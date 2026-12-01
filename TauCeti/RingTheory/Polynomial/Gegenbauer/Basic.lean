/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.ComputeDegree

/-!
# The Gegenbauer polynomials

This file defines the Gegenbauer (ultraspherical) polynomials `Cₙ^{(λ)}` over a commutative
`ℚ`-algebra `R`, with the parameter `λ : R`, by the explicit sum (DLMF 18.5.10)

  `Cₙ^{(λ)} = ∑ k ≤ n/2, (-1)^k (λ)_{n-k} / (k! (n-2k)!) (2X)^{n-2k}`,

where `(λ)_m` is the rising factorial `(ascPochhammer R m).smeval λ`. The rational factors act
through `Algebra ℚ R`, so no division by a parameter-dependent element of `R` occurs, and the
definition makes sense at every `λ`, including `λ = 0` and the negative integers.

For real `λ` with `-1/2 < λ` and `λ ≠ 0`, the Gegenbauer polynomials are the orthogonal
polynomials for the weight `(1 - x²)^{λ - 1/2}` on `(-1, 1)`, and up to normalization they are the
Jacobi polynomials `Pₙ^{(λ-1/2, λ-1/2)}`; `Cₙ^{(1/2)}` is the Legendre polynomial. At `λ = 0` the
definition gives `Cₙ^{(0)} = 0` for every `n ≥ 1`, so that case is excluded there.

## Main definitions and results

* `Polynomial.gegenbauer λ n`: the Gegenbauer polynomial `Cₙ^{(λ)}`, with the defining sum
  `Polynomial.gegenbauer_def`, and the first two values `Polynomial.gegenbauer_zero`,
  `Polynomial.gegenbauer_one`, and the degenerate case `Polynomial.gegenbauer_zero_left` at `λ = 0`.
* `Polynomial.coeff_gegenbauer_self`: the coefficient of `X^n` is `2ⁿ (λ)ₙ / n!`
  (DLMF Table 18.3.1).
* `Polynomial.degree_gegenbauer`: `Cₙ^{(λ)}` has degree `n` as soon as `(λ)ₙ ≠ 0`, and
  `Polynomial.degree_gegenbauer_eq_iff`: exactly then.
* `Polynomial.gegenbauer_comp_neg_X`: the parity `Cₙ^{(λ)}(-X) = (-1)ⁿ Cₙ^{(λ)}(X)`.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov/18>: 18.5.10,
  Tables 18.3.1 and 18.6.1.
* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, Section 4.7.
-/

public section

open Finset

namespace Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The Gegenbauer polynomial `Cₙ^{(λ)}` over a commutative `ℚ`-algebra (DLMF 18.5.10):
`∑ k ≤ n/2, (-1)^k (λ)_{n-k} / (k! (n-2k)!) (2X)^{n-2k}`, with the rising factorial
`(λ)_{n-k} = (ascPochhammer R (n - k)).smeval λ`. -/
noncomputable def gegenbauer (lam : R) (n : ℕ) : R[X] :=
  ∑ k ∈ range (n / 2 + 1),
    ((-1 : R) ^ k * (((1 : ℚ) / (k.factorial * (n - 2 * k).factorial)) •
      (ascPochhammer R (n - k)).smeval lam)) • (C 2 * X) ^ (n - 2 * k)

/-- The defining explicit sum of the Gegenbauer polynomial `Cₙ^{(λ)}`. -/
theorem gegenbauer_def (lam : R) (n : ℕ) :
    gegenbauer lam n = ∑ k ∈ range (n / 2 + 1),
      ((-1 : R) ^ k * (((1 : ℚ) / (k.factorial * (n - 2 * k).factorial)) •
        (ascPochhammer R (n - k)).smeval lam)) • (C 2 * X) ^ (n - 2 * k) := by
  rw [gegenbauer]

/-- The Gegenbauer polynomial of index `0` is `1`. -/
@[simp]
theorem gegenbauer_zero (lam : R) : gegenbauer lam 0 = 1 := by
  simp [gegenbauer_def]

/-- The Gegenbauer polynomial of index `1` is `2λX` (the zero polynomial at `λ = 0`). -/
@[simp]
theorem gegenbauer_one (lam : R) : gegenbauer lam 1 = C (2 * lam) * X := by
  simp only [gegenbauer_def, smul_eq_C_mul]
  simp [C_mul]
  ring

/-- At `λ = 0` every Gegenbauer polynomial of positive index vanishes, since each summand carries
a rising factorial `(0)_{n+1-k}` of positive length. -/
@[simp]
theorem gegenbauer_zero_left (n : ℕ) : gegenbauer (0 : R) (n + 1) = 0 := by
  rw [gegenbauer_def]
  refine sum_eq_zero fun k hk => ?_
  have hk' := mem_range.1 hk
  have hne : n + 1 - k ≠ 0 := by omega
  simp [← eval_eq_smeval, hne]

/-- The summation index `k ≤ n / 2` of the defining sum satisfies `2k ≤ n`. -/
private lemma two_mul_le_of_mem_range {n k : ℕ} (hk : k ∈ range (n / 2 + 1)) : 2 * k ≤ n := by
  have := mem_range.1 hk
  omega

/-- The Gegenbauer polynomial `Cₙ^{(λ)}` has natural degree at most `n`. -/
theorem natDegree_gegenbauer_le (lam : R) (n : ℕ) : (gegenbauer lam n).natDegree ≤ n := by
  rw [gegenbauer_def]
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_smul_le _ _).trans ?_
  have : ((C 2 * X : R[X]) ^ (n - 2 * k)).natDegree ≤ n - 2 * k := by compute_degree
  exact this.trans (Nat.sub_le n _)

/-- The Gegenbauer polynomial `Cₙ^{(λ)}` has degree at most `n`. -/
theorem degree_gegenbauer_le (lam : R) (n : ℕ) : (gegenbauer lam n).degree ≤ n :=
  degree_le_of_natDegree_le (natDegree_gegenbauer_le lam n)

/-- The coefficient of `X^n` in `Cₙ^{(λ)}` is `2ⁿ (λ)ₙ / n!` (DLMF Table 18.3.1): the summand
`k = 0` is the only one of the defining sum that can contribute to the coefficient of `X^n`. -/
theorem coeff_gegenbauer_self (lam : R) (n : ℕ) :
    (gegenbauer lam n).coeff n =
      ((2 : ℚ) ^ n / n.factorial) • (ascPochhammer R n).smeval lam := by
  rw [gegenbauer_def, finsetSum_coeff, sum_eq_single 0]
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_zero, Nat.sub_zero,
      mul_pow, ← C_pow]
    rw [AddMonoidAlgebra.coeff_smul_apply, coeff_C_mul_X_pow]
    simp only [↓reduceIte, smul_eq_mul, Algebra.smul_def, div_eq_inv_mul, map_mul, map_pow,
      map_ofNat, map_one]
    ring
  · intro k hk hk0
    have h2k := two_mul_le_of_mem_range hk
    have hne : n ≠ n - 2 * k := by omega
    rw [mul_pow, ← C_pow, AddMonoidAlgebra.coeff_smul_apply, coeff_C_mul_X_pow]
    simp [hne]
  · intro h
    exact absurd (mem_range.2 (Nat.succ_pos _)) h

private lemma coeff_gegenbauer_self_ne_zero {lam : R} {n : ℕ}
    (h : (ascPochhammer R n).smeval lam ≠ 0) : (gegenbauer lam n).coeff n ≠ 0 := by
  rw [coeff_gegenbauer_self]
  exact smul_ne_zero (div_ne_zero (pow_ne_zero _ two_ne_zero)
    (Nat.cast_ne_zero.2 n.factorial_ne_zero)) h

/-- The Gegenbauer polynomial `Cₙ^{(λ)}` has degree `n` as soon as the rising factorial `(λ)ₙ` is
nonzero; over `ℝ` this holds for `-1/2 < λ`, `λ ≠ 0`. The hypothesis is on `(λ)ₙ`, not `(2λ)ₙ`: at
`λ = -1`, `n = 2`, `(2λ)₂ = 2 ≠ 0` but `(λ)₂ = 0`, and `C₂^{(-1)} = 1` has degree `0`. -/
theorem degree_gegenbauer (lam : R) (n : ℕ) (h : (ascPochhammer R n).smeval lam ≠ 0) :
    (gegenbauer lam n).degree = n :=
  degree_eq_of_le_of_coeff_ne_zero (degree_gegenbauer_le lam n) (coeff_gegenbauer_self_ne_zero h)

/-- The Gegenbauer polynomial `Cₙ^{(λ)}` has degree `n` exactly when the rising factorial `(λ)ₙ`
is nonzero; otherwise its degree drops below `n`. -/
theorem degree_gegenbauer_eq_iff (lam : R) (n : ℕ) :
    (gegenbauer lam n).degree = n ↔ (ascPochhammer R n).smeval lam ≠ 0 := by
  refine ⟨fun h hz => ?_, degree_gegenbauer lam n⟩
  have hc := coeff_ne_zero_of_eq_degree h
  rw [coeff_gegenbauer_self, hz, smul_zero] at hc
  exact hc rfl

/-- The Gegenbauer polynomial `Cₙ^{(λ)}` has natural degree `n` as soon as `(λ)ₙ ≠ 0`. -/
theorem natDegree_gegenbauer (lam : R) (n : ℕ) (h : (ascPochhammer R n).smeval lam ≠ 0) :
    (gegenbauer lam n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_gegenbauer_le lam n)
    (coeff_gegenbauer_self_ne_zero h)

/-- The leading coefficient of `Cₙ^{(λ)}` is `2ⁿ (λ)ₙ / n!` whenever `(λ)ₙ ≠ 0`. -/
theorem leadingCoeff_gegenbauer (lam : R) (n : ℕ) (h : (ascPochhammer R n).smeval lam ≠ 0) :
    (gegenbauer lam n).leadingCoeff =
      ((2 : ℚ) ^ n / n.factorial) • (ascPochhammer R n).smeval lam := by
  rw [leadingCoeff, natDegree_gegenbauer lam n h, coeff_gegenbauer_self]

/-- The parity of the Gegenbauer polynomials: `Cₙ^{(λ)}(-X) = (-1)ⁿ Cₙ^{(λ)}(X)`
(DLMF Table 18.6.1). Every term of the defining sum has degree `n - 2k ≡ n mod 2`. -/
theorem gegenbauer_comp_neg_X (lam : R) (n : ℕ) :
    (gegenbauer lam n).comp (-X) = (-1 : R) ^ n • gegenbauer lam n := by
  rw [gegenbauer_def, sum_comp, smul_sum]
  refine sum_congr rfl fun k hk => ?_
  have h2k := two_mul_le_of_mem_range hk
  have hpow : (-1 : R) ^ n = (-1) ^ (n - 2 * k) :=
    calc (-1 : R) ^ n = (-1) ^ (n - 2 * k) * (-1) ^ (2 * k) := by
          rw [← pow_add, Nat.sub_add_cancel h2k]
      _ = (-1) ^ (n - 2 * k) := by rw [pow_mul, neg_one_sq, one_pow, mul_one]
  rw [smul_comp, pow_comp, mul_comp, C_comp, X_comp, mul_neg, smul_comm]
  congr 1
  rw [neg_pow, hpow, smul_eq_C_mul, C_pow, C_neg, C_1]

end Polynomial
