-- Prove2me | Definitions.hex_1f.hex_37.Def_RNotes_PartII_Chapter03_Entry_3_4_1_RadiusLimit
-- name    : RNotes_PartII_Chapter03_Entry_3_4_1_RadiusLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:52:14.084936+00:00
-- url     : https://prove2.me/theorems/1f3736fc-2338-5941-bf1a-a500e24f2e85
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_1_RadiusLimit
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_1_RadiusLimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_1_RadiusLimit of the rnote repository at 10f18208.

import Definitions.hex_1b.hex_e8.Def_RNotes_PartII_Chapter03_Entry_3_4_1_EventualRegularity

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.1: fixed-index limits as the Cauchy radius grows

The homogeneous finite Watson identity is now available at every radius.
Before interchanging the growing finite sums with `N → ∞`, this module
isolates the factorwise analytic content: all four Cauchy corrections tend
to one at each fixed bilateral index, and the finite Bailey prefactor tends
to the infinite product prefactor with the compensating factor `1+a`.
-/

open Filter Topology

namespace RNotes.PartII.Chapter03.Entry_3_4_1

open RNotes
open Chapter02.LimitingSearsThomae

/-! ## Polynomial deformation along a scaled geometric orbit -/

/-- For a fixed length, the inverse-parameter polynomial is continuous along
every scaled geometric orbit `c Q^N` and therefore converges to its signed
triangular endpoint.  This scaled form is needed for the reflected
corrections with parameters `Q^N/a²`, `a²Q^N`, and `Q^N/q`. -/
theorem tendsto_inverseParameterDeformation_const_mul_qpow
    (Q c : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => inverseParameterDeformation Q (c * Q ^ N) n)
      atTop (𝓝 (inverseParameterDeformation Q 0 n)) := by
  have hpow : Tendsto (fun N : ℕ => c * Q ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ) :
      Tendsto (fun N : ℕ => c * Q ^ N) atTop (𝓝 (c * 0)))
  have hcontinuous :
      Tendsto (fun t : ℂ => inverseParameterDeformation Q t n)
        (𝓝 0) (𝓝 (inverseParameterDeformation Q 0 n)) := by
    unfold inverseParameterDeformation
    apply tendsto_finset_prod (Finset.range n)
    intro k _hk
    exact tendsto_id.sub tendsto_const_nhds
  exact hcontinuous.comp hpow

/-- The square of the homogeneous deformation endpoint is precisely the
explicit triangular base power used in the two right Cauchy corrections. -/
theorem inverseParameterDeformation_zero_sq_div_triangular
    (Q : ℂ) (hQ : Q ≠ 0) (n : ℕ) :
    inverseParameterDeformation Q 0 n *
        inverseParameterDeformation Q 0 n /
      Q ^ (2 * Nat.choose n 2) = 1 := by
  have htri : Q ^ (2 * Nat.choose n 2) ≠ 0 := pow_ne_zero _ hQ
  apply (div_eq_iff htri).2
  rw [one_mul, inverseParameterDeformation_at_zero]
  calc
    ((-1 : ℂ) ^ n * Q ^ Nat.choose n 2) *
        ((-1 : ℂ) ^ n * Q ^ Nat.choose n 2) =
      ((-1 : ℂ) * (-1)) ^ n *
        Q ^ (Nat.choose n 2 + Nat.choose n 2) := by
          rw [mul_pow, pow_add]
          ring
    _ = Q ^ (2 * Nat.choose n 2) := by
      norm_num
      congr 1
      omega

/-! ## Pointwise convergence of the four finite Cauchy corrections -/

/-- At each fixed nonnegative index, the left Cauchy correction tends to
one.  Its two finite products tend to one, while both deformation factors
tend to the same nonzero signed triangular power. -/
theorem tendsto_cauchyLeftPositiveCorrection_zero
    (a q : ℂ) (hq : q ≠ 0) (hqn : ‖q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => cauchyLeftPositiveCorrection a q 0 N n)
      atTop (𝓝 1) := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hnum₁ := tendsto_finiteQPoch_parameter_qpow q Q hQ n
  have hnum₂ := tendsto_inverseParameterDeformation_const_mul_qpow Q 1 hQ n
  have hden₁ := tendsto_finiteQPoch_parameter_qpow Q Q hQ n
  have hD0 : inverseParameterDeformation Q 0 n ≠ 0 := by
    rw [inverseParameterDeformation_at_zero]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) (pow_ne_zero _ hQ0)
  have ht := (hnum₁.mul hnum₂).div
    (hden₁.mul tendsto_const_nhds) (mul_ne_zero one_ne_zero hD0)
  have ht1 : Tendsto
      ((fun N : ℕ => Upstream.finiteQPoch (q * Q ^ N) Q n *
          inverseParameterDeformation Q (Q ^ N) n) /
        (fun N : ℕ => Upstream.finiteQPoch (Q * Q ^ N) Q n *
          inverseParameterDeformation Q 0 n)) atTop (𝓝 1) := by
    simpa only [one_mul, div_self hD0] using ht
  apply ht1.congr'
  filter_upwards with N
  have hsucc : (q ^ 2) ^ (N + 1) = q ^ 2 * (q ^ 2) ^ N :=
    pow_succ' (q ^ 2) N
  simp only [cauchyLeftPositiveCorrection, mul_zero, zero_mul, zero_div,
    hsucc]
  rfl

/-- At each fixed negative magnitude, the left reflected correction tends
to one.  The deformation parameters `Q^N` and `Q^N/q` approach zero with the
same endpoint polynomial value. -/
theorem tendsto_cauchyLeftNegativeCorrection_zero
    (a q : ℂ) (hq : q ≠ 0) (hqn : ‖q‖ < 1) (m : ℕ) :
    Tendsto (fun N : ℕ => cauchyLeftNegativeCorrection a q 0 N m)
      atTop (𝓝 1) := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hnum₂ := tendsto_inverseParameterDeformation_const_mul_qpow Q 1 hQ m
  have hden₁ := tendsto_finiteQPoch_parameter_qpow Q Q hQ m
  have hden₂ := tendsto_inverseParameterDeformation_const_mul_qpow Q (1 / q) hQ m
  have hD0 : inverseParameterDeformation Q 0 m ≠ 0 := by
    rw [inverseParameterDeformation_at_zero]
    exact mul_ne_zero (pow_ne_zero m (by norm_num)) (pow_ne_zero _ hQ0)
  have ht := hnum₂.div
    (hden₁.mul hden₂) (mul_ne_zero one_ne_zero hD0)
  have ht1 : Tendsto
      ((fun N : ℕ => inverseParameterDeformation Q (Q ^ N) m) /
        (fun N : ℕ => Upstream.finiteQPoch (Q * Q ^ N) Q m *
          inverseParameterDeformation Q ((1 / q) * Q ^ N) m))
      atTop (𝓝 1) := by
    simpa only [one_mul, div_self hD0] using ht
  apply ht1.congr'
  filter_upwards with N
  have hzero : Upstream.finiteQPoch (0 : ℂ) (q ^ 2) m = 1 := by
    simp [Upstream.finiteQPoch]
  have hsucc : (q ^ 2) ^ (N + 1) = q ^ 2 * (q ^ 2) ^ N :=
    pow_succ' (q ^ 2) N
  have hdiv : (q ^ 2) ^ N / q = (1 / q) * (q ^ 2) ^ N := by
    rw [div_eq_mul_inv, one_div]
    ring
  simp only [cauchyLeftNegativeCorrection, mul_zero, zero_mul, hzero,
    one_mul, hsucc, hdiv]
  rfl

/-- The positive very-well-poised correction tends to one at every fixed
index.  Both deformation endpoints equal `(-1)^n Q^(n choose 2)`, so their
product cancels the explicit square triangular power in the denominator. -/
theorem tendsto_cauchyRightPositiveCorrection
    (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => cauchyRightPositiveCorrection a q N n)
      atTop (𝓝 1) := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hA : A ≠ 0 := pow_ne_zero 2 ha
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hnum₁ := tendsto_inverseParameterDeformation_const_mul_qpow Q (1 / A) hQ n
  have hnum₂ := tendsto_inverseParameterDeformation_const_mul_qpow Q 1 hQ n
  have hden₁ := tendsto_finiteQPoch_parameter_qpow Q Q hQ n
  have hden₂ := tendsto_finiteQPoch_parameter_qpow (A * Q) Q hQ n
  have htri : Q ^ (2 * Nat.choose n 2) ≠ 0 := pow_ne_zero _ hQ0
  have ht := (hnum₁.mul hnum₂).div
    (((tendsto_const_nhds.mul hden₁).mul hden₂))
    (mul_ne_zero (mul_ne_zero htri one_ne_zero) one_ne_zero)
  have ht1 : Tendsto
      ((fun N : ℕ =>
          inverseParameterDeformation Q ((1 / A) * Q ^ N) n *
            inverseParameterDeformation Q (Q ^ N) n) /
        (fun N : ℕ => Q ^ (2 * Nat.choose n 2) *
          Upstream.finiteQPoch (Q * Q ^ N) Q n *
          Upstream.finiteQPoch (A * Q * Q ^ N) Q n))
      atTop (𝓝 1) := by
    simpa only [one_mul, mul_one,
      inverseParameterDeformation_zero_sq_div_triangular Q hQ0 n] using ht
  apply ht1.congr'
  filter_upwards with N
  have hsucc : (q ^ 2) ^ (N + 1) = q ^ 2 * (q ^ 2) ^ N :=
    pow_succ' (q ^ 2) N
  have hdiv : (q ^ 2) ^ N / a ^ 2 =
      (1 / a ^ 2) * (q ^ 2) ^ N := by
    rw [div_eq_mul_inv]
    ring
  simp only [cauchyRightPositiveCorrection, hsucc, hdiv, mul_assoc]
  rfl

/-- The negative very-well-poised correction has the same unit limit.  The
factor `a²` changes only the rate at which the second deformation parameter
approaches zero, not its endpoint value. -/
theorem tendsto_cauchyRightNegativeCorrection
    (a q : ℂ) (hq : q ≠ 0) (hqn : ‖q‖ < 1) (m : ℕ) :
    Tendsto (fun N : ℕ => cauchyRightNegativeCorrection a q N m)
      atTop (𝓝 1) := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hnum₁ := tendsto_inverseParameterDeformation_const_mul_qpow Q 1 hQ m
  have hnum₂ := tendsto_inverseParameterDeformation_const_mul_qpow Q A hQ m
  have hden₁ := tendsto_finiteQPoch_parameter_qpow Q Q hQ m
  have hden₂ := tendsto_finiteQPoch_parameter_qpow (1 / A * Q) Q hQ m
  have htri : Q ^ (2 * Nat.choose m 2) ≠ 0 := pow_ne_zero _ hQ0
  have ht := (hnum₁.mul hnum₂).div
    (((tendsto_const_nhds.mul hden₁).mul hden₂))
    (mul_ne_zero (mul_ne_zero htri one_ne_zero) one_ne_zero)
  have ht1 : Tendsto
      ((fun N : ℕ =>
          inverseParameterDeformation Q (Q ^ N) m *
            inverseParameterDeformation Q (A * Q ^ N) m) /
        (fun N : ℕ => Q ^ (2 * Nat.choose m 2) *
          Upstream.finiteQPoch (Q * Q ^ N) Q m *
          Upstream.finiteQPoch ((1 / A) * Q * Q ^ N) Q m))
      atTop (𝓝 1) := by
    simpa only [one_mul, mul_one,
      inverseParameterDeformation_zero_sq_div_triangular Q hQ0 m] using ht
  apply ht1.congr'
  filter_upwards with N
  have hsucc : (q ^ 2) ^ (N + 1) = q ^ 2 * (q ^ 2) ^ N :=
    pow_succ' (q ^ 2) N
  have hdiv : q ^ 2 * (q ^ 2) ^ N / a ^ 2 =
      (1 / a ^ 2) * (q ^ 2) * (q ^ 2) ^ N := by
    rw [div_eq_mul_inv]
    ring
  simp only [cauchyRightNegativeCorrection, hsucc, hdiv, mul_assoc]
  rfl

/-! ## Limit of the finite Bailey product prefactor -/

/-- At the homogeneous endpoint, the finite Bailey product tends to
`(1+a)` times `baileyPrefactor`.  The factor is intentional: every right
endpoint summand contains the reciprocal factor `1/(1+a)`, so it cancels
when the finite identity is passed to the bilateral limit. -/
theorem tendsto_finiteBaileyPrefactorCore_zero
    {a q : ℂ} (hsource : sourceDomain a q)
    (hbailey : BaileyProductAdmissible a q) :
    Tendsto (fun N : ℕ => finiteBaileyPrefactorCore a q 0 N)
      atTop (𝓝 ((1 + a) * baileyPrefactor a q)) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hsource.1 (by norm_num)
  rcases hbailey with
    ⟨_hqa, _hQa, _hnegaq, hAQ, hQA, hqprod, h1pa, _hnega, _hnegQa⟩
  have ht := (((tendsto_finiteQPoch_atTop (q / a) (q ^ 2) hQ).mul
      (tendsto_finiteQPoch_atTop (q ^ 2 / a) (q ^ 2) hQ)).mul
      (tendsto_finiteQPoch_atTop (-a * q) (q ^ 2) hQ)).div
    (((tendsto_finiteQPoch_atTop (a ^ 2 * q ^ 2) (q ^ 2) hQ).mul
      (tendsto_finiteQPoch_atTop (q ^ 2 / a ^ 2) (q ^ 2) hQ)).mul
      (tendsto_finiteQPoch_atTop q (q ^ 2) hQ))
    (mul_ne_zero (mul_ne_zero hAQ hQA) hqprod)
  unfold finiteBaileyPrefactorCore
  dsimp only
  simp only [mul_zero]
  have hzero : ∀ N : ℕ, Upstream.finiteQPoch 0 (q ^ 2) N = 1 := by
    intro N
    simp [Upstream.finiteQPoch]
  simp_rw [hzero, mul_one]
  convert ht using 1 <;> (try rfl)
  unfold baileyPrefactor
  field_simp [h1pa]

end RNotes.PartII.Chapter03.Entry_3_4_1


