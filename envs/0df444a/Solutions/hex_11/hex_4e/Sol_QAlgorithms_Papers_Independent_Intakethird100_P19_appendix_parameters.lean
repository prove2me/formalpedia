-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P19.appendix_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:01:59.288901+00:00
-- url     : https://prove2.me/submissions/816ba5c0-d052-4226-9ee0-1b31acebc354

import Definitions.hex_79.hex_1e.Def_QAlgorithms_Papers_Independent_Intakethird100_P19
set_option maxHeartbeats 1200000
noncomputable section

open QAlgorithms QAlgorithms.Entanglement Filter

open scoped Matrix ComplexOrder ComplexConjugate ENNReal

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Intakethird100.P19

open QAlgorithms.Papers.Independent.Information100.P21 (Op FiniteLOCC)

open QAlgorithms.Papers.Independent.Information100.P19 (Bip)

open QAlgorithms.Papers.Independent.Information100.P69 (CP)

open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

open QAlgorithms.Papers.Independent.Dependency50.P19 (epr)

/-- Appendix A, PDF pp.33-34 (parameters used on p.12): the constructed
values delta=d^(-4), epsilon=d^(-12) satisfy both (10) and (11). -/
theorem solution (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    let delta := ((d : ℝ) ^ 4)⁻¹
    let epsilon := ((d : ℝ) ^ 12)⁻¹
    0 < delta ∧ delta < 1 ∧ 0 < epsilon ∧ epsilon < 1 ∧
      1 - delta ≤ 1 / (1 + (d : ℝ) ^ 2 / Real.sqrt ((d : ℝ) - 1) *
        Real.sqrt ((1 - epsilon) * epsilon)) ∧
      (d : ℝ) ^ 2 * (1 - epsilon) ≤
        1 + Real.sqrt ((k : ℝ) - 1) / Real.sqrt ((1 - delta) * delta) := by
  let x : ℝ := d
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hd
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hx0 : 0 < x := by linarith
  let t := (x^2)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have htx : x^2*t=1 := mul_inv_cancel₀ (pow_ne_zero _ hx0.ne')
  have hx2 : 1 < x^2 := by nlinarith [sq_nonneg (x-2)]
  have ht1 : t < 1 := by
    by_contra h
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (sq_nonneg x)]
  have hdlt : t^2 < 1 := by simpa using pow_lt_pow_left₀ ht1 ht.le (show (2:ℕ) ≠ 0 by decide)
  have helt : t^6 < 1 := by simpa using pow_lt_pow_left₀ ht1 ht.le (show (6:ℕ) ≠ 0 by decide)
  have dEq : (x^4)⁻¹=t^2 := by dsimp [t]; field_simp [hx0.ne'] <;> ring
  have eEq : (x^12)⁻¹=t^6 := by dsimp [t]; field_simp [hx0.ne'] <;> ring
  change 0 < (x^4)⁻¹ ∧ (x^4)⁻¹ < 1 ∧ 0 < (x^12)⁻¹ ∧ (x^12)⁻¹ < 1 ∧ 1-(x^4)⁻¹ ≤ 1/(1+x^2/Real.sqrt (x-1)*Real.sqrt ((1-(x^12)⁻¹)*(x^12)⁻¹)) ∧ x^2*(1-(x^12)⁻¹) ≤ 1+Real.sqrt ((k:ℝ)-1)/Real.sqrt ((1-(x^4)⁻¹)*(x^4)⁻¹)
  rw [dEq,eEq]
  refine ⟨by positivity,hdlt,by positivity,helt,?_,?_⟩
  · have hs : 1 ≤ Real.sqrt (x-1) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hf : x^2/Real.sqrt (x-1) ≤ x^2 := by
      apply (div_le_iff₀ (by linarith : 0 < Real.sqrt (x-1))).2
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hs)]
    have he : Real.sqrt ((1-t^6)*t^6) ≤ t^3 := by
      apply (Real.sqrt_le_left (by positivity)).2
      nlinarith [sq_nonneg (t^6)]
    have hm := mul_le_mul hf he (Real.sqrt_nonneg _) (sq_nonneg x)
    have hxt : x^2*t^3=t^2 := by linear_combination t^2*htx
    rw [hxt] at hm
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hdlt.le) (sub_nonneg.mpr hm),sq_nonneg (t^2)]
  · have hs : 1 ≤ Real.sqrt ((k:ℝ)-1) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hu : Real.sqrt ((1-t^2)*t^2) ≤ t := by
      apply (Real.sqrt_le_left ht.le).2
      nlinarith [sq_nonneg (t^2)]
    have hv : 0 < Real.sqrt ((1-t^2)*t^2) := Real.sqrt_pos.2 (mul_pos (sub_pos.mpr hdlt) (pow_pos ht _))
    have hm : x^2 ≤ Real.sqrt ((k:ℝ)-1)/Real.sqrt ((1-t^2)*t^2) := by
      apply (le_div_iff₀ hv).2
      calc
        _ ≤ x^2*t := mul_le_mul_of_nonneg_left hu (sq_nonneg x)
        _ = 1 := htx
        _ ≤ _ := hs
    nlinarith [mul_nonneg (sq_nonneg x) (pow_nonneg ht.le 6)]
