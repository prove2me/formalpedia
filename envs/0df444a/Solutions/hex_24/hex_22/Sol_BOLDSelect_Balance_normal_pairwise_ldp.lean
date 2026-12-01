-- Prove2me | solution 1 for BOLDSelect.Balance.normal_pairwise_ldp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:07:49.226263+00:00
-- url     : https://prove2.me/submissions/e10666a4-7c91-4ccd-a006-616af957713a

import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma gau_tail_upper (m : ℝ) (hm : 0 < m) (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal m v).real (Iio 0) ≤ Real.exp (-(m ^ 2 / (2 * v))) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (by exact_mod_cast h.symm))
  have h1 : (gaussianReal m v).real (Iio 0) ≤ (gaussianReal m v).real {x | id x ≤ 0} :=
    measureReal_mono (fun x (hx : x < 0) => (show id x ≤ 0 from le_of_lt hx))
  have h2 := measure_le_le_exp_mul_mgf (μ := gaussianReal m v) (X := id) (t := -(m / v)) 0
    (by have := div_pos hm hv'; linarith) (integrable_exp_mul_gaussianReal _)
  rw [mgf_id_gaussianReal, mul_zero, Real.exp_zero, one_mul] at h2
  refine h1.trans (h2.trans (le_of_eq ?_))
  congr 1
  field_simp
  ring

lemma gau_tail_lower (m : ℝ) (hm : 0 < m) (v : ℝ≥0) (hv : v ≠ 0) :
    (√(2 * π))⁻¹ * Real.exp (-(m + √(v : ℝ)) ^ 2 / (2 * v)) ≤ (gaussianReal m v).real (Iio 0) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (by exact_mod_cast h.symm))
  have hsv : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv'
  set c : ℝ := (√(2 * π * v))⁻¹ * Real.exp (-(m + √(v : ℝ)) ^ 2 / (2 * v)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hpdf : ∀ x ∈ Ioo (-√(v : ℝ)) 0, ENNReal.ofReal c ≤ gaussianPDF m v x := by
    intro x hx
    rw [gaussianPDF, gaussianPDFReal_def]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.2
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : 0 < m - x := by linarith [hx.2]
    have h2 : m - x < m + √(v : ℝ) := by linarith [hx.1]
    have : (x - m) ^ 2 ≤ (m + √(v : ℝ)) ^ 2 := by
      rw [show (x - m) ^ 2 = (m - x) ^ 2 by ring]
      exact pow_le_pow_left₀ h1.le h2.le 2
    linarith
  have hge : ENNReal.ofReal c * ENNReal.ofReal (√(v : ℝ)) ≤ gaussianReal m v (Iio 0) := by
    rw [gaussianReal_apply m hv]
    calc ENNReal.ofReal c * ENNReal.ofReal (√(v : ℝ))
        = ∫⁻ x in Ioo (-√(v : ℝ)) 0, ENNReal.ofReal c := by
          rw [setLIntegral_const, Real.volume_Ioo, zero_sub, neg_neg]
      _ ≤ ∫⁻ x in Ioo (-√(v : ℝ)) 0, gaussianPDF m v x := setLIntegral_mono
          (measurable_gaussianPDF m v) hpdf
      _ ≤ ∫⁻ x in Iio 0, gaussianPDF m v x :=
          lintegral_mono_set (fun x hx => hx.2)
  have hfin : gaussianReal m v (Iio 0) ≠ ⊤ := measure_ne_top _ _
  have := ENNReal.toReal_mono hfin hge
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, ENNReal.toReal_ofReal hsv.le] at this
  refine le_trans (le_of_eq ?_) this
  rw [hc, Real.sqrt_mul (by positivity) (v : ℝ)]
  field_simp

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution (m : ℝ) (hm : 0 < m) (s : ℝ≥0) (hs : s ≠ 0) :
    Tendsto (fun n : ℕ => -Real.log ((gaussianReal m (s / n)).real (Iio 0)) / n) atTop
      (𝓝 (m ^ 2 / (2 * s))) := by
  have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (fun h => hs (by exact_mod_cast h.symm))
  set K : ℝ := Real.log (√(2 * π)) + 1 / 2 with hK
  -- the upper envelope
  have hup : Tendsto (fun n : ℕ => m ^ 2 / (2 * s) + K / n + m / (√(s : ℝ) * √(n : ℝ))) atTop
      (𝓝 (m ^ 2 / (2 * s))) := by
    have h1 : Tendsto (fun n : ℕ => K / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat K
    have h2 : Tendsto (fun n : ℕ => m / (√(s : ℝ) * √(n : ℝ))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => √(s : ℝ) * √(n : ℝ)) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (Real.sqrt_pos.2 hs')
      exact hsq.const_div_atTop m
    simpa using (tendsto_const_nhds.add h1).add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hv : (s / n : ℝ≥0) ≠ 0 := div_ne_zero hs (by exact_mod_cast (show n ≠ 0 by omega))
    have hvr : ((s / n : ℝ≥0) : ℝ) = s / n := by push_cast; ring
    have hlow := gau_tail_lower m hm _ hv
    have hupp := gau_tail_upper m hm _ hv
    have hp : 0 < (gaussianReal m (s / n)).real (Iio 0) := lt_of_lt_of_le (by positivity) hlow
    have hl := Real.log_le_log hp hupp
    rw [Real.log_exp, hvr] at hl
    rw [le_div_iff₀ hn']
    have : m ^ 2 / (2 * (s / n)) = m ^ 2 / (2 * s) * n := by field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hv : (s / n : ℝ≥0) ≠ 0 := div_ne_zero hs (by exact_mod_cast (show n ≠ 0 by omega))
    have hvr : ((s / n : ℝ≥0) : ℝ) = s / n := by push_cast; ring
    have hlow := gau_tail_lower m hm _ hv
    have hpos : 0 < (√(2 * π))⁻¹ * Real.exp (-(m + √(((s / n : ℝ≥0) : ℝ))) ^ 2 / (2 * ((s / n : ℝ≥0) : ℝ))) := by
      positivity
    have hl := Real.log_le_log hpos hlow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_exp, hvr] at hl
    -- algebra on the envelope
    have hsn : √((s : ℝ) / n) = √(s : ℝ) / √(n : ℝ) := Real.sqrt_div' _ hn'.le
    have hsqs : 0 < √(s : ℝ) := Real.sqrt_pos.2 hs'
    have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    have hsq_s : √(s : ℝ) ^ 2 = s := Real.sq_sqrt hs'.le
    have hsq_n : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
    rw [hsn] at hl
    have e : (m + √(s : ℝ) / √(n : ℝ)) ^ 2 / (2 * ((s : ℝ) / n)) =
        n * (m ^ 2 / (2 * s)) + n * (m / (√(s : ℝ) * √(n : ℝ))) + 1 / 2 := by
      field_simp
      linear_combination (2 * m * (n : ℝ) * √(n : ℝ) + (n : ℝ) * √(s : ℝ)) * hsq_s -
        √(s : ℝ) * (s : ℝ) * hsq_n
    rw [div_le_iff₀ hn']
    have e2 : (m ^ 2 / (2 * s) + K / n + m / (√(s : ℝ) * √(n : ℝ))) * n =
        n * (m ^ 2 / (2 * s)) + K + n * (m / (√(s : ℝ) * √(n : ℝ))) := by
      field_simp
    rw [e2, hK]
    have : -(m + √(s : ℝ) / √(n : ℝ)) ^ 2 / (2 * ((s : ℝ) / n)) =
        -((m + √(s : ℝ) / √(n : ℝ)) ^ 2 / (2 * ((s : ℝ) / n))) := by ring
    rw [this, e] at hl
    linarith


