-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.supremumReflectedPotentialNonsingularV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:09:08.486313+00:00
-- url     : https://prove2.me/submissions/6167bb74-eaa4-4ef0-bd0d-7281b286491d

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_a6.hex_15.Thm_Kyprianou_Ch08_StageB_sourceSupremumPotentialRightScaleDerivativeV1
import Theorems.hex_0c.hex_8f.Thm_Kyprianou_Ch08_StageB_actualSupremumReflectedKilledOccupationBothOrdersV1
import Theorems.hex_21.hex_5b.Thm_Kyprianou_Ch08_StageB_sourceGridOccupationPositiveDiscount
import Theorems.hex_e8.hex_7a.Thm_Kyprianou_Ch08_StageB_sourceSupImpulseCDFFromPositiveAtZeroV1
import Theorems.hex_9e.hex_99.Thm_Kyprianou_Ch08_StageB_positive_right_derivative_strict_increment
import Theorems.hex_53.hex_56.Thm_Kyprianou_Ch08_StageB_clippedScalePrimitiveRightDerivativeV1
import Theorems.hex_27.hex_05.Thm_Kyprianou_Ch08_StageB_impulseOccupiedCDFLimit
import Theorems.hex_36.hex_16.Thm_Kyprianou_Ch08_StageB_supGridSourceCDFLimitV1
import Theorems.hex_60.hex_80.Thm_Kyprianou_Ch08_StageB_antitoneENNRealInfimumOfRealLimitV1
import Theorems.hex_11.hex_0d.Thm_Kyprianou_Ch08_StageB_supremumReflectedCDFRightDerivativeV1
import Theorems.hex_69.hex_d3.Thm_Kyprianou_Ch08_StageB_rightCDFDensityWithZeroAtom
import Theorems.hex_0d.hex_18.Thm_Kyprianou_Ch08_StageB_monotoneClippedScaleCDFHasNonnegativeRealExpressionV1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem solution
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (q x a : ℝ) (hq : 0 ≤ q) (ha : 0 < a)
    (hx : 0 ≤ x) (hxa : x < a) (hd : 0 < derivWithin (W q) (Ici a) a) :
    IsSupremumReflectedPotential P D.X q x a (supremumReflectedScaleResolvent W q x a) := by
  let V := W q
  let s := derivWithin V (Ici a) a
  let J (b : ℝ) := ∫ u in (0 : ℝ)..b, V u
  let F (y : ℝ) := V (a-x) * V y / s - J (max (y-x) 0)
  let F' (y : ℝ) := V (a-x) * derivWithin V (Ici y) y / s - V (y-x)
  let e := supImpulseSpacing
  let k (t : ℝ≥0) := ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
  have hQ := hW q hq
  have hVm : MonotoneOn V (Ici (0 : ℝ)) := hQ.2.2.2.2.1
  have hVc : ContinuousOn V (Ici (0 : ℝ)) := hQ.2.2.2.1
  have hVr (y : ℝ) (hy : 0 < y) : HasDerivWithinAt V (derivWithin V (Ici y) y) (Ici y) y :=
    (sourceSupremumPotentialRightScaleDerivativeV1 Ω P D ψ W hψ hW q y hq hy).1
  have hs (r : ℝ) (hr : 0 ≤ r) (hrd : 0 < derivWithin (W r) (Ici a) a)
      (d : ℝ) (hd' : 0 < d) : W r a < W r (a+d) :=
    positive_right_derivative_strict_increment (W r) a _ hrd
      ((hW r hr).2.2.2.2.1.mono (fun _ h => ha.le.trans h))
      (sourceSupremumPotentialRightScaleDerivativeV1 Ω P D ψ W hψ hW r a hr ha).1 d hd'
  have he (n : ℕ) : 0 < e n := pow_pos (by norm_num) _
  have he0 : Tendsto e atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hJ (y : ℝ) (hy : 0 ≤ y) : HasDerivWithinAt J (V y) (Ici y) y := by
    have h := clippedScalePrimitiveRightDerivativeV1 V hVc hQ.2.1 0 y
    simp only [sub_zero] at h
    apply h.congr_of_mem _ (Set.mem_Ici.mpr le_rfl)
    intro z hz
    change J z = J (max z 0)
    rw [max_eq_left (hy.trans hz)]
  obtain ⟨U,hU,hSupport,_⟩ :=
    actualSupremumReflectedKilledOccupationBothOrdersV1 Ω P D q x a hq ha hx hxa
  have hCDF (y : ℝ) (hy : y ∈ Icc (0 : ℝ) a) : U (Iic y) = ENNReal.ofReal (F y) := by
    let G (n : ℕ) := V (a-x) * ((J (y+e n)-J y)/(V (a+e n)-V a)) - J (max (y-x) 0)
    let I (n : ℕ) := ∫⁻ t : ℝ≥0, k t * P {w | (t : WithTop ℝ≥0) <
      supImpulseRuin D.X x a (e n) w ∧ a-y ≤ supImpulseReserve D.X x a (e n) t w}
      ∂positiveTimeLebesgue
    have hIeq (n : ℕ) : I n = ENNReal.ofReal (G n) := by
      rcases hq.eq_or_lt with hqz | hqp
      · have hz : q = 0 := hqz.symm
        have h0 := sourceSupImpulseCDFFromPositiveAtZeroV1 P D ψ W hW x a (e n) y
          hxa.le ha.le hy.1 (he n) (by simpa only [hz] using hs q hq hd (e n) (he n))
        have hpos := h0 (fun r hr hrstep => (sourceGridOccupationPositiveDiscount Ω P D ψ hψ W hW
          r x a (e n) y hr ha hx hxa.le (he n) hy.1 hy.2 hrstep).2)
        simpa only [I,G,V,J,k,hz,zero_mul,neg_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul]
          using hpos
      · exact (sourceGridOccupationPositiveDiscount Ω P D ψ hψ W hW
          q x a (e n) y hqp ha hx hxa.le (he n) hy.1 hy.2 (hs q hq hd (e n) (he n))).2
    have hIFin (n : ℕ) : I n < ⊤ := by rw [hIeq n]; exact ENNReal.ofReal_lt_top
    have hOcc := supGridSourceCDFLimitV1 P D q x a y hx ha 0 hIFin
    have hLim : Tendsto G atTop (𝓝 (F y)) := by
      simpa only [G,F,mul_div_assoc] using
        (impulseOccupiedCDFLimit V J x a y s hd (hVr a ha) (hJ y hy.1) e he he0).2
    have hInf := antitoneENNRealInfimumOfRealLimitV1 I G (F y) hOcc.2 hIeq hLim
    rw [hU.2.2.2.2 _ measurableSet_Iic]
    exact hOcc.1.trans hInf
  have hJc : ContinuousOn J (Icc (0 : ℝ) a) := by
    have hI : IntervalIntegrable V volume 0 a :=
      (hVc.mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc ha.le
    simpa only [J,uIcc_of_le ha.le] using
      (intervalIntegral.continuousOn_primitive_interval' hI (a := (0:ℝ)) left_mem_uIcc)
  have hFc : ContinuousOn F (Icc (0 : ℝ) a) := by
    have harg : Continuous (fun y : ℝ => max (y-x) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    refine ((continuousOn_const.mul (hVc.mono Icc_subset_Ici_self)).div_const _).sub
      (hJc.comp harg.continuousOn ?_)
    intro y hy
    exact ⟨le_max_right _ _,max_le (sub_le_self _ hx |>.trans hy.2) ha.le⟩
  have hFzero : F 0 = V (a-x) * V 0 / s := by
    have hclip : max ((0 : ℝ)-x) 0 = 0 := max_eq_right (sub_nonpos.mpr hx)
    simp only [F,hclip,J,intervalIntegral.integral_same,sub_zero]
  have hFpos : ∀ y ∈ Icc (0 : ℝ) a, 0 ≤ F y := by
    have hP (y : ℝ) (hy : 0 < y) : 0 < V y :=
      (sourceSupremumPotentialRightScaleDerivativeV1 Ω P D ψ W hψ hW q y hq hy).2.1
    have hC : 0 < V (a-x) / s := div_pos (hP _ (sub_pos.mpr hxa)) hd
    have hm : MonotoneOn (fun y => ENNReal.ofReal (F y)) (Icc 0 a) := by
      intro y hy z hz hyz
      change ENNReal.ofReal (F y) ≤ ENNReal.ofReal (F z)
      rw [← hCDF y hy,← hCDF z hz]
      exact measure_mono (Iic_subset_Iic.mpr hyz)
    have h := monotoneClippedScaleCDFHasNonnegativeRealExpressionV1 V hVc hVm
      (hQ.2.2.1 0) hP a x (V (a-x) / s) hx hC
      (by simpa only [F,J,div_mul_eq_mul_div] using hm)
    simpa only [F,J,div_mul_eq_mul_div] using h
  have hFder (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) a) : HasDerivWithinAt F (F' y) (Ioi y) y :=
    (supremumReflectedCDFRightDerivativeV1 V hVc hQ.2.1 x y (V (a-x)) s (hVr y hy.1)).mono
      Ioi_subset_Ici_self
  have hUeq := rightCDFDensityWithZeroAtom U a ha.le F F' hSupport hFc hFpos hCDF hFder
  rw [hFzero] at hUeq
  rw [← show U = supremumReflectedScaleResolvent W q x a from hUeq]
  exact hU
