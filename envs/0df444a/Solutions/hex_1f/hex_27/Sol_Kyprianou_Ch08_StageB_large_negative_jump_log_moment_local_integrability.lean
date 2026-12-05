-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.large_negative_jump_log_moment_local_integrability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:38:41.299798+00:00
-- url     : https://prove2.me/submissions/fd3778ba-e93b-41f0-b56c-2a6be0d05bf0

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Theorems.hex_85.hex_b1.Thm_Kyprianou_Ch08_StageB_large_negative_jump_log_kernel_bound

open MeasureTheory Set Filter Function
set_option autoImplicit false

theorem solution (J : Measure ℝ) [IsFiniteMeasure J]
    (hSupp : ∀ᵐ b ∂J, 1 ≤ b) (hLog : Integrable Real.log J) :
    ∀ u : ℝ, 0 < u →
      IntervalIntegrable (fun v : ℝ => ∫ b, (1 - Real.exp (-b*v))/v ∂J) volume 0 u := by
  intro u hu
  let U := max 1 u
  have hU : 1 ≤ U := le_max_left _ _
  have huU : u ≤ U := le_max_right _ _
  let μ := volume.restrict (Ioc (0 : ℝ) U)
  let K (b v : ℝ) := (1-Real.exp (-b*v))/v
  let D (b : ℝ) := 1+Real.log U+Real.log b
  have hm : Measurable (uncurry K) := by dsimp [K,uncurry]; fun_prop
  have hD : Integrable D J := (integrable_const (1+Real.log U)).add hLog
  have hp (b v : ℝ) (hb : 1 ≤ b) (hv : 0 < v) : 0 ≤ K b v := by
    apply div_nonneg _ hv.le
    apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hv.le)
  have hProd : Integrable (uncurry K) (J.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨hSupp.mono (fun b hb =>
      (Kyprianou.Ch08.StageB.large_negative_jump_log_kernel_bound b U hb hU).1),?_⟩
    apply hD.mono_nonneg hm.aestronglyMeasurable.norm.integral_prod_right'
    · exact ae_of_all _ fun b => integral_nonneg fun v => norm_nonneg _
    · apply hSupp.mono
      intro b hb
      calc
        (∫ v, ‖uncurry K (b,v)‖ ∂μ) = ∫ v, K b v ∂μ := by
          apply integral_congr_ae
          apply (ae_restrict_iff' measurableSet_Ioc).mpr
          exact ae_of_all _ fun v hv => by
            simp only [uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (hp b v hb hv.1)]
        _ ≤ D b := (Kyprianou.Ch08.StageB.large_negative_jump_log_kernel_bound b U hb hU).2
  have hFull : IntegrableOn (fun v => ∫ b, K b v ∂J) (Ioc 0 U) := hProd.integral_prod_right
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mpr
    (hFull.mono_set (Ioc_subset_Ioc_right huU))
