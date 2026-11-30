-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.shiftedExpComplementENN
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:17:25.262094+00:00
-- url     : https://prove2.me/submissions/3cf61c19-de13-4dc4-b72a-976185b05b4d

import Mathlib
import Theorems.hex_ad.hex_7b.Thm_Kyprianou_Ch05_WorkerF_expWeightPrimitive
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false


/-- Apply weighted layer cake to the nonnegative displacement under the restricted measure; its strict tail is exactly the translated potential tail. -/
theorem solution
    (μ : Measure ℝ) (x beta : ℝ) (hb : 0 < beta) :
    (∫⁻ z in Ioi x, ENNReal.ofReal (1-Real.exp (-beta*(z-x))) ∂μ) =
      ∫⁻ y in Ioi (0 : ℝ), μ (Ioi (x+y)) *
        ENNReal.ofReal (beta * Real.exp (-beta*y)) := by
  let ν := μ.restrict (Ioi x)
  let f : ℝ → ℝ := fun z => z-x
  let g : ℝ → ℝ := fun t => beta * Real.exp (-beta*t)
  have hf : 0 ≤ᵐ[ν] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact sub_nonneg.mpr (mem_Ioi.mp hz).le
  have hfm : AEMeasurable f ν := by
    dsimp [f]
    exact (measurable_id.sub_const x).aemeasurable
  have hg : Continuous g := by fun_prop
  have hgi : ∀ t > 0, IntervalIntegrable g volume 0 t :=
    fun t _ => hg.intervalIntegrable 0 t
  have hgn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ g t :=
    Eventually.of_forall fun t => mul_nonneg hb.le (Real.exp_pos _).le
  have h := lintegral_comp_eq_lintegral_meas_lt_mul ν hf hfm hgi hgn
  calc
    _ = ∫⁻ z, ENNReal.ofReal (∫ t in 0..f z, g t) ∂ν := by
      apply lintegral_congr
      intro z
      rw [Kyprianou.Ch05.WorkerF.expWeightPrimitive beta (z-x) hb]
    _ = _ := h.trans (by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hs : {a : ℝ | y < f a} = Ioi (x+y) := by
        ext z
        simp only [mem_setOf_eq, mem_Ioi, f]
        constructor <;> intro h <;> linarith
      rw [hs]
      dsimp [ν]
      rw [Measure.restrict_apply measurableSet_Ioi]
      rw [inter_eq_left.mpr]
      exact Ioi_subset_Ioi (by linarith [mem_Ioi.mp hy]))

