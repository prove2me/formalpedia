-- Prove2me | solution 1 for Kyprianou.Ch10.SupremumRepair.stopped_progeny_finite_at_finite_strict_upcross
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T03:47:01.171786+00:00
-- url     : https://prove2.me/submissions/dfbabe36-079c-453c-9268-42304f099c7c

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross extinction extendedProgenyLaplace_zero_finite)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 discountedProgenyV3)

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a : Time)
    (hu : upcross Y a w < ⊤) :
    stoppedProgenyV3 Y w (upcross Y a w) < ⊤ := by
  let τ := upcross Y a w
  have hτ : τ ≠ ⊤ := hu.ne
  rw [stoppedProgenyV3,if_neg hτ]
  have hZero : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ 0 := by
    rw [ae_iff]
    have hs : {r : ℝ | ¬ r ≠ 0} = ({0} : Set ℝ) := by ext r; simp
    rw [hs, measure_singleton]
  have hBound : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ico 0 τ.toReal),
      Y.process r.toNNReal w ≤ (a : Mass) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ico : MeasurableSet (Ico (0 : ℝ) τ.toReal)),
      ae_restrict_of_ae hZero] with r hr hne
    by_contra! hHigh
    have hrpos : 0 < r := lt_of_le_of_ne hr.1 hne.symm
    have hrt : (r.toNNReal : Mass) < τ := by
      rw [← ENNReal.coe_toNNReal hτ, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
        Real.coe_toNNReal _ hrpos.le]
      exact hr.2
    have hmin : τ ≤ (r.toNNReal : Mass) := sInf_le
      ⟨ENNReal.coe_ne_top, ENNReal.coe_pos.mpr (Real.toNNReal_pos.mpr hrpos),
       by simpa only [ENNReal.toNNReal_coe] using hHigh⟩
    exact hrt.not_ge hmin
  refine lt_of_le_of_lt (lintegral_mono_ae hBound) ?_
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ico]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

