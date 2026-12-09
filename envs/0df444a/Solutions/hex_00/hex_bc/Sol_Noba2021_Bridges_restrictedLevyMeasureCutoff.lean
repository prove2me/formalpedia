-- Prove2me | solution 1 for Noba2021.Bridges.restrictedLevyMeasureCutoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:52:08.119889+00:00
-- url     : https://prove2.me/submissions/28be3fb7-9df8-4624-a674-8a7c5a33548d

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (hν : IsLevyMeasure ν) (η : ℝ) (hη : η≤1) :
    let S := {z : ℝ | |z|<η}
    IsLevyMeasure (ν.restrict S) ∧ (ν.restrict S) (Ioo (-1:ℝ) 1)ᶜ=0 ∧
      Integrable (fun z : ℝ => z^2) (ν.restrict S) := by
  dsimp only
  let S := {z : ℝ | |z|<η}
  have hS : MeasurableSet S := measurableSet_lt measurable_abs measurable_const
  have H (z : ℝ) (hz : z∈S) : |z|<1 := (show |z|<η from hz).trans_le hη
  refine ⟨⟨le_antisymm ((Measure.restrict_le_self (s:=S)) {0} |>.trans_eq hν.1) bot_le,
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hν.2⟩,?_,?_⟩
  · rw [Measure.restrict_apply measurableSet_Ioo.compl]
    change ν ((Ioo (-1:ℝ) 1)ᶜ ∩ S)=0
    suffices h : (Ioo (-1:ℝ) 1)ᶜ ∩ S = ∅ by rw [h,measure_empty]
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz,hz'⟩
    exact hz (abs_lt.mp (H z hz'))
  · have hm : Measurable (fun z : ℝ => z^2) := measurable_id.pow_const _
    refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall (fun z => sq_nonneg z))).mpr ?_⟩
    calc
      _ = ∫⁻ z, ENNReal.ofReal (min 1 (z^2)) ∂ν.restrict S := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hS] with z hz
        rw [min_eq_right]
        have h := H z hz
        nlinarith [sq_abs z,abs_nonneg z]
      _ ≤ ∫⁻ z, ENNReal.ofReal (min 1 (z^2)) ∂ν := lintegral_mono' Measure.restrict_le_self le_rfl
      _ < ⊤ := hν.2
