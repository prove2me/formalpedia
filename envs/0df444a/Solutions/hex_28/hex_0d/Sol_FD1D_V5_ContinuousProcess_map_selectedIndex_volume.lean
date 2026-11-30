-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.map_selectedIndex_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:16:49.844984+00:00
-- url     : https://prove2.me/submissions/d47bec03-07de-4126-a85b-86b11ba18d39

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_7f.hex_50.Thm_FD1D_V5_ContinuousProcess_map_coe_volume
import Theorems.hex_2a.hex_ed.Thm_FD1D_FiniteLaw_measure_ext_of_singletons
import Theorems.hex_56.hex_b4.Thm_FD1D_FiniteLaw_toMeasure_apply_singleton
attribute [local simp] FD1D.FiniteLaw.toMeasure_apply_singleton



set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (q : DyadicMass L) (hq : q.IsProbability) :
    Measure.map (fun u : unitInterval => q.selectedIndex (u : ℝ)) volume =
      (q.selectedIndexLaw hq).toMeasure := by
  change
    Measure.map
        (q.selectedIndex ∘ (fun u : unitInterval => (u : ℝ))) volume =
      (q.selectedIndexLaw hq).toMeasure
  rw [← Measure.map_map q.selectedIndex_measurable measurable_subtype_coe]
  rw [map_coe_volume]
  letI : IsProbabilityMeasure DyadicMass.uniformDemand := by
    rw [← map_coe_volume]
    exact Measure.isProbabilityMeasure_map
      measurable_subtype_coe.aemeasurable
  apply FiniteLaw.measure_ext_of_singletons
  intro i
  rw [FiniteLaw.toMeasure_apply_singleton]
  apply (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [DyadicMass.selectedIndexLaw_mass]
  rw [ENNReal.toReal_ofReal (q.leafMass_nonneg hq.nonneg i)]
  exact q.selectedIndexPushforwardMass_eq_leafMass hq i
end FD1D.V5.ContinuousProcess
