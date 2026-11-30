-- Prove2me | solution 1 for HsVirial.measurableSet_testClosePairDifferenceRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:02.822363+00:00
-- url     : https://prove2.me/submissions/e9ff06e8-ae95-4d66-8bce-a51ccae00b26

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution :
    MeasurableSet testClosePairDifferenceRegion := by
  rw [show testClosePairDifferenceRegion =
      (Prod.fst ⁻¹' ball (0 : HS3) 1) ∩
        (Prod.snd ⁻¹' ball (0 : HS3) 1) ∩
          ((fun p : HS3 × HS3 => p.1 + p.2) ⁻¹' ball (0 : HS3) 1) by
    ext p
    simp [testClosePairDifferenceRegion, and_assoc]]
  have hfst : MeasurableSet
      (Prod.fst ⁻¹' ball (0 : HS3) 1) :=
    MeasurableSet.preimage measurableSet_ball
      (measurable_fst : Measurable (fun p : HS3 × HS3 => p.1))
  have hsnd : MeasurableSet
      (Prod.snd ⁻¹' ball (0 : HS3) 1) :=
    MeasurableSet.preimage measurableSet_ball
      (measurable_snd : Measurable (fun p : HS3 × HS3 => p.2))
  have hadd : MeasurableSet
      ((fun p : HS3 × HS3 => p.1 + p.2) ⁻¹' ball (0 : HS3) 1) :=
    MeasurableSet.preimage measurableSet_ball
      ((continuous_fst.add continuous_snd :
        Continuous (fun p : HS3 × HS3 => p.1 + p.2))).measurable
  exact (hfst.inter hsnd).inter hadd
end HsVirial
