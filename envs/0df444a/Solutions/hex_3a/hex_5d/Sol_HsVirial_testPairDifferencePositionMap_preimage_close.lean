-- Prove2me | solution 1 for HsVirial.testPairDifferencePositionMap_preimage_close
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:07.696082+00:00
-- url     : https://prove2.me/submissions/271dc3d6-8c25-4b1c-afa9-331217f0bdee

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_ea.hex_0b.Thm_HsVirial_testPairDifferencePositionMap_apply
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
    testPairDifferencePositionMap ⁻¹' testClosePairDifferenceRegion =
      hardSphereClosePairRegion := by
  ext p
  change testPairDifferencePositionMap p ∈ testClosePairDifferenceRegion ↔
    p ∈ hardSphereClosePairRegion
  rw [testPairDifferencePositionMap_apply]
  change ((p.2 - p.1) ∈ ball (0 : HS3) 1 ∧
      p.1 ∈ ball (0 : HS3) 1 ∧
      (p.2 - p.1) + p.1 ∈ ball (0 : HS3) 1) ↔ _
  have hadd : (p.2 - p.1) + p.1 = p.2 := by abel
  rw [hadd]
  simp only [hardSphereClosePairRegion,
    Set.mem_setOf_eq, mem_ball_iff_norm, sub_zero]
  rw [norm_sub_rev]
  tauto
end HsVirial
