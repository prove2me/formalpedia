-- Prove2me | solution 1 for HsVirial.testAxisIntersection_section_volume_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:51:17.171439+00:00
-- url     : https://prove2.me/submissions/13ec7268-ecec-45d7-af71-29e1df0377ed

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_56.hex_80.Thm_HsVirial_testAxisIntersection_section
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
theorem _root_.solution (s t : ℝ) :
    (volume : Measure HS2).real (Prod.mk t ⁻¹' testAxisIntersection s) =
      Real.pi * testSectionRadius s t ^ 2 := by
  change (volume (Prod.mk t ⁻¹' testAxisIntersection s)).toReal = _
  rw [testAxisIntersection_section, EuclideanSpace.volume_ball_fin_two]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]
  have hr : 0 ≤ testSectionRadius s t := by
    exact le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_nonneg]
  ring
end HsVirial
