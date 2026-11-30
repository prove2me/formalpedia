-- Prove2me | solution 1 for HsVirial.testAxisIntersection_volume_as_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:06.203125+00:00
-- url     : https://prove2.me/submissions/b127fdcf-88a1-4502-970c-19270d8be85e

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_74.hex_00.Thm_HsVirial_testMeasurePreserving_split3
import Theorems.hex_c9.hex_50.Thm_HsVirial_measurableSet_testAxisIntersection
import Theorems.hex_7e.hex_66.Thm_HsVirial_testAxisIntersection_image
import Theorems.hex_d3.hex_f2.Thm_HsVirial_measure_image_eq_of_measurePreserving


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (s : ℝ) (hs : 0 ≤ s) :
    volume (ball (0 : HS3) 1 ∩ ball (testAxis3 s 0) 1) =
      ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' testAxisIntersection s) := by
  have hU : MeasurableSet (ball (0 : HS3) 1 ∩ ball (testAxis3 s 0) 1) :=
    measurableSet_ball.inter measurableSet_ball
  calc
    volume (ball (0 : HS3) 1 ∩ ball (testAxis3 s 0) 1) =
        volume (testSplit3 '' (ball (0 : HS3) 1 ∩ ball (testAxis3 s 0) 1)) := by
      symm
      exact measure_image_eq_of_measurePreserving testSplit3
        testMeasurePreserving_split3 hU
    _ = volume (testAxisIntersection s) := by
      rw [testAxisIntersection_image s hs]
    _ = ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' testAxisIntersection s) := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod_apply (measurableSet_testAxisIntersection s)
end HsVirial
