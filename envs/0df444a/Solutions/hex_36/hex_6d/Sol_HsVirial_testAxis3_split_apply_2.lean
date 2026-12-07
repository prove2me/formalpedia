-- Prove2me | solution 2 for HsVirial.testAxis3_split_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:48.7632+00:00
-- url     : https://prove2.me/submissions/0c5cb965-368d-499a-8ade-e1c272e088b3

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
theorem solution (s : ℝ) (y : HS2) :
    testSplit3 (testAxis3 s y) = (s, y) := by 
  rfl
