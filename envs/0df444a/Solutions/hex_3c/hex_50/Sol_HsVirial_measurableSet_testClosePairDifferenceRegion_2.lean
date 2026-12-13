-- Prove2me | solution 2 for HsVirial.measurableSet_testClosePairDifferenceRegion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:57.858578+00:00
-- url     : https://prove2.me/submissions/3c373d4c-c50f-4c41-ace1-7d3d8d2dc473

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
theorem solution :
    MeasurableSet testClosePairDifferenceRegion := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold testClosePairDifferenceRegion; first | fun_prop | continuity | measurability | simp_all | aesop)
