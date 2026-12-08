-- Prove2me | solution 3 for HsVirial.testAxis3_split_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:30:56.811488+00:00
-- url     : https://prove2.me/submissions/ecc1948f-769c-4d86-966c-8ee2f12aa3cd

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold testSplit3; try unfold testAxis3; first | rfl | simp_all | ring | omega | grind | aesop)
