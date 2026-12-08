-- Prove2me | solution 3 for HsVirial.testToLp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:56.72622+00:00
-- url     : https://prove2.me/submissions/e5668bca-f6f7-4bb3-9a3c-d617cc92ce98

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
theorem solution (z : Fin 3 → ℝ) (i : Fin 3) :
    ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) z).ofLp i = z i := by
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
  | (try unfold MeasurableEquiv.toLp; try unfold ofLp; first | rfl | simp_all | ring | omega | grind | aesop)
