-- Prove2me | solution 2 for HsVirial.testToLp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:46:03.073709+00:00
-- url     : https://prove2.me/submissions/43771748-9af3-47fa-85d5-adf8eb1533d7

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
  rfl
