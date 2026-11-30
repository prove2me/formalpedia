-- Prove2me | solution 1 for HsVirial.testToLp_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:58.125139+00:00
-- url     : https://prove2.me/submissions/450ecd89-506e-4f38-8ac9-8c081be3a05a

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
namespace HsVirial
theorem _root_.solution (z : Fin 3 → ℝ) (i : Fin 3) :
    ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) z).ofLp i = z i := by
  rfl
end HsVirial
