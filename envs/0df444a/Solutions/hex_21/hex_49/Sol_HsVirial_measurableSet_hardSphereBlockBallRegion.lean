-- Prove2me | solution 1 for HsVirial.measurableSet_hardSphereBlockBallRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:03.772144+00:00
-- url     : https://prove2.me/submissions/16f49059-e6e9-42e0-8500-6649488651d9

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_d2.hex_ba.Thm_HsVirial_hardSphereBlockBallRegion_eq_preimage
import Theorems.hex_2f.hex_67.Thm_HsVirial_measurableSet_hardSphereProductBallRegion


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (n : Nat) :
    MeasurableSet (hardSphereBlockBallRegion n) := by
  rw [hardSphereBlockBallRegion_eq_preimage]
  exact MeasurableSet.preimage (measurableSet_hardSphereProductBallRegion n)
    (hardSphereBlockToPositionEquiv n).measurable
end HsVirial
