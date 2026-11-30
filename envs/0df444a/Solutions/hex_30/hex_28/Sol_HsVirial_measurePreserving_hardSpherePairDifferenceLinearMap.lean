-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSpherePairDifferenceLinearMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:47.037528+00:00
-- url     : https://prove2.me/submissions/5acdf19f-b4c7-466d-a4b0-bf459389b6af

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_b6.hex_28.Thm_HsVirial_measurePreserving_hardSphereParentDifferenceLinearMap
import Theorems.hex_85.hex_11.Thm_HsVirial_hardSpherePairParent_lt

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution :
    MeasurePreserving hardSpherePairDifferenceLinearMap := by
  exact measurePreserving_hardSphereParentDifferenceLinearMap hardSpherePairParent
    hardSpherePairIndexOrder hardSpherePairParent_lt
end HsVirial
