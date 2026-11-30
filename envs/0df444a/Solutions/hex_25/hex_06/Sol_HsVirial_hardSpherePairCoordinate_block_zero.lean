-- Prove2me | solution 1 for HsVirial.hardSpherePairCoordinate_block_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:28:27.580476+00:00
-- url     : https://prove2.me/submissions/556d81e2-b831-4d08-8d49-0d6ea83effdb

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (p : HSPosition 3 × HSPosition 3) :
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        (fun a => hardSpherePairCoordinateEquiv p (0, a)) = p.1 := by
  change (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      (fun a => hardSpherePairCoordinateEquiv p (0, a)) =
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) (fun a => p.1.ofLp a)
  congr 1
end HsVirial
