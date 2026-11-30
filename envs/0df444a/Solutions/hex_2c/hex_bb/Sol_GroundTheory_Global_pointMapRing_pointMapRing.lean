-- Prove2me | solution 1 for GroundTheory.Global.pointMapRing_pointMapRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:29:29.836307+00:00
-- url     : https://prove2.me/submissions/18b56a46-6dbc-4251-bbbb-3f3a27c92cd5

import Mathlib
import Definitions.hex_14.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionMap
import Definitions.hex_ae.hex_11.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionLift
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
namespace GroundTheory.Global
theorem _root_.solution {F L L' : Type*} [Field F] [Field L] [Field L'] [DecidableEq F]
    [DecidableEq L] [DecidableEq L'] (f : F →+* L) (g : L →+* L') (V : WeierstrassCurve F)
    (P : V.toAffine.Point) :
    pointMapRing g (V.map f) (pointMapRing f V P) = pointMapRing (g.comp f) V P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rfl
end GroundTheory.Global
