-- Prove2me | solution 1 for GroundTheory.Global.pointMapRing_some
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:20:24.883328+00:00
-- url     : https://prove2.me/submissions/563420f1-1cd8-4af1-b4b3-8c6f2624dd65

import Mathlib
import Definitions.hex_63.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionPoints
import Definitions.hex_b6.hex_19.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionGauss
import Definitions.hex_2f.hex_b6.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_ReductionTorsion
import Definitions.hex_14.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionMap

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
open IsLocalRing GroundTheory.Arith.Abelian WeierstrassCurve.Affine
variable {F L : Type*} [Field F] [Field L] [DecidableEq F] [DecidableEq L] (f : F →+* L)
  (V : WeierstrassCurve F)
namespace GroundTheory.Global
theorem _root_.solution {x y : F} (h : V.toAffine.Nonsingular x y) :
    ∃ h' : (V.map f).toAffine.Nonsingular (f x) (f y),
      pointMapRing f V (.some x y h) = .some _ _ h' :=
  ⟨_, rfl⟩
end GroundTheory.Global
