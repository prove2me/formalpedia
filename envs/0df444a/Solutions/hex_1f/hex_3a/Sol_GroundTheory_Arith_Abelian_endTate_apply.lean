-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.endTate_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:06:28.07149+00:00
-- url     : https://prove2.me/submissions/55bf6f15-0924-4981-8627-7ea5e83029d5

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve PadicInt
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
open TateCharpoly
variable {E : WeierstrassCurve F} [E.IsElliptic] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (a : isogEnd E) (t : TateModule ℓ E.toAffine.Point) (k : ℕ) :
    ((endTate ℓ a t : TateModule ℓ E.toAffine.Point) : ℕ → E.toAffine.Point) k =
      homPt a ((t : ℕ → E.toAffine.Point) k) :=
  rfl
end GroundTheory.Arith.Abelian
