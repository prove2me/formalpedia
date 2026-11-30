-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.exists_insepDeg_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:00:22.10704+00:00
-- url     : https://prove2.me/submissions/856d884d-7b59-4dbb-90bc-e0c3e1558f5e

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') : ∃ n, φ.insepDeg = ringExpChar F ^ n := by
  have := φ.finiteDimensional
  have : ExpChar φ.comap.fieldRange (ringExpChar F) :=
    expChar_of_injective_algebraMap (algebraMap F φ.comap.fieldRange).injective (ringExpChar F)
  exact IsPurelyInseparable.finrank_eq_pow φ.comap.fieldRange φ.fixedKer (ringExpChar F)
end GroundTheory.Arith.Abelian.Isogeny
