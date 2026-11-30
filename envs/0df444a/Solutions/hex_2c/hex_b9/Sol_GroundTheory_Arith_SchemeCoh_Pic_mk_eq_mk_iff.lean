-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.Pic.mk_eq_mk_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:47.745044+00:00
-- url     : https://prove2.me/submissions/7856a2e7-49e9-4f43-a880-a19ea223e412

import Mathlib
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_f5.hex_00.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Picard

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry TopologicalSpace
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable (X : Scheme.{u})
variable {X}
open GroundTheory.Arith.SchemeCoh.Pic
namespace GroundTheory.Arith.SchemeCoh.Pic
theorem _root_.solution {L M : X.Modules} (hL : IsInvertibleSheaf L) (hM : IsInvertibleSheaf M) :
    mk L hL = mk M hM ↔ Nonempty (L ≅ M) := by
  rw [← toSkeleton_eq_toSkeleton_iff]
  constructor
  · intro h
    exact congrArg toClass h
  · intro h
    apply Subtype.ext
    apply Units.ext
    exact h
end GroundTheory.Arith.SchemeCoh.Pic
