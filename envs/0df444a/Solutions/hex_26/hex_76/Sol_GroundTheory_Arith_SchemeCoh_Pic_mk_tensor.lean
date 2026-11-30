-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.Pic.mk_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:34:52.527236+00:00
-- url     : https://prove2.me/submissions/b9292086-5cc2-4b78-9b94-6b4e7a094a43

import Mathlib
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_f5.hex_00.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Picard
import Theorems.hex_83.hex_c4.Thm_GroundTheory_Arith_SchemeCoh_IsInvertibleSheaf_tensor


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
    mk (L ⊗ M) (hL.tensor hM) = mk L hL * mk M hM := by
  apply Subtype.ext
  apply Units.ext
  exact Skeleton.toSkeleton_tensorObj L M
end GroundTheory.Arith.SchemeCoh.Pic
