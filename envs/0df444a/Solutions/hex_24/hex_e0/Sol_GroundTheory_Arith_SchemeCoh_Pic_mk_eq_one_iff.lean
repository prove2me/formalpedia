-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.Pic.mk_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:47.889752+00:00
-- url     : https://prove2.me/submissions/cf7fdec0-11d1-4218-92cc-d52bc0bd37eb

import Mathlib
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_f5.hex_00.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Picard
import Theorems.hex_2c.hex_b9.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_eq_mk_iff
import Theorems.hex_0e.hex_17.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_unit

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
theorem _root_.solution {L : X.Modules} (hL : IsInvertibleSheaf L) :
    mk L hL = 1 ↔ Nonempty (L ≅ 𝟙_ X.Modules) := by
  rw [← mk_unit, mk_eq_mk_iff]
end GroundTheory.Arith.SchemeCoh.Pic
