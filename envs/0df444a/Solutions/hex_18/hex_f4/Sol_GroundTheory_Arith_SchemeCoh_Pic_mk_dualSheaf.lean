-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.Pic.mk_dualSheaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:46.827552+00:00
-- url     : https://prove2.me/submissions/e858a534-e75a-4498-abf1-136bd05ea174

import Mathlib
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_f5.hex_00.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Picard
import Theorems.hex_2c.hex_b9.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_eq_mk_iff
import Theorems.hex_26.hex_76.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_tensor
import Theorems.hex_0e.hex_17.Thm_GroundTheory_Arith_SchemeCoh_Pic_mk_unit
import Theorems.hex_c7.hex_15.Thm_GroundTheory_Arith_SchemeCoh_IsInvertibleSheaf_dual
import Theorems.hex_1c.hex_f6.Thm_GroundTheory_Arith_SchemeCoh_isIso_dualEval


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
    mk (dualSheaf L) hL.dual = (mk L hL)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← mk_tensor, ← mk_unit, mk_eq_mk_iff]
  have := isIso_dualEval hL
  exact ⟨asIso (dualEval L)⟩
end GroundTheory.Arith.SchemeCoh.Pic
