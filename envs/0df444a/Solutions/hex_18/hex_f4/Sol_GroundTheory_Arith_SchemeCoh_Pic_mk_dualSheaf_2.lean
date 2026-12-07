-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.Pic.mk_dualSheaf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:45:29.783181+00:00
-- url     : https://prove2.me/submissions/178fea46-b386-4c32-b7f0-0071c5517d31

import Mathlib
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_f5.hex_00.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Picard
import Theorems.hex_c7.hex_15.Thm_GroundTheory_Arith_SchemeCoh_IsInvertibleSheaf_dual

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
theorem solution {L : X.Modules} (hL : IsInvertibleSheaf L) :
    mk (dualSheaf L) hL.dual = (mk L hL)⁻¹ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
