-- Prove2me | solution 1 for GroundTheory.Global.dualOver_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T01:12:49.461966+00:00
-- url     : https://prove2.me/submissions/c620b09c-18dd-45b4-9d95-aae66be6f455

import Mathlib
import Definitions.hex_0b.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentBase
import Definitions.hex_90.hex_6d.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDescent
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Theorems.hex_78.hex_6d.Thm_GroundTheory_Global_isogBaseChange_dualOver
import Theorems.hex_d8.hex_4b.Thm_GroundTheory_Global_isogBaseChange_comp
import Theorems.hex_1e.hex_81.Thm_GroundTheory_Global_isogBaseChange_injective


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
open Polynomial GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F : Type u} [Field F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
  [E''.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (φ : Isogeny E E') :
    (dualOver φ).comp φ = mulIsogeny E φ.degree (isogeny_degree_ne_zero φ) := by
  classical
  apply isogBaseChange_injective (Ω := AlgebraicClosure F)
  rw [isogBaseChange_comp, isogBaseChange_dualOver, isogBaseChange_mulIsogeny,
    mulIsogeny_eq_dual_comp_isogBaseChange]
end GroundTheory.Global
