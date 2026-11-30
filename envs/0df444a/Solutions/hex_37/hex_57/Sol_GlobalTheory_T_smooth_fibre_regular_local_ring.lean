-- Prove2me | solution 1 for GlobalTheory.T.smooth_fibre_regular_local_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:22:39.627893+00:00
-- url     : https://prove2.me/submissions/e5222064-e5ef-4725-a4f4-19a5273795e6

import Mathlib
import Definitions.hex_d0.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFibreRegularLocalRing
import Mathlib
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_32.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFibreRegularLocalRingStatement
import Theorems.hex_ed.hex_b2.Thm_GlobalTheory_FibreRegular_isRegularLocalRing_stalk_quot_maximalIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X Y : Scheme.{0}) (π : Y ⟶ X) [Smooth π] (y : Y), IsRegularLocalRing (Y.presheaf.stalk y ⧸ (IsLocalRing.maximalIdeal (X.presheaf.stalk (π y))).map (π.stalkMap y).hom) := by
  first | exact @GlobalTheory.FibreRegular.isRegularLocalRing_stalk_quot_maximalIdeal | exact GlobalTheory.FibreRegular.isRegularLocalRing_stalk_quot_maximalIdeal | (intros; apply GlobalTheory.FibreRegular.isRegularLocalRing_stalk_quot_maximalIdeal <;> assumption)
end _root_.GlobalTheory.T
