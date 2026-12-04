-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restTM_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:59:57.984908+00:00
-- url     : https://prove2.me/submissions/e872bf65-0985-47d4-b754-825edc4faf98

import Definitions.hex_02.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestTMHypOf
import Definitions.hex_ab.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestTMExists
import Theorems.hex_ab.hex_59.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restTM_of
import Theorems.hex_97.hex_ae.Thm_Formalism_MainNotions_G_CountingStatementReduction_alternative_mean_value_theorem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution : ∃ CM : ℝ, 1 ≤ CM ∧ ∀ (_D : Formalism.BasicNotions.D7) (C0 CE1 CE2 CYb Cde Ck CD Cb Cc : ℝ) (X : flipOneThree.Inst),
    flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X → RestFree C0 CE1 CE2 X → RestTMSize C0 CE1 CE2 X →
      RestTMEps C0 CE1 CE2 X CM → RestTM C0 CE1 CE2 X CM := by
  exact ⟨1, le_rfl, fun D C0 CE1 CE2 CYb Cde Ck CD Cb Cc X hH hF hS hE =>
    restTM_of C0 CE1 CE2 X hH D (alternative_mean_value_theorem D) hF hS hE⟩
end Formalism.MainNotions.G.SymmetricFormBlocks
