-- Prove2me | solution 2 for P2M_Formalism_MainNotions_Proposition5Numerics_posU_le_iff__c87eac3a7463
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:09:28.17648+00:00
-- url     : https://prove2.me/submissions/2bca547d-f1bc-4f8f-96bf-9f50ad15d861

import Definitions.hex_23.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_FrMemLetters
import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Theorems.hex_95.hex_6f.Thm_Formalism_MainNotions_Proposition5Numerics_posU_le_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (j : ℤ) (N : ℕ) (hN : N = (Fr.LLset j).card) (a b : ℕ) (ha : a < N + r)
    (hb : b < N + r) : posU Fr N j a ≤ posU Fr N j b ↔ a ≤ b := by
  subst hN; exact posU_le_iff hV j a b ha hb
end Formalism.MainNotions.Proposition5Numerics
