-- Prove2me | solution 1 for GlobalTheory.BadShare.convCalc_isProj_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:00:16.320677+00:00
-- url     : https://prove2.me/submissions/afa02055-2917-4eaa-b592-68580b7b53e1

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_96.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GroupAlgebraOperatorConvolutionCalculus
import Theorems.hex_b1.hex_e3.Thm_GlobalTheory_BadShare_convCalc_assoc
import Theorems.hex_2b.hex_68.Thm_GlobalTheory_BadShare_convCalc_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare
variable {G : Type} [Group G] [Fintype G]
namespace GlobalTheory.BadShare
theorem _root_.solution (a b : G → ℂ) (ha : IsProj a) (hb : IsProj b) (h : conv a b = conv b a) :
    IsProj (conv a b) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [convCalc_assoc, ← convCalc_assoc b a b, ← h, convCalc_assoc a b b, hb.1, ← convCalc_assoc, ha.1]
  · rw [convCalc_star a b ha.2 hb.2, h]
end GlobalTheory.BadShare
