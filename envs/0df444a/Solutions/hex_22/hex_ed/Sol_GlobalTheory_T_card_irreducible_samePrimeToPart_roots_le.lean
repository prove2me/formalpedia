-- Prove2me | solution 1 for GlobalTheory.T.card_irreducible_samePrimeToPart_roots_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:58:47.13193+00:00
-- url     : https://prove2.me/submissions/e4d8fb88-00a7-4692-b8f3-0d10fb305c71

import Mathlib
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardIrreducibleSamePrimeToPartRootsLe
import Definitions.hex_d2.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SamePartIffOfNeZero
import Definitions.hex_35.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardIrreducibleSamePrimeToPartRootsLeStatement
import Theorems.hex_77.hex_ff.Thm_GlobalTheory_BadShare_TwoRoots_card_irreducible_samePart_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime], ∀ (N d l : ℕ), 2 ≤ d → d ≤ N → l.Prime → ¬ BB g N l → (((sqSet g d).filter fun P => Irreducible P ∧ ∃ x ∈ P.aroots (AlgebraicClosure (ZMod g)), ∃ y ∈ P.aroots (AlgebraicClosure (ZMod g)), x ≠ y ∧ SamePart l x y).card : ℝ) ≤ (g : ℝ) ^ ((3 * d : ℝ) / 4) := by
  first | exact @GlobalTheory.BadShare.TwoRoots.card_irreducible_samePart_le | exact GlobalTheory.BadShare.TwoRoots.card_irreducible_samePart_le | (intros; apply GlobalTheory.BadShare.TwoRoots.card_irreducible_samePart_le <;> assumption)
end _root_.GlobalTheory.T
