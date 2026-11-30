-- Prove2me | solution 1 for GlobalTheory.BadShare.convCalc_op_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:43:32.659945+00:00
-- url     : https://prove2.me/submissions/48c8e3b9-e37f-4281-813a-1d61ccfea325

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_96.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GroupAlgebraOperatorConvolutionCalculus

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
variable {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ G M)
namespace GlobalTheory.BadShare
theorem _root_.solution (a b : G → ℂ) : op ρ (a - b) = op ρ a - op ρ b := by
  simp [op, sub_smul, Finset.sum_sub_distrib]
end GlobalTheory.BadShare
