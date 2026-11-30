-- Prove2me | solution 1 for GlobalTheory.SquareLiftLemmas.liftSq_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:19:21.410472+00:00
-- url     : https://prove2.me/submissions/f119be17-9407-4251-81ce-664da5239d51

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_a4.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomJet
import Theorems.hex_d1.hex_0f.Thm_GlobalTheory_SquareLiftLemmas_liftSq_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SquareLiftLemmas
open CategoryTheory GlobalTheory.AnPer GlobalTheory.AnPer.Charts
namespace GlobalTheory.SquareLiftLemmas
theorem _root_.solution {g : ℕ} {O C : Type} [CommRing O] [CommRing C] (ρ : O →+* C) (n : Fin g → C)
    (hn : ∀ a b, n a * n b = 0) (h : O) : liftSq ρ n hn (TrivSqZeroExt.inl h) = ρ h := by
  simp [liftSq_apply]
end GlobalTheory.SquareLiftLemmas
