-- Prove2me | solution 1 for GlobalTheory.BadShare.CoDiag.exists_unit_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:42:21.404856+00:00
-- url     : https://prove2.me/submissions/5b9b0d0c-40df-4075-8d2e-525c47ec94da

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_8c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShape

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
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.CoDiag
namespace GlobalTheory.BadShare.CoDiag
theorem _root_.solution (g : ℕ) [Fact g.Prime] (ψ ψ' : AddChar (ZMod g) ℂ) (h : ψ ≠ 1) (h' : ψ' ≠ 1) :
    ∃ c : (ZMod g)ˣ, ∀ x, ψ' x = ψ (c * x) := by
  have hp : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one h
  have hinj := AddChar.to_mulShift_inj_of_isPrimitive hp
  have hbij : Function.Bijective ψ.mulShift :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, (AddChar.card_eq (α := ZMod g)).symm⟩
  obtain ⟨c, hc⟩ := hbij.2 ψ'
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact h' (by rw [← hc, AddChar.mulShift_zero])
  exact ⟨Units.mk0 c hc0, fun x => by rw [← hc]; simp⟩
end GlobalTheory.BadShare.CoDiag
