-- Prove2me | solution 1 for GlobalTheory.BadShare.Indep.sum_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:43:18.546041+00:00
-- url     : https://prove2.me/submissions/914d6971-77bf-47d2-ba51-1a7d29ee6bde

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent
import Theorems.hex_5c.hex_f0.Thm_GlobalTheory_BadShare_Indep_rowUp_zero_iff
import Theorems.hex_a8.hex_13.Thm_GlobalTheory_BadShare_Indep_step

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
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Indep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.Indep
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (GG g N) M) (L : Lev g N)
    (hL : L.sharp = false) (x : M) (hx0 : x ≠ 0) (hx : ∀ u, IsUp g N u → ρ u x = L.chi u • x) (k : ℕ) (hk : k < N)
    (φ : GG g N → ℂ) (hφ : ∀ h, φ h ≠ 0 → RowUp k h) (hs : ∑ h, φ h • ρ h x = 0) :
    ∑ u, (if IsUp g N u then φ u * L.chi u else 0) = 0 := by
  induction k generalizing φ with
  | zero =>
    have : ∀ h, φ h • ρ h x = (if IsUp g N h then φ h * L.chi h else 0) • x := by
      intro h
      by_cases h0 : φ h = 0
      · simp [h0]
      have := (rowUp_zero_iff h).1 (hφ h h0)
      rw [if_pos this, hx h this, smul_smul]
    simp only [this, ← Finset.sum_smul] at hs
    exact (smul_eq_zero.1 hs).resolve_right hx0
  | succ k ih =>
    have := ih (by omega) (fun h => if RowUp k h then φ h else 0)
      (fun h hh => by by_contra e; exact hh (if_neg e)) (step ρ L hL x hx k hk φ hφ hs)
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) this
    split_ifs with a b
    · rfl
    · exact absurd (fun c _ => ⟨a.1 c, fun b hb => a.2 c b hb⟩) b
    · rfl
end GlobalTheory.BadShare.Indep
