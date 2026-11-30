-- Prove2me | solution 1 for GlobalTheory.BadShare.Indep.act_colElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:21:17.116913+00:00
-- url     : https://prove2.me/submissions/268cb7b4-ef1e-4cf6-9954-d3c531338977

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent
import Theorems.hex_5c.hex_4e.Thm_GlobalTheory_BadShare_Indep_rowUp_inv
import Theorems.hex_08.hex_21.Thm_GlobalTheory_BadShare_Indep_conj_colElt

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
    (hL : L.sharp = false) (x : M) (hx : ∀ u, IsUp g N u → ρ u x = L.chi u • x) (m n : Fin N) (hmn : (n : ℕ) = m + 1)
    (w : Fin N → ZMod g) (hw : ∀ c, n ≤ c → w c = 0) (h : GG g N) (H : RowUp n h) :
    ρ (colElt n w (hw n le_rfl)) (ρ h x) = L.ψ ((L.co m : ZMod g) * ∑ c, (h⁻¹).val m c * w c) • ρ h x := by
  have Hi := rowUp_inv _ _ H
  have hz : ∀ a : Fin N, n ≤ a → ∑ c, (h⁻¹).val a c * w c = 0 := by
    intro a ha
    refine Finset.sum_eq_zero fun c _ => ?_
    rcases lt_or_ge c n with hc | hc
    · rw [(Hi a ha).2 c (lt_of_lt_of_le hc ha), zero_mul]
    · rw [hw c hc, mul_zero]
  have hn := H n le_rfl
  have hle : ∀ a b : Fin N, b ≤ a → (∑ c, (h⁻¹).val a c * w c) * h.val n b = 0 := by
    intro a b hb
    rcases lt_or_ge a n with hc | hc
    · rw [hn.2 b (lt_of_le_of_lt hb hc), mul_zero]
    · rw [hz a hc, zero_mul]
  set u := h⁻¹ * colElt n w (hw n le_rfl) * h with hu
  have hup : IsUp g N u := by
    refine ⟨fun a => ?_, fun a b hb => ?_⟩
    · rw [hu, conj_colElt, hle a a le_rfl]; simp
    · rw [hu, conj_colElt, hle a b hb.le]; simp [hb.ne']
  have hchi : L.chi u = L.ψ ((L.co m : ZMod g) * ∑ c, (h⁻¹).val m c * w c) := by
    unfold Lev.chi
    congr 1
    have hE : ∀ a b : Fin N, L.Edge a b ↔ (b : ℕ) = a + 1 := by
      intro a b; simp [Lev.Edge, hL]
    rw [Finset.sum_eq_single m, Finset.sum_eq_single n]
    · rw [if_pos ((hE m n).2 hmn), hu, conj_colElt, hn.1, if_neg (by intro e; rw [e] at hmn; omega)]
      simp
    · intro b _ hb
      rw [if_neg]
      intro e
      exact hb (Fin.ext (by rw [(hE m b).1 e, hmn]))
    · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with e
      · have e' := (hE a b).1 e
        rw [hu, conj_colElt, if_neg (by intro e; rw [e] at e'; omega), zero_add]
        have ha' : (a : ℕ) ≠ m := fun e => ha (Fin.ext e)
        rcases lt_or_ge a n with hc | hc
        · rw [hn.2 b (by rw [Fin.lt_def] at hc ⊢; omega)]; simp
        · rw [hz a hc]; simp
      · rfl
    · simp
  have e : colElt n w (hw n le_rfl) * h = h * u := by rw [hu]; group
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hx u hup, map_smul, hchi]
end GlobalTheory.BadShare.Indep
