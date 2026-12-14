-- Prove2me | solution 1 for PredAdvice.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:03.957407+00:00
-- url     : https://prove2.me/submissions/4a8d3ee5-0e76-403c-ac24-cf613dfb2b8d

import Mathlib
import Definitions.hex_55.hex_ff.Def_PredAdvice_IsSeparated

set_option autoImplicit false

open PredAdvice

section
variable {V : Type*} {G : Digraph V} {a b c : V}

private lemma append_walk {m n : ℕ} (p : WalkLen G m a b) (q : WalkLen G n b c) :
    WalkLen G (m + n) a c := by
  induction q with
  | refl => exact p
  | tail _ e ih => exact WalkLen.tail (ih p) e

private lemma triangle (G : Digraph V) (a b c : V) :
    dist G a c ≤ dist G a b + dist G b c := by
  unfold PredAdvice.dist
  refine ENat.le_iInf₂_add_iInf₂ fun m p n q => ?_
  exact iInf₂_le_of_le (m + n) (append_walk p q) (by rw [Nat.cast_add])

private lemma dist_self_zero (G : Digraph V) (a : V) : dist G a a = 0 := by
  unfold PredAdvice.dist
  exact le_antisymm (iInf₂_le_of_le 0 (WalkLen.refl a) (by simp)) zero_le

private lemma eq_of_dist_zero (h : dist G a b = 0) : a = b := by
  by_contra hne
  have lower : 1 ≤ dist G a b := by
    unfold PredAdvice.dist
    refine le_iInf₂ fun n p => ?_
    cases p with
    | refl => exact (hne rfl).elim
    | tail => simp
  rw [h] at lower
  exact (not_le_of_gt zero_lt_one) lower

end

private lemma tight_parts {a b c d : ℕ∞} (hac : a ≤ c) (hbd : b ≤ d)
    (hl : c + d ≤ a + b) (hf : c + d ≠ ⊤) : a = c ∧ b = d := by
  simp only [ne_eq, ENat.add_eq_top, not_or] at hf
  constructor
  · exact le_antisymm hac ((ENat.add_le_add_iff_right hf.2).mp
      (hl.trans (add_le_add le_rfl hbd)))
  · exact le_antisymm hbd ((ENat.add_le_add_iff_left hf.1).mp
      (hl.trans (add_le_add hac le_rfl)))

theorem solution :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : Digraph V) (D L : ℕ)
      (χ : Colorings V D L), 2 ≤ D → D ≤ Fintype.card V → 1 ≤ L →
      ∀ u v x y : V, Reachable G u v →
        dist G u x + dist G x y + dist G y v = dist G u v →
        H G x y ⊆ H G u v ∧ (IsSeparated G χ u v → x ≠ y → IsSeparated G χ x y) := by
  classical
  intro V _ _ G D L χ _ _ _ u v x y huv route
  have fin : (dist G u x + dist G x y) + dist G y v ≠ ⊤ := route ▸ huv
  simp only [ne_eq, ENat.add_eq_top, not_or] at fin
  have facts (z : V) (hz : z ∈ H G x y) :
      z ∈ H G u v ∧ dist G u z = dist G u x + dist G x z ∧
        dist G z v = dist G z y + dist G y v := by
    have hz' := (Finset.mem_filter.mp hz).2.2
    have total : (dist G u x + dist G x z) + (dist G z y + dist G y v) =
        dist G u v := by
      rw [← add_assoc, add_assoc (dist G u x), hz', route]
    obtain ⟨pre, post⟩ := tight_parts (triangle G u x z) (triangle G z y v)
      (total.le.trans (triangle G u z v)) (total ▸ huv)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, ?_⟩, pre, post⟩
    rw [pre, post, total]
  have sub : H G x y ⊆ H G u v := fun z hz => (facts z hz).1
  refine ⟨sub, fun sep _ => ⟨⟨fin.1.2, (Finset.card_le_card sub).trans_lt sep.1.2⟩, ?_⟩⟩
  have inside (z : V) (hz : z ∈ Hcirc G x y) : z ∈ Hcirc G u v := by
    simp only [Hcirc, Finset.mem_sdiff, Finset.mem_singleton] at hz ⊢
    obtain ⟨mem, pre, post⟩ := facts z hz.1.1
    refine ⟨⟨mem, ?_⟩, ?_⟩
    · intro e
      subst z
      rw [dist_self_zero] at pre
      exact hz.1.2 (eq_of_dist_zero (add_eq_zero.mp pre.symm).1)
    · intro e
      subst z
      rw [dist_self_zero] at post
      exact hz.2 (eq_of_dist_zero (add_eq_zero.mp post.symm).1)
  have shift (j : Fin L) (z : V) (hz : z ∈ Hcirc G x y) :
      shiftedColor G χ j u z = (dist G u x).toNat + shiftedColor G χ j x z := by
    have mem := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1
    have eq := (Finset.mem_filter.mp mem).2.2
    have fxz : dist G x z ≠ ⊤ := by
      intro ht
      exact fin.1.2 (eq.symm.trans (ENat.add_eq_top.mpr (Or.inl ht)))
    unfold shiftedColor
    rw [(facts z mem).2.1, ENat.toNat_add fin.1.1 fxz, add_left_comm]
  intro z hz
  obtain ⟨j, hj⟩ := sep.2 z (inside z hz)
  refine ⟨j, hz, fun w hw hne heq => hj.2 w (inside w hw) hne ?_⟩
  rw [shift j z hz, shift j w hw, heq]
