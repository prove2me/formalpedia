-- Prove2me | solution 1 for Dangalchev2026.thm6
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T11:21:27.580237+00:00
-- url     : https://prove2.me/submissions/ca5b7e5e-2eda-446a-b065-dd0b51244b6a

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Theorems.hex_6b.hex_c1.Thm_Dangalchev2026_thm2
import Mathlib

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

namespace Dangalchev2026

/-- If `edist ≤ 2` then equal, adjacent, or joined by a 2-path. -/
theorem edist_two_cases {W : Type*} (H : SimpleGraph W) (x y : W) (h : H.edist x y ≤ 2) :
    x = y ∨ H.Adj x y ∨ ∃ w, H.Adj x w ∧ H.Adj w y := by
  lift H.edist x y to ℕ using ne_top_of_le_ne_top (by simp) h with k hk
  have : k ≤ 2 := by exact_mod_cast h
  interval_cases k
  · exact Or.inl (SimpleGraph.edist_eq_zero_iff.1 hk.symm)
  · exact Or.inr (Or.inl (SimpleGraph.edist_eq_one_iff_adj.1 hk.symm))
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hk.symm
    cases p with
    | cons h1 p => cases p with
      | cons h2 p => cases p with
        | nil => exact Or.inr (Or.inr ⟨_, h1, h2⟩)
        | cons => simp at hp
      | nil => simp at hp
    | nil => simp at hp

theorem two_le_edist {W : Type*} (H : SimpleGraph W) (x y : W) (hne : x ≠ y) (hadj : ¬ H.Adj x y) :
    2 ≤ H.edist x y := by
  by_contra h
  rw [not_le] at h
  lift H.edist x y to ℕ using h.ne_top with k hk
  have : k < 2 := by exact_mod_cast h
  interval_cases k
  · exact hne (SimpleGraph.edist_eq_zero_iff.1 hk.symm)
  · exact hadj (SimpleGraph.edist_eq_one_iff_adj.1 hk.symm)

end Dangalchev2026

open Dangalchev2026 SimpleGraph in
theorem solution (n : ℕ) [NeZero n] :
    closeness (compPrism (star n)) = (5 * (n : ℚ) ^ 2 - 2 * n + 1) / 4 := by
  have hadj : ∀ x y : Fin n, (Dangalchev2026.star n).Adj x y ↔ x ≠ y ∧ (x = 0 ∨ y = 0) := fun x y =>
    starGraph_adj
  have h0 : ∀ v : Fin n, (Dangalchev2026.star n).edist 0 v ≤ 1 := fun v => by
    by_cases hv : v = 0
    · simp [hv]
    · exact (edist_eq_one_iff_adj.2 ((hadj 0 v).2 ⟨Ne.symm hv, Or.inl rfl⟩)).le
  -- two distinct leaves are at distance 2
  have hd : ∀ u v : Fin n, (Dangalchev2026.star n).edist u v = 2 ↔ u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := by
    intro u v
    constructor
    · intro h
      refine ⟨fun hu => ?_, fun hv => ?_, fun huv => ?_⟩
      · subst hu
        have := h0 v
        rw [h] at this
        exact absurd this (by norm_num)
      · subst hv
        have := h0 u
        rw [SimpleGraph.edist_comm, h] at this
        exact absurd this (by norm_num)
      · simp [huv] at h
    · rintro ⟨hu, hv, huv⟩
      refine le_antisymm ?_ (two_le_edist _ _ _ huv (by simp [hu, hv]))
      exact (edist_le (Walk.cons ((hadj u 0).2 ⟨hu, Or.inr rfl⟩)
        (Walk.cons ((hadj 0 v).2 ⟨hv.symm, Or.inl rfl⟩) Walk.nil))).trans (by simp)
  have hc : ∀ u v : Fin n, (Dangalchev2026.star n)ᶜ.edist u v ≠ 2 := by
    intro u v h
    rcases edist_two_cases _ u v h.le with h1 | h1 | ⟨w, h1, h2⟩
    · simp [h1] at h
    · simp [edist_eq_one_iff_adj.2 h1] at h
    · simp only [compl_adj, hadj] at h1 h2
      by_cases huv : u = v
      · simp [huv] at h
      · have : (Dangalchev2026.star n)ᶜ.Adj u v := by
          simp only [compl_adj, hadj]
          tauto
        simp [edist_eq_one_iff_adj.2 this] at h
  have h2 : ∀ u : Fin n, n2 (Dangalchev2026.star n) u = if u = 0 then 0 else n - 2 := by
    intro u
    unfold n2
    simp only [hd]
    by_cases hu : u = 0
    · simp [hu]
    · simp only [hu, ne_eq, not_false_eq_true, true_and, if_false]
      have : (Finset.univ.filter fun v : Fin n => v ≠ 0 ∧ u ≠ v) =
          (Finset.univ.erase 0).erase u := by
        ext v; simp; tauto
      rw [this, Finset.card_erase_of_mem (by simp [hu]), Finset.card_erase_of_mem (by simp)]
      simp; omega
  have h3 : ∀ u : Fin n, n2 (Dangalchev2026.star n)ᶜ u = 0 := fun u => by
    simp [n2, hc u]
  rw [thm2]
  simp only [h2, h3]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  rcases m with _ | m
  · norm_num
  · simp [Fin.sum_univ_succ, Fin.succ_ne_zero]
    ring
