-- Prove2me | solution 1 for FarhiQAOA.Concentration.eq_26_v2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:32:15.611438+00:00
-- url     : https://prove2.me/submissions/b95c146c-b85b-47d1-b58c-94f01b80c9a8

import Mathlib
import Definitions.hex_a6.hex_8d.Def_FarhiQAOA_Concentration_Setting

open FarhiQAOA.Concentration

namespace FarhiQAOAEq26v2

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (j k : Fin n)

/-- `ball m`: vertices reachable from `{j, k}` in at most `m` steps. -/
def ball : ℕ → Finset (Fin n)
  | 0 => {j, k}
  | m + 1 => ball m ∪ Finset.univ.filter fun u => ∃ w ∈ ball m, G.Adj w u

lemma ball_mono_succ (m : ℕ) : ball G j k m ⊆ ball G j k (m + 1) := by
  intro x hx; simp only [ball, Finset.mem_union]; exact Or.inl hx

lemma ball_mono {m m' : ℕ} (h : m ≤ m') : ball G j k m ⊆ ball G j k m' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (ball_mono_succ G j k _)

lemma adj_mem_ball {m : ℕ} {w u : Fin n} (hw : w ∈ ball G j k m) (h : G.Adj w u) :
    u ∈ ball G j k (m + 1) := by
  simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨w, hw, h⟩

lemma walk_mem_ball {t : Fin n} (ht : t ∈ ball G j k 0) :
    ∀ {u : Fin n} (w : G.Walk u t), u ∈ ball G j k w.length
  | _, .nil => ht
  | _, .cons h w => by
      rw [SimpleGraph.Walk.length_cons]
      exact adj_mem_ball G j k (walk_mem_ball ht w) h.symm

lemma mem_ball_of_edist {t u : Fin n} (ht : t ∈ ball G j k 0) {p : ℕ}
    (h : G.edist u t ≤ (p : ℕ∞)) : u ∈ ball G j k p := by
  have hne : G.edist u t ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  rw [← hw] at h
  exact ball_mono G j k (by exact_mod_cast h) (walk_mem_ball G j k ht w)

lemma filter_card_le_one (hdeg : ∀ u, G.degree u ≤ 2) {u w : Fin n} {S : Finset (Fin n)}
    (hwu : G.Adj u w) (hw : w ∈ S) : ((G.neighborFinset u).filter (· ∉ S)).card ≤ 1 := by
  have hwN : w ∈ G.neighborFinset u := by simpa using hwu
  have hs : (G.neighborFinset u).filter (· ∉ S) ⊆ (G.neighborFinset u).erase w := by
    intro x hx
    rw [Finset.mem_filter] at hx
    refine Finset.mem_erase.2 ⟨?_, hx.1⟩
    rintro rfl; exact hx.2 hw
  have := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem hwN, SimpleGraph.card_neighborFinset_eq_degree] at this
  have := hdeg u
  omega

lemma invariant (hdeg : ∀ u, G.degree u ≤ 2) (hjk : G.Adj j k) (m : ℕ) :
    (ball G j k m).card ≤ 2 * m + 2 ∧
    ∃ F ⊆ ball G j k m, F.card ≤ 2 ∧
      (∀ u ∈ ball G j k m, u ∉ F → ∀ v, G.Adj u v → v ∈ ball G j k m) ∧
      (∀ u ∈ F, ((G.neighborFinset u).filter (· ∉ ball G j k m)).card ≤ 1) := by
  induction m with
  | zero =>
    have hj : ∀ u ∈ ({j, k} : Finset (Fin n)),
        ((G.neighborFinset u).filter (· ∉ ball G j k 0)).card ≤ 1 := by
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact filter_card_le_one G hdeg hjk (by simp [ball])
      · rw [Finset.mem_singleton.1 hu]
        exact filter_card_le_one G hdeg hjk.symm (by simp [ball])
    refine ⟨?_, {j, k}, le_rfl, Finset.card_le_two, ?_, hj⟩
    · simpa [ball] using Finset.card_le_two (a := j) (b := k)
    · intro u hu hF; exact absurd hu (by simpa [ball] using hF)
  | succ m ih =>
    obtain ⟨hc, F, hFs, hFc, hint, hfr⟩ := ih
    set B := ball G j k m
    set F' := ball G j k (m + 1) \ B
    have hsub : F' ⊆ F.biUnion fun u => (G.neighborFinset u).filter (· ∉ B) := by
      intro u hu
      rw [Finset.mem_sdiff] at hu
      obtain ⟨hu1, hu2⟩ := hu
      simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
      rcases hu1 with h | ⟨w, hw, hwu⟩
      · exact absurd h hu2
      by_cases hwF : w ∈ F
      · exact Finset.mem_biUnion.2 ⟨w, hwF, by simp [hwu, hu2]⟩
      · exact absurd (hint w hw hwF u hwu) hu2
    have hF'c : F'.card ≤ 2 := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
      calc ∑ u ∈ F, ((G.neighborFinset u).filter (· ∉ B)).card ≤ ∑ _u ∈ F, 1 :=
            Finset.sum_le_sum hfr
        _ = F.card := by simp
        _ ≤ 2 := hFc
    refine ⟨?_, F', Finset.sdiff_subset, hF'c, ?_, ?_⟩
    · have : ball G j k (m + 1) ⊆ B ∪ F' := by
        intro x hx; by_cases h : x ∈ B
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, h⟩)
      have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
      omega
    · intro u hu hF v huv
      have huB : u ∈ B := by
        by_contra h; exact hF (Finset.mem_sdiff.2 ⟨hu, h⟩)
      exact adj_mem_ball G j k huB huv
    · intro u hu
      rw [Finset.mem_sdiff] at hu
      obtain ⟨hu1, hu2⟩ := hu
      simp only [ball, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
      rcases hu1 with h | ⟨w, hw, hwu⟩
      · exact absurd h hu2
      exact filter_card_le_one G hdeg hwu.symm (ball_mono_succ G j k m hw)

end FarhiQAOAEq26v2

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ≤ 2) (p : ℕ) (j k : Fin n) (hjk : G.Adj j k) :
    (FarhiQAOA.Concentration.lightCone G p j k).card ≤ 2 * p + 2 := by
  refine le_trans (Finset.card_le_card ?_) (FarhiQAOAEq26v2.invariant G j k hdeg hjk p).1
  intro u hu
  simp only [lightCone, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with h | h
  · exact FarhiQAOAEq26v2.mem_ball_of_edist G j k (by simp [FarhiQAOAEq26v2.ball]) h
  · exact FarhiQAOAEq26v2.mem_ball_of_edist G j k (by simp [FarhiQAOAEq26v2.ball]) h
