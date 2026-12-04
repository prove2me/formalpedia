-- Prove2me | solution 1 for LefebvreLemmas.comb_ramsey_three_three_of_six_le
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:38:07.362012+00:00
-- url     : https://prove2.me/submissions/f0554d95-6e76-4d18-945d-0db925a77af4

import Mathlib

set_option autoImplicit false

private lemma tri_of_three {V : Type} [DecidableEq V] (H : SimpleGraph V) (v a b c : V) (ha : H.Adj v a)
    (hb : H.Adj v b) (hc : H.Adj v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ H.CliqueFree 3 ∨ ¬ Hᶜ.CliqueFree 3 := by
  by_cases h1 : H.Adj a b
  · exact Or.inl fun hf => hf {v, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, h1⟩)
  by_cases h2 : H.Adj a c
  · exact Or.inl fun hf => hf {v, a, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hc, h2⟩)
  by_cases h3 : H.Adj b c
  · exact Or.inl fun hf => hf {v, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hb, hc, h3⟩)
  refine Or.inr fun hf => hf {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨?_, ?_, ?_⟩)
  · exact (SimpleGraph.compl_adj H a b).mpr ⟨hab, h1⟩
  · exact (SimpleGraph.compl_adj H a c).mpr ⟨hac, h2⟩
  · exact (SimpleGraph.compl_adj H b c).mpr ⟨hbc, h3⟩

private lemma of_two_lt_degree {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (v : V) (h : 2 < H.degree v) : ¬ H.CliqueFree 3 ∨ ¬ Hᶜ.CliqueFree 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
  rw [SimpleGraph.mem_neighborFinset] at ha hb hc
  exact tri_of_three H v a b c ha hb hc hab hac hbc

theorem solution (n : ℕ) (hn : 6 ≤ n) (G : SimpleGraph (Fin n)) :
    ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 3 := by
  classical
  let v : Fin n := ⟨0, by omega⟩
  have hlt := G.degree_lt_card_verts v
  have hdeg : Gᶜ.degree v = Fintype.card (Fin n) - 1 - G.degree v := G.degree_compl v
  rw [Fintype.card_fin] at hlt hdeg
  rcases (by omega : 2 < G.degree v ∨ 2 < Gᶜ.degree v) with h | h
  · exact of_two_lt_degree G v h
  · have := of_two_lt_degree Gᶜ v h
    rw [compl_compl] at this
    exact this.symm
