-- Prove2me | solution 1 for NevoPeevaHallEngine.gapFree_nonisolated_dist_le_three
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:59:50.846064+00:00
-- url     : https://prove2.me/submissions/34f27ba5-72ac-49ad-98aa-ab3b7ba00494

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n) (hgf : IsGapFree G)
    (u1 v1 u2 v2 : Fin n) (he1 : G.adj u1 v1 = true) (he2 : G.adj u2 v2 = true) :
    DistLeThree G u1 u2 := by
  if h12 : u1 = u2 then
    exact Or.inl h12
  else if h14 : u1 = v2 then
    subst h14; exact Or.inr (Or.inl (by rw [G.symm]; exact he2))
  else if h32 : v1 = u2 then
    subst h32; exact Or.inr (Or.inl he1)
  else if h34 : v1 = v2 then
    subst h34; exact Or.inr (Or.inr (Or.inl ⟨v1, he1, by rw [G.symm]; exact he2⟩))
  else
    rcases hgf u1 v1 u2 v2 he1 he2 h12 h14 h32 h34 with ha | hb | hc | hd
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl ⟨v2, hb, by rw [G.symm]; exact he2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨v1, he1, hc⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨v1, v2, he1, hd, by rw [G.symm]; exact he2⟩))
