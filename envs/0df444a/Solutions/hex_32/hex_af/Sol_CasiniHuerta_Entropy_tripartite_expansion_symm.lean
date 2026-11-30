-- Prove2me | solution 1 for CasiniHuerta.Entropy.tripartite_expansion_symm
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:41:12.329064+00:00
-- url     : https://prove2.me/submissions/c9b7f905-39c3-4355-9677-242ba48c2310

import Mathlib
import Definitions.hex_3c.hex_c6.Def_CasiniHuerta_Entropy_mutualInfo

open CasiniHuerta.Entropy

theorem solution {X : Type*} (S : Set X → ℝ) (A B C : Set X) :
    CasiniHuerta.Entropy.tripartiteInfo S A B C =
        S A + S B + S C - S (A ∪ B) - S (A ∪ C) - S (B ∪ C) + S (A ∪ B ∪ C) ∧
    CasiniHuerta.Entropy.tripartiteInfo S A B C = CasiniHuerta.Entropy.tripartiteInfo S B A C ∧
    CasiniHuerta.Entropy.tripartiteInfo S A B C = CasiniHuerta.Entropy.tripartiteInfo S A C B := by
  simp only [CasiniHuerta.Entropy.tripartiteInfo, CasiniHuerta.Entropy.mutualInfo]
  have h1 : A ∪ (B ∪ C) = A ∪ B ∪ C := (Set.union_assoc A B C).symm
  have h2 : B ∪ (A ∪ C) = A ∪ B ∪ C := by rw [← Set.union_assoc, Set.union_comm B A]
  have h3 : A ∪ (C ∪ B) = A ∪ B ∪ C := by rw [Set.union_comm C B, ← Set.union_assoc]
  have h4 : B ∪ A = A ∪ B := Set.union_comm B A
  have h5 : C ∪ B = B ∪ C := Set.union_comm C B
  rw [h1, h2, h3, h4, h5]
  refine ⟨by ring, by ring, by ring⟩
