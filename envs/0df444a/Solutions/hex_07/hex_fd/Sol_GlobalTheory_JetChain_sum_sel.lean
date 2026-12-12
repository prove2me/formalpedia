-- Prove2me | solution 1 for GlobalTheory.JetChain.sum_sel
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:44:54.280303+00:00
-- url     : https://prove2.me/submissions/9ef159f5-616b-4757-9eec-b10640140129

import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
open Classical

theorem solution {T K : Type} [Fintype T] [AddCommMonoid K] {N1 N0 : ℕ} (τ : T) (F : T × Fin N1 × Fin N0 → K) :
    ∑ k : T × Fin N1 × Fin N0, (if τ = k.1 then F k else 0) = ∑ β : Fin N1, ∑ α' : Fin N0, F (τ, β, α') := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single τ]
  · simp
  · intro t _ ht
    simp [Ne.symm ht]
  · simp
