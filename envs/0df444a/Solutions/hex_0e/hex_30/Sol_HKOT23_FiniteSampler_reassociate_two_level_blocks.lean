-- Prove2me | solution 1 for HKOT23.FiniteSampler.reassociate_two_level_blocks
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:17:49.604167+00:00
-- url     : https://prove2.me/submissions/e5cb8041-7ecd-4732-9fab-bdb01a21a62e

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix

theorem solution {A B C E : Type*} [DecidableEq A] [DecidableEq C]
    (e : A ⊕ (B ⊕ C) ≃ E) (M : Matrix B B ℂ) :
    let e' := (Equiv.sumAssoc B A C).symm.trans ((Equiv.sumComm B A).sumCongr (Equiv.refl C))
      |>.trans (Equiv.sumAssoc A B C) |>.trans e
    Matrix.reindex e e (Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks M 0 0 1)) =
      Matrix.reindex e' e' (Matrix.fromBlocks M 0 0 1) := by
  intro e'
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  have E (i : A ⊕ (B ⊕ C)) :
      e'.symm (e i) = match i with
        | .inl a => .inr (.inl a)
        | .inr (.inl b) => .inl b
        | .inr (.inr c) => .inr (.inr c) := by
    rcases i with a|(b|c) <;> simp [e']
  rw [E,E]
  rcases i with a|(b|c) <;> rcases j with a'|(b'|c') <;>
    simp [Matrix.one_apply]
