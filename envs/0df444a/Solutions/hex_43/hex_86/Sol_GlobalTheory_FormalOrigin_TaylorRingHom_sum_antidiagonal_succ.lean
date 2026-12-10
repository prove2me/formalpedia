-- Prove2me | solution 1 for GlobalTheory.FormalOrigin.TaylorRingHom.sum_antidiagonal_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:15:23.52634+00:00
-- url     : https://prove2.me/submissions/9fe16ce6-4515-46a7-85a5-50b4d3607821

import Mathlib
open Finset
noncomputable section
set_option autoImplicit false

theorem solution {M : Type} [AddCommMonoid M] {n : ℕ} (α : Fin (n+1) →₀ ℕ)
    (F : (Fin (n+1) →₀ ℕ) → (Fin (n+1) →₀ ℕ) → M) :
    ∑ p ∈ antidiagonal α, F p.1 p.2 =
      ∑ q ∈ antidiagonal (α 0), ∑ r ∈ antidiagonal α.tail,
        F (Finsupp.cons q.1 r.1) (Finsupp.cons q.2 r.2) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => (((p.1 0, p.2 0)), (p.1.tail, p.2.tail)))
    (fun x _ => (Finsupp.cons x.1.1 x.2.1, Finsupp.cons x.1.2 x.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [HasAntidiagonal.mem_antidiagonal, Finset.mem_product] at hp ⊢
    refine ⟨?_, ?_⟩
    · rw [← hp]; simp
    · rw [← hp]; ext i; simp [Finsupp.tail_apply]
  · intro x hx
    simp only [HasAntidiagonal.mem_antidiagonal, Finset.mem_product] at hx ⊢
    rw [← Finsupp.cons_tail α, ← hx.1, ← hx.2]
    ext i; refine Fin.cases ?_ ?_ i <;> simp
  · intro p hp; ext i <;> refine Fin.cases ?_ ?_ i <;> simp [Finsupp.tail_apply]
  · intro x hx; simp
  · intro p hp; simp
