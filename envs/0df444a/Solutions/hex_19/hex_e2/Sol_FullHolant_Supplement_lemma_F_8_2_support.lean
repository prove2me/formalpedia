-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_8_2_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:59:25.94808+00:00
-- url     : https://prove2.me/submissions/377ea860-8149-4f1a-bc0d-71ad018a4cdb

import Mathlib

set_option autoImplicit false

theorem solution (h : (Fin 4 → Bool) → ℂ)
    (hsupp : ∀ x : Fin 4 → Bool, (Finset.univ.filter (fun k => x k = true)).card = 2 → h x ≠ 0) :
    (∀ (σ : Equiv.Perm (Fin 4)) (g₁ g₂ : Bool → Bool → ℂ),
        g₁ false false = 0 → g₁ true true = 0 → g₂ false false = 0 → g₂ true true = 0 →
        h ≠ fun x => g₁ (x (σ 0)) (x (σ 1)) * g₂ (x (σ 2)) (x (σ 3))) ∧
    ((fun k : Fin 4 => ![true, true, false, false] k ^^ ![true, false, true, false] k ^^
        ![false, true, true, false] k) = fun _ => false) ∧
    ((fun k : Fin 4 => ![false, false, true, true] k ^^ ![false, true, false, true] k ^^
        ![true, false, false, true] k) = fun _ => true) := by
  refine ⟨?_, by decide, by decide⟩
  intro σ g₁ g₂ _ h11 _ _ heq
  set x : Fin 4 → Bool := fun k => decide (k = σ 0 ∨ k = σ 1) with hx
  have hw : (Finset.univ.filter (fun k => x k = true)).card = 2 := by
    have : Finset.univ.filter (fun k => x k = true) = {σ 0, σ 1} := by
      ext k; simp [hx]
    rw [this, Finset.card_pair]
    exact fun e => absurd (σ.injective e) (by decide)
  have h1 := hsupp x hw
  rw [heq] at h1
  apply h1
  have a0 : x (σ 0) = true := by simp [hx]
  have a1 : x (σ 1) = true := by simp [hx]
  simp only [a0, a1, h11, zero_mul]
