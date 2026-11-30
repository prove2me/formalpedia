-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.unmarked_light
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:43.586237+00:00
-- url     : https://prove2.me/submissions/e15b242a-06e3-4b74-8e2d-088fda82c443

import Mathlib
set_option autoImplicit false
theorem solution (A B Cstar : Finset ℤ) (T : ℕ)
    (hheavy : ∀ s : ℤ, T ≤ (A.filter (fun a => s - a ∈ B)).card → s ∈ Cstar) (s : ℤ)
    (hs : s ∉ Cstar) :
    ((A ×ˢ B).filter (fun x => x.1 + x.2 = s)).card = (A.filter (fun a => s - a ∈ B)).card ∧
      ((A ×ˢ B).filter (fun x => x.1 + x.2 = s)).card < T := by
  have heq : ((A ×ˢ B).filter (fun x => x.1 + x.2 = s)).card =
      (A.filter (fun a => s - a ∈ B)).card := by
    apply Finset.card_bij (fun x _ => x.1)
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_product] at hx
      rw [Finset.mem_filter]
      refine ⟨hx.1.1, ?_⟩
      have : s - x.1 = x.2 := by rw [← hx.2]; ring
      rw [this]; exact hx.1.2
    · intro x hx y hy hxy
      rw [Finset.mem_filter] at hx hy
      exact Prod.ext hxy (by linarith [hx.2, hy.2])
    · intro a ha
      rw [Finset.mem_filter] at ha
      refine ⟨(a, s - a), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha.1, ha.2⟩, by ring⟩
  refine ⟨heq, ?_⟩
  rw [heq]
  by_contra h
  exact hs (hheavy s (not_lt.mp h))
