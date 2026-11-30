-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.certify_general_weight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:37:48.787302+00:00
-- url     : https://prove2.me/submissions/557a8a79-ce41-4a3a-803f-539f391cf61d

import Mathlib
set_option autoImplicit false
theorem solution (cls out : Finset (ℤ × ℤ)) (c : ℤ) (w : ℤ → ℝ) (hw0 : ∀ s, 0 ≤ w s)
    (hwc : ∀ s, w s = 0 ↔ s = c) (h : out ⊆ cls) :
    (∑ x ∈ out, w (x.1 + x.2)) ≤ ∑ x ∈ cls, w (x.1 + x.2) ∧
      ((∑ x ∈ out, w (x.1 + x.2)) = ∑ x ∈ cls, w (x.1 + x.2) ↔
        ∀ x ∈ cls, x ∉ out → x.1 + x.2 = c) := by
  have hs := Finset.sum_sdiff (f := fun x : ℤ × ℤ => w (x.1 + x.2)) h
  have hnn : 0 ≤ ∑ x ∈ cls \ out, w (x.1 + x.2) := Finset.sum_nonneg (fun x _ => hw0 _)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq x hx hxo
    have h0 : ∑ x ∈ cls \ out, w (x.1 + x.2) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hw0 _)] at h0
    exact (hwc _).mp (h0 x (Finset.mem_sdiff.mpr ⟨hx, hxo⟩))
  · intro hall
    have h0 : ∑ x ∈ cls \ out, w (x.1 + x.2) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_sdiff] at hx
      exact (hwc _).mpr (hall x hx.1 hx.2)
    linarith
