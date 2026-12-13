-- Prove2me | solution 1 for FCP.Kakeya.kakeya_set_conjecture
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T13:59:30.593278+00:00
-- url     : https://prove2.me/submissions/7c1e4aa5-b709-46e3-98bd-ec419136f0b2

import Mathlib
import Definitions.hex_ee.hex_5b.Def_FCP_Kakeya
import Theorems.hex_04.hex_e0.Thm_OAI_Analysis_Fourier_LocalSmoothing_Comparator_kakeya
import Theorems.hex_95.hex_9f.Thm_LefebvreVariations_kakeya_set_conjecture_dim_one

set_option autoImplicit false
set_option autoImplicit false

/-- An FCP Kakeya set (a segment `[a, a + v]` per unit `v`) is an OAI Kakeya set (a segment
`x + t v`, `t ∈ [-1/2, 1/2]`): take `x = a + v/2`. -/
theorem k1_isKakeya {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (h : FCP.Kakeya.IsKakeya S) :
    OAI.Analysis.Fourier.LocalSmoothing.Comparator.Implications.IsKakeyaSet
      (n := n) S := by
  intro ω hω
  obtain ⟨a, ha⟩ := h ω hω
  refine ⟨a + (1 / 2 : ℝ) • ω, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  apply ha
  refine ⟨t + 1 / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left]
  module

theorem solution (n : ℕ) (hn : 0 < n) : FCP.Kakeya.KakeyaSetConjectureDim n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    exact LefebvreVariations.kakeya_set_conjecture_dim_one
  · intro S hS
    exact OAI.Analysis.Fourier.LocalSmoothing.Comparator.kakeya n h S (k1_isKakeya S hS)
