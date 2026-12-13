-- Prove2me | solution 1 for ElliottHalberstam.exists_pow_log_le_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:56.287902+00:00
-- url     : https://prove2.me/submissions/0e229b50-e485-4347-8bd6-2275409c59a8

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds
import Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow

open Finset
open ElliottHalberstam
theorem solution (j : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ x : ℝ, 1 ≤ x → (2 + Real.log x) ^ j ≤ K * √x := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨1, le_rfl, fun x hx ↦ ?_⟩
    rw [pow_zero, one_mul]; exact Real.one_le_sqrt.2 hx
  · obtain ⟨K, hK, hKb⟩ := exists_polylog_le_rpow (B := (j : ℝ)) (δ := 1 / 2)
      (by exact_mod_cast hj) (by norm_num)
    refine ⟨max K 1, le_max_right _ _, fun x hx ↦ ?_⟩
    have h := hKb x hx
    rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
