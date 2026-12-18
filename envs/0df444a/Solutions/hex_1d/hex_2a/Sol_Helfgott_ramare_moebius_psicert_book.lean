-- Prove2me | solution 1 for Helfgott.ramare_moebius_psicert_book
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T02:40:30.803579+00:00
-- url     : https://prove2.me/submissions/7274c964-78f2-4a93-8e89-dda8f07f7646

import Mathlib
import Theorems.hex_47.hex_6c.Thm_Helfgott_psi_cert_gap

theorem solution : ∀ x : ℝ, 1500 ≤ x → x ≤ (10 : ℝ) ^ 10 → |Chebyshev.psi x - x| ≤ 4 / 5 * Real.sqrt x := by
  intro x hx1 hx2
  exact Helfgott.psi_cert_gap x hx1 hx2
