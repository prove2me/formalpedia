-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_quantitative_root_gap_algebra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:40:40.242862+00:00
-- url     : https://prove2.me/submissions/c666d98b-e048-428d-83ea-2bf1a9b6c155

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution (Mup lam r0 c V : Int)
    (h : 2 * Mup * (lam - r0) + (lam - c) * V ≤ 0) :
    (r0 - c) * V ≤ (2 * Mup + V) * (r0 - lam) := by
  have hid : (2 * Mup + V) * (r0 - lam) - (r0 - c) * V =
      -(2 * Mup * (lam - r0) + (lam - c) * V) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul]
    rw [Int.mul_comm V r0, Int.mul_comm V lam]; omega
  omega
