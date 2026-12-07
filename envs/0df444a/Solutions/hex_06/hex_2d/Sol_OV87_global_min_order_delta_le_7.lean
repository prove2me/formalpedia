-- Prove2me | solution 1 for OV87.global_min_order_delta_le_7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:34:43.814053+00:00
-- url     : https://prove2.me/submissions/7ec8c61e-8a8b-4166-9405-02fb4449b148

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution (n Δ : Nat) (hn : n ≤ 13) (hΔ : Δ ≥ 8) :
    (3 * Δ) / 2 + 1 > n - 2 := by
  omega
