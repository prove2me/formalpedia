-- Prove2me | solution 1 for Airr_9CEV3D.hamming_rank_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:55:26.594245+00:00
-- url     : https://prove2.me/submissions/60225b0f-b22e-446a-85a5-e29a13ebd3ed

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (n q N : Nat) (hq : 2 ≤ q) (h2r : 2 * hammingRank n q ≤ N) :
    1 + hammingRank n q + (N - 2 * hammingRank n q) + n + n * (q - 2) = N := by
  unfold hammingRank at *
  have hprod : n * (q - 1) = n * (q - 2) + n := by
    have hq1 : q - 1 = (q - 2) + 1 := by omega
    rw [hq1, Nat.mul_add, Nat.mul_one]
  omega
