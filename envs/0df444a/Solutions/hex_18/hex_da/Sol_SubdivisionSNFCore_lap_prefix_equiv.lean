-- Prove2me | solution 1 for SubdivisionSNFCore.lap_prefix_equiv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:08:47.963192+00:00
-- url     : https://prove2.me/submissions/1e91fa1c-bf08-4548-88b4-fc2d9aa7a8a0

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution (m r k : Nat) (hk : k >= 2) (hle : m - r <= r) (hrm : r <= m) :
    (k - 1) * m + (r - (m - r)) = (k - 2) * m + 2 * r := by
  have h : (k - 1) * m = (k - 2) * m + m := by
    calc (k - 1) * m = (k - 2 + 1) * m := by congr 1; omega
      _ = (k - 2) * m + 1 * m := by rw [Nat.add_mul]
      _ = (k - 2) * m + m := by rw [Nat.one_mul]
  omega
