-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.sumRange_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:52:14.213284+00:00
-- url     : https://prove2.me/submissions/c2edb132-7ea8-46a5-802e-f015827f0fc0

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    rw [ih]
    omega
