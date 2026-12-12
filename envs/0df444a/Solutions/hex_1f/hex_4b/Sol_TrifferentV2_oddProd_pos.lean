-- Prove2me | solution 1 for TrifferentV2.oddProd_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:34:51.712426+00:00
-- url     : https://prove2.me/submissions/eb1dab79-5c1e-41e4-87ac-5bdbd46e9299

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution (q m : Nat) : 0 < oddProd q m := by
  induction m with
  | zero => simp [oddProd]
  | succ m ih =>
    simp only [oddProd]
    exact Nat.mul_pos ih (by omega)
