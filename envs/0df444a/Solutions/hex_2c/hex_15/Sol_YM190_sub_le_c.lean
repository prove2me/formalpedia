-- Prove2me | solution 1 for YM190.sub_le_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:52:27.572239+00:00
-- url     : https://prove2.me/submissions/57ed179a-b65c-4298-b7c8-8c6b554aa312

import Theorems.hex_87.hex_16.Thm_YM190_le_trans_c

open YM190

theorem solution (a b : Nat) : a - b ≤ a := by
  induction b with
  | zero => exact Nat.le.refl
  | succ k ih =>
    have hp : Nat.pred (a - k) ≤ a - k := by
      cases (a - k) with
      | zero => exact Nat.le.refl
      | succ m => exact Nat.le.step Nat.le.refl
    exact le_trans_c hp ih
