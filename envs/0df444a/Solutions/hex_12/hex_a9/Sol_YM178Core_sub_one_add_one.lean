-- Prove2me | solution 1 for YM178Core.sub_one_add_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:34:04.637562+00:00
-- url     : https://prove2.me/submissions/17003993-27c2-477c-ac2a-89679bf40266

theorem solution (a : Nat) (h : 1 ≤ a) : a - 1 + 1 = a := by
  cases a with
  | zero => cases h
  | succ m => rfl
