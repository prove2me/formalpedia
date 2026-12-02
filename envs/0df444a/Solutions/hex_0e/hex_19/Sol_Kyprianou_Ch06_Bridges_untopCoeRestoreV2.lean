-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.untopCoeRestoreV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:01:08.086578+00:00
-- url     : https://prove2.me/submissions/d5aaa247-210a-43f4-9a7f-a99b4d5c3b08

import Mathlib
theorem solution (x : WithTop NNReal) (hne : x ≠ Top.top) : ((((x.untopD 0 : NNReal)) : WithTop NNReal) = x) := by
  cases x with
  | top =>
    simp at hne
  | coe a =>
    have h : WithTop.untopD (0 : NNReal) ((a : WithTop NNReal)) = a := WithTop.untopD_coe 0 a
    rw [h]
