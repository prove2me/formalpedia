-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.NNRealSubAddCancelV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:54:54.57179+00:00
-- url     : https://prove2.me/submissions/3334dd49-9118-4192-9e69-34eb2b17055c

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem solution (s a : NNReal) (h : s ≤ a) : a - s + s = a := by
  exact tsub_add_cancel_of_le h
