-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.WithTopCoeLtV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:06:30.950389+00:00
-- url     : https://prove2.me/submissions/efe36387-6534-4ae8-85d7-bf95bcb983e1

import Mathlib.Data.NNReal.Basic
import Mathlib.Order.WithBot
set_option autoImplicit false

theorem solution (a b : NNReal) (h : a < b) : (a : WithTop NNReal) < (b : WithTop NNReal) := by
  exact WithTop.coe_lt_coe.mpr h
