-- Prove2me | solution 1 for GlobalTheory.CovTop.MeasUp.le_exp_of_log_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T18:54:22.476087+00:00
-- url     : https://prove2.me/submissions/7efa4655-4e47-4eb1-b568-17a3a64e275a

import Mathlib

theorem solution {y L : ℝ} (hy : 0 ≤ y) (h : Real.log y ≤ L) : y ≤ Real.exp L := by
  rcases hy.eq_or_lt with h0 | h0
  · rw [← h0]; exact (Real.exp_pos L).le
  · calc y = Real.exp (Real.log y) := (Real.exp_log h0).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr h
