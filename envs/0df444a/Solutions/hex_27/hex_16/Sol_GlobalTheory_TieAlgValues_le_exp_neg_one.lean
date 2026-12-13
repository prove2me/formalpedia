-- Prove2me | solution 1 for GlobalTheory.TieAlgValues.le_exp_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:36:58.557027+00:00
-- url     : https://prove2.me/submissions/7cb6b106-39c3-4890-85b5-fb75b26a02eb

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {γ : WithZero (Multiplicative ℤ)} (h : γ < 1) : γ ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne γ 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at h ⊢
    have h1 : WithZero.log γ < 0 := by
      rw [← WithZero.exp_zero] at h
      exact WithZero.exp_lt_exp.mp h
    exact WithZero.exp_le_exp.mpr (by omega)
