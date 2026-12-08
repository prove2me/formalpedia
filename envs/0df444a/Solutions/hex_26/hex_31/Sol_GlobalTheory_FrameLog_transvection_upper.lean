-- Prove2me | solution 1 for GlobalTheory.FrameLog.transvection_upper
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:48:28.906972+00:00
-- url     : https://prove2.me/submissions/809f35f0-f84a-4da1-8727-77bb739ee0ea

import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Data.Complex.Basic

set_option autoImplicit false

open Matrix

theorem solution {N : ℕ} {i j : Fin N} (hij : i < j) (t : ℂ)
    (a c : Fin N) (h : c < a) : transvection i j t a c = 0 := by
  have hac : a ≠ c := ne_of_gt h
  have hspecial : ¬ (i = a ∧ j = c) := by
    rintro ⟨rfl, rfl⟩
    exact (not_lt_of_ge hij.le) h
  simp [Matrix.transvection, hac, hspecial]

