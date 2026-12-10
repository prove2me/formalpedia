-- Prove2me | solution 1 for GlobalTheory.PeriodReps.real_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T16:41:50.146315+00:00
-- url     : https://prove2.me/submissions/ffa0c49f-2dff-4a0d-a47d-8215d934da7f

import Mathlib

theorem solution {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] (r : ℝ) (x : V) : r • x = (r : ℂ) • x := by
  rw [← algebraMap_smul ℂ r x]; rfl
