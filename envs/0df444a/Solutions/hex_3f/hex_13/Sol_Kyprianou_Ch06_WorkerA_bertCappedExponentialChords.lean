-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertCappedExponentialChords
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:12:31.477134+00:00
-- url     : https://prove2.me/submissions/17be341d-611d-4456-b5f0-4a7d3cda0c63

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set
set_option autoImplicit false

/-- Upper and lower exponential chords on capped jump sizes. -/
theorem solution (u : Real) (hu : 0 ≤ u) :
    Real.exp (min 1 u) - 1 ≤ (Real.exp 1 - 1) * min 1 u ∧
    (1 - Real.exp (-1)) * min 1 u ≤ 1 - Real.exp (-u) := by
  let v := min (1 : Real) u
  have hv : 0 ≤ v := le_min (by norm_num) hu
  have hv1 : v ≤ 1 := min_le_left _ _
  have hweights : 1-v+v=1 := by ring
  have hpos := convexOn_exp.2 (mem_univ (0 : Real)) (mem_univ (1 : Real))
    (sub_nonneg.mpr hv1) hv hweights
  have hneg := convexOn_exp.2 (mem_univ (0 : Real)) (mem_univ (-1 : Real))
    (sub_nonneg.mpr hv1) hv hweights
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,Real.exp_zero] at hpos
  simp only [smul_eq_mul,mul_zero,zero_add,mul_neg,mul_one,Real.exp_zero] at hneg
  change Real.exp v - 1 ≤ (Real.exp 1 - 1) * v ∧
    (1 - Real.exp (-1)) * v ≤ 1 - Real.exp (-u)
  refine ⟨?_,?_⟩
  · linarith
  · have hvu : v ≤ u := min_le_right _ _
    have hexp : Real.exp (-u) ≤ Real.exp (-v) := Real.exp_le_exp.mpr (neg_le_neg hvu)
    linarith
