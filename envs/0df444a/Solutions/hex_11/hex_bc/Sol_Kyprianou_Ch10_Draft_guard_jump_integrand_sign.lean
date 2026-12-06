-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_jump_integrand_sign
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T06:02:34.062514+00:00
-- url     : https://prove2.me/submissions/e5311587-9584-4d7d-913d-7f1424f7144c

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem solution :
    ∀ (theta z : Kyprianou.Ch10.Time),
      (z < 1 → 0 ≤ Kyprianou.Ch10.Mechanism.jumpIntegrand theta z) ∧
      (1 ≤ z → Kyprianou.Ch10.Mechanism.jumpIntegrand theta z ≤ 0) := by
  intro theta z
  have h1 : (0 : ℝ) ≤ (theta : ℝ) := theta.property
  have h2 : (0 : ℝ) ≤ (z : ℝ) := z.property
  have hexp : Real.exp (-((theta : ℝ) * (z : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  constructor
  · intro hz
    by_cases hlt : z < 1
    · have h := Real.add_one_le_exp (-((theta : ℝ) * (z : ℝ)))
      simp only [Kyprianou.Ch10.Mechanism.jumpIntegrand, neg_mul, if_pos hlt]
      linarith
    · exact absurd hz hlt
  · intro hz
    by_cases hlt : z < 1
    · exact absurd hlt (not_lt.mpr hz)
    · simp only [Kyprianou.Ch10.Mechanism.jumpIntegrand, neg_mul, if_neg hlt]
      linarith [hexp]
