-- Prove2me | solution 1 for LawsOfForm.iterant_quaternions
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:57:53.37637+00:00
-- url     : https://prove2.me/submissions/dd16d4dc-4f9e-4193-8fe5-6bf2a245dabb

import Definitions.hex_c9.hex_53.Def_LawsOfForm_Iterants
import Mathlib.Analysis.Complex.Basic -- statement
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open LawsOfForm

theorem solution :
    epsMat ℂ * epsMat ℂ = 1 ∧ etaMat ℂ * etaMat ℂ = 1 ∧ epsMat ℂ * etaMat ℂ = -(etaMat ℂ * epsMat ℂ) ∧
    (epsMat ℂ * etaMat ℂ) * (epsMat ℂ * etaMat ℂ) = -1 ∧
    (Complex.I • epsMat ℂ) * (Complex.I • epsMat ℂ) = -1 ∧
    (Complex.I • etaMat ℂ) * (Complex.I • etaMat ℂ) = -1 ∧
    (epsMat ℂ * etaMat ℂ) * (Complex.I • epsMat ℂ) * (Complex.I • etaMat ℂ) = 1 ∧
    (epsMat ℂ * etaMat ℂ) * (Complex.I • epsMat ℂ) * (-(Complex.I • etaMat ℂ)) = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [epsMat, etaMat, iterantMatrix, polarity, Matrix.mul_apply, Fin.sum_univ_two]

#print axioms solution
