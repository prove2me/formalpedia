-- Prove2me | solution 1 for Sublemma.MO.mo_353730
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:57:42.996353+00:00
-- url     : https://prove2.me/submissions/492897ef-6ea7-4b80-8014-ea90032c9190

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Definitions.hex_01.hex_e0.Def_Sublemma_Defs_mo_353730

set_option autoImplicit false

open Sublemma.Defs.mo_353730
open MeasureTheory ProbabilityTheory
open Problem

theorem solution :
    let μ : Measure (ℝ × ℝ) :=
      (gaussianReal 0 1).prod (gaussianReal 0 4)
    IsProbabilityMeasure μ ∧
    μ.map Prod.fst = gaussianReal 0 1 ∧
    μ.map Prod.snd = gaussianReal 0 4 ∧
    (∀ ω : ℝ × ℝ, (X ω).conjTranspose * X ω =
      (1 : Mat) * Eigenvalues ω * (1 : Mat).conjTranspose) ∧
    (1 : Mat).conjTranspose * (1 : Mat) = 1 ∧
    Swap.conjTranspose * Swap = 1 ∧
    μ {ω : ℝ × ℝ | (1 : Mat) = 1} ≠
      μ {ω : ℝ × ℝ | Swap * (1 : Mat) = 1} := by
  intro μ
  have hswap : (Problem.Swap * (1 : Problem.Mat)) ≠ 1 := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [Problem.Swap, Matrix.mul_apply, Fin.sum_univ_two] at this
  have hp : MeasureTheory.IsProbabilityMeasure μ := by
    show MeasureTheory.IsProbabilityMeasure ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 4))
    infer_instance
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 4)).map Prod.fst = _
    rw [MeasureTheory.Measure.map_fst_prod]; simp
  · show ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 4)).map Prod.snd = _
    rw [MeasureTheory.Measure.map_snd_prod]; simp
  · intro ω
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Problem.X, Problem.Eigenvalues, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, pow_two]
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Problem.Swap, Matrix.mul_apply, Fin.sum_univ_two]
  · have h1 : {ω : ℝ × ℝ | (1 : Problem.Mat) = 1} = Set.univ := by ext; simp
    have h2 : {ω : ℝ × ℝ | Problem.Swap * (1 : Problem.Mat) = 1} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hswap
    rw [h1, h2]
    simp [hp.measure_univ]
