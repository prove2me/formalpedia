-- Prove2me | solution 1 for OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.horner_eval
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:44:32.225025+00:00
-- url     : https://prove2.me/submissions/d273034c-cab9-4079-8c68-43d4b0c1ca0d

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Star
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Induction
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Theorems.hex_ea.hex_a8.Thm_OAI_Algorithms_SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseBudgetProgram_replace_eval

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparseBudgetProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Concrete finite-control construction of the Appendix A dyadic search.
The input budget is `1 / s`; the search uses only exact binary arithmetic.
This file separates command construction from theorems about its execution.
-/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram

open BitProgram StructuredCalls BinaryArithmetic
open ParametersProgram
open scoped BigOperators

theorem hornerStep_eval (r : Regs) (w : Words) (ht : w 3 = []) :
    ∃ t rf word, Eval hornerStep t (state r w)
        (state rf (Function.update w 2 word)) ∧
      toNat word = toNat (w 2) * toNat (w 12) + toNat (w 5) ∧
      word.length ≤ (w 2).length + (w 12).length + (w 5).length + 2 ∧
      t ≤ 1200 * ((w 2).length + (w 12).length + (w 5).length + 2) ^ 2 := by
  obtain ⟨t₁, r₁, word₁, he₁, hv₁, hl₁, ht₁⟩ :=
    replace_eval .multiply r w 2 12 2 3 (by decide) (by decide) (by decide) ht
  obtain ⟨t₂, r₂, word₂, he₂, hv₂, hl₂, ht₂⟩ :=
    replace_eval .add r₁ (Function.update w 2 word₁) 2 5 2 3
      (by decide) (by decide) (by decide) (by simpa using ht)
  simp only [Function.update_self, Function.update_of_ne (by decide : (5 : Fin 19) ≠ 2),
    Arithmetic.value] at hv₂ hl₂ ht₂
  refine ⟨t₁ + t₂, r₂, word₂, ?_, ?_, by omega, ?_⟩
  · simpa only [hornerStep, Function.update_idem] using he₁.seq he₂
  · simpa only [Arithmetic.value, hv₁] using hv₂
  · let L := (w 2).length + (w 12).length + (w 5).length + 2
    have h₁ : 2 * (w 2).length + (w 12).length + 2 ≤ 2 * L := by dsimp [L]; omega
    have h₂ : 2 * word₁.length + (w 5).length + 2 ≤ 2 * L := by dsimp [L]; omega
    have hs₁ := Nat.pow_le_pow_left h₁ 2
    have hs₂ := Nat.pow_le_pow_left h₂ 2
    dsimp [L] at hs₁ hs₂
    nlinarith

/-- Horner's recurrence is unrolled in the finite control. The summation below
counts its actual arithmetic traces, with no unit-cost natural multiplication. -/
theorem horner_eval_oai (j : ℕ) (r : Regs) (w : Words) (ht : w 3 = [])
    (hu : toNat (w 5) = 1) :
    ∃ t rf word, Eval (horner j) t (state r w)
        (state rf (Function.update w 2 word)) ∧
      toNat word = toNat (w 12) ^ j * toNat (w 2) +
        ∑ i ∈ Finset.range j, toNat (w 12) ^ i ∧
      word.length ≤ (w 2).length + j * ((w 12).length + (w 5).length + 2) ∧
      t ≤ 1200 * ∑ i ∈ Finset.range j,
        ((w 2).length + (i + 1) * ((w 12).length + (w 5).length + 2) + 2) ^ 2 := by
  induction j with
  | zero =>
    refine ⟨0, r, w 2, ?_, ?_, ?_, ?_⟩
    · simpa only [horner, Function.update_eq_self] using
        Eval.base (StructuredProgram.Eval.skip (state r w))
    · simp
    · simp
    · simp
  | succ j ih =>
    obtain ⟨t₁, r₁, word₁, he₁, hv₁, hl₁, ht₁⟩ := ih
    obtain ⟨t₂, r₂, word₂, he₂, hv₂, hl₂, ht₂⟩ :=
      hornerStep_eval r₁ (Function.update w 2 word₁) (by simpa using ht)
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (12 : Fin 19) ≠ 2),
      Function.update_of_ne (by decide : (5 : Fin 19) ≠ 2)] at hv₂ hl₂ ht₂
    refine ⟨t₁ + t₂, r₂, word₂, ?_, ?_, ?_, ?_⟩
    · simpa only [horner, Function.update_idem] using he₁.seq he₂
    · rw [hv₂, hu, hv₁, geom_sum_succ, pow_succ]
      ring
    · simp only [Nat.add_mul, Nat.one_mul]
      omega
    · have harg : word₁.length + (w 12).length + (w 5).length + 2 ≤
          (w 2).length + (j + 1) * ((w 12).length + (w 5).length + 2) + 2 := by
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      have hs := Nat.pow_le_pow_left harg 2
      rw [Finset.sum_range_succ, Nat.mul_add]
      omega

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram
end

theorem solution : type_of% @OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.horner_eval_oai := @OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.horner_eval_oai
