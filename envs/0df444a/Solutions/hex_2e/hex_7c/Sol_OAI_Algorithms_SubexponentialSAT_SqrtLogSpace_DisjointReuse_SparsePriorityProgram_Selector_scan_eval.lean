-- Prove2me | solution 1 for OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.scan_eval
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:28:19.105294+00:00
-- url     : https://prove2.me/submissions/a62ceef6-5a3a-4b47-9bfb-4e0e41c2a226

import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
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
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Star
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004

section
-- module Solutions.OAIQ684.SubexponentialSAT_Encoding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# An explicit binary encoding of finite CNF formulas

Numeric fields are unary on the binary alphabet: `n` is `n` true bits and
one false bit. Lists use an explicit escape frame, and both levels of finite
sets are sorted before encoding. No enumeration of semantic truth values or
noncomputable choice participates in the encoding.
-/

namespace SubexponentialSAT.Encoding

theorem length_encodeList_lower {α : Type*} (enc : α → List Bool) (as : List α) :
    as.length + 1 ≤ (encodeList enc as).length := by
  induction as with
  | nil => simp
  | cons a as ih => rw [length_encodeList_cons]; simp only [List.length_cons]; omega

end SubexponentialSAT.Encoding

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_Computation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Measured machine execution for the candidate SAT theorem

The definitions here use the transition semantics of mathlib's finite TM2 machines.
A bound is accompanied by an actual execution certificate; no cost is assigned to
an arbitrary mathematical function. TM2 counts executions of finite statements.
Each fixed statement contains finitely many primitive stack operations.
-/

namespace SubexponentialSAT.Computation

universe u v w

namespace Trace

variable {α : Type u} {step : α → Option α} {n m : ℕ} {a b c : α}

theorem iterate (h : Trace step n a b) :
    (fun s : Option α => s.bind step)^[n] (some a) = some b := by
  induction h with
  | refl => rfl
  | cons hs ht ih =>
      simpa only [Function.iterate_succ_apply, Option.bind_some, hs] using ih

theorem of_iterate
    (h : (fun s : Option α => s.bind step)^[n] (some a) = some b) :
    Trace step n a b := by
  induction n generalizing a with
  | zero =>
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst b
      exact .refl a
  | succ n ih =>
      cases hs : step a with
      | none =>
          have hn :
              (fun s : Option α => s.bind step)^[n] none = none :=
            Function.iterate_fixed rfl n
          simp only [Function.iterate_succ_apply, Option.bind_some, hs, hn] at h
          cases h
      | some a' =>
          apply Trace.cons hs
          apply ih
          simpa only [Function.iterate_succ_apply, Option.bind_some, hs] using h

theorem trans (h₁ : Trace step n a b) (h₂ : Trace step m b c) :
    Trace step (n + m) a c := by
  apply of_iterate
  rw [Nat.add_comm, Function.iterate_add_apply, h₁.iterate, h₂.iterate]

end Trace

namespace RunsIn

variable {α : Type u} {step : α → Option α} {n m : ℕ} {a b c : α}

theorem trans (h₁ : RunsIn step n a b) (h₂ : RunsIn step m b c) :
    RunsIn step (n + m) a c := by
  obtain ⟨t₁, ht₁, tr₁⟩ := h₁
  obtain ⟨t₂, ht₂, tr₂⟩ := h₂
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, tr₁.trans tr₂⟩

end RunsIn

end SubexponentialSAT.Computation

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_BitProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! A first-order finite program language. Unbounded data lives only in Boolean
stacks; every register is one bit and all control labels are fixed finite data. -/

namespace SubexponentialSAT.BitProgram

theorem step_code {r s l : ℕ} (p : Program r s l) (c : Cfg r s l)
    (label : Fin l) (instr : Instr r s l) (hp : c.pc = some label)
    (hc : p.code label = instr) : step p c = some (execInstr instr c) := by
  simp [step, hp, hc]

theorem readRegs_value {r : ℕ} (regs : Fin r → Bool)
    (value present : Fin r) (top : Option Bool) (h : value ≠ present) :
    readRegs regs value present top value = top.getD false := by
  simp [readRegs, h]

end SubexponentialSAT.BitProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ProgramLinking
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Finite program relocation and linking

Every linked block is an instruction table inside one finite program.  A block's
halt can be replaced by a jump to a caller-specified continuation.  The proofs
below transfer actual instruction traces, including that final instruction, and
preserve all ambient registers and stacks outside the block's assigned ports.

The finite sizes and maps are fixed when the linked program is constructed; they
do not inspect the unbounded input stacks.
-/

namespace SubexponentialSAT.ProgramLinking

open BitProgram

variable {r s l R S L : ℕ}

theorem extend_update {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (g : α → γ) (base : β → γ)
    (a : α) (value : γ) :
    Function.extend f (Function.update g a value) base =
      Function.update (Function.extend f g base) (f a) value := by
  classical
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨x, rfl⟩ := hb
    simp only [hf.extend_apply, Function.update_apply, hf.eq_iff]
  · have hne : b ≠ f a := by
      intro h
      exact hb ⟨a, h.symm⟩
    simp only [Function.extend_apply' _ _ _ hb, Function.update_of_ne hne]

theorem embedCfg_register_frame (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (label : Fin l → Fin L)
    (returnPc : Option (Fin L)) (frame : Cfg R S L) (c : Cfg r s l)
    (a : Fin R) (ha : ¬ ∃ b, register b = a) :
    (embedCfg register stack label returnPc frame c).regs a = frame.regs a :=
  Function.extend_apply' _ _ _ ha

theorem embedCfg_stack_frame (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (label : Fin l → Fin L)
    (returnPc : Option (Fin L)) (frame : Cfg R S L) (c : Cfg r s l)
    (a : Fin S) (ha : ¬ ∃ b, stack b = a) :
    (embedCfg register stack label returnPc frame c).stacks a = frame.stacks a :=
  Function.extend_apply' _ _ _ ha

/-- Relocation commutes with every instruction, even when read value/presence
registers alias.  Injective port maps preserve exactly the source aliases. -/
theorem execInstr_relocate (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (instr : Instr r s l) (c : Cfg r s l) :
    execInstr (relocateInstr register stack label returnPc instr)
        (embedCfg register stack label returnPc frame c) =
      embedCfg register stack label returnPc frame (execInstr instr c) := by
  cases instr <;> cases returnPc <;>
    simp [relocateInstr, execInstr, embedCfg, relocatePc, readRegs,
      hregister.extend_apply, hstack.extend_apply,
      extend_update hregister, extend_update hstack, apply_ite]
  all_goals split <;> simp_all

theorem relocate_step_at (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {c c' : Cfg r s l}
    (hcode : ∀ pc, c.pc = some pc →
      q.code (label pc) = relocateInstr register stack label returnPc (p.code pc))
    (hstep : step p c = some c') :
    step q (embedCfg register stack label returnPc frame c) =
      some (embedCfg register stack label returnPc frame c') := by
  cases hpc : c.pc with
  | none => simp [step, hpc] at hstep
  | some pc =>
      have hc' : execInstr (p.code pc) c = c' := by
        simpa [step, hpc] using hstep
      simp only [step, embedCfg, hpc, relocatePc, Option.map_some]
      rw [hcode pc hpc]
      change some (execInstr (relocateInstr register stack label returnPc (p.code pc))
        (embedCfg register stack label returnPc frame c)) = _
      rw [execInstr_relocate register stack label returnPc frame hregister hstack, hc']
      rfl

theorem relocate_step (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hcode : CodeEmbedding p q register stack label returnPc)
    {c c' : Cfg r s l} (hstep : step p c = some c') :
    step q (embedCfg register stack label returnPc frame c) =
      some (embedCfg register stack label returnPc frame c') :=
  relocate_step_at p q register stack label returnPc frame hregister hstack
    (fun pc _ => hcode pc) hstep

/-- Complete block traces transfer with exactly the same number of steps.
In particular a source halt is the target's actual return-jump instruction. -/
theorem relocate_trace (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hcode : CodeEmbedding p q register stack label returnPc)
    {steps : ℕ} {c c' : Cfg r s l} (htrace : Trace p steps c c') :
    Trace q steps (embedCfg register stack label returnPc frame c)
      (embedCfg register stack label returnPc frame c') := by
  induction htrace with
  | refl c => exact .refl _
  | cons hs ht ih =>
      exact .cons
        (relocate_step p q register stack label returnPc frame hregister hstack hcode hs) ih

theorem relocate_runsIn (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hcode : CodeEmbedding p q register stack label returnPc)
    {bound : ℕ} {c c' : Cfg r s l} (htrace : RunsIn p bound c c') :
    RunsIn q bound (embedCfg register stack label returnPc frame c)
      (embedCfg register stack label returnPc frame c') := by
  obtain ⟨steps, hsteps, ht⟩ := htrace
  exact ⟨steps, hsteps,
    relocate_trace p q register stack label returnPc frame hregister hstack hcode ht⟩

theorem liftProgram_trace (p : Program r s l) (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (frame : Cfg R S l)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {n : ℕ} {a b : Cfg r s l} (h : Trace p n a b) :
    Trace (liftProgram p register stack) n
      (embedCfg register stack id none frame a) (embedCfg register stack id none frame b) :=
  relocate_trace p _ register stack id none frame hregister hstack (fun _ => rfl) h

theorem trace_from_halted (p : Program r s l) {n : ℕ} {a b : Cfg r s l}
    (h : Trace p n a b) (ha : a.pc = none) : b.pc = none := by
  cases h with
  | refl => exact ha
  | cons hs _ => simp [step, ha] at hs

/-- A trace ending at an active label has not executed any halt instruction.
Thus the target may give all source halt labels an arbitrary continuation body. -/
theorem relocate_trace_before_halt (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (hcode : ∀ pc, p.code pc ≠ .halt →
      q.code (label pc) = relocateInstr register stack label returnPc (p.code pc))
    {n : ℕ} {a b : Cfg r s l} (h : Trace p n a b) (hb : b.pc ≠ none) :
    Trace q n (embedCfg register stack label returnPc frame a)
      (embedCfg register stack label returnPc frame b) := by
  induction h with
  | refl => exact .refl _
  | @cons n a c b hs ht ih =>
      have hlocal : ∀ pc, a.pc = some pc →
          q.code (label pc) = relocateInstr register stack label returnPc (p.code pc) := by
        intro pc hpc
        apply hcode pc
        intro hhalt
        have hc : c = execInstr .halt a := by
          simpa [step, hpc, hhalt] using hs.symm
        have hcpc : c.pc = none := by simp [hc, execInstr]
        exact hb (trace_from_halted p ht hcpc)
      exact .cons
        (relocate_step_at p q register stack label returnPc frame hregister hstack hlocal hs)
        (ih hb)

/-- Designated-exit version: the exit's instruction can be replaced without
charging a step until the caller actually executes that instruction. -/
theorem relocate_trace_to_exit (p : Program r s l) (q : Program R S L)
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L)) (frame : Cfg R S L)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    (exit : Fin l) (hexit : p.code exit = .halt)
    (hcode : ∀ pc, pc ≠ exit →
      q.code (label pc) = relocateInstr register stack label returnPc (p.code pc))
    {n : ℕ} {a b : Cfg r s l} (h : Trace p n a b) (hb : b.pc = some exit) :
    Trace q n (embedCfg register stack label returnPc frame a)
      (embedCfg register stack label returnPc frame b) := by
  apply relocate_trace_before_halt p q register stack label returnPc frame
    hregister hstack ?_ h (by simp [hb])
  intro pc hpc
  apply hcode pc
  intro heq
  exact hpc (heq ▸ hexit)

/-! ## Concrete disjoint linking -/

theorem linkInto_leftCode {r' s' m : ℕ} (p : Program r s l) (q : Program r' s' m)
    (registerP : Fin r → Fin R) (stackP : Fin s → Fin S)
    (registerQ : Fin r' → Fin R) (stackQ : Fin s' → Fin S) :
    CodeEmbedding p (linkInto p q registerP stackP registerQ stackQ)
      registerP stackP (Fin.castAdd m) (some (Fin.natAdd l q.entry)) := by
  intro pc
  simp []

theorem linkInto_rightCode {r' s' m : ℕ} (p : Program r s l) (q : Program r' s' m)
    (registerP : Fin r → Fin R) (stackP : Fin s → Fin S)
    (registerQ : Fin r' → Fin R) (stackQ : Fin s' → Fin S) :
    CodeEmbedding q (linkInto p q registerP stackP registerQ stackQ)
      registerQ stackQ (Fin.natAdd l) none := by
  intro pc
  simp []

end SubexponentialSAT.ProgramLinking

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StackRoutines
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Fixed-alphabet stack routines

This module records stack-state transformations and proves instruction traces
for concrete programs over Boolean stacks. The number of symbols in a stack is
runtime data; no growing alphabet is used.
-/

namespace SubexponentialSAT.StackRoutines

universe u

open BitProgram

theorem readRegs_reset {r : ℕ} (regs : Fin r → Bool) (value present : Fin r)
    (top : Option Bool) :
    readRegs (readRegs regs value present top) value present none =
      readRegs regs value present none := by
  funext j
  by_cases hp : j = present
  · subst j; simp [readRegs]
  · by_cases hv : j = value
    · subst j; simp [readRegs, hp]
    · simp [readRegs, hp, hv]

/-- Exact execution of the two-instruction clear loop. Local code equations
allow the routine to be placed inside any finite caller program. -/
theorem clear_trace_aux {r s l : ℕ} (p : Program r s l)
    (src : Fin s) (value present : Fin r) (loop check exit : Fin l)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present loop exit)
    (xs : List Bool) (regs : Fin r → Bool) (stk : Stacks (Fin s))
    (hxs : stk src = xs) :
    Trace p (2 * xs.length + 2) ⟨some loop, regs, stk⟩
      (clearResult exit src value present regs stk) := by
  induction xs generalizing regs stk with
  | nil =>
      refine .cons (b := ⟨some check, readRegs regs value present none,
        clearStacks src stk⟩) ?_ ?_
      · simp [step, hloop, execInstr, hxs, clearStacks]
      · refine .cons (b := clearResult exit src value present regs stk) ?_ (.refl _)
        simp [step, hcheck, execInstr, readRegs_present, clearResult]
  | cons a xs ih =>
      let regs' := readRegs regs value present (some a)
      let stk' := Function.update stk src xs
      have hxs' : stk' src = xs := by simp [stk']
      have ht := ih regs' stk' hxs'
      have ht' : Trace p (2 * xs.length + 2) ⟨some loop, regs', stk'⟩
          (clearResult exit src value present regs stk) := by
        simpa only [clearResult, regs', readRegs_reset, stk', clearStacks,
          Function.update_idem] using ht
      have total : Trace p (2 * xs.length + 2 + 1 + 1) ⟨some loop, regs, stk⟩
          (clearResult exit src value present regs stk) := by
        refine .cons (b := ⟨some check, regs', stk'⟩) ?_ ?_
        · simp [step, hloop, execInstr, hxs, regs', stk']
        · refine .cons (b := ⟨some loop, regs', stk'⟩) ?_ ht'
          simp [step, hcheck, execInstr, regs', readRegs_present]
      simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using total

theorem clear_trace {r s l : ℕ} (p : Program r s l)
    (src : Fin s) (value present : Fin r) (loop check exit : Fin l)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present loop exit)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace p (2 * (stk src).length + 2) ⟨some loop, regs, stk⟩
      (clearResult exit src value present regs stk) :=
  clear_trace_aux p src value present loop check exit hloop hcheck _ regs stk rfl

theorem clearProgram_trace {r s : ℕ} (src : Fin s) (value present : Fin r)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace (clearProgram src value present) (2 * (stk src).length + 2)
      ⟨some 0, regs, stk⟩ (clearResult 2 src value present regs stk) :=
  clear_trace _ src value present 0 1 2 rfl rfl regs stk

theorem transferStacks_cons_step {S : Type u} [DecidableEq S]
    (src dst : S) (stk : Stacks S) (a : Bool) (xs : List Bool)
    (hsd : src ≠ dst) (hxs : stk src = a :: xs) :
    transferStacks src dst
        (Function.update (Function.update stk src xs) dst (a :: stk dst)) =
      transferStacks src dst stk := by
  funext j
  by_cases hd : j = dst
  · subst j
    simp [transferStacks, hsd, hxs, List.reverse_cons, List.append_assoc]
  · by_cases hs : j = src
    · subst j
      simp [transferStacks, hsd ]
    · simp [transferStacks, hs, hd]

/-- A concrete transfer loop, with one pop, one branch, and one push per bit.
The final empty read and branch account for the additional two transitions. -/
theorem transfer_trace_aux {r s l : ℕ} (p : Program r s l)
    (src dst : Fin s) (value present : Fin r) (loop check put exit : Fin l)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present put exit)
    (hput : p.code put = .push dst value loop)
    (xs : List Bool) (regs : Fin r → Bool) (stk : Stacks (Fin s))
    (hxs : stk src = xs) :
    Trace p (3 * xs.length + 2) ⟨some loop, regs, stk⟩
      (transferResult exit src dst value present regs stk) := by
  induction xs generalizing regs stk with
  | nil =>
      have hst : transferStacks src dst stk = Function.update stk src [] := by
        funext j
        by_cases hd : j = dst
        · subst j; simp [transferStacks, hxs, hsd.symm]
        · simp [transferStacks, hd]
      refine .cons (b := ⟨some check, readRegs regs value present none,
        Function.update stk src []⟩) ?_ ?_
      · simp [step, hloop, execInstr, hxs]
      · refine .cons (b := transferResult exit src dst value present regs stk) ?_ (.refl _)
        simp [step, hcheck, execInstr, transferResult, hst, readRegs_present]
  | cons a xs ih =>
      let regs' := readRegs regs value present (some a)
      let stk₁ := Function.update stk src xs
      let stk₂ := Function.update stk₁ dst (a :: stk dst)
      have hxs' : stk₂ src = xs := by simp [stk₂, stk₁, hsd]
      have ht := ih regs' stk₂ hxs'
      have hst : transferStacks src dst stk₂ = transferStacks src dst stk :=
        transferStacks_cons_step src dst stk a xs hsd hxs
      have ht' : Trace p (3 * xs.length + 2) ⟨some loop, regs', stk₂⟩
          (transferResult exit src dst value present regs stk) := by
        simpa only [transferResult, regs', readRegs_reset, hst] using ht
      have total : Trace p (3 * xs.length + 2 + 1 + 1 + 1) ⟨some loop, regs, stk⟩
          (transferResult exit src dst value present regs stk) := by
        refine .cons (b := ⟨some check, regs', stk₁⟩) ?_ ?_
        · simp [step, hloop, execInstr, hxs, regs', stk₁]
        · refine .cons (b := ⟨some put, regs', stk₁⟩) ?_ ?_
          · simp [step, hcheck, execInstr, regs', readRegs_present]
          · refine .cons (b := ⟨some loop, regs', stk₂⟩) ?_ ht'
            simp [step, hput, execInstr, regs', stk₂, stk₁,
              readRegs_value, hvp, hsd.symm]
      simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using total

theorem transfer_trace {r s l : ℕ} (p : Program r s l)
    (src dst : Fin s) (value present : Fin r) (loop check put exit : Fin l)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present put exit)
    (hput : p.code put = .push dst value loop)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace p (3 * (stk src).length + 2) ⟨some loop, regs, stk⟩
      (transferResult exit src dst value present regs stk) :=
  transfer_trace_aux p src dst value present loop check put exit hsd hvp
    hloop hcheck hput _ regs stk rfl

theorem transferProgram_trace {r s : ℕ} (src dst : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace (transferProgram src dst value present) (3 * (stk src).length + 2)
      ⟨some 0, regs, stk⟩ (transferResult 3 src dst value present regs stk) :=
  transfer_trace _ src dst value present 0 1 2 3 hsd hvp rfl rfl rfl regs stk

theorem fanoutStacks_cons_step {S : Type u} [DecidableEq S]
    (src dst₁ dst₂ : S) (stk : Stacks S) (a : Bool) (xs : List Bool)
    (h₁ : src ≠ dst₁) (h₂ : src ≠ dst₂) (h₁₂ : dst₁ ≠ dst₂)
    (hxs : stk src = a :: xs) :
    fanoutStacks src dst₁ dst₂
        (Function.update
          (Function.update (Function.update stk src xs) dst₁ (a :: stk dst₁))
          dst₂ (a :: stk dst₂)) =
      fanoutStacks src dst₁ dst₂ stk := by
  funext j
  by_cases hj₂ : j = dst₂
  · subst j
    simp [fanoutStacks, h₁, h₂, h₁₂,
      hxs, List.reverse_cons, List.append_assoc]
  · by_cases hj₁ : j = dst₁
    · subst j
      simp [fanoutStacks, h₁, h₂, h₁₂,
        hxs, List.reverse_cons, List.append_assoc]
    · by_cases hjs : j = src
      · subst j
        simp [fanoutStacks, h₁, h₂, h₁₂]
      · simp [fanoutStacks, hj₁, hj₂, hjs]

/-- Pop one source and push its bits onto two destinations, using four actual
instructions per nonempty iteration. -/
theorem fanout_trace_aux {r s l : ℕ} (p : Program r s l)
    (src dst₁ dst₂ : Fin s) (value present : Fin r)
    (loop check put₁ put₂ exit : Fin l)
    (h₁ : src ≠ dst₁) (h₂ : src ≠ dst₂) (h₁₂ : dst₁ ≠ dst₂) (hvp : value ≠ present)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present put₁ exit)
    (hput₁ : p.code put₁ = .push dst₁ value put₂)
    (hput₂ : p.code put₂ = .push dst₂ value loop)
    (xs : List Bool) (regs : Fin r → Bool) (stk : Stacks (Fin s))
    (hxs : stk src = xs) :
    Trace p (4 * xs.length + 2) ⟨some loop, regs, stk⟩
      (fanoutResult exit src dst₁ dst₂ value present regs stk) := by
  induction xs generalizing regs stk with
  | nil =>
      have hst : fanoutStacks src dst₁ dst₂ stk = Function.update stk src [] := by
        funext j
        by_cases hj₂ : j = dst₂
        · subst j; simp [fanoutStacks, hxs, h₂.symm]
        · by_cases hj₁ : j = dst₁
          · subst j; simp [fanoutStacks, hxs, h₁.symm, h₁₂]
          · simp [fanoutStacks, hj₁, hj₂]
      refine .cons (b := ⟨some check, readRegs regs value present none,
        Function.update stk src []⟩) ?_ ?_
      · simp [step, hloop, execInstr, hxs]
      · refine .cons (b := fanoutResult exit src dst₁ dst₂ value present regs stk)
          ?_ (.refl _)
        simp [step, hcheck, execInstr, fanoutResult, hst, readRegs_present]
  | cons a xs ih =>
      let regs' := readRegs regs value present (some a)
      let stk₁ := Function.update stk src xs
      let stk₂ := Function.update stk₁ dst₁ (a :: stk dst₁)
      let stk₃ := Function.update stk₂ dst₂ (a :: stk dst₂)
      have hxs' : stk₃ src = xs := by simp [stk₃, stk₂, stk₁, h₁, h₂]
      have ht := ih regs' stk₃ hxs'
      have hst : fanoutStacks src dst₁ dst₂ stk₃ = fanoutStacks src dst₁ dst₂ stk :=
        fanoutStacks_cons_step src dst₁ dst₂ stk a xs h₁ h₂ h₁₂ hxs
      have ht' : Trace p (4 * xs.length + 2) ⟨some loop, regs', stk₃⟩
          (fanoutResult exit src dst₁ dst₂ value present regs stk) := by
        simpa only [fanoutResult, regs', readRegs_reset, hst] using ht
      have total : Trace p (4 * xs.length + 2 + 1 + 1 + 1 + 1) ⟨some loop, regs, stk⟩
          (fanoutResult exit src dst₁ dst₂ value present regs stk) := by
        refine .cons (b := ⟨some check, regs', stk₁⟩) ?_ ?_
        · simp [step, hloop, execInstr, hxs, regs', stk₁]
        · refine .cons (b := ⟨some put₁, regs', stk₁⟩) ?_ ?_
          · simp [step, hcheck, execInstr, regs', readRegs_present]
          · refine .cons (b := ⟨some put₂, regs', stk₂⟩) ?_ ?_
            · simp [step, hput₁, execInstr, regs', stk₂, stk₁,
                readRegs_value, hvp, h₁.symm]
            · refine .cons (b := ⟨some loop, regs', stk₃⟩) ?_ ht'
              simp [step, hput₂, execInstr, regs', stk₃, stk₂, stk₁,
                readRegs_value, hvp, h₂.symm, h₁₂.symm]
      simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using total

theorem fanout_trace {r s l : ℕ} (p : Program r s l)
    (src dst₁ dst₂ : Fin s) (value present : Fin r)
    (loop check put₁ put₂ exit : Fin l)
    (h₁ : src ≠ dst₁) (h₂ : src ≠ dst₂) (h₁₂ : dst₁ ≠ dst₂) (hvp : value ≠ present)
    (hloop : p.code loop = .pop src value present check)
    (hcheck : p.code check = .branch present put₁ exit)
    (hput₁ : p.code put₁ = .push dst₁ value put₂)
    (hput₂ : p.code put₂ = .push dst₂ value loop)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Trace p (4 * (stk src).length + 2) ⟨some loop, regs, stk⟩
      (fanoutResult exit src dst₁ dst₂ value present regs stk) :=
  fanout_trace_aux p src dst₁ dst₂ value present loop check put₁ put₂ exit
    h₁ h₂ h₁₂ hvp hloop hcheck hput₁ hput₂ _ regs stk rfl

theorem fanout_after_transfer_eq_copy {S : Type u} [DecidableEq S]
    (src dst tmp : S) (stk : Stacks S)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst) (htmp : stk tmp = []) :
    fanoutStacks tmp src dst (transferStacks src tmp stk) = copyStacks src dst stk := by
  funext j
  by_cases hd : j = dst
  · subst j
    simp [fanoutStacks, transferStacks, copyStacks, hst,
      hsd.symm, htd.symm, htmp]
  · by_cases hs : j = src
    · subst j
      simp [fanoutStacks, transferStacks, copyStacks, hsd, hst,
        hsd.symm, htd.symm, htmp]
    · by_cases ht : j = tmp
      · subst j
        simp [fanoutStacks, transferStacks, copyStacks, hst, htd,
          hsd.symm, hst.symm, htd.symm, htmp]
      · simp [fanoutStacks, transferStacks, copyStacks, hd, hs, ht]

/-- Preserving copy through one initially empty temporary stack. The source is
restored; its original word is prefixed in forward order to the destination. -/
theorem copy_trace {r s l : ℕ} (p : Program r s l)
    (src dst tmp : Fin s) (value present : Fin r)
    (moveLoop moveCheck movePut copyLoop copyCheck copyPut₁ copyPut₂ exit : Fin l)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst) (hvp : value ≠ present)
    (hm₀ : p.code moveLoop = .pop src value present moveCheck)
    (hm₁ : p.code moveCheck = .branch present movePut copyLoop)
    (hm₂ : p.code movePut = .push tmp value moveLoop)
    (hc₀ : p.code copyLoop = .pop tmp value present copyCheck)
    (hc₁ : p.code copyCheck = .branch present copyPut₁ exit)
    (hc₂ : p.code copyPut₁ = .push src value copyPut₂)
    (hc₃ : p.code copyPut₂ = .push dst value copyLoop)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) (htmp : stk tmp = []) :
    Trace p (7 * (stk src).length + 4) ⟨some moveLoop, regs, stk⟩
      (copyResult exit src dst value present regs stk) := by
  have move := transfer_trace p src tmp value present moveLoop moveCheck movePut copyLoop
    hst hvp hm₀ hm₁ hm₂ regs stk
  have copy := fanout_trace p tmp src dst value present copyLoop copyCheck copyPut₁ copyPut₂ exit
    hst.symm htd hsd hvp hc₀ hc₁ hc₂ hc₃ (readRegs regs value present none)
    (transferStacks src tmp stk)
  have hlen : (transferStacks src tmp stk tmp).length = (stk src).length := by
    simp [transferStacks, htmp]
  have hfinal := fanout_after_transfer_eq_copy src dst tmp stk hsd hst htd htmp
  have copy' : Trace p (4 * (stk src).length + 2)
      (transferResult copyLoop src tmp value present regs stk)
      (copyResult exit src dst value present regs stk) := by
    simpa only [hlen, transferResult, fanoutResult, copyResult, readRegs_reset, hfinal] using copy
  have total := move.trans copy'
  convert total using 1 <;> first | (with_reducible_and_instances rfl) | (omega)

theorem copyProgram_trace {r s : ℕ} (src dst tmp : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst) (hvp : value ≠ present)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) (htmp : stk tmp = []) :
    Trace (copyProgram src dst tmp value present) (7 * (stk src).length + 4)
      ⟨some 0, regs, stk⟩ (copyResult 7 src dst value present regs stk) :=
  copy_trace _ src dst tmp value present 0 1 2 3 4 5 6 7 hsd hst htd hvp
    rfl rfl rfl rfl rfl rfl rfl regs stk htmp

/-- A routine boundary can be turned into a terminating execution by executing
the caller's halt instruction, with exactly one additional transition. -/
theorem halt_after_trace {r s l : ℕ} (p : Program r s l) {n : ℕ}
    {start finish : Cfg r s l} (h : Trace p n start finish) (label : Fin l)
    (hpc : finish.pc = some label) (hcode : p.code label = .halt) :
    Trace p (n + 1) start {finish with pc := none} :=
  h.trans (.cons (step_code p finish label .halt hpc hcode) (.refl _))

end SubexponentialSAT.StackRoutines

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StructuredProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Structured programs compiled to finite bit instruction tables

The syntax has no unbounded natural-number registers or semantic-function
instructions. All data operations are the concrete Boolean-register and stack
instructions of BitProgram. Loops inspect a Boolean register, and changing data
never changes the finite generated instruction table.
-/

namespace SubexponentialSAT.StructuredProgram

open SubexponentialSAT.BitProgram

namespace Atom

theorem exec_instr {r s l : ℕ} (a : Atom r s) (d : State r s)
    (pc : Option (Fin l)) (next : Fin l) :
    execInstr (a.instr next) (d.withPC pc) = (a.eval d).withPC (some next) := by
  cases a <;> rfl

end Atom

/-- The compiler correctness statement is about the actual BitProgram step.
The local table-agreement premise is discharged by the whole-program compiler. -/
theorem eval_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) :
    ∀ {l : ℕ} (p : Program r s l) (embed : Site c → Fin l) (exit : Fin l),
    (∀ q, p.code (embed q) = code c embed exit q) →
    Trace p n (a.withPC (some (entry c embed exit))) (b.withPC (some exit)) := by
  induction h with
  | skip d =>
      intro l p embed exit hcode
      exact .refl _
  | atom op d =>
      intro l p embed exit hcode
      refine .cons ?_ (.refl _)
      rw [← Atom.exec_instr op d (some (entry (.atom op) embed exit)) exit]
      exact step_code p _ (embed ()) (op.instr exit) rfl (hcode ())
  | @seq first second n m a b c hf hs ihf ihs =>
      intro l p embed exit hcode
      exact (ihf p (embed ∘ Sum.inl) (entry second (embed ∘ Sum.inr) exit)
        (fun q => hcode (.inl q))).trans
        (ihs p (embed ∘ Sum.inr) exit (fun q => hcode (.inr q)))
  | @ite_true test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inl q))) exit (fun q => hcode (some (.inl q))))
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]
  | @ite_false test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inr q))) exit (fun q => hcode (some (.inr q))))
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_false test body a ht =>
      intro l p embed exit hcode
      refine .cons ?_ (.refl _)
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_true test body n m a b c ht hb hw ihb ihw =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        ((ihb p (embed ∘ some) (embed none) (fun q => hcode (some q))).trans
          (ihw p embed exit hcode))
      simp [step, State.withPC, entry, hcode none, code, execInstr, ht]

end SubexponentialSAT.StructuredProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StructuredCalls
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Structured invocation of existing finite bit programs

A call contains a fixed finite instruction table. Its execution premise is an
actual trace of that table, rather than a semantic or cost oracle. Compilation
relocates all its instructions and replaces each halt by a return jump. Thus
arbitrary cyclic subroutines can occur inside structured loops without manually
assigning global labels.
-/

namespace SubexponentialSAT.StructuredCalls

open SubexponentialSAT.BitProgram

/-- Exact execution preservation, proved with the concrete subroutine linker
in the call case. -/
theorem eval_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) :
    ∀ {l : ℕ} (p : Program r s l) (embed : Site c → Fin l) (exit : Fin l),
    (∀ q, p.code (embed q) = code c embed exit q) →
    Trace p n (a.withPC (some (entry c embed exit))) (b.withPC (some exit)) := by
  induction h with
  | base he =>
      intro l p embed exit hcode
      exact StructuredProgram.eval_trace he p embed exit hcode
  | @call labels routine n a b ht =>
      intro l p embed exit hcode
      have hrun := ProgramLinking.relocate_trace routine p id id embed (some exit)
        (a.withPC (some (embed routine.entry))) Function.injective_id Function.injective_id
        hcode ht
      simpa [ProgramLinking.embedCfg, ProgramLinking.relocatePc,
        StructuredProgram.State.withPC, entry] using hrun
  | @seq first second n m a b c hf hs ihf ihs =>
      intro l p embed exit hcode
      exact (ihf p (embed ∘ Sum.inl) (entry second (embed ∘ Sum.inr) exit)
        (fun q => hcode (.inl q))).trans
        (ihs p (embed ∘ Sum.inr) exit (fun q => hcode (.inr q)))
  | @ite_true test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inl q))) exit (fun q => hcode (some (.inl q))))
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]
  | @ite_false test yes no n a b ht he ih =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        (ih p (fun q => embed (some (.inr q))) exit (fun q => hcode (some (.inr q))))
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_false test body a ht =>
      intro l p embed exit hcode
      refine .cons ?_ (.refl _)
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]
  | @while_true test body n m a b c ht hb hw ihb ihw =>
      intro l p embed exit hcode
      apply SubexponentialSAT.Computation.Trace.cons _
        ((ihb p (embed ∘ some) (embed none) (fun q => hcode (some q))).trans
          (ihw p embed exit hcode))
      simp [step, StructuredProgram.State.withPC, entry, hcode none, code, execInstr, ht]

theorem compiled_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) (inputStack outputStack : Fin s) :
    Trace (compiled c inputStack outputStack) n
      (a.withPC (some (compiled c inputStack outputStack).entry))
      (b.withPC (some (exitAddress c))) :=
  eval_trace h _ _ _ (compiled_site c inputStack outputStack)

theorem compiled_halt_trace {r s : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) (inputStack outputStack : Fin s) :
    Trace (compiled c inputStack outputStack) (n + 1)
      (a.withPC (some (compiled c inputStack outputStack).entry)) (b.withPC none) := by
  apply (compiled_trace h inputStack outputStack).trans
  refine .cons ?_ (.refl _)
  rw [step]
  simp only [StructuredProgram.State.withPC, Option.map_some]
  rw [compiled_exit]
  rfl

theorem embedState_register {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s)
    (hinj : Function.Injective register) (i : Fin r) :
    (embedState register stack frame d).regs (register i) = d.regs i :=
  hinj.extend_apply _ _ _

theorem embedState_stack {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s)
    (hinj : Function.Injective stack) (i : Fin s) :
    (embedState register stack frame d).stacks (stack i) = d.stacks i :=
  hinj.extend_apply _ _ _

theorem embedState_register_frame {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s) (i : Fin R)
    (hi : ¬ ∃ j, register j = i) :
    (embedState register stack frame d).regs i = frame.regs i :=
  Function.extend_apply' _ _ _ hi

theorem embedState_stack_frame {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s) (i : Fin S)
    (hi : ¬ ∃ j, stack j = i) :
    (embedState register stack frame d).stacks i = frame.stacks i :=
  Function.extend_apply' _ _ _ hi

/-- Invoke an existing smaller program using fixed injective port assignments.
Its exact trace count is retained, and all unassigned caller data is framed. -/
theorem eval_call_lifted {r s l R S : ℕ} (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S) (frame : State R S)
    (hregister : Function.Injective register) (hstack : Function.Injective stack)
    {n : ℕ} {a b : State r s}
    (h : Trace p n (a.withPC (some p.entry)) (b.withPC none)) :
    Eval (.call (ProgramLinking.liftProgram p register stack)) n
      (embedState register stack frame a) (embedState register stack frame b) := by
  apply Eval.call
  simpa [ProgramLinking.embedCfg, ProgramLinking.relocatePc, embedState,
    StructuredProgram.State.withPC, ProgramLinking.liftProgram] using
    ProgramLinking.liftProgram_trace p register stack (frame.withPC none) hregister hstack h

end SubexponentialSAT.StructuredCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ListRegisterProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Unbounded Boolean-list registers implemented by finite programs

Logical words are Boolean stacks.  Three fixed scratch stacks suffice for
alias-safe word assignment, prefixing, and appending; all are restored empty.
The programs below contain only the existing finite Boolean/stack instructions.
Every stated cost is proved by an actual execution trace.
-/

namespace SubexponentialSAT.ListRegisterProgram

open BitProgram StackRoutines ProgramLinking

theorem clear_run {r s : ℕ} (src : Fin s) (value present : Fin r)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Run (clearProgram src value present) (2 * (stk src).length + 3)
      regs stk (readRegs regs value present none) (clearStacks src stk) := by
  have h := halt_after_trace _ (clearProgram_trace src value present regs stk) 2 rfl rfl
  simpa [Run, clearProgram, clearResult, Nat.add_assoc] using h

theorem transfer_run {r s : ℕ} (src dst : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hvp : value ≠ present)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) :
    Run (transferProgram src dst value present) (3 * (stk src).length + 3)
      regs stk (readRegs regs value present none) (transferStacks src dst stk) := by
  have h := halt_after_trace _ (transferProgram_trace src dst value present hsd hvp regs stk)
    3 rfl rfl
  simpa [Run, transferProgram, transferResult, Nat.add_assoc] using h

theorem copy_run {r s : ℕ} (src dst tmp : Fin s) (value present : Fin r)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (htd : tmp ≠ dst) (hvp : value ≠ present)
    (regs : Fin r → Bool) (stk : Stacks (Fin s)) (htmp : stk tmp = []) :
    Run (copyProgram src dst tmp value present) (7 * (stk src).length + 5)
      regs stk (readRegs regs value present none) (copyStacks src dst stk) := by
  have h := halt_after_trace _ (copyProgram_trace src dst tmp value present
    hsd hst htd hvp regs stk htmp) 7 rfl rfl
  simpa [Run, copyProgram, copyResult, Nat.add_assoc] using h

end SubexponentialSAT.ListRegisterProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ProgramFrames
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Extensional frame rules for connecting finite programs on fixed ports. -/

namespace SubexponentialSAT.ProgramLinking

open BitProgram

/-- Identify an embedded configuration by its assigned ports and its frame.
This is a proof rule; the executable table uses the finite port maps directly. -/
theorem embedCfg_eq_of_ports {r s l R S L : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (label : Fin l → Fin L) (returnPc : Option (Fin L))
    (frame target : Cfg R S L) (source : Cfg r s l)
    (hr : Function.Injective register) (hs : Function.Injective stack)
    (hpc : relocatePc label returnPc source.pc = target.pc)
    (hreg : ∀ i, target.regs (register i) = source.regs i)
    (hregFrame : ∀ i, (¬ ∃ j, register j = i) → target.regs i = frame.regs i)
    (hstack : ∀ i, target.stacks (stack i) = source.stacks i)
    (hstackFrame : ∀ i, (¬ ∃ j, stack j = i) → target.stacks i = frame.stacks i) :
    embedCfg register stack label returnPc frame source = target := by
  have hregs : (embedCfg register stack label returnPc frame source).regs = target.regs := by
    funext i
    classical
    by_cases hi : ∃ j, register j = i
    · obtain ⟨j, rfl⟩ := hi
      exact (embedCfg_register register stack label returnPc frame source hr j).trans
        (hreg j).symm
    · exact (embedCfg_register_frame register stack label returnPc frame source i hi).trans
        (hregFrame i hi).symm
  have hstacks : (embedCfg register stack label returnPc frame source).stacks = target.stacks := by
    funext i
    classical
    by_cases hi : ∃ j, stack j = i
    · obtain ⟨j, rfl⟩ := hi
      exact (embedCfg_stack register stack label returnPc frame source hs j).trans
        (hstack j).symm
    · exact (embedCfg_stack_frame register stack label returnPc frame source i hi).trans
        (hstackFrame i hi).symm
  cases target
  cases he : embedCfg register stack label returnPc frame source
  simp_all [embedCfg]

end SubexponentialSAT.ProgramLinking

namespace SubexponentialSAT.StructuredCalls

/-- The corresponding data-only frame rule for structured subroutine calls. -/
theorem embedState_eq_of_ports {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame target : State R S) (source : State r s)
    (hr : Function.Injective register) (hs : Function.Injective stack)
    (hreg : ∀ i, target.regs (register i) = source.regs i)
    (hregFrame : ∀ i, (¬ ∃ j, register j = i) → target.regs i = frame.regs i)
    (hstack : ∀ i, target.stacks (stack i) = source.stacks i)
    (hstackFrame : ∀ i, (¬ ∃ j, stack j = i) → target.stacks i = frame.stacks i) :
    embedState register stack frame source = target := by
  have h := ProgramLinking.embedCfg_eq_of_ports register stack (id : Fin 1 → Fin 1) none
    (frame.withPC none) (target.withPC none) (source.withPC none) hr hs rfl
    hreg hregFrame hstack hstackFrame
  exact congrArg StructuredProgram.State.ofCfg h

end SubexponentialSAT.StructuredCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ArithmeticExpressionSupport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

namespace SubexponentialSAT.ArithmeticExpressionSupport

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

theorem clear_eval {S : ℕ} (port : Fin S) (d : Data S) :
    Eval (clearCmd port) (2 * (d.stacks port).length + 3) d
      ⟨readRegs d.regs 0 1 none, Function.update d.stacks port []⟩ := by
  apply Eval.call
  exact ListRegisterProgram.clear_run port (0 : Fin 8) 1 d.regs d.stacks

theorem pushWord_eval {S : ℕ} (dst : Fin S) (bits : List Bool) (d : Data S) :
    ∃ rf : Fin 8 → Bool, Eval (pushWord dst bits) (2 * bits.length) d
      ⟨rf, Function.update d.stacks dst (bits ++ d.stacks dst)⟩ := by
  induction bits generalizing d with
  | nil =>
      refine ⟨d.regs, ?_⟩
      have hs : Function.update d.stacks dst (d.stacks dst) = d.stacks :=
        Function.update_eq_self dst d.stacks
      simpa [pushWord, hs] using Eval.base (StructuredProgram.Eval.skip d)
  | cons b bs ih =>
      obtain ⟨rf, h⟩ := ih d
      let middle : Data S := ⟨rf, Function.update d.stacks dst (bs ++ d.stacks dst)⟩
      have hset := Eval.base (StructuredProgram.Eval.atom (.set (0 : Fin 8) b) middle)
      have hpush := Eval.base (StructuredProgram.Eval.atom (.push dst (0 : Fin 8))
        ((StructuredProgram.Atom.set 0 b).eval middle))
      refine ⟨Function.update rf 0 b, ?_⟩
      simpa [pushWord, atom, middle, StructuredProgram.Atom.eval,
        StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg,
        StructuredProgram.State.withPC, execInstr, Nat.mul_add, Nat.add_assoc] using
        Eval.seq h (Eval.seq hset hpush)

end SubexponentialSAT.ArithmeticExpressionSupport

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_CoreMaskProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Applying a runtime mask to an encoded clause

The mask and clause occupy separate Boolean stacks.  Selection consumes one
mask bit per literal, treating a missing bit as false and leaving excess mask
bits unread.  Payloads are copied as framed bit strings without interpreting
their contents.
-/

namespace SubexponentialSAT.CoreMaskProgram

open SubexponentialSAT.BitProgram
open SubexponentialSAT.StructuredProgram

theorem frame_eq_prefix (bits : List Bool) :
    Encoding.frame bits = framePrefix bits ++ [false] := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp [Encoding.frame_cons, framePrefix, ih]

theorem encode_eq_prefix (records : List (List Bool)) :
    Encoding.encodeList id records = recordPrefix records ++ [false] := by
  induction records with
  | nil => rfl
  | cons item rest ih => simp [Encoding.encodeList, recordPrefix, ih, List.append_assoc]

theorem selected_encoded_length_le (mask : List Bool) (records : List (List Bool)) :
    (Encoding.encodeList id (select mask records)).length ≤
      (Encoding.encodeList id records).length := by
  induction records generalizing mask with
  | nil => simp [select]
  | cons item rest ih =>
      simp only [select]
      split
      · simpa only [Encoding.length_encodeList_cons, id_eq] using
          Nat.add_le_add_left (ih mask.tail) (2 * item.length + 2)
      · exact (ih mask.tail).trans (by rw [Encoding.length_encodeList_cons]; omega)

theorem emitCost_le (keep : Bool) : emitCost keep ≤ 2 := by
  cases keep <;> decide

theorem popTag_eval (t p k d b : Bool) (source mask accum output : List Bool) :
    StructuredCalls.Eval popTag 1
      (state t p k d (b :: source) mask accum output)
      (state b true k d source mask accum output) := by
  apply StructuredCalls.Eval.base
  convert StructuredProgram.Eval.atom (.pop (0 : Fin 4) 0 1)
    (state t p k d (b :: source) mask accum output) using 1
  all_goals try with_reducible_and_instances rfl
  simp [Atom.eval, Atom.instr, State.ofCfg, execInstr, state, readRegs]

theorem popBit_eval (t p k d b : Bool) (source mask accum output : List Bool) :
    StructuredCalls.Eval popBit 1
      (state t p k d (b :: source) mask accum output)
      (state t true k b source mask accum output) := by
  apply StructuredCalls.Eval.base
  convert StructuredProgram.Eval.atom (.pop (0 : Fin 4) 3 1)
    (state t p k d (b :: source) mask accum output) using 1
  all_goals try with_reducible_and_instances rfl
  simp [Atom.eval, Atom.instr, State.ofCfg, execInstr, state, readRegs]

theorem popMask_eval (t p k d : Bool) (source mask accum output : List Bool) :
    StructuredCalls.Eval popMask 1 (state t p k d source mask accum output)
      (state t (!mask.isEmpty) (mask.headD false) d source mask.tail accum output) := by
  apply StructuredCalls.Eval.base
  convert StructuredProgram.Eval.atom (.pop (1 : Fin 4) 2 1)
    (state t p k d source mask accum output) using 1
  all_goals try with_reducible_and_instances rfl
  cases mask <;>
    simp [Atom.eval, Atom.instr, State.ofCfg, execInstr, state, readRegs]

theorem push_eval (r : Fin 4) (t p k d : Bool) (source mask accum output : List Bool) :
    StructuredCalls.Eval (atom (.push 2 r)) 1
      (state t p k d source mask accum output)
      (state t p k d source mask (regs t p k d r :: accum) output) := by
  apply StructuredCalls.Eval.base
  convert StructuredProgram.Eval.atom (.push (2 : Fin 4) r)
    (state t p k d source mask accum output) using 1
  all_goals try with_reducible_and_instances rfl
  simp [Atom.eval, Atom.instr, State.ofCfg, execInstr, state]

theorem emit_eval (r : Fin 4) (t p k d : Bool) (source mask accum output : List Bool) :
    StructuredCalls.Eval (emit r) (emitCost k)
      (state t p k d source mask accum output)
      (state t p k d source mask
        (if k then regs t p k d r :: accum else accum) output) := by
  cases k with
  | false =>
      exact StructuredCalls.Eval.ite_false rfl (.base (.skip _))
  | true =>
      exact StructuredCalls.Eval.ite_true rfl (push_eval r t p true d source mask accum output)

theorem pop_frame_eval (bits tail mask accum output : List Bool) (t p k d : Bool) :
    StructuredCalls.Eval popTag 1
      (state t p k d (Encoding.frame bits ++ tail) mask accum output)
      (frameReady bits tail mask accum output k d) := by
  cases bits with
  | nil => exact popTag_eval t p k d false tail mask accum output
  | cons b bs => exact popTag_eval t p k d true _ mask accum output

theorem frameLoop_eval (bits tail mask accum output : List Bool) (keep bit : Bool) :
    ∃ steps ≤ 7 * bits.length + 1, ∃ last : Bool,
      StructuredCalls.Eval frameLoop steps
        (frameReady bits tail mask accum output keep bit)
        (state false true keep last tail mask
          (if keep then (framePrefix bits).reverse ++ accum else accum) output) := by
  induction bits generalizing accum bit with
  | nil =>
      refine ⟨1, by simp, bit, ?_⟩
      have h : StructuredCalls.Eval frameLoop 1
          (state false true keep bit tail mask accum output)
          (state false true keep bit tail mask accum output) :=
        StructuredCalls.Eval.while_false rfl
      simpa [frameReady, framePrefix] using h
  | cons b bs ih =>
      let a₁ := if keep then true :: accum else accum
      let a₂ := if keep then b :: a₁ else a₁
      have h₁ := emit_eval 0 true true keep bit
        (b :: (Encoding.frame bs ++ tail)) mask accum output
      have h₂ := popBit_eval true true keep bit b
        (Encoding.frame bs ++ tail) mask a₁ output
      have h₃ := emit_eval 3 true true keep b
        (Encoding.frame bs ++ tail) mask a₁ output
      have h₄ := pop_frame_eval bs tail mask a₂ output true true keep b
      have hb : StructuredCalls.Eval frameBody
          (emitCost keep + (1 + (emitCost keep + 1)))
          (frameReady (b :: bs) tail mask accum output keep bit)
          (frameReady bs tail mask a₂ output keep b) :=
        .seq h₁ (.seq h₂ (.seq h₃ h₄))
      obtain ⟨n, hn, last, hi⟩ := ih a₂ b
      have hrun := StructuredCalls.Eval.while_true
        (test := (0 : Fin 4)) (body := frameBody) rfl hb hi
      refine ⟨(emitCost keep + (1 + (emitCost keep + 1))) + n + 1, ?_, last, ?_⟩
      · have he := emitCost_le keep
        simp only [List.length_cons]
        omega
      · convert hrun using 1
        · rfl
        · cases keep <;>
            simp [framePrefix, a₁, a₂, List.reverse_cons, List.append_assoc]

theorem scanFrame_eval (bits tail mask accum output : List Bool) (t p keep bit : Bool) :
    ∃ steps ≤ 7 * bits.length + 4, ∃ last : Bool,
      StructuredCalls.Eval scanFrame steps
        (state t p keep bit (Encoding.frame bits ++ tail) mask accum output)
        (state false true keep last tail mask
          (if keep then (Encoding.frame bits).reverse ++ accum else accum) output) := by
  obtain ⟨n, hn, last, hi⟩ := frameLoop_eval bits tail mask accum output keep bit
  have hp := pop_frame_eval bits tail mask accum output t p keep bit
  have he := emit_eval 0 false true keep last tail mask
    (if keep then (framePrefix bits).reverse ++ accum else accum) output
  have hrun := StructuredCalls.Eval.seq hp (StructuredCalls.Eval.seq hi he)
  refine ⟨1 + (n + emitCost keep), ?_, last, ?_⟩
  · have hc := emitCost_le keep
    omega
  · convert hrun using 1
    · rfl
    · cases keep <;>
        simp [frame_eq_prefix, List.reverse_append, regs]

theorem pop_record_eval (records : List (List Bool)) (suffix mask accum output : List Bool)
    (t p k d : Bool) :
    StructuredCalls.Eval popTag 1
      (state t p k d (Encoding.encodeList id records ++ suffix) mask accum output)
      (recordReady records suffix mask accum output k d) := by
  cases records with
  | nil => exact popTag_eval t p k d false suffix mask accum output
  | cons item rest =>
      simpa only [Encoding.encodeList, id_eq, List.cons_append, List.append_assoc,
        recordReady] using
        popTag_eval t p k d true
          (Encoding.frame item ++ (Encoding.encodeList id rest ++ suffix)) mask accum output

theorem recordLoop_eval (records : List (List Bool)) (suffix mask accum output : List Bool)
    (keep bit : Bool) :
    ∃ steps ≤ recordCost records, ∃ finalKeep finalBit : Bool,
      StructuredCalls.Eval recordLoop steps
        (recordReady records suffix mask accum output keep bit)
        (state false true finalKeep finalBit suffix (mask.drop records.length)
          ((recordPrefix (select mask records)).reverse ++ accum) output) := by
  induction records generalizing mask accum keep bit with
  | nil =>
      refine ⟨1, by simp [recordCost], keep, bit, ?_⟩
      have h : StructuredCalls.Eval recordLoop 1
          (state false true keep bit suffix mask accum output)
          (state false true keep bit suffix mask accum output) :=
        StructuredCalls.Eval.while_false rfl
      simpa [recordReady, recordPrefix, select] using h
  | cons item rest ih =>
      let chosen := mask.headD false
      let tail := Encoding.encodeList id rest ++ suffix
      let a₁ := if chosen then true :: accum else accum
      let a₂ := if chosen then (Encoding.frame item).reverse ++ a₁ else a₁
      have hm := popMask_eval true true keep bit
        (Encoding.frame item ++ tail) mask accum output
      have he := emit_eval 0 true (!mask.isEmpty) chosen bit
        (Encoding.frame item ++ tail) mask.tail accum output
      obtain ⟨f, hf, middleBit, hframe⟩ :=
        scanFrame_eval item tail mask.tail a₁ output true (!mask.isEmpty) chosen bit
      have hp := pop_record_eval rest suffix mask.tail a₂ output false true chosen middleBit
      have hb : StructuredCalls.Eval recordBody (1 + (emitCost chosen + (f + 1)))
          (recordReady (item :: rest) suffix mask accum output keep bit)
          (recordReady rest suffix mask.tail a₂ output chosen middleBit) :=
        .seq hm (.seq he (.seq hframe hp))
      obtain ⟨n, hn, finalKeep, finalBit, hi⟩ := ih mask.tail a₂ chosen middleBit
      have hrun := StructuredCalls.Eval.while_true
        (test := (0 : Fin 4)) (body := recordBody) rfl hb hi
      refine ⟨(1 + (emitCost chosen + (f + 1))) + n + 1, ?_,
        finalKeep, finalBit, ?_⟩
      · have hc := emitCost_le chosen
        simp only [recordCost, List.map_cons, List.sum_cons, List.length_cons] at *
        omega
      · convert hrun using 1
        · rfl
        · cases mask with
          | nil =>
              simp [select, chosen, a₁, a₂
                 ]
          | cons b mask =>
              cases b <;> simp [select, chosen, a₁, a₂, recordPrefix,
                List.reverse_cons, List.reverse_append, List.append_assoc]

theorem scanRecords_eval (records : List (List Bool))
    (suffix mask accum output : List Bool) (t p keep bit : Bool) :
    ∃ steps ≤ recordCost records + 1, ∃ finalKeep finalBit : Bool,
      StructuredCalls.Eval scanRecords steps
        (state t p keep bit (Encoding.encodeList id records ++ suffix) mask accum output)
        (state false true finalKeep finalBit suffix (mask.drop records.length)
          ((recordPrefix (select mask records)).reverse ++ accum) output) := by
  obtain ⟨n, hn, finalKeep, finalBit, hi⟩ :=
    recordLoop_eval records suffix mask accum output keep bit
  refine ⟨1 + n, by omega, finalKeep, finalBit, ?_⟩
  exact .seq (pop_record_eval records suffix mask accum output t p keep bit) hi

theorem reverseAccum_eval (keep bit : Bool) (suffix mask word : List Bool) :
    StructuredCalls.Eval reverseAccum (3 * word.length + 3)
      (state false true keep bit suffix mask word [])
      (state false false keep false suffix mask [] word.reverse) := by
  apply StructuredCalls.Eval.call
  have h := StackRoutines.transferProgram_trace (2 : Fin 4) 3 (3 : Fin 4) 1
    (by decide) (by decide) (regs false true keep bit) (stackData suffix mask word [])
  have hh := StackRoutines.halt_after_trace _ h 3 rfl rfl
  convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (simp [state, State.withPC, StackRoutines.transferResult, StackRoutines.transferStacks, readRegs])

theorem resetKeep_eval (keep : Bool) (suffix mask word : List Bool) :
    StructuredCalls.Eval resetKeep 1
      (state false false keep false suffix mask [] word)
      (state false false false false suffix mask [] word) := by
  apply StructuredCalls.Eval.base
  convert StructuredProgram.Eval.atom (.set (2 : Fin 4) false)
    (state false false keep false suffix mask [] word) using 1
  all_goals try with_reducible_and_instances rfl
  simp [Atom.eval, Atom.instr, State.ofCfg, execInstr, state]

theorem command_eval (records : List (List Bool)) (suffix mask : List Bool)
    (t p keep bit : Bool) :
    ∃ steps, steps + 1 ≤ runtimeBound records ∧
      StructuredCalls.Eval command steps
        (state t p keep bit (Encoding.encodeList id records ++ suffix) mask [] [])
        (state false false false false suffix (mask.drop records.length) []
          (Encoding.encodeList id (select mask records))) := by
  obtain ⟨n, hn, finalKeep, finalBit, hs⟩ :=
    scanRecords_eval records suffix mask [] [] t p keep bit
  let selected := Encoding.encodeList id (select mask records)
  have hword : false :: (recordPrefix (select mask records)).reverse = selected.reverse := by
    simp [selected, encode_eq_prefix, List.reverse_append]
  have hp := push_eval 0 false true finalKeep finalBit suffix (mask.drop records.length)
    (recordPrefix (select mask records)).reverse []
  have hr := reverseAccum_eval finalKeep finalBit suffix (mask.drop records.length) selected.reverse
  have hc := resetKeep_eval finalKeep suffix (mask.drop records.length) selected
  have hs' : StructuredCalls.Eval scanRecords n
      (state t p keep bit (Encoding.encodeList id records ++ suffix) mask [] [])
      (state false true finalKeep finalBit suffix (mask.drop records.length)
        (recordPrefix (select mask records)).reverse []) := by simpa using hs
  have hp' : StructuredCalls.Eval (atom (.push 2 0)) 1
      (state false true finalKeep finalBit suffix (mask.drop records.length)
        (recordPrefix (select mask records)).reverse [])
      (state false true finalKeep finalBit suffix (mask.drop records.length) selected.reverse []) := by
    simpa [regs, hword] using hp
  have hr' : StructuredCalls.Eval reverseAccum (3 * selected.length + 3)
      (state false true finalKeep finalBit suffix (mask.drop records.length) selected.reverse [])
      (state false false finalKeep false suffix (mask.drop records.length) [] selected) := by
    simpa using hr
  refine ⟨n + (1 + ((3 * selected.length + 3) + 1)), ?_,
    .seq hs' (.seq hp' (.seq hr' hc))⟩
  have he := ProgramEncoding.encodeRecords_length records
  have hselect := selected_encoded_length_le mask records
  change (Encoding.encodeList id records).length =
    2 * (records.map List.length).sum + 2 * records.length + 1 at he
  dsimp [recordCost] at hn
  dsimp [runtimeBound, selected]
  omega

theorem run_correct (records : List (List Bool)) (suffix mask : List Bool)
    (t p keep bit : Bool) :
    BitProgram.RunsIn program (runtimeBound records)
      ((state t p keep bit (Encoding.encodeList id records ++ suffix) mask [] []).withPC
        (some program.entry))
      ((state false false false false suffix (mask.drop records.length) []
        (Encoding.encodeList id (select mask records))).withPC none) := by
  obtain ⟨steps, hsteps, hrun⟩ := command_eval records suffix mask t p keep bit
  exact ⟨steps + 1, hsteps, StructuredCalls.compiled_halt_trace hrun 0 3⟩

theorem call_eval (records : List (List Bool)) (suffix mask : List Bool)
    (t p keep bit : Bool) :
    ∃ steps ≤ runtimeBound records,
      StructuredCalls.Eval (.call program) steps
        (state t p keep bit (Encoding.encodeList id records ++ suffix) mask [] [])
        (state false false false false suffix (mask.drop records.length) []
          (Encoding.encodeList id (select mask records))) := by
  obtain ⟨steps, hsteps, htrace⟩ := run_correct records suffix mask t p keep bit
  exact ⟨steps, hsteps, .call program htrace⟩

end SubexponentialSAT.CoreMaskProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_CounterPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryClogProgram.Floor.update_lengthStacks_one _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.dyadicWord_value _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Executable binary counters on Boolean stacks

The head of a stack is the least-significant bit.  Leading zeroes are allowed:
there is no hidden normalization precondition, and zero testing scans the bits.
The arithmetic functions below specify the results of finite instruction-table
programs; the machine execution theorems appear after the specifications.
-/

namespace SubexponentialSAT.CounterPrograms

/-- Compatibility with the arithmetic module's identical little-endian convention. -/
theorem value_eq_toNat (bs : List Bool) : value bs = BinaryArithmetic.toNat bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp [value, BinaryArithmetic.toNat, BinaryArithmetic.bitVal, ih]

theorem value_increment (bs : List Bool) : value (ripple true bs) = value bs + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp [ripple, value] at * <;> omega

theorem ripple_length_le (carry : Bool) (bs : List Bool) :
    (ripple carry bs).length ≤ bs.length + 1 := by
  induction bs with
  | nil => simp [ripple]
  | cons b bs ih =>
      simp only [ripple, List.length_cons]
      split_ifs <;> simp_all only [List.length_cons] <;> omega


open SubexponentialSAT.BitProgram

/-- Exact instruction count of the complete scratch-restoration loop. -/
theorem ripple_restore_trace (c b p z : Bool) (xs ys : List Bool) :
    Trace (rippleProgram c) (3 * ys.length + 2)
      (counterCfg 7 b p z xs ys)
      (counterCfg 10 false false z (ys.reverse ++ xs) []) := by
  induction ys generalizing b p xs with
  | nil =>
      simpa using SubexponentialSAT.Computation.Trace.cons (ripple_step7_nil c b p z xs)
        (SubexponentialSAT.Computation.Trace.cons (ripple_step8 c false false z xs [])
          (SubexponentialSAT.Computation.Trace.refl (counterCfg 10 false false z xs [])))
  | cons a ys ih =>
      have h := SubexponentialSAT.Computation.Trace.cons (ripple_step7_cons c b p z a xs ys)
        (SubexponentialSAT.Computation.Trace.cons (ripple_step8 c a true z xs ys)
          (SubexponentialSAT.Computation.Trace.cons (ripple_step9 c a true z xs ys) (ih a true (a :: xs))))
      convert h using 1
      all_goals try with_reducible_and_instances rfl
      simp [ List.reverse_cons, List.append_assoc]

/-- Complete program correctness, allowing arbitrary initial scratch contents.
The old scratch contents are restored to the front of the result in reverse. -/
theorem ripple_trace (c b p z : Bool) (xs ys : List Bool) :
    Trace (rippleProgram c) (rippleCost c xs + 3 * ys.length)
      (counterCfg 0 b p z xs ys)
      (counterCfg 10 false false z (ys.reverse ++ ripple c xs) []) := by
  induction xs generalizing b p ys with
  | nil =>
      have h := SubexponentialSAT.Computation.Trace.cons (ripple_step0_nil c b p z ys)
        (SubexponentialSAT.Computation.Trace.cons (ripple_step1 c false false z [] ys)
          (SubexponentialSAT.Computation.Trace.cons (ripple_step5 c false false z [] ys)
            (SubexponentialSAT.Computation.Trace.cons (ripple_step6 c c false z [] ys)
              (ripple_restore_trace c c false z [c] ys))))
      convert h using 1
      · simp [rippleCost ]
        omega
      · simp [ ripple]
  | cons a xs ih =>
      by_cases ha : a = c
      · subst a
        have h := SubexponentialSAT.Computation.Trace.cons (ripple_step0_cons c b p z c xs ys)
          (SubexponentialSAT.Computation.Trace.cons (ripple_step1 c c true z xs ys)
            (SubexponentialSAT.Computation.Trace.cons (by simp)
              (SubexponentialSAT.Computation.Trace.cons (ripple_step3 c c true z xs ys)
                (SubexponentialSAT.Computation.Trace.cons (ripple_step4 c (!c) true z xs ys)
                  (ih (!c) true ((!c) :: ys))))))
        convert h using 1 <;>
          simp [rippleCost, ripple, List.length_cons, List.reverse_cons, List.append_assoc]
        omega
      · have h := SubexponentialSAT.Computation.Trace.cons (ripple_step0_cons c b p z a xs ys)
          (SubexponentialSAT.Computation.Trace.cons (ripple_step1 c a true z xs ys)
            (SubexponentialSAT.Computation.Trace.cons (by simp [ha])
              (SubexponentialSAT.Computation.Trace.cons (ripple_step5 c a true z xs ys)
                (SubexponentialSAT.Computation.Trace.cons (ripple_step6 c c true z xs ys)
                  (ripple_restore_trace c c true z (c :: xs) ys)))))
        convert h using 1 <;> first | (with_reducible_and_instances rfl) | (simp [rippleCost, ripple, ha])
        omega

theorem rippleCost_le (c : Bool) (xs : List Bool) :
    rippleCost c xs ≤ 8 * xs.length + 7 := by
  induction xs with
  | nil => simp [rippleCost]
  | cons a xs ih =>
      simp only [rippleCost, List.length_cons]
      split_ifs <;> omega


/-! ## Deriving a binary counter from an input list -/

theorem length_increment_code (i : Fin 11) (hi : i ≠ 10) :
    lengthProgram.code (lengthLabel i) =
      ProgramLinking.relocateInstr id Fin.succ lengthLabel none ((rippleProgram true).code i) := by
  fin_cases i <;>
    simp_all [ lengthLabel, ProgramLinking.relocateInstr]

theorem extend_lengthStacks (data count scratch : List Bool) :
    Function.extend (Fin.succ : Fin 2 → Fin 3) (counterStacks count scratch)
      (lengthStacks data [] []) = lengthStacks data count scratch := by
  funext i
  fin_cases i
  · have hn : ¬ ∃ j : Fin 2, j.succ = (0 : Fin 3) := by simp
    change Function.extend (Fin.succ : Fin 2 → Fin 3) (counterStacks count scratch)
      (lengthStacks data [] []) 0 = data
    rw [Function.extend_apply' _ _ _ hn]
    rfl
  · exact (Fin.succ_injective 2).extend_apply _ _ 0
  · exact (Fin.succ_injective 2).extend_apply _ _ 1

@[simp] theorem embed_lengthCfg (q : Fin 11) (b p z : Bool) (data count scratch : List Bool) :
    ProgramLinking.embedCfg id Fin.succ lengthLabel none
      (lengthCfg 0 false false false data [] []) (counterCfg q b p z count scratch) =
        lengthCfg (lengthLabel q) b p z data count scratch := by
  simp [ProgramLinking.embedCfg, ProgramLinking.relocatePc, counterCfg, lengthCfg,
    extend_lengthStacks]

theorem length_increment_trace (b p : Bool) (data count : List Bool) :
    Trace lengthProgram (rippleCost true count)
      (lengthCfg 2 b p false data count [])
      (lengthCfg 12 false false false data (ripple true count) []) := by
  have h := ProgramLinking.relocate_trace_to_exit (rippleProgram true) lengthProgram
    id Fin.succ lengthLabel none (lengthCfg 0 false false false data [] [])
    Function.injective_id (Fin.succ_injective 2) 10 rfl length_increment_code
    (ripple_trace true b p false count []) rfl
  simpa [lengthLabel] using h

theorem length_iteration (b p a : Bool) (data count : List Bool) (B : ℕ)
    (hB : count.length ≤ B) :
    RunsIn lengthProgram (8 * B + 10)
      (lengthCfg 0 b p false (a :: data) count [])
      (lengthCfg 0 false false false data (ripple true count) []) := by
  have hprefix : Trace lengthProgram 2
      (lengthCfg 0 b p false (a :: data) count [])
      (lengthCfg 2 a true false data count []) :=
    .cons (length_step0_cons b p a data count)
      (.cons (length_step1 a true data count) (.refl _))
  have hsuffix : Trace lengthProgram 1
      (lengthCfg 12 false false false data (ripple true count) [])
      (lengthCfg 0 false false false data (ripple true count) []) :=
    .cons (length_step12 data (ripple true count)) (.refl _)
  refine ⟨2 + rippleCost true count + 1, ?_,
    (hprefix.trans (length_increment_trace a true data count)).trans hsuffix⟩
  have hcost := rippleCost_le true count
  omega

/-- General accumulating count: a pre-existing binary counter gains exactly
one for each consumed input bit. `B` is a proved width bound, not machine state. -/
theorem length_accumulate (data count : List Bool) (B : ℕ)
    (hB : count.length + data.length ≤ B) (b p : Bool) :
    ∃ output : List Bool,
      value output = value count + data.length ∧ output.length ≤ count.length + data.length ∧
      RunsIn lengthProgram (data.length * (8 * B + 10) + 2)
        (lengthCfg 0 b p false data count [])
        (lengthCfg 13 false false false [] output []) := by
  induction data generalizing count b p with
  | nil =>
      refine ⟨count, by simp, by simp, ?_⟩
      refine ⟨2, by simp, ?_⟩
      exact .cons (length_step0_nil b p count)
        (.cons (length_step1 false false [] count) (.refl _))
  | cons a data ih =>
      have hlen := ripple_length_le true count
      have hnext : (ripple true count).length + data.length ≤ B := by
        simp only [List.length_cons] at hB
        omega
      obtain ⟨output, hvalue, hsize, hrun⟩ :=
        ih (ripple true count) hnext false false
      have hcount : count.length ≤ B := by omega
      have hprefix := length_iteration b p a data count B hcount
      refine ⟨output, ?_, ?_, ?_⟩
      · rw [value_increment] at hvalue
        simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        omega
      · convert hprefix.trans hrun using 1
        all_goals try with_reducible_and_instances rfl
        simp only [List.length_cons]
        ring

theorem length_halt_step (output : List Bool) :
    step lengthProgram (lengthCfg 13 false false false [] output []) =
      some (terminal lengthProgram output) := by
  simp [step, lengthCfg, execInstr, terminal]
  constructor
  · funext i
    simp [counterRegs]
  · funext i
    fin_cases i <;> simp [lengthStacks]

/-- The utility accepted by callers whose current value/presence bits are dirty.
Only the accumulator bit must start false; both live data bits are overwritten. -/
theorem length_correct_from (b p : Bool) (data : List Bool) :
    ∃ output : List Bool, value output = data.length ∧ output.length ≤ data.length ∧
      RunsIn lengthProgram (data.length * (8 * data.length + 10) + 3)
        (lengthCfg 0 b p false data [] []) (terminal lengthProgram output) := by
  obtain ⟨output, hvalue, hsize, hrun⟩ :=
    length_accumulate data [] data.length (by simp) b p
  have hhalt : RunsIn lengthProgram 1
      (lengthCfg 13 false false false [] output []) (terminal lengthProgram output) :=
    ⟨1, le_rfl, .cons (length_halt_step output) (.refl _)⟩
  refine ⟨output, by simpa using hvalue, by simpa using hsize, ?_⟩
  convert hrun.trans hhalt using 1
  all_goals try with_reducible_and_instances rfl

end SubexponentialSAT.CounterPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_CounterForPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# A finite binary-counted callback loop

The loop bound lives on a little-endian Boolean stack.  Fixed finite subroutines
perform zero testing and decrement, and an arbitrary fixed command is the loop
body.  The body may overwrite every register.  All measured evaluations below
compile to traces of a finite instruction table; proof-level state embeddings
are never used as executable instructions.
-/

namespace SubexponentialSAT.CounterForPrograms

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredProgram SubexponentialSAT.CounterPrograms

variable {R S : ℕ}

@[simp] theorem install_register (p : Ports R S) (d : Data R S)
    (b present flag : Bool) (xs ys : List Bool) (i : Fin 3) :
    (install p d b present flag xs ys).regs (p.register i) =
      counterRegs b present flag i :=
  StructuredCalls.embedState_register _ _ _ _ p.register.injective i

@[simp] theorem install_counter (p : Ports R S) (d : Data R S)
    (b present flag : Bool) (xs ys : List Bool) :
    (install p d b present flag xs ys).stacks p.counter = xs :=
  StructuredCalls.embedState_stack _ _ _ _ (stackPorts p).injective 0

@[simp] theorem install_scratch (p : Ports R S) (d : Data R S)
    (b present flag : Bool) (xs ys : List Bool) :
    (install p d b present flag xs ys).stacks p.scratch = ys :=
  StructuredCalls.embedState_stack _ _ _ _ (stackPorts p).injective 1

@[simp] theorem testResult_flag (p : Ports R S) (d : Data R S) :
    (testResult p d).regs (p.register 2) = !(isZero (d.stacks p.counter)) := by
  simp only [testResult, Atom.eval, State.ofCfg, Atom.instr, execInstr, Function.update_self]
  simp [zeroResult]

@[simp] theorem decrementResult_counter (p : Ports R S) (d : Data R S) :
    (decrementResult p d).stacks p.counter = ripple false (d.stacks p.counter) :=
  install_counter p d _ _ _ _ _

@[simp] theorem decrementResult_scratch (p : Ports R S) (d : Data R S) :
    (decrementResult p d).stacks p.scratch = [] := install_scratch p d _ _ _ _ _

end SubexponentialSAT.CounterForPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ParserProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.embed_lengthCfg _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Fixed-control parsers for the canonical formula encoding

These programs operate on two Boolean stacks and two Boolean registers.
Stack 0 is input; stack 1 accumulates output. Register 0 holds the last data
bit and register 1 records whether the last pop succeeded. Thus register 1
is true on successful delimiter termination and false on malformed input.
All stated running times count actual `BitProgram.step` transitions.
-/

namespace SubexponentialSAT.ParserProgram

open SubexponentialSAT.BitProgram

theorem nat_pop (b v p : Bool) (input output : List Bool) :
    step natProgram (cfg (some 0) v p (b :: input) output) =
      some (cfg (some 1) b true input output) := by
  simp [step, cfg, execInstr, readRegs]

theorem nat_present (v : Bool) (input output : List Bool) :
    step natProgram (cfg (some 1) v true input output) =
      some (cfg (some 2) v true input output) := by
  simp [step, cfg, execInstr]

theorem nat_true (input output : List Bool) :
    step natProgram (cfg (some 2) true true input output) =
      some (cfg (some 3) true true input output) := by
  simp [step, cfg, execInstr]

theorem nat_push (input output : List Bool) :
    step natProgram (cfg (some 3) true true input output) =
      some (cfg (some 0) true true input (true :: output)) := by
  simp [step, cfg, execInstr]

theorem nat_false (input output : List Bool) :
    step natProgram (cfg (some 2) false true input output) =
      some (cfg (some 4) false true input output) := by
  simp [step, cfg, execInstr]

theorem nat_halt (v p : Bool) (input output : List Bool) :
    step natProgram (cfg (some 4) v p input output) =
      some (cfg none v p input output) := by
  simp [step, cfg, execInstr]

theorem nat_cycle (v p : Bool) (input output : List Bool) :
    Trace natProgram 4 (cfg (some 0) v p (true :: input) output)
      (cfg (some 0) true true input (true :: output)) :=
  .cons (nat_pop true v p input output)
    (.cons (nat_present true input output)
      (.cons (nat_true input output) (.cons (nat_push input output) (.refl _))))

theorem nat_finish (v p : Bool) (input output : List Bool) :
    Trace natProgram 4 (cfg (some 0) v p (false :: input) output)
      (cfg none false true input output) :=
  .cons (nat_pop false v p input output)
    (.cons (nat_present false input output)
      (.cons (nat_false input output) (.cons (nat_halt false true input output) (.refl _))))

/-- The count is data on stack 1, rather than an input-dependent control state. -/
theorem nat_trace (n : ℕ) (rest output : List Bool) (v p : Bool) :
    Trace natProgram (4 * n + 4)
      (cfg (some 0) v p (Encoding.encodeNat n ++ rest) output)
      (cfg none false true rest (List.replicate n true ++ output)) := by
  induction n generalizing output v p with
  | zero => simpa [Encoding.encodeNat] using nat_finish v p rest output
  | succ n ih =>
      have h := (nat_cycle v p (Encoding.encodeNat n ++ rest) output).trans
        (ih (true :: output) true true)
      have ht : 4 + (4 * n + 4) = 4 * (n + 1) + 4 := by omega
      have hin : Encoding.encodeNat (n + 1) ++ rest =
          true :: (Encoding.encodeNat n ++ rest) := by
        simp [Encoding.encodeNat, List.replicate_succ]
      simpa only [ht, hin, List.replicate_succ', List.append_assoc,
        List.singleton_append] using h

theorem frame_pop_tag (b v p : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 0) v p (b :: input) output) =
      some (cfg (some 1) b true input output) := by
  simp [step, cfg, execInstr, readRegs]

theorem frame_present_tag (v : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 1) v true input output) =
      some (cfg (some 2) v true input output) := by
  simp [step, cfg, execInstr]

theorem frame_true_tag (input output : List Bool) :
    step frameProgram (cfg (some 2) true true input output) =
      some (cfg (some 3) true true input output) := by
  simp [step, cfg, execInstr]

theorem frame_pop_data (b v p : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 3) v p (b :: input) output) =
      some (cfg (some 4) b true input output) := by
  simp [step, cfg, execInstr, readRegs]

theorem frame_present_data (v : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 4) v true input output) =
      some (cfg (some 5) v true input output) := by
  simp [step, cfg, execInstr]

theorem frame_push (b : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 5) b true input output) =
      some (cfg (some 0) b true input (b :: output)) := by
  simp [step, cfg, execInstr]

theorem frame_false_tag (input output : List Bool) :
    step frameProgram (cfg (some 2) false true input output) =
      some (cfg (some 6) false true input output) := by
  simp [step, cfg, execInstr]

theorem frame_halt (v p : Bool) (input output : List Bool) :
    step frameProgram (cfg (some 6) v p input output) =
      some (cfg none v p input output) := by
  simp [step, cfg, execInstr]

theorem frame_cycle (b v p : Bool) (input output : List Bool) :
    Trace frameProgram 6 (cfg (some 0) v p (true :: b :: input) output)
      (cfg (some 0) b true input (b :: output)) :=
  .cons (frame_pop_tag true v p (b :: input) output)
    (.cons (frame_present_tag true (b :: input) output)
      (.cons (frame_true_tag (b :: input) output)
        (.cons (frame_pop_data b true true input output)
          (.cons (frame_present_data b input output)
            (.cons (frame_push b input output) (.refl _))))))

theorem frame_finish (v p : Bool) (input output : List Bool) :
    Trace frameProgram 4 (cfg (some 0) v p (false :: input) output)
      (cfg none false true input output) :=
  .cons (frame_pop_tag false v p input output)
    (.cons (frame_present_tag false input output)
      (.cons (frame_false_tag input output)
        (.cons (frame_halt false true input output) (.refl _))))

/-- Exact measured execution of the actual parser, preserving the unused suffix. -/
theorem frame_trace (bits rest output : List Bool) (v p : Bool) :
    Trace frameProgram (6 * bits.length + 4)
      (cfg (some 0) v p (Encoding.frame bits ++ rest) output)
      (cfg none false true rest (bits.reverse ++ output)) := by
  induction bits generalizing output v p with
  | nil => simpa [Encoding.frame_nil] using frame_finish v p rest output
  | cons b bits ih =>
      have h := (frame_cycle b v p (Encoding.frame bits ++ rest) output).trans
        (ih (b :: output) b true)
      have ht : 6 + (6 * bits.length + 4) = 6 * (b :: bits).length + 4 := by
        simp only [List.length_cons]
        omega
      simpa only [ht, Encoding.frame_cons, List.cons_append, List.reverse_cons,
        List.append_assoc, List.singleton_append, List.nil_append] using h

/-! ## In-place removal of one escape frame -/

/-! The compiler turns the preceding actual instruction traces into actual
primitive tape executions. Each overhead below belongs to one fixed program. -/

end SubexponentialSAT.ParserProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.embed_lengthCfg _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Explicit costs for the executable clause loops

These routines return their result together with the number of charged events
in the displayed recursive execution. A recursive list-case inspection costs
one event; a literal equality test costs one further event. These are list-loop
and comparison units, **not** primitive bit-machine transitions. In particular,
`DecidableEq α` is an equality interface, not a unit-cost bit implementation.
No cost is attached to an arbitrary uninstrumented function.
-/

namespace SubexponentialSAT.ExecClauseCost

universe u v
variable {α : Type u} {β : Type v}

open SubexponentialSAT.BitProgram

theorem bitEquality_nil_nil (r : Fin 5 → Bool) :
    Trace bitEqualityProgram 7 (bitEqualityStart r [] [])
      (bitEqualityEnd (poppedRegs r none none) [] [] true) := by
  apply SubexponentialSAT.Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, bitEqualityProgram, execInstr,
    bitEqualityStart, bitEqualityEnd, poppedRegs, readRegs, bitStacks]
  funext i
  fin_cases i <;> simp [bitStacks]

theorem bitEquality_cons_nil (r : Fin 5 → Bool) (x : Bool) (xs : List Bool) :
    Trace bitEqualityProgram 6 (bitEqualityStart r (x :: xs) [])
      (bitEqualityEnd (poppedRegs r (some x) none) xs [] false) := by
  apply SubexponentialSAT.Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, bitEqualityProgram, execInstr,
    bitEqualityStart, bitEqualityEnd, poppedRegs, readRegs, bitStacks]
  funext i
  fin_cases i <;> simp [bitStacks]

theorem bitEquality_nil_cons (r : Fin 5 → Bool) (y : Bool) (ys : List Bool) :
    Trace bitEqualityProgram 6 (bitEqualityStart r [] (y :: ys))
      (bitEqualityEnd (poppedRegs r none (some y)) [] ys false) := by
  apply SubexponentialSAT.Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, bitEqualityProgram, execInstr,
    bitEqualityStart, bitEqualityEnd, poppedRegs, readRegs, bitStacks]
  funext i
  fin_cases i <;> simp [bitStacks]

theorem bitEquality_cons_eq (r : Fin 5 → Bool) (x : Bool) (xs ys : List Bool) :
    Trace bitEqualityProgram 7 (bitEqualityStart r (x :: xs) (x :: ys))
      (bitEqualityStart (Function.update (poppedRegs r (some x) (some x)) 4 false) xs ys) := by
  apply SubexponentialSAT.Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, bitEqualityProgram, execInstr,
    bitEqualityStart, poppedRegs, readRegs, bitStacks]
  funext i
  fin_cases i <;> simp [bitStacks]

theorem bitEquality_cons_ne (r : Fin 5 → Bool) (x y : Bool) (xs ys : List Bool)
    (h : x ≠ y) :
    Trace bitEqualityProgram 9 (bitEqualityStart r (x :: xs) (y :: ys))
      (bitEqualityEnd (poppedRegs r (some x) (some y)) xs ys false) := by
  have hxor : (x ^^ y) = true := by cases x <;> cases y <;> simp_all
  apply SubexponentialSAT.Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, bitEqualityProgram, execInstr,
    bitEqualityStart, bitEqualityEnd, poppedRegs, readRegs, bitStacks, hxor]
  funext i
  fin_cases i <;> simp [bitStacks]


/-- A genuine instruction trace. Comparison destroys the inspected prefixes;
it may leave residual tails on an early mismatch. -/
theorem bitEquality_runs (r : Fin 5 → Bool) (xs ys : List Bool) :
    ∃ n ≤ 9 * (xs.length + 1), ∃ c : Cfg 5 2 10,
      Trace bitEqualityProgram n (bitEqualityStart r xs ys) c ∧
      c.pc = none ∧ c.regs 4 = decide (xs = ys) := by
  induction xs generalizing r ys with
  | nil =>
    cases ys with
    | nil =>
      refine ⟨7, by simp, bitEqualityEnd (poppedRegs r none none) [] [] true,
        bitEquality_nil_nil r, rfl, ?_⟩
      simp [bitEqualityEnd]
    | cons y ys =>
      refine ⟨6, by simp, bitEqualityEnd (poppedRegs r none (some y)) [] ys false,
        bitEquality_nil_cons r y ys, rfl, ?_⟩
      simp [bitEqualityEnd]
  | cons x xs ih =>
    cases ys with
    | nil =>
      refine ⟨6, by simp; omega,
        bitEqualityEnd (poppedRegs r (some x) none) xs [] false,
        bitEquality_cons_nil r x xs, rfl, ?_⟩
      simp [bitEqualityEnd]
    | cons y ys =>
      by_cases hxy : x = y
      · subst y
        obtain ⟨n, hn, c, hc, hpc, hout⟩ :=
          ih (Function.update (poppedRegs r (some x) (some x)) 4 false) ys
        refine ⟨7 + n, ?_, c, (bitEquality_cons_eq r x xs ys).trans hc, hpc, ?_⟩
        · simp only [List.length_cons]
          omega
        · simpa using hout
      · refine ⟨9, by simp,
          bitEqualityEnd (poppedRegs r (some x) (some y)) xs ys false,
          bitEquality_cons_ne r x y xs ys hxy, rfl, ?_⟩
        simp [bitEqualityEnd, hxy]

theorem bitEquality_runsIn (r : Fin 5 → Bool) (xs ys : List Bool) :
    ∃ c : Cfg 5 2 10,
      RunsIn bitEqualityProgram (9 * (xs.length + 1)) (bitEqualityStart r xs ys) c ∧
      c.pc = none ∧ c.regs 4 = decide (xs = ys) := by
  obtain ⟨n, hn, c, hc, hpc, hout⟩ := bitEquality_runs r xs ys
  exact ⟨c, ⟨n, hn, hc⟩, hpc, hout⟩


theorem bitEquality_step_length_le {c c' : Cfg 5 2 10}
    (h : step bitEqualityProgram c = some c') (i : Fin 2) :
    (c'.stacks i).length ≤ (c.stacks i).length := by
  cases hpc : c.pc with
  | none => simp [step, hpc] at h
  | some q =>
    have he : execInstr (bitEqualityProgram.code q) c = c' := by
      simpa [step, hpc] using h
    subst c'
    fin_cases q <;> simp [ execInstr]
    all_goals
      simp only [Function.update_apply]
      split <;> simp_all [List.length_tail]

theorem bitEquality_trace_length_le {c c' : Cfg 5 2 10} {n : ℕ}
    (h : Trace bitEqualityProgram n c c') (i : Fin 2) :
    (c'.stacks i).length ≤ (c.stacks i).length := by
  induction h with
  | refl => exact le_rfl
  | cons hs ht ih => exact ih.trans (bitEquality_step_length_le hs i)

/-- The additional size postcondition permits the caller to charge cleanup. -/
theorem bitEquality_runsIn_bounded (r : Fin 5 → Bool) (xs ys : List Bool) :
    ∃ c : Cfg 5 2 10,
      RunsIn bitEqualityProgram (9 * (xs.length + 1)) (bitEqualityStart r xs ys) c ∧
      c.pc = none ∧ c.regs 4 = decide (xs = ys) ∧
      (c.stacks 0).length ≤ xs.length ∧ (c.stacks 1).length ≤ ys.length := by
  obtain ⟨c, ⟨n, hn, ht⟩, hpc, hout⟩ := bitEquality_runsIn r xs ys
  refine ⟨c, ⟨n, hn, ht⟩, hpc, hout, ?_, ?_⟩
  · simpa [bitEqualityStart, bitStacks] using bitEquality_trace_length_le ht 0
  · simpa [bitEqualityStart, bitStacks] using bitEquality_trace_length_le ht 1


end SubexponentialSAT.ExecClauseCost

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseCost39Lift
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.embed_lengthCfg _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms
namespace SubexponentialSAT.ExecClauseCost
open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

theorem membershipEqReg_injective : Function.Injective membershipEqReg := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : Fin 7 => x.val) h

theorem membershipEqStack_injective : Function.Injective membershipEqStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [membershipEqStack]

private theorem embed_restricted {r s R S : ℕ}
    (reg : Fin r → Fin R) (stk : Fin s → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk)
    (frame : State R S) :
    embedState reg stk frame ⟨frame.regs ∘ reg, frame.stacks ∘ stk⟩ = frame := by
  cases frame with
  | mk regs stkValues =>
    unfold embedState
    congr 1
    · funext i
      by_cases h : ∃ j, reg j = i
      · obtain ⟨j, rfl⟩ := h
        exact hr.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h
    · funext i
      by_cases h : ∃ j, stk j = i
      · obtain ⟨j, rfl⟩ := h
        exact hs.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

/-- The actual comparator call framed in the membership routine's fixed ports.
Unassigned data is preserved, and the inspected stacks retain bounded tails. -/
theorem membershipEq_eval (d : State 7 5) :
    ∃ n ≤ 9 * ((d.stacks 1).length + 1), ∃ e : State 7 5,
      Eval (.call membershipEqProgram) n d e ∧
      e.regs 4 = decide (d.stacks 1 = d.stacks 3) ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 2 = d.stacks 2 ∧ e.stacks 4 = d.stacks 4 ∧
      (e.stacks 1).length ≤ (d.stacks 1).length ∧
      (e.stacks 3).length ≤ (d.stacks 3).length ∧
      e.regs 5 = d.regs 5 ∧ e.regs 6 = d.regs 6 := by
  let a : State 5 2 := ⟨d.regs ∘ membershipEqReg, d.stacks ∘ membershipEqStack⟩
  obtain ⟨c, ⟨n, hn, ht⟩, hpc, hout, hleft, hright⟩ :=
    bitEquality_runsIn_bounded (d.regs ∘ membershipEqReg) (d.stacks 1) (d.stacks 3)
  have ha : a.withPC (some bitEqualityProgram.entry) =
      bitEqualityStart (d.regs ∘ membershipEqReg) (d.stacks 1) (d.stacks 3) := by
    unfold a SubexponentialSAT.StructuredProgram.State.withPC bitEqualityStart bitEqualityProgram
    congr 1
    funext i
    fin_cases i <;> rfl
  have hc : (SubexponentialSAT.StructuredProgram.State.ofCfg c).withPC (none : Option (Fin 10)) = c := by
    cases c
    simp_all [SubexponentialSAT.StructuredProgram.State.ofCfg, SubexponentialSAT.StructuredProgram.State.withPC]
  have htrace : Trace bitEqualityProgram n (a.withPC (some bitEqualityProgram.entry))
      ((SubexponentialSAT.StructuredProgram.State.ofCfg c).withPC none) := by
    rw [ha, hc]
    exact ht
  have heval := eval_call_lifted bitEqualityProgram membershipEqReg membershipEqStack d
    membershipEqReg_injective membershipEqStack_injective htrace
  have hstart : embedState membershipEqReg membershipEqStack d a = d :=
    embed_restricted _ _ membershipEqReg_injective membershipEqStack_injective d
  rw [hstart] at heval
  let e := embedState membershipEqReg membershipEqStack d (SubexponentialSAT.StructuredProgram.State.ofCfg c)
  refine ⟨n, hn, e, heval, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change e.regs (membershipEqReg 4) = _
    rw [embedState_register _ _ _ _ membershipEqReg_injective]
    exact hout
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · change (e.stacks (membershipEqStack 0)).length ≤ _
    rw [embedState_stack _ _ _ _ membershipEqStack_injective]
    exact hleft
  · change (e.stacks (membershipEqStack 1)).length ≤ _
    rw [embedState_stack _ _ _ _ membershipEqStack_injective]
    exact hright
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)

end SubexponentialSAT.ExecClauseCost

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_RecordPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.embed_lengthCfg _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Filter.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! A reusable actual iterator over the project's framed-record representation.
The callback is a fixed structured program, whose executions are measured in the
same semantics as the parser and iterator. It is never an atomic semantic oracle.
-/

namespace SubexponentialSAT.RecordPrograms

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

theorem state_eq_self {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f : Bool) (src out : List Bool)
    (ht : base.regs p.tag = v) (hp : base.regs p.present = pr)
    (hf : base.regs p.found = f) (hs : base.stacks p.source = src)
    (ho : base.stacks p.payload = out) : state p base v pr f src out = base := by
  cases base with
  | mk regs stk =>
      simp only at ht hp hf hs ho
      simp only [state]
      congr 1
      · funext i
        by_cases hit : i = p.tag <;> by_cases hip : i = p.present <;>
          by_cases hif : i = p.found <;> subst_vars <;>
          simp_all []
      · funext i
        by_cases his : i = p.source <;> by_cases hio : i = p.payload <;>
          subst_vars <;> simp_all []

theorem registerMap_injective {r s : ℕ} (p : Ports r s) : Function.Injective (registerMap p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [registerMap, p.tag_ne_present, Ne.symm p.tag_ne_present]

theorem stackMap_injective {r s : ℕ} (p : Ports r s) : Function.Injective (stackMap p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [stackMap, p.source_ne_payload, Ne.symm p.source_ne_payload]

private theorem extend_pair {α β : Type} [DecidableEq α] (x y : α) (hxy : x ≠ y)
    (a b : β) (base : α → β) :
    Function.extend (ParserProgram.pair x y) (ParserProgram.pair a b) base =
      Function.update (Function.update base x a) y b := by
  classical
  have hinj : Function.Injective (ParserProgram.pair x y) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [ParserProgram.pair, Ne.symm hxy]
  funext z
  by_cases hx : z = x
  · subst z
    have h := hinj.extend_apply (ParserProgram.pair a b) base (0 : Fin 2)
    simpa [ParserProgram.pair, hxy] using h
  · by_cases hy : z = y
    · subst z
      have h := hinj.extend_apply (ParserProgram.pair a b) base (1 : Fin 2)
      simpa [ParserProgram.pair] using h
    · have hout : ¬ ∃ i, ParserProgram.pair x y i = z := by
        rintro ⟨i, hi⟩
        fin_cases i <;> simp [ParserProgram.pair] at hi <;> subst z <;> contradiction
      rw [Function.extend_apply' _ _ _ hout]
      simp [hx, hy]

theorem embed_parserState {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f v' pr' : Bool) (src out src' out' : List Bool) :
    embedState (registerMap p) (stackMap p) (state p base v pr f src out)
      (parserState v' pr' src' out') = state p base v' pr' f src' out' := by
  unfold embedState parserState
  change StructuredProgram.State.mk
    (Function.extend (ParserProgram.pair p.tag p.present) (ParserProgram.pair v' pr') _)
    (Function.extend (ParserProgram.pair p.source p.payload) (ParserProgram.pair src' out') _) = _
  rw [extend_pair _ _ p.tag_ne_present, extend_pair _ _ p.source_ne_payload]
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    by_cases ht : i = p.tag <;> by_cases hp : i = p.present <;> by_cases hf : i = p.found <;>
      simp_all [state, Function.update_apply, p.found_ne_tag, p.found_ne_present,
        p.tag_ne_present]
  · funext i
    by_cases hs : i = p.source <;> by_cases hp : i = p.payload <;>
      simp_all [state, Function.update_apply]

/-- The callback receives the reversed payload, with every auxiliary port framed. -/
theorem reader_eval {r s : ℕ} (p : Ports r s) (base : State r s)
    (bits tail out : List Bool) (v pr f : Bool) :
    Eval (reader p) (6 * bits.length + 4)
      (state p base v pr f (Encoding.frame bits ++ tail) out)
      (state p base false true f tail (bits.reverse ++ out)) := by
  have h := eval_call_lifted ParserProgram.frameProgram (registerMap p) (stackMap p)
    (state p base v pr f (Encoding.frame bits ++ tail) out)
    (registerMap_injective p) (stackMap_injective p)
    (a := parserState v pr (Encoding.frame bits ++ tail) out)
    (b := parserState false true tail (bits.reverse ++ out))
    (ParserProgram.frame_trace bits tail out v pr)
  simpa only [embed_parserState, reader] using h

theorem set_found_eval {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f f' : Bool) (src out : List Bool) :
    Eval (atom (.set p.found f')) 1 (state p base v pr f src out)
      (state p base v pr f' src out) := by
  have h : (StructuredProgram.Atom.set p.found f').eval (state p base v pr f src out) =
      state p base v pr f' src out := by
    simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr, state]
  rw [← h]
  exact .base (.atom _ _)

theorem set_tag_eval {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f v' : Bool) (src out : List Bool) :
    Eval (atom (.set p.tag v')) 1 (state p base v pr f src out)
      (state p base v' pr f src out) := by
  have h : (StructuredProgram.Atom.set p.tag v').eval (state p base v pr f src out) =
      state p base v' pr f src out := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases ht : i = p.tag <;> by_cases hp : i = p.present <;> by_cases hf : i = p.found <;>
        simp_all [ StructuredProgram.Atom.instr, execInstr,
          state, p.found_ne_tag, p.tag_ne_present,
          Ne.symm p.tag_ne_present]
    · rfl
  rw [← h]
  exact .base (.atom _ _)

theorem pop_eval {r s : ℕ} (p : Ports r s) (base : State r s)
    (v pr f b : Bool) (src out : List Bool) :
    Eval (atom (.pop p.source p.tag p.present)) 1 (state p base v pr f (b :: src) out)
      (state p base b true f src out) := by
  have h : (StructuredProgram.Atom.pop p.source p.tag p.present).eval
      (state p base v pr f (b :: src) out) = state p base b true f src out := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases ht : i = p.tag <;> by_cases hp : i = p.present <;> by_cases hf : i = p.found <;>
        simp_all [ StructuredProgram.Atom.instr, execInstr,
          readRegs, state, p.found_ne_tag, p.found_ne_present,
          p.tag_ne_present, p.source_ne_payload]
    · funext i
      by_cases hs : i = p.source <;> by_cases hp : i = p.payload <;>
        simp_all [ StructuredProgram.Atom.instr, execInstr,
          state, p.source_ne_payload, Ne.symm p.source_ne_payload]
  rw [← h]
  exact .base (.atom _ _)

theorem pop_list_eval {r s : ℕ} (p : Ports r s) (base : State r s)
    (records : List (List Bool)) (suffix : List Bool) (v pr : Bool) :
    Eval (atom (.pop p.source p.tag p.present)) 1
      (state p base v pr false (Encoding.encodeList id records ++ suffix) [])
      (afterTag p base records suffix) := by
  cases records with
  | nil => simpa [Encoding.encodeList, afterTag] using pop_eval p base v pr false false suffix []
  | cons bits rest =>
      simpa [Encoding.encodeList, afterTag, List.append_assoc] using
        pop_eval p base v pr false true
          (Encoding.frame bits ++ (Encoding.encodeList id rest ++ suffix)) []

/-- Measured loop execution, including the final failed loop guard. -/
theorem loop_run {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (contract : CallbackContract p callback test cost invariant)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (valid : invariant base) :
    ∃ (n : ℕ) (next : State r s), n ≤ 1 + budget cost records ∧ invariant next ∧
      Eval (loop p callback) n (afterTag p base records suffix)
        (state p next false true (records.any test) (unread test records suffix) []) := by
  induction records generalizing base with
  | nil =>
      refine ⟨1, base, by simp [budget], valid, ?_⟩
      apply Eval.while_false
      simp [afterTag]
  | cons bits rest ih =>
      let tail := Encoding.encodeList id rest ++ suffix
      obtain ⟨n, middle, hn, hmiddle, hcallback⟩ := contract bits tail base valid
      have hreader : Eval (reader p) (6 * bits.length + 4)
          (afterTag p base (bits :: rest) suffix)
          (state p base false true false tail bits.reverse) := by
        simpa [afterTag, tail] using reader_eval p base bits tail [] true true false
      have hguard : (afterTag p base (bits :: rest) suffix).regs p.tag = true := by
        simp [afterTag]
      cases ht : test bits with
      | true =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (state p middle false true true tail []) := by
            rw [ht]
            apply Eval.ite_true (by simp)
            exact set_tag_eval p middle false true true false tail []
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          have hfinish : Eval (loop p callback) 1
              (state p middle false true true tail [])
              (state p middle false true true tail []) :=
            Eval.while_false (by simp)
          have hrun := Eval.while_true hguard hbody hfinish
          refine ⟨(6 * bits.length + 4 + (n + 2)) + 1 + 1, middle, ?_, hmiddle, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht, tail] using hrun
      | false =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (afterTag p middle rest suffix) := by
            rw [ht]
            apply Eval.ite_false (by simp)
            exact pop_list_eval p middle rest suffix false true
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          obtain ⟨m, next, hm, hnext, hrest⟩ := ih middle hmiddle
          have hrun := Eval.while_true hguard hbody hrest
          refine ⟨(6 * bits.length + 4 + (n + 2)) + m + 1, next, ?_, hnext, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht] using hrun

/-- One fixed iterator handles all record counts and payload lengths. The
bound sums genuine callback executions and parser/guard instructions. -/
theorem iterate_run {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (contract : CallbackContract p callback test cost invariant)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (valid : invariant base) (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 3 + budget cost records ∧ invariant next ∧
      Eval (iterate p callback) n
        (state p base v pr f (Encoding.encodeList id records ++ suffix) [])
        (state p next false true (records.any test) (unread test records suffix) []) := by
  obtain ⟨n, next, hn, hnext, hloop⟩ := loop_run p callback test cost invariant contract
    records suffix base valid
  refine ⟨1 + (1 + n), next, by omega, hnext, ?_⟩
  exact Eval.seq (set_found_eval p base v pr f false _ [])
    (Eval.seq (pop_list_eval p base records suffix v pr) hloop)

theorem budget_le_linear (cost : List Bool → ℕ) (records : List (List Bool))
    (a b : ℕ) (h : ∀ bits ∈ records, cost bits ≤ a * bits.length + b) :
    budget cost records ≤ (a + 6) * (records.map List.length).sum + (b + 7) * records.length := by
  induction records with
  | nil => simp [budget]
  | cons bits rest ih =>
      have hh := h bits (by simp)
      have ht := ih (fun item hi => h item (by simp [hi]))
      simp only [budget, List.map_cons, List.sum_cons, List.length_cons]
      nlinarith

/-- Linear callbacks give a polynomial bound in the actual serialized input,
with all payload bits and record delimiters included. -/
theorem program_budget_le_input (cost : List Bool → ℕ) (records : List (List Bool))
    (a b : ℕ) (h : ∀ bits ∈ records, cost bits ≤ a * bits.length + b) :
    4 + budget cost records ≤
      (a + b + 17) * ((ProgramEncoding.encodeRecords records).length + 1) := by
  have hb := budget_le_linear cost records a b h
  rw [ProgramEncoding.encodeRecords_length]
  let k := a + b + 17
  have hs : (a + 6) * (records.map List.length).sum ≤ k * (records.map List.length).sum :=
    Nat.mul_le_mul_right _ (by dsimp [k]; omega)
  have hr : (b + 7) * records.length ≤ k * records.length :=
    Nat.mul_le_mul_right _ (by dsimp [k]; omega)
  have hfour : 4 ≤ k * 2 := by dsimp [k]; omega
  calc
    4 + budget cost records ≤ k * 2 +
        (k * (records.map List.length).sum + k * records.length) :=
      Nat.add_le_add hfour (hb.trans (Nat.add_le_add hs hr))
    _ = k * ((records.map List.length).sum + records.length + 2) := by ring
    _ ≤ k * (2 * (records.map List.length).sum + 2 * records.length + 1 + 1) :=
      Nat.mul_le_mul_left _ (by omega)

theorem loop_run_with_on {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop) (validPayload : List Bool → Prop)
    (contract : CallbackContractWithOn p callback test cost invariant effect validPayload)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (validRecords : ∀ bits ∈ records, validPayload bits) (valid : invariant base) :
    ∃ (n : ℕ) (next : State r s), n ≤ 1 + budget cost records ∧ invariant next ∧
      Visits test effect records base next ∧
      Eval (loop p callback) n (afterTag p base records suffix)
        (state p next false true (records.any test) (unread test records suffix) []) := by
  induction records generalizing base with
  | nil =>
      refine ⟨1, base, by simp [budget], valid, Visits.nil _, ?_⟩
      apply Eval.while_false
      simp [afterTag]
  | cons bits rest ih =>
      let tail := Encoding.encodeList id rest ++ suffix
      obtain ⟨n, middle, hn, hmiddle, heffect, hcallback⟩ :=
        contract bits tail base (validRecords bits (by simp)) valid
      have hreader : Eval (reader p) (6 * bits.length + 4)
          (afterTag p base (bits :: rest) suffix)
          (state p base false true false tail bits.reverse) := by
        simpa [afterTag, tail] using reader_eval p base bits tail [] true true false
      have hguard : (afterTag p base (bits :: rest) suffix).regs p.tag = true := by
        simp [afterTag]
      cases ht : test bits with
      | true =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (state p middle false true true tail []) := by
            rw [ht]
            apply Eval.ite_true (by simp)
            exact set_tag_eval p middle false true true false tail []
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          have hfinish : Eval (loop p callback) 1
              (state p middle false true true tail [])
              (state p middle false true true tail []) := Eval.while_false (by simp)
          have hrun := Eval.while_true hguard hbody hfinish
          refine ⟨(6 * bits.length + 4 + (n + 2)) + 1 + 1, middle, ?_, hmiddle,
            Visits.hit ht heffect, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht, tail] using hrun
      | false =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (afterTag p middle rest suffix) := by
            rw [ht]
            apply Eval.ite_false (by simp)
            exact pop_list_eval p middle rest suffix false true
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          obtain ⟨m, next, hm, hnext, hhistory, hrest⟩ :=
            ih middle (fun item hi => validRecords item (by simp [hi])) hmiddle
          have hrun := Eval.while_true hguard hbody hrest
          refine ⟨(6 * bits.length + 4 + (n + 2)) + m + 1, next, ?_, hnext,
            Visits.miss ht heffect hhistory, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht] using hrun

theorem iterate_run_with_on {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop) (validPayload : List Bool → Prop)
    (contract : CallbackContractWithOn p callback test cost invariant effect validPayload)
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (validRecords : ∀ bits ∈ records, validPayload bits) (valid : invariant base)
    (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 3 + budget cost records ∧ invariant next ∧
      Visits test effect records base next ∧
      Eval (iterate p callback) n
        (state p base v pr f (Encoding.encodeList id records ++ suffix) [])
        (state p next false true (records.any test) (unread test records suffix) []) := by
  obtain ⟨n, next, hn, hnext, hhistory, hloop⟩ :=
    loop_run_with_on p callback test cost invariant effect validPayload contract
      records suffix base validRecords valid
  refine ⟨1 + (1 + n), next, by omega, hnext, hhistory, ?_⟩
  exact Eval.seq (set_found_eval p base v pr f false _ [])
    (Eval.seq (pop_list_eval p base records suffix v pr) hloop)

end SubexponentialSAT.RecordPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFMembership
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.embed_lengthCfg _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Encoded CNF membership building blocks

Fixed ports: source 0, reversed current payload 1, preserved reversed query 2,
query copy 3, and temporary stack 4. Register 4 is the answer; registers 5 and
6 are the outer-list tag and presence flag. Registers 0--3 are work bits.
-/

namespace SubexponentialSAT.ExecCNFMembership

open SubexponentialSAT.BitProgram
open SubexponentialSAT.StructuredCalls

theorem copyQuery_eval (d : Data) (htmp : d.stacks 4 = []) :
    Eval copyQuery (7 * (d.stacks 2).length + 5) d (copied d) := by
  have h := StackRoutines.copyProgram_trace (r := 7) (s := 5)
    2 3 4 0 1 (by decide) (by decide) (by decide) (by decide) d.regs d.stacks htmp
  have hh : step copyQueryProgram
      (StackRoutines.copyResult 7 2 3 0 1 d.regs d.stacks) =
      some ((copied d).withPC none) := by
    simp [step, StackRoutines.copyResult,
      copied, StructuredProgram.State.withPC, execInstr]
  apply Eval.call
  change Computation.Trace (step copyQueryProgram) (7 * (d.stacks 2).length + 5)
    (d.withPC (some 0)) ((copied d).withPC none)
  exact h.trans (.cons hh (.refl _))

theorem clear_eval (port : Fin 5) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d (cleared port d) := by
  have h := StackRoutines.clearProgram_trace (r := 7) (s := 5) port 0 1 d.regs d.stacks
  have hh : step (clearProgram port)
      (StackRoutines.clearResult 2 port 0 1 d.regs d.stacks) =
      some ((cleared port d).withPC none) := by
    simp [step, StackRoutines.clearResult,
      cleared, StructuredProgram.State.withPC, execInstr]
  apply Eval.call
  change Computation.Trace (step (clearProgram port)) (2 * (d.stacks port).length + 3)
    (d.withPC (some 0)) ((cleared port d).withPC none)
  exact h.trans (.cons hh (.refl _))

/-- Actual call traces, not a semantic equality instruction, implement the
callback. The preserved query and source suffix make another iteration safe. -/
theorem callback_eval (d : Data) (hcopy : d.stacks 3 = []) (htmp : d.stacks 4 = []) :
    ∃ n ≤ 20 * ((d.stacks 1).length + (d.stacks 2).length + 1), ∃ e : Data,
      Eval callback n d e ∧
      e.regs 4 = decide (d.stacks 1 = d.stacks 2) ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = [] ∧ e.stacks 2 = d.stacks 2 ∧
      e.stacks 3 = [] ∧ e.stacks 4 = [] ∧
      e.regs 5 = d.regs 5 ∧ e.regs 6 = d.regs 6 := by
  obtain ⟨n, hn, e, heval, hanswer, hsource, hquery, htemp, hleft, hright, htag, hpresent⟩ :=
    SubexponentialSAT.ExecClauseCost.membershipEq_eval (copied d)
  simp only [copied_stack_zero, copied_stack_one, copied_stack_two, copied_stack_three,
    copied_stack_four, copied_reg_five, copied_reg_six, hcopy, List.append_nil]
      at hn hanswer hsource hquery htemp hleft hright htag hpresent
  let result := cleared 3 (cleared 1 e)
  let steps := (7 * (d.stacks 2).length + 5) +
    (n + ((2 * (e.stacks 1).length + 3) + (2 * (e.stacks 3).length + 3)))
  refine ⟨steps, ?_, result, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [steps]
    omega
  · apply Eval.seq (copyQuery_eval d htmp)
    apply Eval.seq heval
    apply Eval.seq (clear_eval 1 e)
    simpa [result, cleared, StackRoutines.clearStacks] using clear_eval 3 (cleared 1 e)
  · simpa [result] using hanswer
  · simpa [result, cleared, StackRoutines.clearStacks] using hsource
  · simp [result, cleared, StackRoutines.clearStacks]
  · simpa [result, cleared, StackRoutines.clearStacks] using hquery
  · simp [result]
  · simpa [result, cleared, StackRoutines.clearStacks, htmp] using htemp
  · simpa [result] using htag
  · simpa [result] using hpresent


theorem callback_contract (query : List Bool) :
    RecordPrograms.CallbackContract ports callback (fun bits => decide (bits = query))
      (perRecordCost query) (invariant query) := by
  intro bits tail base hbase
  rcases hbase with ⟨hquery, hcopy, htmp⟩
  let d := RecordPrograms.state ports base false true false tail bits.reverse
  have hd0 : d.stacks 0 = tail := by simp [d, RecordPrograms.state ]
  have hd1 : d.stacks 1 = bits.reverse := by simp [d, RecordPrograms.state ]
  have hd2 : d.stacks 2 = query.reverse := by simp [d, RecordPrograms.state, hquery]
  have hd3 : d.stacks 3 = [] := by simp [d, RecordPrograms.state, hcopy]
  have hd4 : d.stacks 4 = [] := by simp [d, RecordPrograms.state, htmp]
  have hd5 : d.regs 5 = false := by simp [d, RecordPrograms.state ]
  have hd6 : d.regs 6 = true := by simp [d, RecordPrograms.state ]
  obtain ⟨n, hn, e, he, ha, hs, hp, hq, hc, ht, hv, hpr⟩ := callback_eval d hd3 hd4
  have heq : e.regs 4 = decide (bits = query) := by simpa [hd1, hd2] using ha
  have es : e.stacks 0 = tail := hs.trans hd0
  have ev : e.regs 5 = false := hv.trans hd5
  have epr : e.regs 6 = true := hpr.trans hd6
  have eState : RecordPrograms.state ports e false true (decide (bits = query)) tail [] = e :=
    RecordPrograms.state_eq_self ports e _ _ _ _ _ ev epr heq es hp
  refine ⟨n, e, ?_, ⟨hq.trans hd2, hc, ht⟩, ?_⟩
  · simpa [perRecordCost, hd1, hd2] using hn
  · rw [eState]
    exact he

/-- Coarse polynomial bound for the iterator's complete per-record budget. -/
theorem budget_le (query : List Bool) (records : List (List Bool)) :
    3 + RecordPrograms.budget (perRecordCost query) records ≤
      (20 * query.length + 30) * (Encoding.encodeList id records).length := by
  induction records with
  | nil => simp [RecordPrograms.budget, Encoding.encodeList]
  | cons bits rest ih =>
    have hstep : 6 * bits.length + perRecordCost query bits + 7 ≤
        (20 * query.length + 30) * (2 * bits.length + 2) := by
      simp only [perRecordCost, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
    simp only [RecordPrograms.budget, Encoding.length_encodeList_cons, id_eq]
    calc
      3 + (6 * bits.length + perRecordCost query bits + 7 +
          RecordPrograms.budget (perRecordCost query) rest)
          = (6 * bits.length + perRecordCost query bits + 7) +
              (3 + RecordPrograms.budget (perRecordCost query) rest) := by omega
      _ ≤ (20 * query.length + 30) * (2 * bits.length + 2) +
          (20 * query.length + 30) * (Encoding.encodeList id rest).length :=
        Nat.add_le_add hstep ih
      _ = (20 * query.length + 30) *
          (2 * bits.length + 2 + (Encoding.encodeList id rest).length) := by
        simp [Nat.mul_add, Nat.add_assoc]


theorem any_eq_membership (query : List Bool) (records : List (List Bool)) :
    records.any (fun bits => decide (bits = query)) = decide (query ∈ records) := by
  induction records with
  | nil => simp
  | cons bits rest ih =>
      rw [List.any_cons, ih]
      simp [eq_comm]

theorem emit_eval (base : Data) (answer : Bool) (source : List Bool) :
    Eval (RecordPrograms.atom (.push 1 4)) 1
      (RecordPrograms.state ports base false true answer source [])
      (RecordPrograms.state ports base false true answer source [answer]) := by
  have h : (StructuredProgram.Atom.push (r := 7) (s := 5) 1 4).eval
      (RecordPrograms.state ports base false true answer source []) =
      RecordPrograms.state ports base false true answer source [answer] := by
    simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr,
      RecordPrograms.state ]
  rw [← h]
  exact .base (.atom _ _)

theorem membership_eval (query : List Bool) (records : List (List Bool))
    (suffix : List Bool) (base : Data) (valid : invariant query base) (v pr f : Bool) :
    ∃ (n : ℕ) (next : Data), n ≤ 4 + RecordPrograms.budget (perRecordCost query) records ∧
      invariant query next ∧
      Eval membership n
        (RecordPrograms.state ports base v pr f (Encoding.encodeList id records ++ suffix) [])
        (RecordPrograms.state ports next false true (decide (query ∈ records))
          (RecordPrograms.unread (fun bits => decide (bits = query)) records suffix)
          [decide (query ∈ records)]) := by
  obtain ⟨n, next, hn, hnext, he⟩ := RecordPrograms.iterate_run ports callback
    (fun bits => decide (bits = query)) (perRecordCost query) (invariant query)
    (callback_contract query) records suffix base valid v pr f
  rw [any_eq_membership] at he
  exact ⟨n + 1, next, by omega, hnext, Eval.seq he (emit_eval _ _ _)⟩

theorem membership_runsIn (query : List Bool) (records : List (List Bool))
    (suffix : List Bool) (base : Data) (valid : invariant query base) (v pr f : Bool) :
    ∃ next : Data, invariant query next ∧
      RunsIn membershipProgram
        ((20 * query.length + 30) * (Encoding.encodeList id records).length + 2)
        ((RecordPrograms.state ports base v pr f
          (Encoding.encodeList id records ++ suffix) []).withPC (some membershipProgram.entry))
        ((RecordPrograms.state ports next false true (decide (query ∈ records))
          (RecordPrograms.unread (fun bits => decide (bits = query)) records suffix)
          [decide (query ∈ records)]).withPC none) := by
  obtain ⟨n, next, hn, hnext, he⟩ := membership_eval query records suffix base valid v pr f
  refine ⟨next, hnext, n + 1, ?_, compiled_halt_trace he 0 1⟩
  have hbudget := budget_le query records
  omega


end SubexponentialSAT.ExecCNFMembership

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecCNFSubset
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.embed_lengthCfg _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Filter.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual encoded clause subset testing

The fixed program uses ten Boolean registers and eight Boolean stacks. The
source clause is scanned destructively on stack 0. Stack 2 preserves the entire
encoded target clause. All comparisons use the proved encoded membership
program, after a real preserving copy of the target.
-/
namespace SubexponentialSAT.ExecCNFSubset
open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

theorem copyTarget_eval (d : Data) (htmp : d.stacks 7 = []) :
    Eval copyTarget (7 * (d.stacks 2).length + 5) d (copied d) := by
  have h := StackRoutines.copyProgram_trace (r := 10) (s := 8)
    2 3 7 0 1 (by decide) (by decide) (by decide) (by decide) d.regs d.stacks htmp
  have hh : step copyTargetProgram
      (StackRoutines.copyResult 7 2 3 0 1 d.regs d.stacks) =
      some ((copied d).withPC none) := by
    simp [step, StackRoutines.copyResult, StructuredProgram.State.withPC, execInstr]
  apply Eval.call
  simpa [copyTargetProgram, copied, StructuredProgram.State.withPC, Nat.add_assoc] using
    h.trans (.cons hh (.refl _))

theorem clear_eval (port : Fin 8) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d (cleared port d) := by
  have h := StackRoutines.clearProgram_trace (r := 10) (s := 8) port 0 1 d.regs d.stacks
  have hh : step (clearProgram port)
      (StackRoutines.clearResult 2 port 0 1 d.regs d.stacks) =
      some ((cleared port d).withPC none) := by
    simp [step, StackRoutines.clearResult, StructuredProgram.State.withPC, execInstr]
  apply Eval.call
  simpa [clearProgram, cleared, StructuredProgram.State.withPC, Nat.add_assoc] using
    h.trans (.cons hh (.refl _))

theorem memberReg_injective : Function.Injective memberReg := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun i : Fin 10 => i.val) h

theorem memberStack_injective : Function.Injective memberStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [memberStack]

private theorem embed_restricted {r s R S : ℕ}
    (reg : Fin r → Fin R) (stk : Fin s → Fin S)
    (hr : Function.Injective reg) (hs : Function.Injective stk)
    (frame : State R S) :
    embedState reg stk frame ⟨frame.regs ∘ reg, frame.stacks ∘ stk⟩ = frame := by
  cases frame with
  | mk regs stkValues =>
    unfold embedState
    congr 1
    · funext i
      by_cases h : ∃ j, reg j = i
      · obtain ⟨j, rfl⟩ := h
        exact hr.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h
    · funext i
      by_cases h : ∃ j, stk j = i
      · obtain ⟨j, rfl⟩ := h
        exact hs.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

theorem unread_length_le (test : List Bool → Bool) (records : List (List Bool)) :
    (RecordPrograms.unread test records []).length ≤ (Encoding.encodeList id records).length := by
  induction records with
  | nil => simp [RecordPrograms.unread, Encoding.encodeList]
  | cons x xs ih =>
    cases h : test x <;>
      simp [RecordPrograms.unread, h, Encoding.length_encodeList_cons] ; omega

/-- The real membership program lifted into the subset caller. Only its assigned
ports change; its output bit and residual sizes are explicit. -/
theorem memberCall_eval (query : List Bool) (records : List (List Bool)) (d : Data)
    (hsrc : d.stacks 3 = Encoding.encodeList id records)
    (hquery : d.stacks 1 = query.reverse) (hout : d.stacks 4 = [])
    (hcopy : d.stacks 5 = []) (htmp : d.stacks 6 = []) :
    ∃ n ≤ (20 * query.length + 30) * (Encoding.encodeList id records).length + 2,
      ∃ e : Data, Eval memberCall n d e ∧
      e.regs 4 = decide (query ∈ records) ∧
      (e.stacks 3).length ≤ (Encoding.encodeList id records).length ∧
      e.stacks 4 = [decide (query ∈ records)] ∧ e.stacks 1 = query.reverse ∧
      e.stacks 5 = [] ∧ e.stacks 6 = [] ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 2 = d.stacks 2 ∧ e.stacks 7 = d.stacks 7 ∧
      e.regs 7 = d.regs 7 ∧ e.regs 8 = d.regs 8 ∧ e.regs 9 = d.regs 9 := by
  let a : State 7 5 := ⟨d.regs ∘ memberReg, d.stacks ∘ memberStack⟩
  have hvalid : ExecCNFMembership.invariant query a := by
    exact ⟨hquery, hcopy, htmp⟩
  have hstart : RecordPrograms.state ExecCNFMembership.ports a
      (a.regs 5) (a.regs 6) (a.regs 4) (Encoding.encodeList id records ++ []) [] = a := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · simpa [a, memberStack] using hsrc
    · exact hout
  obtain ⟨next, hnext, n, hn, ht⟩ := ExecCNFMembership.membership_runsIn
    query records [] a hvalid (a.regs 5) (a.regs 6) (a.regs 4)
  rw [hstart] at ht
  let b := RecordPrograms.state ExecCNFMembership.ports next false true
    (decide (query ∈ records)) (RecordPrograms.unread (fun bits => decide (bits = query)) records [])
    [decide (query ∈ records)]
  have heval := eval_call_lifted ExecCNFMembership.membershipProgram memberReg memberStack d
    memberReg_injective memberStack_injective ht
  have hea : embedState memberReg memberStack d a = d :=
    embed_restricted _ _ memberReg_injective memberStack_injective d
  rw [hea] at heval
  let e := embedState memberReg memberStack d b
  have hstack (i : Fin 5) : e.stacks (memberStack i) = b.stacks i :=
    embedState_stack _ _ _ _ memberStack_injective i
  have hreg (i : Fin 7) : e.regs (memberReg i) = b.regs i :=
    embedState_register _ _ _ _ memberReg_injective i
  refine ⟨n, hn, e, heval, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change e.regs (memberReg 4) = _
    rw [hreg]
    simp [b, RecordPrograms.state ]
  · change (e.stacks (memberStack 0)).length ≤ _
    rw [hstack]
    simpa [b, RecordPrograms.state, ExecCNFMembership.ports] using
      unread_length_le (fun bits => decide (bits = query)) records
  · change e.stacks (memberStack 1) = _
    rw [hstack]
    simp [b, RecordPrograms.state ]
  · change e.stacks (memberStack 2) = _
    rw [hstack]
    simpa [b, RecordPrograms.state, ExecCNFMembership.ports] using hnext.1
  · change e.stacks (memberStack 3) = _
    rw [hstack]
    simpa [b, RecordPrograms.state, ExecCNFMembership.ports] using hnext.2.1
  · change e.stacks (memberStack 4) = _
    rw [hstack]
    simpa [b, RecordPrograms.state, ExecCNFMembership.ports] using hnext.2.2
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_stack_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)

theorem mark_eval (d : Data) :
    Eval (RecordPrograms.atom (.bnot 9 4)) 1 d (mark d) := by
  have h : (StructuredProgram.Atom.bnot (r := 10) (s := 8) 9 4).eval d = mark d := by
    rfl
  rw [← h]
  exact .base (.atom _ _)

theorem callback_eval (query : List Bool) (records : List (List Bool)) (d : Data)
    (hquery : d.stacks 1 = query.reverse) (valid : invariant records d) :
    ∃ n ≤ perRecordCost records query, ∃ e : Data,
      Eval callback n d e ∧ invariant records e ∧
      e.regs 9 = !decide (query ∈ records) ∧
      e.stacks 0 = d.stacks 0 ∧ e.stacks 1 = [] ∧
      e.regs 7 = d.regs 7 ∧ e.regs 8 = d.regs 8 := by
  rcases valid with ⟨htarget, hsource, hout, hcopy, htemp, hcopyTemp⟩
  have hsrc : (copied d).stacks 3 = Encoding.encodeList id records := by
    simp [ StackRoutines.copyStacks, htarget, hsource]
  have hq : (copied d).stacks 1 = query.reverse := by
    simpa [copied, StackRoutines.copyStacks] using hquery
  have ho : (copied d).stacks 4 = [] := by
    simpa [copied, StackRoutines.copyStacks] using hout
  have hc : (copied d).stacks 5 = [] := by
    simpa [copied, StackRoutines.copyStacks] using hcopy
  have ht : (copied d).stacks 6 = [] := by
    simpa [copied, StackRoutines.copyStacks] using htemp
  obtain ⟨n, hn, e, he, ha, hs, hp, hq, hc, ht, hzero, htwo, hseven, hr7, hr8, hr9⟩ :=
    memberCall_eval query records (copied d) hsrc hq ho hc ht
  let result := cleared 1 (cleared 4 (cleared 3 (mark e)))
  let steps := (7 * (d.stacks 2).length + 5) +
    (n + (1 + ((2 * (e.stacks 3).length + 3) +
      ((2 * (e.stacks 4).length + 3) + (2 * (e.stacks 1).length + 3)))))
  refine ⟨steps, ?_, result, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [steps, perRecordCost]
    rw [htarget, hp, hq]
    simp only [List.length_cons, List.length_nil, List.length_reverse]
    nlinarith
  · apply Eval.seq (copyTarget_eval d hcopyTemp)
    apply Eval.seq he
    apply Eval.seq (mark_eval e)
    apply Eval.seq (clear_eval 3 (mark e))
    apply Eval.seq (clear_eval 4 (cleared 3 (mark e)))
    simpa [result, cleared, StackRoutines.clearStacks, mark] using
      clear_eval 1 (cleared 4 (cleared 3 (mark e)))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [result, cleared, StackRoutines.clearStacks, mark, copied,
        StackRoutines.copyStacks, htarget] using htwo
    · simp [result, StackRoutines.clearStacks ]
    · simp [result, StackRoutines.clearStacks ]
    · simpa [result, cleared, StackRoutines.clearStacks, mark] using hc
    · simpa [result, cleared, StackRoutines.clearStacks, mark] using ht
    · simpa [result, cleared, StackRoutines.clearStacks, mark, copied,
        StackRoutines.copyStacks, hcopyTemp] using hseven
  · simp [result, readRegs, ha]
  · simpa [result, cleared, StackRoutines.clearStacks, mark, copied,
      StackRoutines.copyStacks] using hzero
  · simp [result, StackRoutines.clearStacks]
  · simpa [result, cleared, readRegs, mark, copied] using hr7
  · simpa [result, cleared, readRegs, mark, copied] using hr8

theorem callback_contract (records : List (List Bool)) :
    RecordPrograms.CallbackContract ports callback (fun bits => !decide (bits ∈ records))
      (perRecordCost records) (invariant records) := by
  intro bits tail base hbase
  let d := RecordPrograms.state ports base false true false tail bits.reverse
  have hd0 : d.stacks 0 = tail := by simp [d, RecordPrograms.state, ports]
  have hd1 : d.stacks 1 = bits.reverse := by simp [d, RecordPrograms.state, ports]
  have hd7 : d.regs 7 = false := by simp [d, RecordPrograms.state, ports]
  have hd8 : d.regs 8 = true := by simp [d, RecordPrograms.state, ports]
  have hv : invariant records d := by
    simpa [invariant, d, RecordPrograms.state, ports] using hbase
  obtain ⟨n, hn, e, he, hv, ha, hs, hp, h7, h8⟩ := callback_eval bits records d hd1 hv
  have eState : RecordPrograms.state ports e false true (!decide (bits ∈ records)) tail [] = e :=
    RecordPrograms.state_eq_self ports e _ _ _ _ _ (h7.trans hd7) (h8.trans hd8)
      ha (hs.trans hd0) hp
  refine ⟨n, e, hn, hv, ?_⟩
  rw [eState]
  exact he

theorem contains_eq_decide (bits : List Bool) (records : List (List Bool)) :
    ExecCNF.contains bits records = decide (bits ∈ records) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem not_any_missing (source target : List (List Bool)) :
    (!(source.any (fun bits => !decide (bits ∈ target)))) = ExecCNF.subset source target := by
  induction source with
  | nil => rfl
  | cons bits rest ih =>
    simp only [List.any_cons, Bool.not_or, Bool.not_not, ExecCNF.subset,
      contains_eq_decide, ih]

theorem finish_eval (base : Data) (missing : Bool) (source : List Bool) :
    Eval finish 2 (RecordPrograms.state ports base false true missing source [])
      (RecordPrograms.state ports base false true (!missing) source [!missing]) := by
  have h1 : (StructuredProgram.Atom.bnot (r := 10) (s := 8) 9 9).eval
      (RecordPrograms.state ports base false true missing source []) =
      RecordPrograms.state ports base false true (!missing) source [] := by
    simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr,
      RecordPrograms.state, ports]
  have h2 : (StructuredProgram.Atom.push (r := 10) (s := 8) 1 9).eval
      (RecordPrograms.state ports base false true (!missing) source []) =
      RecordPrograms.state ports base false true (!missing) source [!missing] := by
    simp [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr, StructuredProgram.State.ofCfg, execInstr,
      RecordPrograms.state, ports]
  have he1 : Eval (RecordPrograms.atom (.bnot 9 9)) 1
      (RecordPrograms.state ports base false true missing source [])
      (RecordPrograms.state ports base false true (!missing) source []) := by
    rw [← h1]
    exact .base (.atom _ _)
  have he2 : Eval (RecordPrograms.atom (.push 1 9)) 1
      (RecordPrograms.state ports base false true (!missing) source [])
      (RecordPrograms.state ports base false true (!missing) source [!missing]) := by
    rw [← h2]
    exact .base (.atom _ _)
  exact Eval.seq he1 he2

theorem subset_eval (source target : List (List Bool)) (suffix : List Bool)
    (base : Data) (valid : invariant target base) (v pr f : Bool) :
    ∃ (n : ℕ) (next : Data),
      n ≤ 5 + RecordPrograms.budget (perRecordCost target) source ∧
      invariant target next ∧
      Eval subset n
        (RecordPrograms.state ports base v pr f (Encoding.encodeList id source ++ suffix) [])
        (RecordPrograms.state ports next false true (ExecCNF.subset source target)
          (RecordPrograms.unread (fun bits => !decide (bits ∈ target)) source suffix)
          [ExecCNF.subset source target]) := by
  obtain ⟨n, next, hn, hnext, he⟩ := RecordPrograms.iterate_run ports callback
    (fun bits => !decide (bits ∈ target)) (perRecordCost target) (invariant target)
    (callback_contract target) source suffix base valid v pr f
  have hf := finish_eval next (source.any (fun bits => !decide (bits ∈ target)))
    (RecordPrograms.unread (fun bits => !decide (bits ∈ target)) source suffix)
  rw [not_any_missing] at hf
  exact ⟨n + 2, next, by omega, hnext, Eval.seq he hf⟩

/-- The bound accounts for every parsed bit, target copy, membership scan,
cleanup instruction, and loop test in the fixed subset program. -/
theorem budget_le (source target : List (List Bool)) :
    3 + RecordPrograms.budget (perRecordCost target) source ≤
      64 * ((Encoding.encodeList id target).length + 1) *
        (Encoding.encodeList id source).length := by
  induction source with
  | nil => simp only [RecordPrograms.budget, Encoding.encodeList, List.length_cons,
      List.length_nil, Nat.zero_add, Nat.add_zero, Nat.mul_one]; omega
  | cons bits rest ih =>
    have hstep : 6 * bits.length + perRecordCost target bits + 7 ≤
        64 * ((Encoding.encodeList id target).length + 1) * (2 * bits.length + 2) := by
      dsimp [perRecordCost]
      nlinarith
    simp only [RecordPrograms.budget, Encoding.length_encodeList_cons, id_eq]
    calc
      3 + (6 * bits.length + perRecordCost target bits + 7 +
          RecordPrograms.budget (perRecordCost target) rest)
          = (6 * bits.length + perRecordCost target bits + 7) +
              (3 + RecordPrograms.budget (perRecordCost target) rest) := by omega
      _ ≤ 64 * ((Encoding.encodeList id target).length + 1) * (2 * bits.length + 2) +
          64 * ((Encoding.encodeList id target).length + 1) *
            (Encoding.encodeList id rest).length := Nat.add_le_add hstep ih
      _ = _ := by ring

theorem subset_runsIn (source target : List (List Bool)) (suffix : List Bool)
    (base : Data) (valid : invariant target base) (v pr f : Bool) :
    ∃ next : Data, invariant target next ∧
      RunsIn subsetProgram
        (64 * ((Encoding.encodeList id target).length + 1) *
          (Encoding.encodeList id source).length + 3)
        ((RecordPrograms.state ports base v pr f
          (Encoding.encodeList id source ++ suffix) []).withPC (some subsetProgram.entry))
        ((RecordPrograms.state ports next false true (ExecCNF.subset source target)
          (RecordPrograms.unread (fun bits => !decide (bits ∈ target)) source suffix)
          [ExecCNF.subset source target]).withPC none) := by
  obtain ⟨n, next, hn, hnext, he⟩ := subset_eval source target suffix base valid v pr f
  refine ⟨next, hnext, n + 1, ?_, compiled_halt_trace he 0 1⟩
  have hb := budget_le source target
  omega

theorem subset_call (source target : List (List Bool)) (d : Data)
    (hsource : d.stacks 0 = Encoding.encodeList id source) (hout : d.stacks 1 = [])
    (valid : invariant target d) :
    ∃ n ≤ 64 * ((Encoding.encodeList id target).length + 1) *
        (Encoding.encodeList id source).length + 3, ∃ e : Data,
      Eval (.call subsetProgram) n d e ∧ invariant target e ∧
      e.regs 9 = ExecCNF.subset source target ∧
      e.stacks 1 = [ExecCNF.subset source target] ∧
      (e.stacks 0).length ≤ (Encoding.encodeList id source).length := by
  obtain ⟨next, hnxt, n, hn, ht⟩ := subset_runsIn source target [] d valid
    (d.regs 7) (d.regs 8) (d.regs 9)
  have hs : RecordPrograms.state ports d (d.regs 7) (d.regs 8) (d.regs 9)
      (Encoding.encodeList id source ++ []) [] = d := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · simpa [ports] using hsource
    · exact hout
  rw [hs] at ht
  refine ⟨n, hn, _, Eval.call subsetProgram ht, ?_, ?_, ?_, ?_⟩
  · simpa [invariant, RecordPrograms.state, ports] using hnxt
  · simp [RecordPrograms.state, ports]
  · simp [RecordPrograms.state, ports]
  · simpa [RecordPrograms.state, ports] using
      unread_length_le (fun bits => !decide (bits ∈ target)) source

end SubexponentialSAT.ExecCNFSubset

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ExecClauseRelationsProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.embed_lengthCfg _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Preserving encoded clause relations

Two invocations of the concrete subset tester compute equivalence and strict
inclusion. The original encoded clauses occupy stacks 8 and 9 throughout;
stacks 0 through 7 are empty workspace at both boundaries. Registers 10 and
11 return equivalence and strict inclusion, respectively.
-/

namespace SubexponentialSAT.ExecClauseRelationsProgram

open BitProgram StructuredCalls

theorem regPort_injective : Function.Injective regPort := Fin.castAdd_injective 10 2
theorem stackPort_injective : Function.Injective stackPort := Fin.castAdd_injective 8 2

private theorem embed_restrict (d : Data) :
    embedState regPort stackPort d (restrict d) = d := by
  cases d with
  | mk regs stk =>
    unfold embedState restrict
    congr 1
    · funext i
      by_cases h : ∃ j, regPort j = i
      · obtain ⟨j, rfl⟩ := h
        exact regPort_injective.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h
    · funext i
      by_cases h : ∃ j, stackPort j = i
      · obtain ⟨j, rfl⟩ := h
        exact stackPort_injective.extend_apply _ _ _
      · exact Function.extend_apply' _ _ _ h

/-- The subset routine has an actual trace. Its lifted call preserves the two
original clauses and the caller's two saved Boolean flags. -/
theorem subset_eval (source target : List (List Bool)) (d : Data)
    (hs : d.stacks 0 = Encoding.encodeList id source) (ho : d.stacks 1 = [])
    (hv : ExecCNFSubset.invariant target (restrict d)) :
    ∃ n ≤ 64 * ((Encoding.encodeList id target).length + 1) *
        (Encoding.encodeList id source).length + 3, ∃ e : Data,
      Eval (.call subsetProgram) n d e ∧
      ExecCNFSubset.invariant target (restrict e) ∧
      e.regs 9 = ExecCNF.subset source target ∧
      e.stacks 1 = [ExecCNF.subset source target] ∧
      (e.stacks 0).length ≤ (Encoding.encodeList id source).length ∧
      (∀ i : Fin 2, e.stacks (original i) = d.stacks (original i)) ∧
      e.regs 10 = d.regs 10 ∧ e.regs 11 = d.regs 11 := by
  obtain ⟨n, hn, b, he, hb, hr, hout, hlen⟩ :=
    ExecCNFSubset.subset_call source target (restrict d) hs ho hv
  have ht : Trace ExecCNFSubset.subsetProgram n
      ((restrict d).withPC (some ExecCNFSubset.subsetProgram.entry)) (b.withPC none) := by
    cases he with
    | call _ h => exact h
  have heval := eval_call_lifted ExecCNFSubset.subsetProgram regPort stackPort d
    regPort_injective stackPort_injective ht
  rw [embed_restrict] at heval
  let e := embedState regPort stackPort d b
  have hstack (i : Fin 8) : e.stacks (stackPort i) = b.stacks i :=
    embedState_stack _ _ _ _ stackPort_injective i
  have hreg (i : Fin 10) : e.regs (regPort i) = b.regs i :=
    embedState_register _ _ _ _ regPort_injective i
  have hre : restrict e = b := by
    cases b
    unfold restrict
    congr 1
    · funext i; exact hreg i
    · funext i; exact hstack i
  refine ⟨n, hn, e, heval, hre.symm ▸ hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hreg 9).trans hr
  · exact (hstack 1).trans hout
  · exact (congrArg List.length (hstack 0)).trans_le hlen
  · intro i
    apply embedState_stack_frame
    fin_cases i <;> decide
  · exact embedState_register_frame _ _ _ _ _ (by decide)
  · exact embedState_register_frame _ _ _ _ _ (by decide)

theorem copy_eval (src dst : Fin 10) (d : Data)
    (hsd : src ≠ dst) (hst : src ≠ 7) (htd : (7 : Fin 10) ≠ dst)
    (htmp : d.stacks 7 = []) :
    Eval (copy src dst) (7 * (d.stacks src).length + 5) d (copied src dst d) := by
  have h := StackRoutines.copyProgram_trace src dst 7 (0 : Fin 12) 1
    hsd hst htd (by decide) d.regs d.stacks htmp
  have hh := StackRoutines.halt_after_trace _ h 7 rfl rfl
  apply Eval.call
  simpa [copied, StackRoutines.copyResult, StructuredProgram.State.withPC,
    StackRoutines.copyProgram, Nat.add_assoc] using hh

theorem clear_eval (port : Fin 10) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d (cleared port d) := by
  have h := StackRoutines.clearProgram_trace port (0 : Fin 12) 1 d.regs d.stacks
  have hh := StackRoutines.halt_after_trace _ h 2 rfl rfl
  apply Eval.call
  simpa [cleared, StackRoutines.clearResult, StructuredProgram.State.withPC,
    StackRoutines.clearProgram, Nat.add_assoc] using hh

/-- A complete directional comparison restores all workspace, so the same
fixed routine can be invoked with the clause ports interchanged. -/
theorem compare_eval (source target : List (List Bool)) (i j : Fin 2) (d : Data)
    (hs : d.stacks (original i) = Encoding.encodeList id source)
    (ht : d.stacks (original j) = Encoding.encodeList id target) (hc : clean d) :
    ∃ n ≤ compareBound source target, ∃ e : Data,
      Eval (compare i j) n d e ∧ clean e ∧
      e.regs 9 = ExecCNF.subset source target ∧
      (∀ k : Fin 2, e.stacks (original k) = d.stacks (original k)) ∧
      e.regs 10 = d.regs 10 ∧ e.regs 11 = d.regs 11 := by
  have hi0 : original i ≠ 0 := by fin_cases i <;> decide
  have hi7 : original i ≠ 7 := by fin_cases i <;> decide
  have hj2 : original j ≠ 2 := by fin_cases j <;> decide
  have hj7 : original j ≠ 7 := by fin_cases j <;> decide
  have hj0 : original j ≠ 0 := by fin_cases j <;> decide
  let a := copied (original i) 0 d
  let b := copied (original j) 2 a
  have hc0 : d.stacks 0 = [] := hc 0
  have hc1 : d.stacks 1 = [] := hc 1
  have hc2 : d.stacks 2 = [] := hc 2
  have hc7 : d.stacks 7 = [] := hc 7
  have ha7 : a.stacks 7 = [] := by simpa [a, copied, StackRoutines.copyStacks] using hc7
  have haj : a.stacks (original j) = Encoding.encodeList id target := by
    simpa [a, copied, StackRoutines.copyStacks, hj0] using ht
  have hb0 : b.stacks 0 = Encoding.encodeList id source := by
    simp [b, a, copied, StackRoutines.copyStacks, hs, hc0]
  have hb1 : b.stacks 1 = [] := by
    simpa [b, a, copied, StackRoutines.copyStacks] using hc1
  have hbv : ExecCNFSubset.invariant target (restrict b) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [restrict, stackPort, b, a, copied, StackRoutines.copyStacks, hj0, ht, hc2]
    · simpa [restrict, stackPort, b, a, copied, StackRoutines.copyStacks] using hc 3
    · simpa [restrict, stackPort, b, a, copied, StackRoutines.copyStacks] using hc 4
    · simpa [restrict, stackPort, b, a, copied, StackRoutines.copyStacks] using hc 5
    · simpa [restrict, stackPort, b, a, copied, StackRoutines.copyStacks] using hc 6
    · simpa [restrict, stackPort, b, a, copied, StackRoutines.copyStacks] using hc 7
  obtain ⟨m, hm, e, he, hv, hr, hout, hlen, hframe, h10, h11⟩ :=
    subset_eval source target b hb0 hb1 hbv
  let result := cleared 2 (cleared 1 (cleared 0 e))
  let count := (7 * (d.stacks (original i)).length + 5) +
    ((7 * (a.stacks (original j)).length + 5) +
      (m + ((2 * (e.stacks 0).length + 3) +
        ((2 * (e.stacks 1).length + 3) + (2 * (e.stacks 2).length + 3)))))
  have he2 : e.stacks 2 = Encoding.encodeList id target := hv.1
  refine ⟨count, ?_, result, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [count, compareBound]
    rw [hs, haj, hout, he2]
    simp only [List.length_cons, List.length_nil]
    nlinarith
  · apply Eval.seq (copy_eval _ _ d hi0 hi7 (by decide) hc7)
    apply Eval.seq (copy_eval _ _ a hj2 hj7 (by decide) ha7)
    apply Eval.seq he
    apply Eval.seq (clear_eval 0 e)
    apply Eval.seq (clear_eval 1 (cleared 0 e))
    simpa [result, cleared, StackRoutines.clearStacks] using
      clear_eval 2 (cleared 1 (cleared 0 e))
  · intro k
    fin_cases k
    · simp [result, cleared, StackRoutines.clearStacks, stackPort]
    · simp [result, cleared, StackRoutines.clearStacks, stackPort]
    · simp [result, cleared, StackRoutines.clearStacks, stackPort]
    · simpa [result, cleared, StackRoutines.clearStacks, restrict, stackPort] using hv.2.1
    · simpa [result, cleared, StackRoutines.clearStacks, restrict, stackPort] using hv.2.2.1
    · simpa [result, cleared, StackRoutines.clearStacks, restrict, stackPort] using hv.2.2.2.1
    · simpa [result, cleared, StackRoutines.clearStacks, restrict, stackPort] using hv.2.2.2.2.1
    · simpa [result, cleared, StackRoutines.clearStacks, restrict, stackPort] using hv.2.2.2.2.2
  · simpa [result, cleared, readRegs] using hr
  · intro k
    have hk0 : original k ≠ 0 := by fin_cases k <;> decide
    have hk1 : original k ≠ 1 := by fin_cases k <;> decide
    have hk2 : original k ≠ 2 := by fin_cases k <;> decide
    simpa [result, cleared, StackRoutines.clearStacks, b, a, copied,
      StackRoutines.copyStacks, hk0, hk1, hk2] using hframe k
  · simpa [result, cleared, readRegs, b, a, copied] using h10
  · simpa [result, cleared, readRegs, b, a, copied] using h11

end SubexponentialSAT.ExecClauseRelationsProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_FrontendProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryClogProgram.Floor.update_lengthStacks_one _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual initialization of the canonical SAT input

The nineteen-label program splits the variable-count header and counts its
unary marks into a binary stack word. The untouched encoded CNF body remains
on stack 0. All growing values live on Boolean stacks, not in finite control.
-/

namespace SubexponentialSAT.FrontendProgram

open SubexponentialSAT.BitProgram

theorem extend_parser_regs (b p : Bool) :
    Function.extend (Fin.castSucc : Fin 2 → Fin 3) (ParserProgram.pair b p)
      (CounterPrograms.counterRegs false false false) = CounterPrograms.counterRegs b p false := by
  funext i
  fin_cases i
  · exact (Fin.castSucc_injective 2).extend_apply _ _ 0
  · exact (Fin.castSucc_injective 2).extend_apply _ _ 1
  · have hn : ¬ ∃ j : Fin 2, j.castSucc = (2 : Fin 3) := by
      rintro ⟨j, hj⟩
      have hv := congrArg Fin.val hj
      have hl := j.isLt
      change j.val = 2 at hv
      omega
    exact Function.extend_apply' _ _ _ hn

theorem extend_parser_stacks (body unary : List Bool) :
    Function.extend (Fin.castAdd 2 : Fin 2 → Fin 4) (ParserProgram.pair body unary)
      (storage [] [] [] []) = storage body unary [] [] := by
  funext i
  fin_cases i
  · exact (Fin.castAdd_injective 2 2).extend_apply _ _ 0
  · exact (Fin.castAdd_injective 2 2).extend_apply _ _ 1
  · have hn : ¬ ∃ j : Fin 2, j.castAdd 2 = (2 : Fin 4) := by
      rintro ⟨j, hj⟩
      have hv := congrArg Fin.val hj
      have hl := j.isLt
      change j.val = 2 at hv
      omega
    exact Function.extend_apply' _ _ _ hn
  · have hn : ¬ ∃ j : Fin 2, j.castAdd 2 = (3 : Fin 4) := by
      rintro ⟨j, hj⟩
      have hv := congrArg Fin.val hj
      have hl := j.isLt
      change j.val = 3 at hv
      omega
    exact Function.extend_apply' _ _ _ hn

theorem extend_counter_stacks (body unary binary scratch : List Bool) :
    Function.extend (Fin.succ : Fin 3 → Fin 4)
      (CounterPrograms.lengthStacks unary binary scratch) (storage body [] [] []) =
      storage body unary binary scratch := by
  funext i
  fin_cases i
  · have hn : ¬ ∃ j : Fin 3, j.succ = (0 : Fin 4) := by simp
    exact Function.extend_apply' _ _ _ hn
  · exact (Fin.succ_injective 3).extend_apply _ _ 0
  · exact (Fin.succ_injective 3).extend_apply _ _ 1
  · exact (Fin.succ_injective 3).extend_apply _ _ 2

@[simp] theorem embed_parser (pc : Option (Fin 5)) (b p : Bool) (body unary : List Bool) :
    ProgramLinking.embedCfg Fin.castSucc (Fin.castAdd 2) (Fin.castAdd 14) (some 5)
      emptyFrame (ParserProgram.cfg pc b p body unary) =
      cfg (ProgramLinking.relocatePc (Fin.castAdd 14) (some 5) pc) b p body unary [] [] := by
  simp [ProgramLinking.embedCfg, emptyFrame, cfg, ParserProgram.cfg,
    extend_parser_regs, extend_parser_stacks]

@[simp] theorem embed_counter (pc : Option (Fin 14)) (b p : Bool)
    (body unary binary scratch : List Bool) :
    ProgramLinking.embedCfg id Fin.succ (Fin.natAdd 5) none (bodyFrame body)
      (⟨pc, CounterPrograms.counterRegs b p false,
        CounterPrograms.lengthStacks unary binary scratch⟩ : Cfg 3 3 14) =
      cfg (ProgramLinking.relocatePc (Fin.natAdd 5) none pc) b p body unary binary scratch := by
  simp [ProgramLinking.embedCfg, bodyFrame, cfg, extend_counter_stacks]

theorem counter_terminal_eq (output : List Bool) :
    terminal CounterPrograms.lengthProgram output =
      (⟨none, CounterPrograms.counterRegs false false false,
        CounterPrograms.lengthStacks [] output []⟩ : Cfg 3 3 14) := by
  simp [terminal ]
  constructor
  · funext i
    simp [CounterPrograms.counterRegs]
  · funext i
    fin_cases i <;> simp [CounterPrograms.lengthStacks]

theorem initialize_initial (input : List Bool) :
    initial initializeProgram input = cfg (some 0) false false input [] [] [] := by
  simp [initial, cfg]
  constructor
  · funext i
    simp [CounterPrograms.counterRegs]
  · funext i
    fin_cases i <;> simp [storage]

theorem header_trace (n : ℕ) (body : List Bool) :
    Trace initializeProgram (4 * n + 4)
      (initial initializeProgram (Encoding.encodeNat n ++ body))
      (cfg (some 5) false true body (List.replicate n true) [] []) := by
  have h := ProgramLinking.relocate_trace ParserProgram.natProgram initializeProgram
    Fin.castSucc (Fin.castAdd 2) (Fin.castAdd 14) (some 5) emptyFrame
    (Fin.castSucc_injective 2) (Fin.castAdd_injective 2 2)
    (ProgramLinking.linkInto_leftCode ParserProgram.natProgram CounterPrograms.lengthProgram
      Fin.castSucc (Fin.castAdd 2) id Fin.succ)
    (ParserProgram.nat_trace n body [] false false)
  simpa [embed_parser, ProgramLinking.relocatePc, initialize_initial] using h

theorem initializeBound_eq (n : ℕ) : initializeBound n = 8 * n ^ 2 + 14 * n + 7 := by
  unfold initializeBound
  ring

/-- Actual raw-input initialization. The formula body is preserved on stack 0,
the binary count is on stack 2, and both work stacks are empty. -/
theorem initialize_raw (n : ℕ) (body : List Bool) :
    ∃ binary : List Bool, CounterPrograms.value binary = n ∧ binary.length ≤ n ∧
      RunsIn initializeProgram (initializeBound n)
        (initial initializeProgram (Encoding.encodeNat n ++ body))
        (cfg none false false body [] binary []) := by
  obtain ⟨binary, hv, hlen, hc⟩ :=
    CounterPrograms.length_correct_from false true (List.replicate n true)
  simp only [List.length_replicate] at hv hlen hc
  have hrel := ProgramLinking.relocate_runsIn CounterPrograms.lengthProgram initializeProgram
    id Fin.succ (Fin.natAdd 5) none (bodyFrame body)
    Function.injective_id (Fin.succ_injective 3)
    (ProgramLinking.linkInto_rightCode ParserProgram.natProgram CounterPrograms.lengthProgram
      Fin.castSucc (Fin.castAdd 2) id Fin.succ) hc
  have hcounter : RunsIn initializeProgram (n * (8 * n + 10) + 3)
      (cfg (some 5) false true body (List.replicate n true) [] [])
      (cfg none false false body [] binary []) := by
    simpa [CounterPrograms.lengthCfg, counter_terminal_eq, embed_counter,
      ProgramLinking.relocatePc] using hrel
  have hheader : RunsIn initializeProgram (4 * n + 4)
      (initial initializeProgram (Encoding.encodeNat n ++ body))
      (cfg (some 5) false true body (List.replicate n true) [] []) :=
    ⟨_, le_rfl, header_trace n body⟩
  exact ⟨binary, hv, hlen, hheader.trans hcounter⟩

end SubexponentialSAT.FrontendProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ProgramStateFrames
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-! Reusable data projection and framing for genuine finite subroutine calls.
The projection/embedding functions specify states; executable code uses only
the fixed instruction-port relocation already proved by ProgramLinking. -/

namespace SubexponentialSAT.StructuredCalls

open SubexponentialSAT.BitProgram

@[simp] theorem embedState_project {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S) (d : State R S)
    (hr : Function.Injective register) (hs : Function.Injective stack) :
    embedState register stack d (projectState register stack d) = d := by
  apply embedState_eq_of_ports register stack d d _ hr hs
  · intro i; rfl
  · intro i hi; rfl
  · intro i; rfl
  · intro i hi; rfl

@[simp] theorem projectState_embed {r s R S : ℕ}
    (register : Fin r → Fin R) (stack : Fin s → Fin S)
    (frame : State R S) (d : State r s)
    (hr : Function.Injective register) (hs : Function.Injective stack) :
    projectState register stack (embedState register stack frame d) = d := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    exact embedState_register register stack frame d hr i
  · funext i
    exact embedState_stack register stack frame d hs i

/-- A complete local run can be called directly from an arbitrary caller state. -/
theorem eval_call_from_state {r s l R S : ℕ} (p : Program r s l)
    (register : Fin r → Fin R) (stack : Fin s → Fin S) (d : State R S)
    (hr : Function.Injective register) (hs : Function.Injective stack)
    {n : ℕ} {b : State r s}
    (h : Trace p n ((projectState register stack d).withPC (some p.entry)) (b.withPC none)) :
    Eval (.call (ProgramLinking.liftProgram p register stack)) n
      d (embedState register stack d b) := by
  simpa only [embedState_project register stack d hr hs] using
    eval_call_lifted p register stack d hr hs h

theorem eval_liftCommand {r s R S : ℕ} {c : Cmd r s} {n : ℕ} {a b : State r s}
    (h : Eval c n a b) (inputStack outputStack : Fin s)
    (register : Fin r → Fin R) (stack : Fin s → Fin S) (frame : State R S)
    (hr : Function.Injective register) (hs : Function.Injective stack) :
    Eval (liftCommand c inputStack outputStack register stack) (n + 1)
      (embedState register stack frame a) (embedState register stack frame b) :=
  eval_call_lifted (compiled c inputStack outputStack) register stack frame hr hs
    (compiled_halt_trace h inputStack outputStack)

theorem eval_liftCommand_from_state {r s R S : ℕ}
    (c : Cmd r s) (inputStack outputStack : Fin s)
    (register : Fin r → Fin R) (stack : Fin s → Fin S) (d : State R S)
    (hr : Function.Injective register) (hs : Function.Injective stack)
    {n : ℕ} {b : State r s} (h : Eval c n (projectState register stack d) b) :
    Eval (liftCommand c inputStack outputStack register stack) (n + 1)
      d (embedState register stack d b) := by
  simpa only [embedState_project register stack d hr hs] using
    eval_liftCommand h inputStack outputStack register stack d hr hs

end SubexponentialSAT.StructuredCalls

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_BinaryCompareProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.embed_lengthCfg _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.FrontendProgram.embed_counter _root_.OAI.Algorithms.SubexponentialSAT.FrontendProgram.embed_parser _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_found _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_payload _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_present _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_source _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_state _root_.OAI.Algorithms.SubexponentialSAT.RecordPrograms.state_tag _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.dyadicWord_value _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.embedState_project _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.projectState_embed _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Minimal actual binary comparison, extracted from SubexpGuardProgram.
Only the concrete Boolean borrow operation and fixed comparison machine are retained.
The source map and hashes are recorded in verification/counting-draft/worker04/extraction.json. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryCompareProgram

open OAI.Algorithms.SubexponentialSAT.BitProgram OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

namespace Compare

/-- The final borrow is the strict comparison, even for unequal word lengths. -/
theorem carry_iff (xs ys : List Bool) (c : Bool) :
    carry c xs ys = true ↔ BinaryArithmetic.toNat xs < BinaryArithmetic.toNat ys + bitVal c := by
  induction xs generalizing ys c with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [carry, bitVal]
    | cons b ys ih =>
      rw [carry, ih]
      cases b <;> cases c <;>
        simp [borrowBit, bitVal, BinaryArithmetic.toNat]
  | cons a xs ih =>
    cases ys with
    | nil =>
      rw [carry, ih]
      cases a <;> cases c <;>
        simp [borrowBit, bitVal, BinaryArithmetic.toNat]
    | cons b ys =>
      rw [carry, ih]
      cases a <;> cases b <;> cases c <;>
        simp [borrowBit, bitVal, BinaryArithmetic.toNat] <;> omega

private theorem update_left (xs ys zs : List Bool) :
    Function.update (operandStacks xs ys) 0 zs = operandStacks zs ys := by
  funext i
  fin_cases i <;> simp [operandStacks]

private theorem update_right (xs ys zs : List Bool) :
    Function.update (operandStacks xs ys) 1 zs = operandStacks xs zs := by
  funext i
  fin_cases i <;> simp [operandStacks]

theorem roundRegs_borrow (regs : Fin 8 → Bool) (a b : Option Bool) :
    roundRegs regs a b 0 = borrowBit (a.getD false) (b.getD false) (regs 0) := by
  simp only [roundRegs, Function.update_self]
  cases ha : a.getD false <;> cases hb : b.getD false <;> cases hc : regs 0 <;>
    simp [borrowBit]

private theorem round_nil_cons (regs : Fin 8 → Bool) (b : Bool) (ys : List Bool) :
    Trace program 10 (cfg (some 1) regs [] (b :: ys))
      (cfg (some 1) (roundRegs regs none (some b)) [] ys) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, program, execInstr, cfg,
    read, roundRegs, readRegs, update_left, update_right, Function.update_apply]

private theorem round_cons_nil (regs : Fin 8 → Bool) (a : Bool) (xs : List Bool) :
    Trace program 10 (cfg (some 1) regs (a :: xs) [])
      (cfg (some 1) (roundRegs regs (some a) none) xs []) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, program, execInstr, cfg,
    read, roundRegs, readRegs, update_left, update_right, Function.update_apply]

private theorem round_cons_cons (regs : Fin 8 → Bool) (a b : Bool) (xs ys : List Bool) :
    Trace program 10 (cfg (some 1) regs (a :: xs) (b :: ys))
      (cfg (some 1) (roundRegs regs (some a) (some b)) xs ys) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, program, execInstr, cfg,
    read, roundRegs, readRegs, update_left, update_right, Function.update_apply]

/-- A concrete nonterminal round, including its branch instruction. -/
theorem round_trace (regs : Fin 8 → Bool) (xs ys : List Bool)
    (hne : xs ≠ [] ∨ ys ≠ []) :
    Trace program 10 (cfg (some 1) regs xs ys)
      (cfg (some 1) (roundRegs regs xs.head? ys.head?) xs.tail ys.tail) := by
  cases xs with
  | nil =>
    cases ys with
    | nil => simp at hne
    | cons b ys => exact round_nil_cons regs b ys
  | cons a xs =>
    cases ys with
    | nil => exact round_cons_nil regs a xs
    | cons b ys => exact round_cons_cons regs a b xs ys

theorem exit_trace (regs : Fin 8 → Bool) :
    Trace program 5 (cfg (some 1) regs [] []) (cfg none (exitRegs regs) [] []) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, program, execInstr, cfg,
    read, exitRegs, readRegs, update_left, update_right,
    Function.update_apply]

/-- Exact instruction count for the data-dependent loop. -/
theorem loop_trace (regs : Fin 8 → Bool) (xs ys : List Bool) :
    ∃ rf : Fin 8 → Bool,
      Trace program (10 * max xs.length ys.length + 5)
        (cfg (some 1) regs xs ys) (cfg none rf [] []) ∧
      rf 0 = carry (regs 0) xs ys := by
  induction xs generalizing ys regs with
  | nil =>
    induction ys generalizing regs with
    | nil =>
      exact ⟨exitRegs regs, by simpa using exit_trace regs, by simp [carry]⟩
    | cons b ys ih =>
      obtain ⟨rf, hr, hb⟩ := ih (roundRegs regs none (some b))
      refine ⟨rf, ?_, ?_⟩
      · have h := (round_trace regs [] (b :: ys) (by simp)).trans hr
        simpa [cfg, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      · simpa [carry, roundRegs_borrow] using hb
  | cons a xs ih =>
    cases ys with
    | nil =>
      obtain ⟨rf, hr, hb⟩ := ih (roundRegs regs (some a) none) []
      refine ⟨rf, ?_, ?_⟩
      · have h := (round_trace regs (a :: xs) [] (by simp)).trans hr
        simpa [cfg, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      · simpa [carry, roundRegs_borrow] using hb
    | cons b ys =>
      obtain ⟨rf, hr, hb⟩ := ih (roundRegs regs (some a) (some b)) ys
      refine ⟨rf, ?_, ?_⟩
      · have h := (round_trace regs (a :: xs) (b :: ys) (by simp)).trans hr
        simpa [cfg, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      · simpa [carry, roundRegs_borrow] using hb

/-- Complete comparator contract. Leading zero bits and unequal widths are allowed. -/
theorem run (regs : Fin 8 → Bool) (xs ys : List Bool) :
    ∃ rf : Fin 8 → Bool,
      Trace program (10 * max xs.length ys.length + 6)
        (cfg (some program.entry) regs xs ys) (cfg none rf [] []) ∧
      (rf 0 = true ↔ BinaryArithmetic.toNat xs < BinaryArithmetic.toNat ys) := by
  obtain ⟨rf, hr, hb⟩ := loop_trace (Function.update regs 0 false) xs ys
  refine ⟨rf, ?_, ?_⟩
  · have he : Trace program 1 (cfg (some program.entry) regs xs ys)
        (cfg (some 1) (Function.update regs 0 false) xs ys) := by
      exact .cons (by rfl) (.refl _)
    convert he.trans hr using 1
    all_goals try with_reducible_and_instances rfl
    omega
  · rw [hb]
    simpa only [Function.update_self, bitVal_false, Nat.add_zero] using carry_iff xs ys false

end Compare

open StructuredProgram

private theorem extend_restrict {α β γ : Type} (f : α → β) (hf : Function.Injective f)
    (g : β → γ) : Function.extend f (g ∘ f) g = g := by
  classical
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    exact hf.extend_apply _ _ _
  · exact Function.extend_apply' _ _ _ hb

private theorem embed_restrict {R S : ℕ} (register : Fin 8 → Fin R) (stack : Fin 2 → Fin S)
    (hr : Function.Injective register) (hs : Function.Injective stack) (a : State R S) :
    StructuredCalls.embedState register stack a (restrictState register stack a) = a := by
  unfold StructuredCalls.embedState restrictState
  change State.mk (Function.extend register (a.regs ∘ register) a.regs)
    (Function.extend stack (a.stacks ∘ stack) a.stacks) = a
  rw [extend_restrict register hr, extend_restrict stack hs]

private theorem pair_eta (f : Fin 2 → List Bool) : Compare.operandStacks (f 0) (f 1) = f := by
  funext i
  fin_cases i <;> rfl

/-- A measured comparison call on fixed injective ports, with every other
caller register and stack preserved. -/
theorem compare_call {R S : ℕ} (register : Fin 8 → Fin R) (stack : Fin 2 → Fin S)
    (hr : Function.Injective register) (hs : Function.Injective stack) (a : State R S) :
    ∃ b : State R S,
      StructuredCalls.Eval (.call (ProgramLinking.liftProgram Compare.program register stack))
        (10 * max (a.stacks (stack 0)).length (a.stacks (stack 1)).length + 6) a b ∧
      (b.regs (register 0) = true ↔
        BinaryArithmetic.toNat (a.stacks (stack 0)) <
          BinaryArithmetic.toNat (a.stacks (stack 1))) ∧
      (∀ i, (¬ ∃ j, register j = i) → b.regs i = a.regs i) ∧
      (∀ i, (¬ ∃ j, stack j = i) → b.stacks i = a.stacks i) ∧
      (∀ j, b.stacks (stack j) = []) := by
  obtain ⟨rf, hrun, hcmp⟩ := Compare.run (fun i => a.regs (register i))
    (a.stacks (stack 0)) (a.stacks (stack 1))
  have hstack := pair_eta (fun i => a.stacks (stack i))
  have hempty : Compare.operandStacks [] [] = (fun _ : Fin 2 => []) := by
    simpa using pair_eta (fun _ : Fin 2 => [])
  simp only [Compare.cfg, hstack, hempty] at hrun
  let localOut : State 8 2 := ⟨rf, fun _ => []⟩
  let b := StructuredCalls.embedState register stack a localOut
  refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
  · have h := StructuredCalls.eval_call_lifted Compare.program register stack a hr hs
      (a := restrictState register stack a) (b := localOut) hrun
    rw [embed_restrict register stack hr hs a] at h
    exact h
  · simpa only [b, StructuredCalls.embedState_register register stack a localOut hr,
      localOut] using hcmp
  · exact fun i hi => StructuredCalls.embedState_register_frame register stack a localOut i hi
  · exact fun i hi => StructuredCalls.embedState_stack_frame register stack a localOut i hi
  · exact fun j => StructuredCalls.embedState_stack register stack a localOut hs j


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryCompareProgram
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SubexpSunflowerProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.embed_lengthCfg _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.FrontendProgram.embed_counter _root_.OAI.Algorithms.SubexponentialSAT.FrontendProgram.embed_parser _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

/-!
# Actual finite programs used by sunflower candidate checking

Runtime clause counts and widths remain encoded stack data. The first
primitive counts framed records; it is an actual finite instruction table,
with a trace theorem, rather than a semantic list-length instruction.
-/
namespace SubexponentialSAT.SubexpSunflowerProgram

open BitProgram

namespace CountRecords

theorem start (value present : Bool) (input output : List Bool) :
    Trace program 2 (cfg (some 0) value present input output)
      (cfg (some 2) false present input (false :: output)) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, program, cfg, execInstr, readRegs,
    ParserProgram.pair]

theorem begin_record (value present : Bool) (input output : List Bool) :
    Trace program 4 (cfg (some 2) value present (true :: input) output)
      (cfg (some 6) true true input (true :: output)) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, program, cfg, execInstr, readRegs,
    ParserProgram.pair]

theorem skip_bit (bit value present : Bool) (input output : List Bool) :
    Trace program 4 (cfg (some 6) value present (true :: bit :: input) output)
      (cfg (some 6) bit true input output) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, program, cfg, execInstr, readRegs,
    ParserProgram.pair]

theorem skip_end (value present : Bool) (input output : List Bool) :
    Trace program 2 (cfg (some 6) value present (false :: input) output)
      (cfg (some 2) false true input output) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, program, cfg, execInstr, readRegs,
    ParserProgram.pair]

theorem frame_trace (bits rest output : List Bool) (value present : Bool) :
    Trace program (4 * bits.length + 2)
      (cfg (some 6) value present (Encoding.frame bits ++ rest) output)
      (cfg (some 2) false true rest output) := by
  induction bits generalizing value present with
  | nil => simpa [Encoding.frame] using skip_end value present rest output
  | cons bit bits ih =>
      have h := (skip_bit bit value present (Encoding.frame bits ++ rest) output).trans
        (ih bit true)
      simpa [Encoding.frame, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using h

theorem record_trace (bits rest output : List Bool) (value present : Bool) :
    Trace program (4 * bits.length + 6)
      (cfg (some 2) value present (true :: (Encoding.frame bits ++ rest)) output)
      (cfg (some 2) false true rest (true :: output)) := by
  have h := (begin_record value present (Encoding.frame bits ++ rest) output).trans
    (frame_trace bits rest (true :: output) true true)
  convert h using 1 <;> first | (with_reducible_and_instances rfl) | (omega)

theorem finish (value present : Bool) (rest output : List Bool) :
    Trace program 5 (cfg (some 2) value present (false :: rest) output)
      (cfg none false false rest output) := by
  apply Computation.Trace.of_iterate
  simp [Function.iterate_succ_apply, step, program, cfg, execInstr, readRegs,
    ParserProgram.pair]

theorem loop_trace (records : List (List Bool)) (suffix output : List Bool)
    (value present : Bool) :
    Trace program (loopSteps records)
      (cfg (some 2) value present (Encoding.encodeList id records ++ suffix) output)
      (cfg none false false suffix (List.replicate records.length true ++ output)) := by
  induction records generalizing value present output with
  | nil => simpa [loopSteps, Encoding.encodeList] using finish value present suffix output
  | cons bits records ih =>
      have h := (record_trace bits (Encoding.encodeList id records ++ suffix) output
        value present).trans (ih (true :: output) false true)
      have hout : List.replicate records.length true ++ true :: output =
          List.replicate (records.length + 1) true ++ output := by
        rw [List.replicate_succ', List.append_assoc]
        rfl
      rw [hout] at h
      convert h using 1 <;> first | (with_reducible_and_instances rfl) | (simp [loopSteps, Encoding.encodeList, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, List.append_assoc])

theorem trace (records : List (List Bool)) (suffix output : List Bool)
    (value present : Bool) :
    Trace program (steps records)
      (cfg (some program.entry) value present (Encoding.encodeList id records ++ suffix) output)
      (cfg none false false suffix (Encoding.encodeNat records.length ++ output)) := by
  have h := (start value present (Encoding.encodeList id records ++ suffix) output).trans
    (loop_trace records suffix (false :: output) false present)
  simpa [steps, Encoding.encodeNat, Nat.add_comm, List.append_assoc] using h

theorem steps_le_encoded (records : List (List Bool)) :
    steps records ≤ 3 * (Encoding.encodeList id records).length + 4 := by
  have hlen := ProgramEncoding.encodeRecords_length records
  change (Encoding.encodeList id records).length = _ at hlen
  unfold steps loopSteps
  omega

end CountRecords

end SubexponentialSAT.SubexpSunflowerProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriorityPrimitives
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.decrementResult_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_counter _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_register _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.install_scratch _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.size_forCmd _root_.OAI.Algorithms.SubexponentialSAT.CounterForPrograms.testResult_flag _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.dyadicWord_value _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Concrete record-count and emission primitives extracted from supplied sources.
No sparsification schedule or formula evaluator is imported. Provenance is recorded
in verification/counting-draft/worker04/extraction.json. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives

open BitProgram StructuredCalls BinaryArithmetic

namespace Tuple

theorem copy_eval (src dst : Fin 9) (d : Data)
    (hsd : src ≠ dst) (hst : src ≠ 8) (htd : (8 : Fin 9) ≠ dst)
    (htmp : d.stacks 8 = []) :
    Eval (copy src dst) (7 * (d.stacks src).length + 5) d (copied src dst d) := by
  have ht := StackRoutines.copyProgram_trace src dst 8 (0 : Fin 13) 1
    hsd hst htd (by decide) d.regs d.stacks htmp
  have hh := StackRoutines.halt_after_trace _ ht 7 rfl rfl
  apply Eval.call
  simpa [copied, StackRoutines.copyResult, StackRoutines.copyProgram,
    StructuredProgram.State.withPC, Nat.add_assoc] using hh

theorem clear_eval (port : Fin 9) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d (cleared port d) := by
  have ht := StackRoutines.clearProgram_trace port (0 : Fin 13) 1 d.regs d.stacks
  have hh := StackRoutines.halt_after_trace _ ht 2 rfl rfl
  apply Eval.call
  simpa [cleared, StackRoutines.clearResult, StackRoutines.clearProgram,
    StructuredProgram.State.withPC, Nat.add_assoc] using hh

theorem workReg_injective : Function.Injective workReg := Fin.castAdd_injective 8 5

theorem pairPort_injective (left right : Fin 9) (h : left ≠ right) :
    Function.Injective (pairPort left right) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [pairPort]

theorem compare_eval (left right : Fin 9) (h : left ≠ right) (d : Data) :
    ∃ e : Data,
      Eval (compare left right)
        (10 * max (d.stacks left).length (d.stacks right).length + 6) d e ∧
      e.regs 0 = decide (toNat (d.stacks left) < toNat (d.stacks right)) ∧
      (∀ i : Fin 13, 8 ≤ i.val → e.regs i = d.regs i) ∧
      (∀ i : Fin 9, i ≠ left → i ≠ right → e.stacks i = d.stacks i) ∧
      e.stacks left = [] ∧ e.stacks right = [] := by
  obtain ⟨e, he, ha, hr, hs, hz⟩ := BinaryCompareProgram.compare_call workReg
    (pairPort left right) workReg_injective (pairPort_injective left right h) d
  refine ⟨e, he, ?_, ?_, ?_, hz 0, hz 1⟩
  · apply Bool.eq_iff_iff.mpr
    simpa [workReg, pairPort] using ha
  · intro i hi
    apply hr
    rintro ⟨j, hj⟩
    have hjv := congrArg Fin.val hj
    change j.val = i.val at hjv
    have := j.isLt
    omega
  · intro i hl hr'
    apply hs
    rintro ⟨j, hj⟩
    fin_cases j <;> simp [pairPort] at hj <;> subst i <;> contradiction

end Tuple

namespace Count

open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.Tuple
  (Data copied copy copy_eval cleared clear clear_eval)

theorem countReg_injective : Function.Injective countReg := Fin.castAdd_injective 2 11
theorem countStack_injective : Function.Injective countStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [countStack]

theorem count_eval (records : List (List Bool)) (d : Data)
    (hinput : d.stacks 5 = Encoding.encodeList id records) (houtput : d.stacks 7 = []) :
    Eval (.call countProgram) (SubexpSunflowerProgram.CountRecords.steps records)
      d (counted records d) := by
  let b : State 2 2 := ⟨ParserProgram.pair false false,
    ParserProgram.pair [] (Encoding.encodeNat records.length)⟩
  have hstart : (projectState countReg countStack d).withPC
      (some SubexpSunflowerProgram.CountRecords.program.entry) =
      SubexpSunflowerProgram.CountRecords.cfg
        (some SubexpSunflowerProgram.CountRecords.program.entry) (d.regs 0) (d.regs 1)
        (Encoding.encodeList id records) [] := by
    simp only [projectState, StructuredProgram.State.withPC,
      SubexpSunflowerProgram.CountRecords.cfg, Cfg.mk.injEq, true_and]
    constructor <;> funext i <;> fin_cases i <;>
      simp [countReg, countStack, ParserProgram.pair, hinput, houtput]
  have ht : Trace SubexpSunflowerProgram.CountRecords.program
      (SubexpSunflowerProgram.CountRecords.steps records)
      ((projectState countReg countStack d).withPC
        (some SubexpSunflowerProgram.CountRecords.program.entry)) (b.withPC none) := by
    rw [hstart]
    simpa [b, SubexpSunflowerProgram.CountRecords.cfg, StructuredProgram.State.withPC] using
      SubexpSunflowerProgram.CountRecords.trace records [] [] (d.regs 0) (d.regs 1)
  have hb : embedState countReg countStack d b = counted records d := by
    apply embedState_eq_of_ports _ _ _ _ _ countReg_injective countStack_injective
    · intro i; fin_cases i <;> simp [counted, countReg, readRegs, b]
    · intro i hi
      have hi0 : i ≠ 0 := by intro h; apply hi; exact ⟨0, h.symm⟩
      have hi1 : i ≠ 1 := by intro h; apply hi; exact ⟨1, h.symm⟩
      simp [counted, readRegs, hi0, hi1]
    · intro i; fin_cases i <;> simp [counted, countStack, b]
    · intro i hi
      have hi5 : i ≠ 5 := by intro h; apply hi; exact ⟨0, h.symm⟩
      have hi7 : i ≠ 7 := by intro h; apply hi; exact ⟨1, h.symm⟩
      simp [counted, hi5, hi7]
  simpa only [hb, countProgram] using eval_call_from_state
    SubexpSunflowerProgram.CountRecords.program countReg countStack d
    countReg_injective countStack_injective ht

theorem reset_eval (d : Data) : Eval reset 3 d (resetState d) :=
  .seq (.base (.atom _ _)) (.seq (.base (.atom _ _)) (.base (.atom _ _)))

theorem binaryReg_injective : Function.Injective binaryReg := Fin.castAdd_injective 3 10
theorem binaryStack_injective : Function.Injective binaryStack := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [binaryStack]

/-- Convert an input-sized unary record count to binary. The cost comes from
the actual header parser and dynamic binary length counter. -/
theorem toBinary_eval (n : ℕ) (d : Data) (h7 : d.stacks 7 = Encoding.encodeNat n)
    (h5 : d.stacks 5 = []) (h6 : d.stacks 6 = []) (h8 : d.stacks 8 = []) :
    ∃ t ≤ FrontendProgram.initializeBound n + 3, ∃ bits : List Bool, ∃ e : Data,
      Eval toBinary t d e ∧ toNat bits = n ∧ bits.length ≤ n ∧
      e.stacks = Function.update (Function.update d.stacks 7 []) 6 bits ∧
      (∀ i : Fin 13, 3 ≤ i.val → e.regs i = d.regs i) := by
  obtain ⟨bits, hvalue, hlength, t, ht, htrace⟩ := FrontendProgram.initialize_raw n []
  let a := resetState d
  let b : State 3 4 := StructuredProgram.State.ofCfg
    (FrontendProgram.cfg none false false [] [] bits [])
  have hstart : (projectState binaryReg binaryStack a).withPC
      (some FrontendProgram.initializeProgram.entry) =
      initial FrontendProgram.initializeProgram (Encoding.encodeNat n ++ []) := by
    rw [FrontendProgram.initialize_initial]
    simp only [projectState, StructuredProgram.State.withPC, FrontendProgram.cfg,
      Cfg.mk.injEq]
    refine ⟨rfl, ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [a, resetState, binaryReg, CounterPrograms.counterRegs]
    · funext i
      fin_cases i <;> simp [a, resetState, binaryStack, FrontendProgram.storage,
        h7, h5, h6, h8]
  have hl : Trace FrontendProgram.initializeProgram t
      ((projectState binaryReg binaryStack a).withPC
        (some FrontendProgram.initializeProgram.entry)) (b.withPC none) := by
    rw [hstart]
    exact htrace
  have he := eval_call_from_state FrontendProgram.initializeProgram binaryReg binaryStack a
    binaryReg_injective binaryStack_injective hl
  let e := embedState binaryReg binaryStack a b
  have hs (i : Fin 4) : e.stacks (binaryStack i) = b.stacks i :=
    embedState_stack _ _ _ _ binaryStack_injective i
  refine ⟨3 + t, by omega, bits, e, Eval.seq (reset_eval d) he, ?_, hlength, ?_, ?_⟩
  · simpa only [CounterPrograms.value_eq_toNat] using hvalue
  · funext i
    fin_cases i
    · exact embedState_stack_frame _ _ _ _ _ (by decide)
    · exact embedState_stack_frame _ _ _ _ _ (by decide)
    · exact embedState_stack_frame _ _ _ _ _ (by decide)
    · exact embedState_stack_frame _ _ _ _ _ (by decide)
    · exact embedState_stack_frame _ _ _ _ _ (by decide)
    · simpa [binaryStack, b, FrontendProgram.cfg, FrontendProgram.storage,
        StructuredProgram.State.ofCfg, h5] using hs 1
    · simpa [binaryStack, b, FrontendProgram.cfg, FrontendProgram.storage,
        StructuredProgram.State.ofCfg] using hs 2
    · simpa [binaryStack, b, FrontendProgram.cfg, FrontendProgram.storage,
        StructuredProgram.State.ofCfg] using hs 0
    · simpa [binaryStack, b, FrontendProgram.cfg, FrontendProgram.storage,
        StructuredProgram.State.ofCfg, h8] using hs 3
  · intro i hi
    have hfr : e.regs i = a.regs i := by
      apply embedState_register_frame
      rintro ⟨j, hj⟩
      have hjv := congrArg Fin.val hj
      change j.val = i.val at hjv
      have := j.isLt
      omega
    have hi0 : i ≠ 0 := by intro h; subst i; simp at hi
    have hi1 : i ≠ 1 := by intro h; subst i; simp at hi
    have hi2 : i ≠ 2 := by intro h; subst i; simp at hi
    simpa [a, resetState, hi0, hi1, hi2] using hfr

theorem less_eval (left right : Fin 9) (d : Data)
    (hl : left ≠ 5 ∧ left ≠ 7 ∧ left ≠ 8)
    (hr : right ≠ 5 ∧ right ≠ 7 ∧ right ≠ 8)
    (h5 : d.stacks 5 = []) (h7 : d.stacks 7 = []) (h8 : d.stacks 8 = []) :
    ∃ n ≤ 20 * ((d.stacks left).length + (d.stacks right).length + 1), ∃ e : Data,
      Eval (less left right) n d e ∧ e.stacks = d.stacks ∧
      e.regs 0 = decide (toNat (d.stacks left) < toNat (d.stacks right)) ∧
      (∀ i : Fin 13, 8 ≤ i.val → e.regs i = d.regs i) := by
  let a := copied left 5 d
  let b := copied right 7 a
  have ha8 : a.stacks 8 = [] := by simpa [a, copied, StackRoutines.copyStacks] using h8
  have har : a.stacks right = d.stacks right := by simp [a, copied, StackRoutines.copyStacks, hr.1]
  have hb5 : b.stacks 5 = d.stacks left := by simp [b, a, copied, StackRoutines.copyStacks, h5]
  have hb7 : b.stacks 7 = d.stacks right := by
    simp [b, a, copied, StackRoutines.copyStacks, hr.1, h7]
  obtain ⟨e, he, hresult, hregs, hstacks, he5, he7⟩ :=
    Tuple.compare_eval 5 7 (by decide) b
  refine ⟨(7 * (d.stacks left).length + 5) + ((7 * (a.stacks right).length + 5) +
    (10 * max (b.stacks 5).length (b.stacks 7).length + 6)), ?_, e, ?_, ?_, ?_, ?_⟩
  · rw [har, hb5, hb7]
    have hmax := max_le
      (Nat.le_add_right (d.stacks left).length (d.stacks right).length)
      (Nat.le_add_left (d.stacks right).length (d.stacks left).length)
    omega
  · exact Eval.seq (copy_eval left 5 d hl.1 hl.2.2 (by decide) h8)
      (Eval.seq (copy_eval right 7 a hr.2.1 hr.2.2 (by decide) ha8) he)
  · funext i
    by_cases hi5 : i = 5
    · subst i; exact he5.trans h5.symm
    by_cases hi7 : i = 7
    · subst i; exact he7.trans h7.symm
    simpa [b, a, copied, StackRoutines.copyStacks, hi5, hi7] using hstacks i hi5 hi7
  · simpa [hb5, hb7] using hresult
  · intro i hi
    have hi0 : i ≠ 0 := by intro h; subst i; simp at hi
    have hi1 : i ≠ 1 := by intro h; subst i; simp at hi
    simpa [b, a, copied, readRegs, hi0, hi1] using hregs i hi

/-- Numeric equality tolerates leading zero padding in the supplied bound.
Both comparisons consume only real copies of the preserved operands. -/
theorem numericEq_eval (expected : Fin 2) (d : Data)
    (h5 : d.stacks 5 = []) (h7 : d.stacks 7 = []) (h8 : d.stacks 8 = []) :
    ∃ n ≤ 50 * ((d.stacks 6).length + (d.stacks (expectedPort expected)).length + 1),
      ∃ e : Data, Eval (numericEq expected) n d e ∧ e.stacks = d.stacks ∧
        e.regs 4 = decide (toNat (d.stacks 6) = toNat (d.stacks (expectedPort expected))) ∧
        (∀ i : Fin 13, 8 ≤ i.val → i ≠ 12 → e.regs i = d.regs i) := by
  have hp : expectedPort expected ≠ 5 ∧ expectedPort expected ≠ 7 ∧ expectedPort expected ≠ 8 := by
    fin_cases expected <;> decide
  obtain ⟨n, hn, a, ha, hast, ha0, hareg⟩ := less_eval 6 (expectedPort expected) d
    (by decide) hp h5 h7 h8
  let b := (StructuredProgram.Atom.copy (r := 13) (s := 9) 12 0).eval a
  have hbst : b.stacks = d.stacks := hast
  have hb12 : b.regs 12 = decide (toNat (d.stacks 6) < toNat (d.stacks (expectedPort expected))) := by
    simpa [b, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr] using ha0
  obtain ⟨m, hm, c, hc, hcst, hc0, hcreg⟩ := less_eval (expectedPort expected) 6 b hp
    (by decide) (by simpa only [hbst] using h5)
    (by simpa only [hbst] using h7) (by simpa only [hbst] using h8)
  let e := (StructuredProgram.Atom.bnot (r := 13) (s := 9) 4 4).eval
    ((StructuredProgram.Atom.bor (r := 13) (s := 9) 4 12 0).eval c)
  have hc12 : c.regs 12 = decide (toNat (d.stacks 6) < toNat (d.stacks (expectedPort expected))) :=
    (hcreg 12 (by decide)).trans hb12
  have hbool (a b : ℕ) : (!(decide (a < b) || decide (b < a))) = decide (a = b) := by
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  refine ⟨n + (1 + (m + (1 + 1))), ?_, e, ?_, hcst.trans hbst, ?_, ?_⟩
  · rw [hbst] at hm
    omega
  · exact Eval.seq ha (Eval.seq (.base (.atom _ _))
      (Eval.seq hc (Eval.seq (.base (.atom _ _)) (.base (.atom _ _)))))
  · simp [e, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr,
      hc12, hc0, hbst, hbool]
  · intro i hi hne
    have hi4 : i ≠ 4 := by
      intro h
      subst i
      change 8 ≤ 4 at hi
      omega
    have hci := hcreg i hi
    have hai := hareg i hi
    simpa [e, b, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr,
      hi4, hne, hai] using hci

/-- Count the actual records, convert the count, compare it with a supplied
binary word, and clear every temporary. Only the scanned input is consumed. -/
theorem countTest_eval (expected : Fin 2) (records : List (List Bool)) (d : Data)
    (hin : d.stacks 5 = Encoding.encodeList id records)
    (h6 : d.stacks 6 = []) (h7 : d.stacks 7 = []) (h8 : d.stacks 8 = []) :
    ∃ n ≤ 200 * ((Encoding.encodeList id records).length +
      (d.stacks (expectedPort expected)).length + 1) ^ 2, ∃ e : Data,
      Eval (countTest expected) n d e ∧ e.stacks = Function.update d.stacks 5 [] ∧
      e.regs 4 = decide (records.length = toNat (d.stacks (expectedPort expected))) ∧
      (∀ i : Fin 13, 8 ≤ i.val → i ≠ 12 → e.regs i = d.regs i) := by
  let a := counted records d
  have ha7 : a.stacks 7 = Encoding.encodeNat records.length := by simp [a, counted]
  have ha5 : a.stacks 5 = [] := by simp [a, counted]
  have ha6 : a.stacks 6 = [] := by simpa [a, counted] using h6
  have ha8 : a.stacks 8 = [] := by simpa [a, counted] using h8
  obtain ⟨n, hn, bits, b, hb, hvalue, hlength, hbst, hbreg⟩ :=
    toBinary_eval records.length a ha7 ha5 ha6 ha8
  have hb5 : b.stacks 5 = [] := by simp [hbst, a, counted]
  have hb6 : b.stacks 6 = bits := by simp [hbst]
  have hb7 : b.stacks 7 = [] := by simp [hbst]
  have hb8 : b.stacks 8 = [] := by simpa [hbst, a, counted] using h8
  have hbexpected : b.stacks (expectedPort expected) = d.stacks (expectedPort expected) := by
    fin_cases expected <;> simp [expectedPort, hbst, a, counted]
  obtain ⟨m, hm, c, hc, hcst, hc4, hcreg⟩ := numericEq_eval expected b hb5 hb7 hb8
  let e := cleared 6 c
  have hm' : m ≤ 50 * (bits.length + (d.stacks (expectedPort expected)).length + 1) := by
    simpa [hb6, hbexpected] using hm
  have hc6 : c.stacks 6 = bits := by simpa [hcst] using hb6
  refine ⟨SubexpSunflowerProgram.CountRecords.steps records +
    (n + (m + (2 * (c.stacks 6).length + 3))), ?_, e,
    Eval.seq (count_eval records d hin h7) (Eval.seq hb (Eval.seq hc (clear_eval 6 c))),
    ?_, ?_, ?_⟩
  · rw [hc6]
    have hcount := SubexpSunflowerProgram.CountRecords.steps_le_encoded records
    have hrecords := Encoding.length_encodeList_lower id records
    have hrecords' : records.length ≤ (Encoding.encodeList id records).length := by omega
    have hquad := Nat.mul_le_mul hrecords' hrecords'
    have hbits : bits.length ≤ (Encoding.encodeList id records).length :=
      hlength.trans hrecords'
    have hsum : bits.length + (d.stacks (expectedPort expected)).length + 1 ≤
        (Encoding.encodeList id records).length +
          (d.stacks (expectedPort expected)).length + 1 := by omega
    have hsumquad := Nat.mul_le_mul hsum hsum
    rw [FrontendProgram.initializeBound_eq] at hn
    let H := (Encoding.encodeList id records).length +
      (d.stacks (expectedPort expected)).length + 1
    have hH : 1 ≤ H := by dsimp [H]; omega
    have hEH : (Encoding.encodeList id records).length ≤ H := by dsimp [H]; omega
    have hRH : records.length ≤ H := hrecords'.trans hEH
    have hBH : bits.length ≤ H := hbits.trans hEH
    have hsq : H ≤ H ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ hH
    have hRsq : records.length ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hRH 2
    have hcount' : SubexpSunflowerProgram.CountRecords.steps records ≤ 7 * H ^ 2 := by
      have h7 := Nat.mul_le_mul_left 7 hsq
      omega
    have hn' : n ≤ 32 * H ^ 2 := by
      have h8 := Nat.mul_le_mul_left 8 hRsq
      have h14 := Nat.mul_le_mul_left 14 (hRH.trans hsq)
      have h10 : 10 ≤ 10 * H ^ 2 := by omega
      omega
    have hm'' : m ≤ 50 * H ^ 2 := by
      have hmH : m ≤ 50 * H := hm'.trans (Nat.mul_le_mul_left 50 (by
        dsimp [H]
        exact hsum))
      exact hmH.trans (Nat.mul_le_mul_left 50 hsq)
    have hclear : 2 * bits.length + 3 ≤ 5 * H ^ 2 := by
      have h5 := Nat.mul_le_mul_left 5 hsq
      omega
    change SubexpSunflowerProgram.CountRecords.steps records +
        (n + (m + (2 * bits.length + 3))) ≤ 200 * H ^ 2
    omega
  · funext i
    fin_cases i <;> simp [e, cleared, StackRoutines.clearStacks, hcst, hbst, a, counted, h6, h7]
  · simpa [e, cleared, readRegs, hb6, hbexpected, hvalue] using hc4
  · intro i hi hne
    have hi3 : 3 ≤ i.val := by omega
    have hi0 : i ≠ 0 := by intro h; subst i; simp at hi
    have hi1 : i ≠ 1 := by intro h; subst i; simp at hi
    have hh := (hcreg i hi hne).trans (hbreg i hi3)
    simpa [e, cleared, readRegs, a, counted, hi0, hi1] using hh

end Count

namespace FrameWriter

theorem escapeBits_append (a b : List Bool) :
    escapeBits (a ++ b) = escapeBits a ++ escapeBits b := by
  induction a with
  | nil => rfl
  | cons a as ih => simp [escapeBits, ih]

theorem frame_eq_escape (bits : List Bool) :
    Encoding.frame bits = escapeBits bits ++ [false] := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
      rw [Encoding.frame_cons, escapeBits, ih]
      simp only [List.cons_append]

theorem literalService_encode_cycle (b v p op : Bool) (code depth operands scratch : List Bool) :
    Trace literalService 5
      (cfg4 (some 9) v p op code depth operands (b :: scratch))
      (cfg4 (some 9) true true op code depth (true :: b :: operands) scratch) := by
  refine .cons (b := cfg4 (some 10) b true op code depth operands scratch) ?_ ?_
  · simp [step, execInstr, cfg4, readRegs]
  refine .cons (b := cfg4 (some 11) b true op code depth operands scratch) ?_ ?_
  · simp [step, execInstr, cfg4]
  refine .cons (b := cfg4 (some 12) b true op code depth (b :: operands) scratch) ?_ ?_
  · simp [step, execInstr, cfg4]
  refine .cons (b := cfg4 (some 13) true true op code depth (b :: operands) scratch) ?_ ?_
  · simp [step, execInstr, cfg4]
  refine .cons ?_ (.refl _)
  simp [step, execInstr, cfg4]

theorem literalService_encode_loop (scratch code depth operands : List Bool) (v p op : Bool) :
    Trace literalService (5 * scratch.length + 2)
      (cfg4 (some 9) v p op code depth operands scratch)
      (cfg4 (some 14) false false op code depth (escapeBits scratch.reverse ++ operands) []) := by
  induction scratch generalizing operands v p with
  | nil =>
      refine .cons (b := cfg4 (some 10) false false op code depth operands []) ?_ ?_
      · simp [step, execInstr, cfg4, readRegs]
      · refine .cons ?_ (.refl _)
        simp [step, execInstr, cfg4, escapeBits]
  | cons b bs ih =>
      have h := (literalService_encode_cycle b v p op code depth operands bs).trans
        (ih (true :: b :: operands) true true)
      have hn : 5 + (5 * bs.length + 2) = 5 * (b :: bs).length + 2 := by
        simp only [List.length_cons]
        omega
      simpa only [hn, List.reverse_cons, escapeBits_append, escapeBits,
        List.append_assoc, List.cons_append, List.nil_append] using h

theorem literalService_encode_trace (bits code depth operands : List Bool) (v p op : Bool) :
    Trace literalService (5 * bits.length + 7)
      (cfg4 (some 7) v p op code depth operands bits.reverse)
      (cfg4 none true false op code depth (true :: (Encoding.frame bits ++ operands)) []) := by
  have init : Trace literalService 2
      (cfg4 (some 7) v p op code depth operands bits.reverse)
      (cfg4 (some 9) false p op code depth (false :: operands) bits.reverse) := by
    refine .cons (b := cfg4 (some 8) false p op code depth operands bits.reverse) ?_ ?_
    · simp [step, execInstr, cfg4]
    · refine .cons ?_ (.refl _)
      simp [step, execInstr, cfg4]
  have loop := literalService_encode_loop bits.reverse code depth (false :: operands) false p op
  have finish : Trace literalService 3
      (cfg4 (some 14) false false op code depth (Encoding.frame bits ++ operands) [])
      (cfg4 none true false op code depth (true :: (Encoding.frame bits ++ operands)) []) := by
    refine .cons (b := cfg4 (some 15) true false op code depth (Encoding.frame bits ++ operands) []) ?_ ?_
    · simp [step, execInstr, cfg4]
    refine .cons (b := cfg4 (some 16) true false op code depth (true :: (Encoding.frame bits ++ operands)) []) ?_ ?_
    · simp [step, execInstr, cfg4]
    refine .cons ?_ (.refl _)
    simp [step, execInstr, cfg4]
  have loop' : Trace literalService (5 * bits.length + 2)
      (cfg4 (some 9) false p op code depth (false :: operands) bits.reverse)
      (cfg4 (some 14) false false op code depth (Encoding.frame bits ++ operands) []) := by
    simpa [List.length_reverse, List.reverse_reverse, frame_eq_escape,
      List.append_assoc] using loop
  have h := (init.trans loop').trans finish
  have hn : 2 + (5 * bits.length + 2) + 3 = 5 * bits.length + 7 := by omega
  simpa only [hn] using h


end FrameWriter

namespace Filter

theorem emitRecord_trace (bits source work output : List Bool) (v p selected : Bool) :
    Trace emitRecordProgram (5 * bits.length + 7)
      ((filterState v p selected source work output bits.reverse).withPC
        (some emitRecordProgram.entry))
      ((filterState true false selected source work
        (true :: (Encoding.frame bits ++ output)) []).withPC none) := by
  simpa only [emitRecordProgram, step, filterState, StructuredProgram.State.withPC,
    FrameWriter.cfg4] using
    FrameWriter.literalService_encode_trace bits source work output v p selected

theorem discardRecord_trace (bits source work output : List Bool) (v p selected : Bool) :
    Trace discardRecordProgram (2 * bits.length + 3)
      ((filterState v p selected source work output bits.reverse).withPC
        (some discardRecordProgram.entry))
      ((filterState false false selected source work output []).withPC none) := by
  have h := StackRoutines.clearProgram_trace (r := 3) (s := 4) 3 0 1
    (FrameWriter.triple v p selected)
    (FrameWriter.quadruple source work output bits.reverse)
  have hh := StackRoutines.halt_after_trace (StackRoutines.clearProgram (3 : Fin 4)
    (0 : Fin 3) 1) h 2 rfl rfl
  simpa [discardRecordProgram, StackRoutines.clearProgram, StackRoutines.clearResult,
    StackRoutines.clearStacks, filterState, StructuredProgram.State.withPC,
    readRegs, Nat.add_assoc] using hh

theorem resetFilterFlags_eval (v p selected : Bool)
    (source work output payload : List Bool) :
    StructuredProgram.Eval resetFilterFlags 3
      (filterState v p selected source work output payload)
      (filterState false true false source work output payload) := by
  have h0 : StructuredProgram.Eval (.atom (.set 0 false)) 1
      (filterState v p selected source work output payload)
      (filterState false p selected source work output payload) := by
    simpa [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr,
      filterState] using StructuredProgram.Eval.atom (.set 0 false)
        (filterState v p selected source work output payload)
  have h1 : StructuredProgram.Eval (.atom (.set 1 true)) 1
      (filterState false p selected source work output payload)
      (filterState false true selected source work output payload) := by
    simpa [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr,
      filterState] using StructuredProgram.Eval.atom (.set 1 true)
        (filterState false p selected source work output payload)
  have h2 : StructuredProgram.Eval (.atom (.set 2 false)) 1
      (filterState false true selected source work output payload)
      (filterState false true false source work output payload) := by
    simpa [StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr,
      filterState] using StructuredProgram.Eval.atom (.set 2 false)
        (filterState false true selected source work output payload)
  exact .seq h0 (.seq h1 h2)

/-- An actual measured branch: the kept record is encoded, and an omitted
record is consumed. Both paths leave the callback ready for the next record. -/
theorem emitIfSelected_eval (selected : Bool)
    (bits source work output : List Bool) (v p : Bool) :
    StructuredCalls.Eval emitIfSelected (emitIfSelectedSteps selected bits)
      (filterState v p selected source work output bits.reverse)
      (filterState false true false source work
        (if selected then true :: (Encoding.frame bits ++ output) else output) []) := by
  cases selected with
  | false =>
      have hc := StructuredCalls.Eval.call discardRecordProgram
        (discardRecord_trace bits source work output v p false)
      have hi := StructuredCalls.Eval.ite_false (yes := .call emitRecordProgram)
        (test := (2 : Fin 3)) (by rfl) hc
      have hs := hi.seq (StructuredCalls.Eval.base
        (resetFilterFlags_eval false false false source work output []))
      simpa [emitIfSelected, emitIfSelectedSteps, Nat.add_assoc] using hs
  | true =>
      have hc := StructuredCalls.Eval.call emitRecordProgram
        (emitRecord_trace bits source work output v p true)
      have hi := StructuredCalls.Eval.ite_true (no := .call discardRecordProgram)
        (test := (2 : Fin 3)) (by rfl) hc
      have hs := hi.seq (StructuredCalls.Eval.base
        (resetFilterFlags_eval true false true source work
          (true :: (Encoding.frame bits ++ output)) []))
      simpa [emitIfSelected, emitIfSelectedSteps, Nat.add_assoc] using hs

theorem emitIfSelected_trace (selected : Bool)
    (bits source work output : List Bool) (v p : Bool) :
    Trace emitIfSelectedProgram (emitIfSelectedSteps selected bits + 1)
      ((filterState v p selected source work output bits.reverse).withPC
        (some emitIfSelectedProgram.entry))
      ((filterState false true false source work
        (if selected then true :: (Encoding.frame bits ++ output) else output) []).withPC none) :=
  StructuredCalls.compiled_halt_trace
    (emitIfSelected_eval selected bits source work output v p) 3 2

theorem emitIfSelected_steps_le (selected : Bool) (bits : List Bool) :
    emitIfSelectedSteps selected bits + 1 ≤ 5 * bits.length + 12 := by
  unfold emitIfSelectedSteps
  split <;> omega

theorem filterVisits_result {r s : ℕ} (output : Fin s) (keep : List Bool → Bool)
    {records : List (List Bool)} {before after : StructuredProgram.State r s}
    (h : RecordPrograms.Visits (fun _ => false) (FilterEffect output keep)
      records before after)
    (acc : List (List Bool)) (hacc : before.stacks output = Encoding.encodeList id acc) :
    after.stacks output = Encoding.encodeList id ((records.filter keep).reverse ++ acc) := by
  induction h generalizing acc with
  | nil base => simpa using hacc
  | hit ht _ => cases ht
  | @miss bits records before middle after _ he _ ih =>
      cases hkeep : keep bits with
      | false =>
          have hm : middle.stacks output = Encoding.encodeList id acc := by
            simpa [hkeep, hacc] using he.output_eq
          simpa [List.filter_cons, hkeep] using ih acc hm
      | true =>
          have hm : middle.stacks output = Encoding.encodeList id (bits :: acc) := by
            simpa [hkeep, hacc, Encoding.encodeList] using he.output_eq
          simpa [List.filter_cons, hkeep, List.reverse_cons, List.append_assoc] using
            ih (bits :: acc) hm


end Filter

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_VisitedTape
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Passive absolute-coordinate instrumentation for the primitive machine.
The interval on every tape includes its initial input cells and every visited
head coordinate. The instrumentation never changes a primitive transition. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

open OAI.Algorithms.SubexponentialSAT.Computation
open scoped BigOperators

@[simp] theorem LocatedCfg.monitor_config {machine : PrimitiveMachine}
    (c : LocatedCfg machine) (config : machine.Cfg) :
    (c.monitor config).config = config := by
  cases hs : c.config.state with
  | inl answer => simp [LocatedCfg.monitor, hs]
  | inr q =>
      cases ht : machine.transition q (c.config.tapes (machine.scan q)).head with
      | inl answer => simp [LocatedCfg.monitor, hs, ht]
      | inr result =>
          obtain ⟨next, action⟩ := result
          simp [LocatedCfg.monitor, hs, ht]


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriorityProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.cleanLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.contains_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupClauses_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.dedupLiterals_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.equivalent_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.strictSubset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.subset_map _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFCodeTransport.tautology_map _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.formulaList_length _root_.OAI.Algorithms.SubexponentialSAT.ExecQuantitativeSparsify.literalList_set _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_core _root_.OAI.Algorithms.SubexponentialSAT.ExecSparsifyWorklist.choiceOfSelected_petals _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.NegatedCoreProgram.unitCode_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.dyadicWord_value _root_.OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram.unread_false _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpTautologyProgram.oppositePresent_encodeNat _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4 _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Concrete components of the sharp clause/core search from Appendix A.
The guard counts actual framed literals and executes the preserving subset tester.
The complete search and its polynomial resource bound are developed separately below. -/


namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.RecordSearch
open OAI.Algorithms.SubexponentialSAT.RecordPrograms StructuredCalls

theorem loop_run_with_miss_invariant {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop) (validPayload : List Bool → Prop)
    (contract : ∀ (bits tail : List Bool) (base : State r s),
      validPayload bits → invariant base →
      ∃ (n : ℕ) (next : State r s), n ≤ cost bits ∧
        (test bits = false → invariant next) ∧ effect bits base next ∧
        Eval callback n (state p base false true false tail bits.reverse)
          (state p next false true (test bits) tail []))
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (validRecords : ∀ bits ∈ records, validPayload bits) (valid : invariant base) :
    ∃ (n : ℕ) (next : State r s), n ≤ 1 + budget cost records ∧ (records.any test = false → invariant next) ∧
      Visits test effect records base next ∧
      Eval (loop p callback) n (afterTag p base records suffix)
        (state p next false true (records.any test) (unread test records suffix) []) := by
  induction records generalizing base with
  | nil =>
      refine ⟨1, base, by simp [budget], (fun _ => valid), Visits.nil _, ?_⟩
      apply Eval.while_false
      simp [afterTag]
  | cons bits rest ih =>
      let tail := Encoding.encodeList id rest ++ suffix
      obtain ⟨n, middle, hn, hmiddle, heffect, hcallback⟩ :=
        contract bits tail base (validRecords bits (by simp)) valid
      have hreader : Eval (reader p) (6 * bits.length + 4)
          (afterTag p base (bits :: rest) suffix)
          (state p base false true false tail bits.reverse) := by
        simpa [afterTag, tail] using reader_eval p base bits tail [] true true false
      have hguard : (afterTag p base (bits :: rest) suffix).regs p.tag = true := by
        simp [afterTag]
      cases ht : test bits with
      | true =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (state p middle false true true tail []) := by
            rw [ht]
            apply Eval.ite_true (by simp)
            exact set_tag_eval p middle false true true false tail []
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          have hfinish : Eval (loop p callback) 1
              (state p middle false true true tail [])
              (state p middle false true true tail []) := Eval.while_false (by simp)
          have hrun := Eval.while_true hguard hbody hfinish
          refine ⟨(6 * bits.length + 4 + (n + 2)) + 1 + 1, middle, ?_, (by simp [ht]),
            Visits.hit ht heffect, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht, tail] using hrun
      | false =>
          have hbranch : Eval
              (.ite p.found (atom (.set p.tag false)) (atom (.pop p.source p.tag p.present))) 2
              (state p middle false true (test bits) tail [])
              (afterTag p middle rest suffix) := by
            rw [ht]
            apply Eval.ite_false (by simp)
            exact pop_list_eval p middle rest suffix false true
          have hbody := Eval.seq hreader (Eval.seq hcallback hbranch)
          obtain ⟨m, next, hm, hnext, hhistory, hrest⟩ :=
            ih middle (fun item hi => validRecords item (by simp [hi])) (hmiddle ht)
          have hrun := Eval.while_true hguard hbody hrest
          refine ⟨(6 * bits.length + 4 + (n + 2)) + m + 1, next, ?_, (by simpa [ht] using hnext),
            Visits.miss ht heffect hhistory, ?_⟩
          · simp only [budget]
            omega
          · simpa [loop, body, unread, ht] using hrun

theorem iterate_run_with_miss_invariant {r s : ℕ} (p : Ports r s) (callback : Cmd r s)
    (test : List Bool → Bool) (cost : List Bool → ℕ) (invariant : State r s → Prop)
    (effect : List Bool → State r s → State r s → Prop) (validPayload : List Bool → Prop)
    (contract : ∀ (bits tail : List Bool) (base : State r s),
      validPayload bits → invariant base →
      ∃ (n : ℕ) (next : State r s), n ≤ cost bits ∧
        (test bits = false → invariant next) ∧ effect bits base next ∧
        Eval callback n (state p base false true false tail bits.reverse)
          (state p next false true (test bits) tail []))
    (records : List (List Bool)) (suffix : List Bool) (base : State r s)
    (validRecords : ∀ bits ∈ records, validPayload bits) (valid : invariant base)
    (v pr f : Bool) :
    ∃ (n : ℕ) (next : State r s), n ≤ 3 + budget cost records ∧ (records.any test = false → invariant next) ∧
      Visits test effect records base next ∧
      Eval (iterate p callback) n
        (state p base v pr f (Encoding.encodeList id records ++ suffix) [])
        (state p next false true (records.any test) (unread test records suffix) []) := by
  obtain ⟨n, next, hn, hnext, hhistory, hloop⟩ :=
    loop_run_with_miss_invariant p callback test cost invariant effect validPayload contract
      records suffix base validRecords valid
  refine ⟨1 + (1 + n), next, by omega, hnext, hhistory, ?_⟩
  exact Eval.seq (set_found_eval p base v pr f false _ [])
    (Eval.seq (pop_list_eval p base records suffix v pr) hloop)


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.RecordSearch


namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram

open OAI.Algorithms.SubexponentialSAT.BitProgram OAI.Algorithms.SubexponentialSAT.StructuredCalls

theorem masked_words (mask : List Bool) (C : Clause) :
    masked mask C = CoreMaskProgram.select mask C := by
  induction C generalizing mask with
  | nil => rfl
  | cons x xs ih => simp only [masked, CoreMaskProgram.select]; split <;> simp [ih]

namespace Guard

theorem widthStack_injective : Function.Injective widthStack := by decide

theorem subsetReg_injective : Function.Injective subsetReg := Fin.castAdd_injective 12 1

theorem subsetStack_injective : Function.Injective subsetStack := Fin.castAdd_injective 10 1

theorem copyClause_eval (d : Data) (h0 : d.stacks 0 = []) (h5 : d.stacks 5 = []) :
    Eval copyClause (7 * (d.stacks 9).length + 5) d (copied d) := by
  have h := ListRegisterProgram.copy_run (r := 13) (s := 11) 9 5 0 0 1
    (by decide) (by decide) (by decide) (by decide) d.regs d.stacks h0
  apply Eval.call
  simpa [copied, StackRoutines.copyStacks, h5] using h

theorem width_eval (C : Clause) (d : Data)
    (h5 : d.stacks 5 = Encoding.encodeList id C)
    (h6 : d.stacks 6 = []) (h7 : d.stacks 7 = []) (h3 : d.stacks 3 = []) :
    ∃ t ≤ 200 * ((Encoding.encodeList id C).length + (d.stacks 10).length + 1) ^ 2 + 1,
      ∃ e : Data, Eval width t d e ∧
        e.stacks = Function.update d.stacks 5 [] ∧
        e.regs 4 = decide (C.length = BinaryArithmetic.toNat (d.stacks 10)) := by
  let a := projectState id widthStack d
  obtain ⟨t, ht, b, hb, hbs, hbr, _⟩ :=
    SparsePriorityPrimitives.Count.countTest_eval 0 C a h5 h6 h7 h3
  let e := embedState id widthStack d b
  have he := eval_liftCommand_from_state (SparsePriorityPrimitives.Count.countTest 0) 5 5
    id widthStack d Function.injective_id widthStack_injective hb
  refine ⟨t + 1, by simpa [a, projectState, SparsePriorityPrimitives.Count.expectedPort,
    widthStack] using Nat.add_le_add_right ht 1, e, he, ?_, ?_⟩
  · funext i
    by_cases hi : ∃ j, widthStack j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [embedState_stack _ _ _ _ widthStack_injective j, hbs]
      fin_cases j <;> simp [a, projectState, widthStack]
    · rw [embedState_stack_frame _ _ _ _ _ hi]
      have hi5 : i ≠ 5 := fun h => hi ⟨5, h.symm⟩
      simp [hi5]
  · exact (embedState_register id widthStack d b Function.injective_id 4).trans hbr

theorem subset_eval (H C : Clause) (d : Data)
    (hH : d.stacks 8 = Encoding.encodeList id H)
    (hC : d.stacks 9 = Encoding.encodeList id C)
    (hwork : ∀ i : Fin 8, d.stacks (Fin.castAdd 3 i) = []) :
    ∃ t ≤ ExecClauseRelationsProgram.compareBound H C + 1,
      ∃ e : Data, Eval subset t d e ∧ e.stacks = d.stacks ∧
        e.regs 9 = ExecCNF.subset H C ∧ e.regs 12 = d.regs 12 := by
  let a := projectState subsetReg subsetStack d
  have ha : ExecClauseRelationsProgram.clean a := hwork
  obtain ⟨t, ht, b, hb, hclean, hresult, hframe, _, _⟩ :=
    ExecClauseRelationsProgram.compare_eval H C 0 1 a hH hC ha
  let e := embedState subsetReg subsetStack d b
  have he := eval_liftCommand_from_state (ExecClauseRelationsProgram.compare 0 1) 8 9
    subsetReg subsetStack d subsetReg_injective subsetStack_injective hb
  refine ⟨t + 1, Nat.add_le_add_right ht 1, e, he, ?_, ?_, ?_⟩
  · funext i
    by_cases hi : ∃ j, subsetStack j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [embedState_stack _ _ _ _ subsetStack_injective j]
      fin_cases j
      · exact (hclean 0).trans (hwork 0).symm
      · exact (hclean 1).trans (hwork 1).symm
      · exact (hclean 2).trans (hwork 2).symm
      · exact (hclean 3).trans (hwork 3).symm
      · exact (hclean 4).trans (hwork 4).symm
      · exact (hclean 5).trans (hwork 5).symm
      · exact (hclean 6).trans (hwork 6).symm
      · exact (hclean 7).trans (hwork 7).symm
      · exact hframe 0
      · exact hframe 1
    · exact embedState_stack_frame _ _ _ _ _ hi
  · exact (embedState_register subsetReg subsetStack d b subsetReg_injective 9).trans hresult
  · exact embedState_register_frame _ _ _ _ _ (by decide)

theorem command_eval (H C : Clause) (d : Data)
    (hH : d.stacks 8 = Encoding.encodeList id H)
    (hC : d.stacks 9 = Encoding.encodeList id C)
    (hwork : ∀ i : Fin 8, d.stacks (Fin.castAdd 3 i) = []) :
    ∃ t ≤ 400 * ((Encoding.encodeList id H).length + (Encoding.encodeList id C).length +
        (d.stacks 10).length + 1) ^ 2,
      ∃ e : Data, Eval command t d e ∧ e.stacks = d.stacks ∧
        e.regs 12 = (decide (C.length = BinaryArithmetic.toNat (d.stacks 10)) &&
          ExecCNF.subset H C) := by
  let a := copied d
  have ha5 : a.stacks 5 = Encoding.encodeList id C := by simp [a, copied, hC]
  have haw (i : Fin 8) (hi : i.val ≠ 5) : a.stacks (Fin.castAdd 3 i) = [] := by
    have hi' : Fin.castAdd 3 i ≠ (5 : Fin 11) := fun h => hi (congrArg Fin.val h)
    simpa [a, copied, hi'] using hwork i
  obtain ⟨t, ht, b, hb, hbs, hb4⟩ := width_eval C a ha5
    (haw 6 (by decide)) (haw 7 (by decide)) (haw 3 (by decide))
  have hbstate : b.stacks = d.stacks := by
    rw [hbs]
    funext i
    by_cases hi : i = 5
    · subst i; simpa using (hwork 5).symm
    · simp [a, copied, hi]
  let c := (StructuredProgram.Atom.copy (r := 13) (s := 11) 12 4).eval b
  have hcs : c.stacks = d.stacks := hbstate
  have hc12 : c.regs 12 = decide (C.length = BinaryArithmetic.toNat (d.stacks 10)) := by
    simpa [c, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.withPC, StructuredProgram.State.ofCfg, execInstr, a, copied] using hb4
  obtain ⟨u, hu, z, hz, hzs, hz9, hz12⟩ := subset_eval H C c
    (by simpa only [hcs] using hH) (by simpa only [hcs] using hC)
    (by simpa only [hcs] using hwork)
  let e := (StructuredProgram.Atom.band (r := 13) (s := 11) 12 12 9).eval z
  refine ⟨(7 * (d.stacks 9).length + 5) + (t + (1 + (u + 1))), ?_, e,
    (copyClause_eval d (hwork 0) (hwork 5)).seq
      (hb.seq ((Eval.base (.atom _ _)).seq (hz.seq (Eval.base (.atom _ _))))),
    hzs.trans hcs, ?_⟩
  · rw [hC]
    have ha10 : a.stacks 10 = d.stacks 10 := by simp [a, copied]
    rw [ha10] at ht
    unfold ExecClauseRelationsProgram.compareBound at hu
    let L := (Encoding.encodeList id H).length + (Encoding.encodeList id C).length +
      (d.stacks 10).length + 1
    have hwidth : (Encoding.encodeList id C).length + (d.stacks 10).length + 1 ≤ L := by omega
    have hcore : (Encoding.encodeList id H).length + 1 ≤ L := by omega
    have hclause : (Encoding.encodeList id C).length + 1 ≤ L := by omega
    have hsq := Nat.pow_le_pow_left hwidth 2
    have hprod := Nat.mul_le_mul hcore hclause
    have hL : 1 ≤ L := by omega
    have hLSq : L ≤ L ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right L hL
    have ht' : t ≤ 200 * L ^ 2 + 1 :=
      ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 200 hsq) 1)
    have hu' : u ≤ 80 * L ^ 2 + 1 := by
      apply hu.trans
      simpa only [Nat.mul_assoc, pow_two] using
        Nat.add_le_add_right (Nat.mul_le_mul_left 80 hprod) 1
    have hclauseSq : (Encoding.encodeList id C).length ≤ L ^ 2 :=
      (by omega : (Encoding.encodeList id C).length ≤ L).trans hLSq
    change _ ≤ 400 * L ^ 2
    omega
  · simp [e, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr, hz12, hc12, hz9]

end Guard

namespace Filter

theorem guard_eval (H C : Clause) (width source output : List Bool) (regs : Regs) :
    ∃ t ≤ 400 * ((clauseCode H).length + (clauseCode C).length + width.length + 1) ^ 2 + 1,
      ∃ rf : Regs, Eval guard t
        (state regs (clauseCode H) width source output [] (clauseCode C))
        (state rf (clauseCode H) width source output [] (clauseCode C)) ∧
      rf 12 = (decide (C.length = BinaryArithmetic.toNat width) && ExecCNF.subset H C) := by
  let d := state regs (clauseCode H) width source output [] (clauseCode C)
  let a := projectState guardReg guardStack d
  obtain ⟨t, ht, b, hb, hbs, hbr⟩ := Guard.command_eval H C a rfl rfl (by intro i; fin_cases i <;> rfl)
  let e := embedState guardReg guardStack d b
  have hr : Function.Injective guardReg := Fin.castAdd_injective 13 3
  have hs : Function.Injective guardStack := Fin.castAdd_injective 11 3
  have he := eval_liftCommand_from_state Guard.command 9 9 guardReg guardStack d hr hs hb
  have hes : e.stacks = d.stacks := by
    funext i
    by_cases hi : ∃ j, guardStack j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [embedState_stack _ _ _ _ hs j, hbs]
      rfl
    · exact embedState_stack_frame _ _ _ _ _ hi
  have heq : e = state e.regs (clauseCode H) width source output [] (clauseCode C) :=
    congrArg₂ StructuredProgram.State.mk rfl hes
  refine ⟨t + 1, Nat.add_le_add_right ht 1, e.regs, heq ▸ he, ?_⟩
  exact (embedState_register guardReg guardStack d b hr 12).trans hbr

theorem transfer_in (regs : Regs) (core width source output bits : List Bool) :
    Eval (transfer 13 9) (3 * bits.length + 3)
      (state regs core width source output bits.reverse [])
      (state (readRegs regs 0 1 none) core width source output [] bits) := by
  have h := ListRegisterProgram.transfer_run (r := 16) (s := 14) 13 9 0 1
    (by decide) (by decide) regs (state regs core width source output bits.reverse []).stacks
  have hs : StackRoutines.transferStacks 13 9
      (state regs core width source output bits.reverse []).stacks =
      (state (readRegs regs 0 1 none) core width source output [] bits).stacks := by
    funext i
    fin_cases i <;> simp [state, StackRoutines.transferStacks]
  apply Eval.call
  rw [hs] at h
  simpa [ListRegisterProgram.Run, state, StructuredProgram.State.withPC] using h

theorem transfer_out (regs : Regs) (core width source output bits : List Bool) :
    Eval (transfer 9 13) (3 * bits.length + 3)
      (state regs core width source output [] bits)
      (state (readRegs regs 0 1 none) core width source output bits.reverse []) := by
  have h := ListRegisterProgram.transfer_run (r := 16) (s := 14) 9 13 0 1
    (by decide) (by decide) regs (state regs core width source output [] bits).stacks
  have hs : StackRoutines.transferStacks 9 13
      (state regs core width source output [] bits).stacks =
      (state (readRegs regs 0 1 none) core width source output bits.reverse []).stacks := by
    funext i
    fin_cases i <;> simp [state, StackRoutines.transferStacks]
  apply Eval.call
  rw [hs] at h
  simpa [ListRegisterProgram.Run, state, StructuredProgram.State.withPC] using h

theorem emitReg_injective : Function.Injective emitReg := by decide

theorem emitStack_injective : Function.Injective emitStack := by decide

private theorem embed_emit (regs : Regs) (v p f : Bool)
    (core width source₀ output₀ payload₀ source output payload clause : List Bool) :
    embedState emitReg emitStack (state regs core width source₀ output₀ payload₀ [])
      (SparsePriorityPrimitives.Filter.filterState v p f source clause output payload) =
      state (flags regs v p f) core width source output payload clause := by
  apply embedState_eq_of_ports _ _ _ _ _ emitReg_injective emitStack_injective
  · intro i; fin_cases i <;> simp [emitReg, flags, state, SparsePriorityPrimitives.Filter.filterState]
  · intro i hi
    have h13 : i ≠ 13 := fun h => hi ⟨0, h.symm⟩
    have h14 : i ≠ 14 := fun h => hi ⟨1, h.symm⟩
    have h15 : i ≠ 15 := fun h => hi ⟨2, h.symm⟩
    simp [state, flags, h13, h14, h15]
  · intro i; fin_cases i <;> rfl
  · intro i hi
    have h11 : i ≠ 11 := fun h => hi ⟨0, h.symm⟩
    have h9 : i ≠ 9 := fun h => hi ⟨1, h.symm⟩
    have h12 : i ≠ 12 := fun h => hi ⟨2, h.symm⟩
    have h13 : i ≠ 13 := fun h => hi ⟨3, h.symm⟩
    fin_cases i <;> simp_all [state]

theorem emit_eval (regs : Regs) (bits core width source output : List Bool) :
    Eval emit (SparsePriorityPrimitives.Filter.emitIfSelectedSteps (regs 15) bits + 1)
      (state regs core width source output bits.reverse [])
      (state (flags regs false true false) core width source
        (if regs 15 then true :: (Encoding.frame bits ++ output) else output) [] []) := by
  have h := eval_call_lifted SparsePriorityPrimitives.Filter.emitIfSelectedProgram emitReg emitStack
    (state regs core width source output bits.reverse []) emitReg_injective emitStack_injective
    (SparsePriorityPrimitives.Filter.emitIfSelected_trace (regs 15) bits source [] output (regs 13) (regs 14))
  simpa only [embed_emit, flags_self, emit] using h

theorem callback_eval (H C : Clause) (width source output : List Bool) (regs : Regs) :
    ∃ t ≤ cost H width (clauseCode C), ∃ rf : Regs,
      rf 13 = false ∧ rf 14 = true ∧ rf 15 = false ∧
      Eval callback t
        (state regs (clauseCode H) width source output (clauseCode C).reverse [])
        (state rf (clauseCode H) width source
          (if decide (C.length = BinaryArithmetic.toNat width) && ExecCNF.subset H C
            then true :: (Encoding.frame (clauseCode C) ++ output) else output) [] []) := by
  obtain ⟨t, ht, rg, hg, hr⟩ := guard_eval H C width source output (readRegs regs 0 1 none)
  let selected := Function.update rg 15 (rg 12)
  have hset : Eval (.base (.atom (.copy 15 12))) 1
      (state rg (clauseCode H) width source output [] (clauseCode C))
      (state selected (clauseCode H) width source output [] (clauseCode C)) := .base (.atom _ _)
  let restored := readRegs selected 0 1 none
  have hs : restored 15 = (decide (C.length = BinaryArithmetic.toNat width) &&
      ExecCNF.subset H C) := by simp [restored, selected, readRegs, hr]
  have he := emit_eval restored (clauseCode C) (clauseCode H) width source output
  rw [hs] at he
  have hfull := (transfer_in regs (clauseCode H) width source output (clauseCode C)).seq
    (hg.seq (hset.seq ((transfer_out selected (clauseCode H) width source output (clauseCode C)).seq he)))
  refine ⟨_, ?_, flags restored false true false, by simp [flags], by simp [flags],
    by simp [flags], hfull⟩
  have hem := SparsePriorityPrimitives.Filter.emitIfSelected_steps_le
    (decide (C.length = BinaryArithmetic.toNat width) && ExecCNF.subset H C) (clauseCode C)
  dsimp [cost]
  have hsquare := Nat.le_self_pow (by decide : 2 ≠ 0)
    ((clauseCode H).length + (clauseCode C).length + width.length + 1)
  omega

theorem record_state (regs : Regs) (core width source output payload clause tail bits : List Bool)
    (v p f : Bool) :
    RecordPrograms.state ports (state regs core width source output payload clause)
      v p f tail bits = state (flags regs v p f) core width tail output bits clause := by
  apply congrArg₂ StructuredProgram.State.mk rfl
  funext i
  fin_cases i <;> simp [ports, state]

theorem callback_contract (H : Clause) (width : List Bool) :
    RecordPrograms.CallbackContractWithOn ports callback (fun _ => false) (cost H width)
      (Ready H width) (SparsePriorityPrimitives.Filter.FilterEffect 12 (keep H width))
      (fun bits => ∃ C : Clause, bits = clauseCode C) := by
  intro bits tail base hbits hbase
  obtain ⟨C, rfl⟩ := hbits
  obtain ⟨regs, source, output, payload, rfl⟩ := hbase.shape
  obtain ⟨t, ht, rf, h13, h14, h15, he⟩ :=
    callback_eval H C width tail output (flags regs false true false)
  let out := if decide (C.length = BinaryArithmetic.toNat width) && ExecCNF.subset H C
    then true :: (Encoding.frame (clauseCode C) ++ output) else output
  let next := state rf (clauseCode H) width [] out [] []
  have hf : flags rf false true false = rf := by
    simpa only [h13, h14, h15] using flags_self rf
  refine ⟨t, next, ht, ⟨rf, [], out, [], rfl⟩, ?_, ?_⟩
  · constructor
    simp [next, out, state]
  · simpa only [next, record_state, hf] using he

theorem formulaCode_records (F : Formula) :
    formulaCode F = Encoding.encodeList id (records F) := by
  induction F with
  | nil => rfl
  | cons C F ih => simpa [formulaCode, records, Encoding.encodeList] using ih

theorem filter_records (F : Formula) (H : Clause) (width : List Bool) :
    (records F).filter (keep H width) = records (result F H width) := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    simp only [records, result] at ih
    cases h : decide (C.length = BinaryArithmetic.toNat width) && ExecCNF.subset H C <;>
      simp [records, result, h, ih]

theorem scan_eval (F : Formula) (H : Clause) (width : List Bool)
    (acc : List (List Bool)) (regs : Regs) :
    ∃ t ≤ 3 + RecordPrograms.budget (cost H width) (records F), ∃ rf : Regs,
      Eval scan t
        (state regs (clauseCode H) width (formulaCode F) (Encoding.encodeList id acc) [] [])
        (state rf (clauseCode H) width []
          (Encoding.encodeList id ((records (result F H width)).reverse ++ acc)) [] []) := by
  let d := state regs (clauseCode H) width (formulaCode F) (Encoding.encodeList id acc) [] []
  have hvalid : ∀ bits ∈ records F, ∃ C : Clause, bits = clauseCode C := by
    intro bits hb
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hb
    exact ⟨C, rfl⟩
  obtain ⟨t, next, ht, hnext, hhistory, he⟩ := RecordPrograms.iterate_run_with_on
    ports callback (fun _ => false) (cost H width) (Ready H width)
    (SparsePriorityPrimitives.Filter.FilterEffect 12 (keep H width))
    (fun bits => ∃ C : Clause, bits = clauseCode C) (callback_contract H width)
    (records F) [] d hvalid ⟨regs, _, _, [], rfl⟩ (regs 13) (regs 14) (regs 15)
  have hout := SparsePriorityPrimitives.Filter.filterVisits_result 12 (keep H width) hhistory acc
    (show d.stacks 12 = _ from rfl)
  obtain ⟨rf, source, output, payload, rfl⟩ := hnext.shape
  have hout' : output = Encoding.encodeList id ((records (result F H width)).reverse ++ acc) := by
    simpa [d, state, filter_records] using hout
  have hany : (records F).any (fun _ => false) = false := by simp
  refine ⟨t, ht, flags rf false true false, ?_⟩
  simpa only [scan, d, List.append_nil, record_state, flags_self, ← formulaCode_records,
    hany, SparsePriorityPrimitives.Filter.unread_false, hout'] using he


theorem member_length_le (records : List (List Bool)) (bits : List Bool) (h : bits ∈ records) :
    bits.length ≤ (Encoding.encodeList id records).length := by
  induction records with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · rw [Encoding.length_encodeList_cons]
      simp only [id_eq]
      omega
    · exact (ih h).trans (by rw [Encoding.length_encodeList_cons]; omega)

theorem budget_le (records : List (List Bool)) (H : Clause) (width : List Bool) :
    3 + RecordPrograms.budget (cost H width) records ≤
      600 * ((clauseCode H).length + (Encoding.encodeList id records).length +
        width.length + 1) ^ 3 := by
  let L := (clauseCode H).length + (Encoding.encodeList id records).length + width.length + 1
  have hc : ∀ bits ∈ records, cost H width bits ≤ 0 * bits.length + 500 * L ^ 2 := by
    intro bits hb
    have hlen := member_length_le records bits hb
    simp only [Nat.zero_mul, Nat.zero_add, cost]
    exact Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left (by dsimp [L]; omega) 2)
  have hb := RecordPrograms.program_budget_le_input (cost H width) records 0 (500 * L ^ 2) hc
  change 4 + RecordPrograms.budget (cost H width) records ≤
    (0 + 500 * L ^ 2 + 17) * ((Encoding.encodeList id records).length + 1) at hb
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hinput : (Encoding.encodeList id records).length + 1 ≤ L := by dsimp [L]; omega
  have hm := Nat.mul_le_mul_left (500 * L ^ 2 + 17) hinput
  have hsq : 1 ≤ L ^ 2 := one_le_pow₀ hL
  change _ ≤ 600 * L ^ 3
  nlinarith

theorem scan_polynomial (F : Formula) (H : Clause) (width : List Bool)
    (acc : List (List Bool)) (regs : Regs) :
    ∃ t ≤ 600 * ((clauseCode H).length + (formulaCode F).length + width.length + 1) ^ 3,
      ∃ rf : Regs, Eval scan t
        (state regs (clauseCode H) width (formulaCode F) (Encoding.encodeList id acc) [] [])
        (state rf (clauseCode H) width []
          (Encoding.encodeList id ((records (result F H width)).reverse ++ acc)) [] []) := by
  obtain ⟨t, ht, rf, he⟩ := scan_eval F H width acc regs
  refine ⟨t, ht.trans ?_, rf, he⟩
  simpa only [← formulaCode_records] using budget_le (records F) H width


theorem startOutput_eval (regs : Regs) (core width source : List Bool) :
    Eval startOutput 2 (state regs core width source [] [] [])
      (state (Function.update regs 0 false) core width source [false] [] []) := by
  have h := (Eval.base (StructuredProgram.Eval.atom
    (StructuredProgram.Atom.set (r := 16) (s := 14) 0 false)
    (state regs core width source [] [] []))).seq
    (Eval.base (StructuredProgram.Eval.atom (StructuredProgram.Atom.push 12 0)
      ((StructuredProgram.Atom.set 0 false).eval (state regs core width source [] [] []))))
  convert h using 1
  · rfl
  · apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [state, StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg, execInstr]

theorem command_eval (F : Formula) (H : Clause) (width : List Bool) (regs : Regs) :
    ∃ t ≤ 600 * ((clauseCode H).length + (formulaCode F).length + width.length + 1) ^ 3 + 2,
      ∃ rf : Regs, Eval command t
        (state regs (clauseCode H) width (formulaCode F) [] [] [])
        (state rf (clauseCode H) width []
          (formulaCode ((result F H width).reverse)) [] []) := by
  obtain ⟨t, ht, rf, he⟩ := scan_polynomial F H width [] (Function.update regs 0 false)
  refine ⟨2 + t, by omega, rf, ?_⟩
  have hfull := (startOutput_eval regs (clauseCode H) width (formulaCode F)).seq he
  simpa [command, formulaCode_records, records, List.map_reverse] using hfull


end Filter

namespace CountThreshold

/-- Compare a scanned family's exact size with a binary threshold without expanding
that threshold to unary. The only unary count has length bounded by the input. -/
theorem command_eval (records : List (List Bool)) (d : Data)
    (hin : d.stacks 5 = Encoding.encodeList id records)
    (h6 : d.stacks 6 = []) (h7 : d.stacks 7 = []) (h8 : d.stacks 8 = []) :
    ∃ t ≤ 300 * ((Encoding.encodeList id records).length + (d.stacks 4).length + 1) ^ 2,
      ∃ e : Data, Eval command t d e ∧ e.stacks = Function.update d.stacks 5 [] ∧
        e.regs 4 = decide (BinaryArithmetic.toNat (d.stacks 4) ≤ records.length) := by
  let a := SparsePriorityPrimitives.Count.counted records d
  have ha7 : a.stacks 7 = Encoding.encodeNat records.length := by
    simp [a, SparsePriorityPrimitives.Count.counted]
  have ha5 : a.stacks 5 = [] := by simp [a, SparsePriorityPrimitives.Count.counted]
  have ha6 : a.stacks 6 = [] := by simpa [a, SparsePriorityPrimitives.Count.counted] using h6
  have ha8 : a.stacks 8 = [] := by simpa [a, SparsePriorityPrimitives.Count.counted] using h8
  obtain ⟨t, ht, bits, b, hb, hvalue, hlength, hbs, _⟩ :=
    SparsePriorityPrimitives.Count.toBinary_eval records.length a ha7 ha5 ha6 ha8
  have hb5 : b.stacks 5 = [] := by simp [hbs, a, SparsePriorityPrimitives.Count.counted]
  have hb6 : b.stacks 6 = bits := by simp [hbs]
  have hb7 : b.stacks 7 = [] := by simp [hbs]
  have hb8 : b.stacks 8 = [] := by simpa [hbs, a, SparsePriorityPrimitives.Count.counted] using h8
  have hb4 : b.stacks 4 = d.stacks 4 := by simp [hbs, a, SparsePriorityPrimitives.Count.counted]
  obtain ⟨u, hu, c, hc, hcs, hc0, _⟩ := SparsePriorityPrimitives.Count.less_eval 6 4 b
    (by decide) (by decide) hb5 hb7 hb8
  let z := (StructuredProgram.Atom.bnot (r := 13) (s := 9) 4 0).eval c
  let e := SparsePriorityPrimitives.Tuple.cleared 6 z
  have hc6 : c.stacks 6 = bits := by simpa [hcs] using hb6
  have hz6 : z.stacks 6 = bits := hc6
  have hu' : u ≤ 20 * (bits.length + (d.stacks 4).length + 1) := by
    simpa only [hb6, hb4] using hu
  refine ⟨SubexpSunflowerProgram.CountRecords.steps records +
    (t + (u + (1 + (2 * (z.stacks 6).length + 3)))), ?_, e,
    (SparsePriorityPrimitives.Count.count_eval records d hin h7).seq
      (hb.seq (hc.seq ((Eval.base (.atom _ _)).seq (SparsePriorityPrimitives.Tuple.clear_eval 6 z)))),
    ?_, ?_⟩
  · rw [hz6]
    have hcount := SubexpSunflowerProgram.CountRecords.steps_le_encoded records
    have hrecords := Encoding.length_encodeList_lower id records
    have hrecords' : records.length ≤ (Encoding.encodeList id records).length := by omega
    have hbits : bits.length ≤ (Encoding.encodeList id records).length :=
      hlength.trans hrecords'
    let H := (Encoding.encodeList id records).length + (d.stacks 4).length + 1
    have hH : 1 ≤ H := by dsimp [H]; omega
    have hEH : (Encoding.encodeList id records).length ≤ H := by dsimp [H]; omega
    have hRH : records.length ≤ H := hrecords'.trans hEH
    have hBH : bits.length ≤ H := hbits.trans hEH
    have hsq : H ≤ H ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right H hH
    have hRsq : records.length ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hRH 2
    have hcount' : SubexpSunflowerProgram.CountRecords.steps records ≤ 7 * H ^ 2 := by
      have h7 := Nat.mul_le_mul_left 7 hsq
      omega
    rw [FrontendProgram.initializeBound_eq] at ht
    have ht' : t ≤ 32 * H ^ 2 := by
      have h8 := Nat.mul_le_mul_left 8 hRsq
      have h14 := Nat.mul_le_mul_left 14 (hRH.trans hsq)
      have h10 : 10 ≤ 10 * H ^ 2 := by omega
      omega
    have hsum : bits.length + (d.stacks 4).length + 1 ≤ H := by
      dsimp [H]
      omega
    have hu'' : u ≤ 20 * H ^ 2 :=
      (hu'.trans (Nat.mul_le_mul_left 20 hsum)).trans (Nat.mul_le_mul_left 20 hsq)
    have hclear : 1 + (2 * bits.length + 3) ≤ 6 * H ^ 2 := by
      have h6 := Nat.mul_le_mul_left 6 hsq
      omega
    change SubexpSunflowerProgram.CountRecords.steps records +
      (t + (u + (1 + (2 * bits.length + 3)))) ≤ 300 * H ^ 2
    omega
  · funext i
    fin_cases i <;>
      simp [e, z, SparsePriorityPrimitives.Tuple.cleared, StackRoutines.clearStacks,
        StructuredProgram.Atom.eval, StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg, execInstr,
        hcs, hbs, a, SparsePriorityPrimitives.Count.counted, h6, h7]
  · have hnot : (!decide (records.length < BinaryArithmetic.toNat (d.stacks 4))) =
        decide (BinaryArithmetic.toNat (d.stacks 4) ≤ records.length) := by
      by_cases h : records.length < BinaryArithmetic.toNat (d.stacks 4)
      · simp [h, Nat.not_le_of_lt h]
      · have hh : BinaryArithmetic.toNat (d.stacks 4) ≤ records.length := by omega
        simp [h, hh]
    simpa [e, z, SparsePriorityPrimitives.Tuple.cleared, readRegs, StructuredProgram.Atom.eval,
      StructuredProgram.Atom.instr, StructuredProgram.State.withPC,
      StructuredProgram.State.ofCfg, execInstr, hc0, hb6, hb4, hvalue] using hnot

end CountThreshold

namespace Mask

theorem applyMask_eval (C : Clause) (mask : List Bool) (regs : Regs) :
    ∃ t ≤ CoreMaskProgram.runtimeBound C + 1, ∃ rf : Regs,
      Eval applyMask t (state regs (Encoding.encodeList id C) mask [])
        (state rf [] (mask.drop C.length) (Encoding.encodeList id (masked mask C))) := by
  obtain ⟨t, ht, he⟩ := CoreMaskProgram.call_eval C [] mask (regs 0) (regs 1) (regs 2) (regs 3)
  let d := state regs (Encoding.encodeList id C) mask []
  let b := CoreMaskProgram.state false false false false [] (mask.drop C.length) []
    (Encoding.encodeList id (CoreMaskProgram.select mask C))
  have hs : projectState regPort id d =
      CoreMaskProgram.state (regs 0) (regs 1) (regs 2) (regs 3)
        (Encoding.encodeList id C ++ []) mask [] [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> simp [d, state,
        CoreMaskProgram.stackData]
  have hr : Function.Injective regPort := Fin.castAdd_injective 4 4
  have hl := eval_liftCommand_from_state (.call CoreMaskProgram.program) 0 3 regPort id d
    hr Function.injective_id (hs.symm ▸ he)
  let e := embedState regPort id d b
  have heq : e = state e.regs [] (mask.drop C.length)
      (Encoding.encodeList id (masked mask C)) := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    apply (Function.injective_id.extend_apply b.stacks d.stacks i).trans
    fin_cases i <;> simp [b, CoreMaskProgram.state, CoreMaskProgram.stackData, masked_words]
  exact ⟨t + 1, Nat.add_le_add_right ht 1, e.regs, heq ▸ hl⟩

theorem command_eval (C : Clause) (mask : List Bool) (regs : Regs) :
    ∃ t ≤ CoreMaskProgram.runtimeBound C + 4 * mask.length + 4,
      ∃ rf : Regs, Eval (command mask) t (state regs (Encoding.encodeList id C) [] [])
        (state rf [] [] (Encoding.encodeList id (masked mask C))) := by
  obtain ⟨ra, ha⟩ := ArithmeticExpressionSupport.pushWord_eval
    (1 : Fin 4) mask (state regs (Encoding.encodeList id C) [] [])
  have ha' : Eval (ArithmeticExpressionSupport.pushWord 1 mask) (2 * mask.length)
      (state regs (Encoding.encodeList id C) [] []) (state ra (Encoding.encodeList id C) mask []) := by
    convert ha using 1
    all_goals try with_reducible_and_instances rfl
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [state]
  obtain ⟨t, ht, rf, he⟩ := applyMask_eval C mask ra
  have hc := ArithmeticExpressionSupport.clear_eval (1 : Fin 4)
    (state rf [] (mask.drop C.length) (Encoding.encodeList id (masked mask C)))
  have hc' : Eval (ArithmeticExpressionSupport.clearCmd 1)
      (2 * (mask.drop C.length).length + 3)
      (state rf [] (mask.drop C.length) (Encoding.encodeList id (masked mask C)))
      (state (readRegs rf 0 1 none) [] [] (Encoding.encodeList id (masked mask C))) := by
    convert hc using 1
    · simp [state]
    · apply congrArg₂ StructuredProgram.State.mk rfl
      funext i
      fin_cases i <;> simp [state]
  refine ⟨2 * mask.length + (t + (2 * (mask.drop C.length).length + 3)), ?_,
    readRegs rf 0 1 none, ha'.seq (he.seq hc')⟩
  simp only [List.length_drop]
  omega

end Mask

namespace Selector

private theorem embed_stacks_eq {r s R S : ℕ} (register : Fin r → Fin R)
    (stack : Fin s → Fin S) (d : State R S) (b : State r s)
    (hs : Function.Injective stack) (out : Fin S → List Bool)
    (hports : ∀ j, b.stacks j = out (stack j))
    (hframe : ∀ i, (¬ ∃ j, stack j = i) → d.stacks i = out i) :
    (embedState register stack d b).stacks = out := by
  funext i
  by_cases hi : ∃ j, stack j = i
  · obtain ⟨j, rfl⟩ := hi
    exact (embedState_stack register stack d b hs j).trans (hports j)
  · exact (embedState_stack_frame register stack d b i hi).trans (hframe i hi)

theorem copy_eval (source target : Fin 24) (d : Data)
    (hs : source ≠ target) (hs8 : source ≠ 8) (ht8 : (8 : Fin 24) ≠ target)
    (h8 : d.stacks 8 = []) (ht : d.stacks target = []) :
    Eval (copy source target) (7 * (d.stacks source).length + 5) d
      ⟨readRegs d.regs 0 1 none, Function.update d.stacks target (d.stacks source)⟩ := by
  have h := ListRegisterProgram.copy_run source target 8 (0 : Fin 24) 1
    hs hs8 ht8 (by decide) d.regs d.stacks h8
  apply Eval.call
  simpa [ListRegisterProgram.Run, StructuredProgram.State.withPC,
    StackRoutines.copyStacks, ht] using h

theorem transfer_eval (source target : Fin 24) (d : Data) (h : source ≠ target) :
    Eval (transfer source target) (3 * (d.stacks source).length + 3) d
      ⟨readRegs d.regs 0 1 none, StackRoutines.transferStacks source target d.stacks⟩ := by
  apply Eval.call
  exact ListRegisterProgram.transfer_run source target (0 : Fin 24) 1 h (by decide)
    d.regs d.stacks

theorem clear_eval (port : Fin 24) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d
      ⟨readRegs d.regs 0 1 none, Function.update d.stacks port []⟩ := by
  apply Eval.call
  exact ListRegisterProgram.clear_run port (0 : Fin 24) 1 d.regs d.stacks

theorem maskStack_injective : Function.Injective maskStack := by decide

theorem maskCall_eval (mask : List Bool) (C : Clause) (d : Data)
    (h10 : d.stacks 10 = Encoding.encodeList id C) (h11 : d.stacks 11 = [])
    (h8 : d.stacks 8 = []) (h9 : d.stacks 9 = []) :
    ∃ t ≤ CoreMaskProgram.runtimeBound C + 4 * mask.length + 5, ∃ e : Data,
      Eval (maskCall mask) t d e ∧
      e.stacks = Function.update (Function.update d.stacks 10 []) 9
        (Encoding.encodeList id (masked mask C)) ∧
      (∀ i : Fin 24, 8 ≤ i.val → e.regs i = d.regs i) := by
  let a := projectState (Fin.castAdd 16) maskStack d
  have ha : a = Mask.state a.regs (Encoding.encodeList id C) [] [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [maskStack, h10, h11, h8, h9]
  obtain ⟨t, ht, rf, he⟩ := Mask.command_eval C mask a.regs
  rw [← ha] at he
  let b := Mask.state rf [] [] (Encoding.encodeList id (masked mask C))
  let e := embedState (Fin.castAdd 16) maskStack d b
  refine ⟨t + 1, by omega, e, eval_liftCommand_from_state _ 0 3
    (Fin.castAdd 16) maskStack d (Fin.castAdd_injective 8 16) maskStack_injective he, ?_, ?_⟩
  · apply embed_stacks_eq _ _ _ _ maskStack_injective
    · intro j
      fin_cases j <;> simp [b, Mask.state, maskStack, h11, h8]
    · intro i hi
      have hi10 : i ≠ 10 := fun h => hi ⟨0, h.symm⟩
      have hi9 : i ≠ 9 := fun h => hi ⟨3, h.symm⟩
      simp [hi10, hi9]
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j, hj⟩
    have hh := congrArg Fin.val hj
    change j.val = i.val at hh
    have := j.isLt
    omega

theorem sizeStack_injective : Function.Injective sizeStack := by decide

theorem sizeCall_eval (C : Clause) (d : Data)
    (h5 : d.stacks 5 = Encoding.encodeList id C)
    (h6 : d.stacks 6 = []) (h7 : d.stacks 7 = []) (h8 : d.stacks 8 = []) :
    ∃ t ≤ 200 * ((Encoding.encodeList id C).length + (d.stacks 20).length + 1) ^ 2 + 1,
      ∃ e : Data, Eval sizeCall t d e ∧ e.stacks = Function.update d.stacks 5 [] ∧
        e.regs 4 = decide (C.length = BinaryArithmetic.toNat (d.stacks 20)) ∧
        (∀ i : Fin 24, 13 ≤ i.val → e.regs i = d.regs i) := by
  let a := projectState (Fin.castAdd 11) sizeStack d
  obtain ⟨t, ht, b, he, hb, hv, _⟩ :=
    SparsePriorityPrimitives.Count.countTest_eval 0 C a h5 h6 h7 h8
  let e := embedState (Fin.castAdd 11) sizeStack d b
  refine ⟨t + 1, by simpa [a, projectState, sizeStack,
    SparsePriorityPrimitives.Count.expectedPort] using Nat.add_le_add_right ht 1,
    e, eval_liftCommand_from_state _ 5 5 (Fin.castAdd 11) sizeStack d
      (Fin.castAdd_injective 13 11) sizeStack_injective he, ?_, ?_, ?_⟩
  · apply embed_stacks_eq _ _ _ _ sizeStack_injective
    · intro j
      rw [hb]
      fin_cases j <;> simp [a, projectState, sizeStack]
    · intro i hi
      have hi5 : i ≠ 5 := fun h => hi ⟨5, h.symm⟩
      simp [hi5]
  · exact (embedState_register _ _ _ _ (Fin.castAdd_injective 13 11) 4).trans hv
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j, hj⟩
    have hh := congrArg Fin.val hj
    change j.val = i.val at hh
    have := j.isLt
    omega

theorem thresholdStack_injective : Function.Injective thresholdStack := by decide

theorem thresholdCall_eval (F : Formula) (d : Data)
    (h5 : d.stacks 5 = Filter.formulaCode F)
    (h6 : d.stacks 6 = []) (h7 : d.stacks 7 = []) (h8 : d.stacks 8 = []) :
    ∃ t ≤ 300 * ((Filter.formulaCode F).length + (d.stacks 17).length + 1) ^ 2 + 1,
      ∃ e : Data, Eval thresholdCall t d e ∧ e.stacks = Function.update d.stacks 5 [] ∧
        e.regs 4 = decide (BinaryArithmetic.toNat (d.stacks 17) ≤ F.length) ∧
        (∀ i : Fin 24, 13 ≤ i.val → e.regs i = d.regs i) := by
  let a := projectState (Fin.castAdd 11) thresholdStack d
  have hin : a.stacks 5 = Encoding.encodeList id (Filter.records F) := by
    simpa [a, projectState, thresholdStack, ← Filter.formulaCode_records] using h5
  obtain ⟨t, ht, b, he, hb, hv⟩ := CountThreshold.command_eval (Filter.records F) a hin
    (by simpa [a, projectState, thresholdStack] using h6)
    (by simpa [a, projectState, thresholdStack] using h7)
    (by simpa [a, projectState, thresholdStack] using h8)
  let e := embedState (Fin.castAdd 11) thresholdStack d b
  refine ⟨t + 1, by simpa [a, projectState, thresholdStack,
    ← Filter.formulaCode_records] using Nat.add_le_add_right ht 1,
    e, eval_liftCommand_from_state _ 5 5 (Fin.castAdd 11) thresholdStack d
      (Fin.castAdd_injective 13 11) thresholdStack_injective he, ?_, ?_, ?_⟩
  · apply embed_stacks_eq _ _ _ _ thresholdStack_injective
    · intro j
      rw [hb]
      fin_cases j <;> simp [a, projectState, thresholdStack]
    · intro i hi
      have hi5 : i ≠ 5 := fun h => hi ⟨5, h.symm⟩
      simp [hi5]
  · simpa [e, a, projectState, thresholdStack, Filter.records, List.length_map] using
      (embedState_register _ _ _ _ (Fin.castAdd_injective 13 11) 4).trans hv
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j, hj⟩
    have hh := congrArg Fin.val hj
    change j.val = i.val at hh
    have := j.isLt
    omega

theorem filterStack_injective : Function.Injective filterStack := by decide

theorem filterCall_eval (F : Formula) (H : Clause) (width : List Bool) (d : Data)
    (h9 : d.stacks 9 = Filter.clauseCode H) (h16 : d.stacks 16 = width)
    (h10 : d.stacks 10 = Filter.formulaCode F)
    (hwork : ∀ i : Fin 9, d.stacks (Fin.castAdd 15 i) = [])
    (h11 : d.stacks 11 = []) (h12 : d.stacks 12 = []) :
    ∃ t ≤ 600 * ((Filter.clauseCode H).length + (Filter.formulaCode F).length +
      width.length + 1) ^ 3 + 3, ∃ e : Data,
      Eval filterCall t d e ∧
      e.stacks = Function.update (Function.update d.stacks 10 []) 12
        (Filter.formulaCode ((Filter.result F H width).reverse)) ∧
      (∀ i : Fin 24, 16 ≤ i.val → e.regs i = d.regs i) := by
  let a := projectState (Fin.castAdd 8) filterStack d
  have ha : a = Filter.state a.regs (Filter.clauseCode H) width
      (Filter.formulaCode F) [] [] [] := by
    apply congrArg₂ StructuredProgram.State.mk rfl
    funext i
    fin_cases i <;> simp [filterStack, h9, h16, h10, h11, h12]
    all_goals first | exact hwork 0 | exact hwork 1 | exact hwork 2 | exact hwork 3 | exact hwork 4 | exact hwork 5 | exact hwork 6 | exact hwork 7 | exact hwork 8
  obtain ⟨t, ht, rf, he⟩ := Filter.command_eval F H width a.regs
  rw [← ha] at he
  let b := Filter.state rf (Filter.clauseCode H) width []
    (Filter.formulaCode ((Filter.result F H width).reverse)) [] []
  let e := embedState (Fin.castAdd 8) filterStack d b
  refine ⟨t + 1, by omega, e, eval_liftCommand_from_state _ 11 12
    (Fin.castAdd 8) filterStack d (Fin.castAdd_injective 16 8) filterStack_injective he, ?_, ?_⟩
  · apply embed_stacks_eq _ _ _ _ filterStack_injective
    · intro j
      fin_cases j <;> simp [b, Filter.state, filterStack, h9, h16, h11]
      all_goals first | exact hwork 0 | exact hwork 1 | exact hwork 2 | exact hwork 3 | exact hwork 4 | exact hwork 5 | exact hwork 6 | exact hwork 7 | exact hwork 8
    · intro i hi
      have hi10 : i ≠ 10 := fun h => hi ⟨11, h.symm⟩
      have hi12 : i ≠ 12 := fun h => hi ⟨12, h.symm⟩
      simp [hi10, hi12]
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j, hj⟩
    have hh := congrArg Fin.val hj
    change j.val = i.val at hh
    have := j.isLt
    omega

theorem prepareCandidate_eval (C : Clause) (mask : List Bool) (d : Data)
    (h15 : d.stacks 15 = (Filter.clauseCode C).reverse)
    (h5 : d.stacks 5 = []) (h6 : d.stacks 6 = []) (h7 : d.stacks 7 = [])
    (h8 : d.stacks 8 = []) (h9 : d.stacks 9 = []) (h10 : d.stacks 10 = [])
    (h11 : d.stacks 11 = []) :
    ∃ t ≤ prepareCandidateBound C mask (d.stacks 20), ∃ e : Data,
      Eval (prepareCandidate mask) t d e ∧
      e.stacks = Function.update (Function.update d.stacks 15 []) 9
        (Filter.clauseCode (masked mask C)) ∧
      e.regs 4 = decide ((masked mask C).length = BinaryArithmetic.toNat (d.stacks 20)) ∧
      (∀ i : Fin 24, 13 ≤ i.val → e.regs i = d.regs i) := by
  let a : Data := ⟨readRegs d.regs 0 1 none, StackRoutines.transferStacks 15 10 d.stacks⟩
  have ha := transfer_eval 15 10 d (by decide)
  have has : a.stacks = Function.update (Function.update d.stacks 15 []) 10
      (Filter.clauseCode C) := by
    funext i
    simp [a, StackRoutines.transferStacks, h15, h10]
  have ha10 : a.stacks 10 = Filter.clauseCode C := by simp [has]
  have ha11 : a.stacks 11 = [] := by simp [has, h11]
  have ha8 : a.stacks 8 = [] := by simp [has, h8]
  have ha9 : a.stacks 9 = [] := by simp [has, h9]
  obtain ⟨t, ht, b, hb, hbs, hbr⟩ := maskCall_eval mask C a ha10 ha11 ha8 ha9
  have hbstate : b.stacks = Function.update (Function.update d.stacks 15 []) 9
      (Filter.clauseCode (masked mask C)) := by
    rw [hbs, has]
    funext i
    by_cases hi10 : i = 10
    · subst i; simp [h10]
    · simp [Function.update_apply, hi10, Filter.clauseCode]
  have hb9 : b.stacks 9 = Filter.clauseCode (masked mask C) := by simp [hbstate]
  have hb8 : b.stacks 8 = [] := by simp [hbstate, h8]
  have hb5 : b.stacks 5 = [] := by simp [hbstate, h5]
  let c : Data := ⟨readRegs b.regs 0 1 none, Function.update b.stacks 5 (b.stacks 9)⟩
  have hc := copy_eval 9 5 b (by decide) (by decide) (by decide) hb8 hb5
  have hc5 : c.stacks 5 = Filter.clauseCode (masked mask C) := by simp [c, hb9]
  have hc6 : c.stacks 6 = [] := by simp [c, hbstate, h6]
  have hc7 : c.stacks 7 = [] := by simp [c, hbstate, h7]
  have hc8 : c.stacks 8 = [] := by simp [c, hbstate, h8]
  have hc20 : c.stacks 20 = d.stacks 20 := by simp [c, hbstate]
  obtain ⟨u, hu, e, he, hes, hev, her⟩ := sizeCall_eval (masked mask C) c hc5 hc6 hc7 hc8
  refine ⟨3 * (d.stacks 15).length + 3 + (t + (7 * (b.stacks 9).length + 5 + u)),
    ?_, e, ha.seq (hb.seq (hc.seq he)), ?_, ?_, ?_⟩
  · rw [hc20] at hu
    simp only [h15, List.length_reverse, hb9]
    unfold prepareCandidateBound
    simp only [Filter.clauseCode] at hu ⊢
    omega
  · rw [hes]
    funext i
    by_cases hi5 : i = 5
    · subst i; simp [h5]
    · simp [c, hbstate, hi5]
  · simpa only [hc20] using hev
  · intro i hi
    have hi0 : i ≠ 0 := by intro h; subst i; simp at hi
    have hi1 : i ≠ 1 := by intro h; subst i; simp at hi
    have hbi := hbr i (by omega)
    have hei := her i hi
    simpa [a, c, readRegs, hi0, hi1, hbi] using hei
theorem checkCandidate_eval (F : Formula) (H : Clause) (width : List Bool) (d : Data)
    (h9 : d.stacks 9 = Filter.clauseCode H) (h16 : d.stacks 16 = width)
    (h18 : d.stacks 18 = Filter.formulaCode F)
    (hwork : ∀ i : Fin 9, d.stacks (Fin.castAdd 15 i) = [])
    (h10 : d.stacks 10 = []) (h11 : d.stacks 11 = []) (h12 : d.stacks 12 = []) :
    ∃ t ≤ checkCandidateBound F H width (d.stacks 17), ∃ e : Data,
      Eval checkCandidate t d e ∧
      e.stacks = Function.update d.stacks 12 (Filter.formulaCode (selectedFamily F H width)) ∧
      e.regs 4 = decide (BinaryArithmetic.toNat (d.stacks 17) ≤ (Filter.result F H width).length) ∧
      (∀ i : Fin 24, 16 ≤ i.val → e.regs i = d.regs i) := by
  let a : Data := ⟨readRegs d.regs 0 1 none, Function.update d.stacks 10 (d.stacks 18)⟩
  have ha := copy_eval 18 10 d (by decide) (by decide) (by decide) (hwork 8) h10
  have ha9 : a.stacks 9 = Filter.clauseCode H := by simp [a, h9]
  have ha16 : a.stacks 16 = width := by simp [a, h16]
  have ha10 : a.stacks 10 = Filter.formulaCode F := by simp [a, h18]
  have haw (i : Fin 9) : a.stacks (Fin.castAdd 15 i) = [] := by
    have hi : Fin.castAdd 15 i ≠ (10 : Fin 24) := by
      intro h
      have hh := congrArg Fin.val h
      have := i.isLt
      change i.val = 10 at hh
      omega
    simpa [a, hi] using hwork i
  obtain ⟨t, ht, b, hb, hbs, hbr⟩ := filterCall_eval F H width a ha9 ha16 ha10 haw
    (by simpa [a] using h11) (by simpa [a] using h12)
  have hbstate : b.stacks = Function.update d.stacks 12
      (Filter.formulaCode (selectedFamily F H width)) := by
    rw [hbs]
    funext i
    by_cases hi10 : i = 10
    · subst i; simp [h10]
    · simp [a, Function.update_apply, hi10, selectedFamily]
  have hb12 : b.stacks 12 = Filter.formulaCode (selectedFamily F H width) := by simp [hbstate]
  have hb8 : b.stacks 8 = [] := by simpa [hbstate] using hwork 8
  have hb5 : b.stacks 5 = [] := by simpa [hbstate] using hwork 5
  let c : Data := ⟨readRegs b.regs 0 1 none, Function.update b.stacks 5 (b.stacks 12)⟩
  have hc := copy_eval 12 5 b (by decide) (by decide) (by decide) hb8 hb5
  have hc5 : c.stacks 5 = Filter.formulaCode (selectedFamily F H width) := by simp [c, hb12]
  have hc6 : c.stacks 6 = [] := by simpa [c, hbstate] using hwork 6
  have hc7 : c.stacks 7 = [] := by simpa [c, hbstate] using hwork 7
  have hc8 : c.stacks 8 = [] := by simpa [c, hbstate] using hwork 8
  have hc17 : c.stacks 17 = d.stacks 17 := by simp [c, hbstate]
  obtain ⟨u, hu, e, he, hes, hev, her⟩ :=
    thresholdCall_eval (selectedFamily F H width) c hc5 hc6 hc7 hc8
  refine ⟨7 * (d.stacks 18).length + 5 + (t + (7 * (b.stacks 12).length + 5 + u)),
    ?_, e, ha.seq (hb.seq (hc.seq he)), ?_, ?_, ?_⟩
  · rw [hc17] at hu
    simp only [h18, hb12]
    unfold checkCandidateBound
    omega
  · rw [hes]
    funext i
    by_cases hi5 : i = 5
    · subst i; simpa using hwork 5
    · simp [c, hbstate, hi5]
  · simpa only [hc17, selectedFamily, List.length_reverse] using hev
  · intro i hi
    have hi0 : i ≠ 0 := by intro h; subst i; simp at hi
    have hi1 : i ≠ 1 := by intro h; subst i; simp at hi
    have hbi := hbr i hi
    have hei := her i (by omega)
    simpa [a, c, readRegs, hi0, hi1, hbi] using hei
theorem retainCandidate_eval (d : Data) :
    ∃ t ≤ 2 * ((d.stacks 9).length + (d.stacks 12).length) + 8, ∃ e : Data,
      Eval retainCandidate t d e ∧
      e.stacks = (if d.regs 4 then d.stacks else
        Function.update (Function.update d.stacks 9 []) 12 []) ∧
      e.regs 23 = d.regs 4 ∧
      (∀ i : Fin 24, 16 ≤ i.val → i ≠ 23 → e.regs i = d.regs i) := by
  let a : Data := ⟨Function.update d.regs 23 (d.regs 4), d.stacks⟩
  have ha : Eval (atom (.copy 23 4)) 1 d a := .base (.atom _ _)
  cases hb : d.regs 4 with
  | false =>
    let b : Data := ⟨readRegs a.regs 0 1 none, Function.update a.stacks 9 []⟩
    let e : Data := ⟨readRegs b.regs 0 1 none, Function.update b.stacks 12 []⟩
    have hclear := (clear_eval 9 a).seq (clear_eval 12 b)
    have hbranch := Eval.ite_false (yes := (.base .skip : Code))
      (test := (23 : Fin 24)) (by simp [a, hb]) hclear
    refine ⟨1 + ((2 * (a.stacks 9).length + 3 + (2 * (b.stacks 12).length + 3)) + 1),
      ?_, e, ha.seq hbranch, ?_, ?_, ?_⟩
    · simp [a, b]
      omega
    · simp [e, b, a]
    · simp [e, b, a, readRegs, hb]
    · intro i hi hi23
      have hi0 : i ≠ 0 := by intro h; subst i; simp at hi
      have hi1 : i ≠ 1 := by intro h; subst i; simp at hi
      simp [e, b, a, readRegs, hi0, hi1, hi23]
  | true =>
    refine ⟨2, by omega, a, ha.seq (.ite_true (by simp [a, hb]) (.base (.skip a))), ?_, ?_, ?_⟩
    · simp [a]
    · simp [a, hb]
    · intro i _ hi
      simp [a, hi]

theorem resetCandidateFlags_eval (d : Data) :
    Eval resetCandidateFlags 2 d
      ⟨Function.update (Function.update d.regs 21 false) 22 true, d.stacks⟩ :=
  .seq (.base (.atom _ _)) (.base (.atom _ _))
theorem testedCandidate_eval (F : Formula) (C : Clause)
    (mask width size threshold : List Bool) (d : Data)
    (h15 : d.stacks 15 = (Filter.clauseCode C).reverse)
    (h16 : d.stacks 16 = width) (h17 : d.stacks 17 = threshold)
    (h18 : d.stacks 18 = Filter.formulaCode F) (h20 : d.stacks 20 = size)
    (hwork : ∀ i : Fin 9, d.stacks (Fin.castAdd 15 i) = [])
    (h9 : d.stacks 9 = []) (h10 : d.stacks 10 = []) (h11 : d.stacks 11 = [])
    (h12 : d.stacks 12 = []) :
    ∃ t ≤ candidateBound F C mask width size threshold, ∃ e : Data,
      Eval (testedCandidate mask) t d e ∧
      e.stacks = Function.update
        (Function.update (Function.update d.stacks 15 []) 9
          (if accepted F C mask width size threshold then
            Filter.clauseCode (masked mask C) else [])) 12
        (if accepted F C mask width size threshold then
          Filter.formulaCode (selectedFamily F (masked mask C) width) else []) ∧
      e.regs 23 = accepted F C mask width size threshold ∧
      e.regs 21 = false ∧ e.regs 22 = true := by
  obtain ⟨t, ht, a, ha, has, hav, _⟩ := prepareCandidate_eval C mask d h15
    (hwork 5) (hwork 6) (hwork 7) (hwork 8) h9 h10 h11
  rw [h20] at ht hav
  have ha9 : a.stacks 9 = Filter.clauseCode (masked mask C) := by simp [has]
  have ha10 : a.stacks 10 = [] := by simp [has, h10]
  have ha11 : a.stacks 11 = [] := by simp [has, h11]
  have ha12 : a.stacks 12 = [] := by simp [has, h12]
  have ha16 : a.stacks 16 = width := by simp [has, h16]
  have ha17 : a.stacks 17 = threshold := by simp [has, h17]
  have ha18 : a.stacks 18 = Filter.formulaCode F := by simp [has, h18]
  have haw (i : Fin 9) : a.stacks (Fin.castAdd 15 i) = [] := by
    have hi9 : Fin.castAdd 15 i ≠ (9 : Fin 24) := by
      intro h; have hh := congrArg Fin.val h; change i.val = 9 at hh; have := i.isLt; omega
    have hi15 : Fin.castAdd 15 i ≠ (15 : Fin 24) := by
      intro h; have hh := congrArg Fin.val h; change i.val = 15 at hh; have := i.isLt; omega
    simpa [has, hi9, hi15] using hwork i
  by_cases hsize : (masked mask C).length = BinaryArithmetic.toNat size
  · have ha4 : a.regs 4 = true := by simpa [hsize] using hav
    obtain ⟨u, hu, b, hb, hbs, hb4, _⟩ := checkCandidate_eval F (masked mask C) width a
      ha9 ha16 ha18 haw ha10 ha11 ha12
    rw [ha17] at hu hb4
    have hb9 : b.stacks 9 = Filter.clauseCode (masked mask C) := by simp [hbs, ha9]
    have hb12 : b.stacks 12 = Filter.formulaCode (selectedFamily F (masked mask C) width) := by
      simp [hbs]
    obtain ⟨v, hv, c, hc, hcs, hc23, _⟩ := retainCandidate_eval b
    let e : Data := ⟨Function.update (Function.update c.regs 21 false) 22 true, c.stacks⟩
    have he := resetCandidateFlags_eval c
    have haccept : b.regs 4 = accepted F C mask width size threshold := by
      simpa [accepted, hsize] using hb4
    refine ⟨t + ((u + v + 1) + 2), ?_, e,
      ha.seq ((Eval.ite_true ha4 (hb.seq hc)).seq he), ?_, ?_, ?_, ?_⟩
    · rw [hb9, hb12] at hv
      unfold candidateBound
      omega
    · change c.stacks = _
      rw [hcs, haccept, hbs, has]
      funext i
      cases hh : accepted F C mask width size threshold <;>
        simp [Function.update_apply]
      split_ifs <;> rfl
    · simp [e, hc23, haccept]
    · simp [e]
    · simp [e]
  · have ha4 : a.regs 4 = false := by simpa [hsize] using hav
    let b : Data := ⟨readRegs a.regs 0 1 none, Function.update a.stacks 9 []⟩
    let c : Data := ⟨Function.update b.regs 23 false, b.stacks⟩
    let e : Data := ⟨Function.update (Function.update c.regs 21 false) 22 true, c.stacks⟩
    have hb := clear_eval 9 a
    have hc : Eval (atom (.set 23 false)) 1 b c := .base (.atom _ _)
    have he := resetCandidateFlags_eval c
    refine ⟨t + ((2 * (a.stacks 9).length + 3 + 1 + 1) + 2), ?_, e,
      ha.seq ((Eval.ite_false ha4 (hb.seq hc)).seq he), ?_, ?_, ?_, ?_⟩
    · rw [ha9]
      unfold candidateBound
      omega
    · simpa [e, c, b, has, accepted, hsize] using h12
    · simp [e, c, accepted, hsize]
    · simp [e]
    · simp [e]

/-- Failed callbacks restore the empty output banks. A successful callback
retains its actual output, and no further callback is required by the iterator. -/
theorem scan_callback_contract (F : Formula) (mask width size threshold : List Bool)
    (bits tail : List Bool) (base : Data)
    (hbits : ∃ C ∈ F, bits = Filter.clauseCode C)
    (hbase : ScanReady F width size threshold base) :
    ∃ t next, t ≤ scanCost F mask width size threshold bits ∧
      (scanTest F mask width size threshold bits = false → ScanReady F width size threshold next) ∧
      ScanEffect F mask width size threshold bits base next ∧
      Eval (candidate mask) t
        (RecordPrograms.state ports base false true false tail bits.reverse)
        (RecordPrograms.state ports next false true (scanTest F mask width size threshold bits) tail []) := by
  obtain ⟨C, hCF, rfl⟩ := hbits
  let d := RecordPrograms.state ports base false true false tail (Filter.clauseCode C).reverse
  have hwork (i : Fin 9) : d.stacks (Fin.castAdd 15 i) = [] := by
    have hi14 : Fin.castAdd 15 i ≠ (14 : Fin 24) := by
      intro h; have hh := congrArg Fin.val h; change i.val = 14 at hh; have := i.isLt; omega
    have hi15 : Fin.castAdd 15 i ≠ (15 : Fin 24) := by
      intro h; have hh := congrArg Fin.val h; change i.val = 15 at hh; have := i.isLt; omega
    have hcast : Fin.castAdd 11 (Fin.castAdd 4 i) = Fin.castAdd 15 i := by
      apply Fin.ext
      rfl
    simpa [d, RecordPrograms.state, ports, hi14, hi15, hcast] using
      hbase.scratch (Fin.castAdd 4 i)
  obtain ⟨t, ht, e, he, hes, he23, he21, he22⟩ := testedCandidate_eval F C mask width size threshold d
    (by simp [d, RecordPrograms.state, ports])
    (by simpa [d, RecordPrograms.state, ports] using hbase.width_word)
    (by simpa [d, RecordPrograms.state, ports] using hbase.threshold_word)
    (by simpa [d, RecordPrograms.state, ports] using hbase.family_word)
    (by simpa [d, RecordPrograms.state, ports] using hbase.size_word) hwork
    (by simpa [d, RecordPrograms.state, ports] using hbase.scratch 9)
    (by simpa [d, RecordPrograms.state, ports] using hbase.scratch 10)
    (by simpa [d, RecordPrograms.state, ports] using hbase.scratch 11)
    (by simpa [d, RecordPrograms.state, ports] using hbase.scratch 12)
  let next : Data := ⟨e.regs, Function.update (Function.update e.stacks 14 (base.stacks 14))
    15 (base.stacks 15)⟩
  have hnext : next.stacks = Function.update (Function.update base.stacks 9
      (if accepted F C mask width size threshold then Filter.clauseCode (masked mask C) else [])) 12
      (if accepted F C mask width size threshold then
        Filter.formulaCode (selectedFamily F (masked mask C) width) else []) := by
    funext i
    simp only [next, hes, d, RecordPrograms.state, ports, Function.update_apply]
    split_ifs <;> simp_all
  have htest : scanTest F mask width size threshold (Filter.clauseCode C) =
      accepted F C mask width size threshold := by simp [scanTest]
  refine ⟨t, next, by simpa [scanCost] using ht, ?_, ⟨C, hCF, rfl, hnext⟩, ?_⟩
  · intro hfalse
    rw [htest] at hfalse
    have hs : next.stacks = base.stacks := by
      rw [hnext, hfalse]
      simp only [Bool.false_eq_true, ite_false, if_false]
      funext i
      by_cases hi9 : i = 9
      · subst i; simpa using (hbase.scratch 9).symm
      by_cases hi12 : i = 12
      · subst i; simpa using (hbase.scratch 12).symm
      simp [hi9, hi12]
    exact ⟨by simpa only [hs] using hbase.width_word,
      by simpa only [hs] using hbase.size_word,
      by simpa only [hs] using hbase.threshold_word,
      by simpa only [hs] using hbase.family_word,
      by simpa only [hs] using hbase.scratch⟩
  · have hstate : RecordPrograms.state ports next false true
        (scanTest F mask width size threshold (Filter.clauseCode C)) tail [] = e := by
      apply congrArg₂ StructuredProgram.State.mk
      · funext i
        by_cases hi21 : i = 21
        · subst i; simp [ports, he21]
        by_cases hi22 : i = 22
        · subst i; simp [ports, he22]
        by_cases hi23 : i = 23
        · subst i; simp [ports, htest, he23]
        simp [ports, next, hi21, hi22, hi23]
      · funext i
        simp only [RecordPrograms.state, ports, hnext, hes, d, Function.update_apply]
        split_ifs <;> simp_all
    simpa only [candidate, hstate] using he

theorem scan_eval_oai (F : Formula) (mask width size threshold : List Bool) (base : Data)
    (hbase : ScanReady F width size threshold base) (v p f : Bool) :
    ∃ t next, t ≤ 3 + RecordPrograms.budget (scanCost F mask width size threshold) (Filter.records F) ∧
      ((Filter.records F).any (scanTest F mask width size threshold) = false →
        ScanReady F width size threshold next) ∧
      RecordPrograms.Visits (scanTest F mask width size threshold)
        (ScanEffect F mask width size threshold) (Filter.records F) base next ∧
      Eval (RecordPrograms.iterate ports (candidate mask)) t
        (RecordPrograms.state ports base v p f (Filter.formulaCode F) [])
        (RecordPrograms.state ports next false true
          ((Filter.records F).any (scanTest F mask width size threshold))
          (RecordPrograms.unread (scanTest F mask width size threshold) (Filter.records F) []) []) := by
  have hvalid : ∀ bits ∈ Filter.records F, ∃ C ∈ F, bits = Filter.clauseCode C := by
    intro bits hbits
    obtain ⟨C, hCF, rfl⟩ := List.mem_map.mp hbits
    exact ⟨C, hCF, rfl⟩
  simpa only [← Filter.formulaCode_records, List.append_nil] using
    RecordSearch.iterate_run_with_miss_invariant ports (candidate mask)
      (scanTest F mask width size threshold) (scanCost F mask width size threshold)
      (ScanReady F width size threshold) (ScanEffect F mask width size threshold)
      (fun bits => ∃ C ∈ F, bits = Filter.clauseCode C)
      (scan_callback_contract F mask width size threshold)
      (Filter.records F) [] base hvalid hbase v p f

end Selector

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram
end

theorem solution : type_of% @OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.scan_eval_oai := @OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.scan_eval_oai
