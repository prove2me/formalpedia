-- Prove2me | solution 1 for OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.command_eval_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:58:27.113147+00:00
-- url     : https://prove2.me/submissions/1f4ea7c8-79fa-43fd-8ffd-7f227ce08a46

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
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Theorems.hex_9e.hex_62.Thm_OAI_Algorithms_SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriorityProgram_Selector_familyInit_eval_q684
import Theorems.hex_55.hex_91.Thm_OAI_Algorithms_SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriorityProgram_Selector_parameterInit_eval
import Theorems.hex_2e.hex_7c.Thm_OAI_Algorithms_SubexponentialSAT_SqrtLogSpace_DisjointReuse_SparsePriorityProgram_Selector_scan_eval

section
-- module Solutions.OAIQ684.SubexponentialSAT_Computation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

end SubexponentialSAT.Computation

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_BitProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4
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

end SubexponentialSAT.BitProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_StackRoutines
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_register _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.embedCfg_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_initial _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.link_terminal _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_exit _root_.OAI.Algorithms.SubexponentialSAT.StructuredCalls.compiled_site _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4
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
-- module Solutions.OAIQ684.SubexponentialSAT_ListRegisterProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.BitProgram.initial_dataBits _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_length_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_ripple_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.initial_zero_eq _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.length_step12 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step0_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step1 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step6 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step7_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step8 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.ripple_step9 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step0 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step1_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step2 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step3 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step4 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step5 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_cons _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step6_nil _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step7 _root_.OAI.Algorithms.SubexponentialSAT.CounterPrograms.zero_step8 _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.addService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.doneExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.errorExit_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.mulService_halt _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushService_halt _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityPrimitives.FrameWriter.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code10 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code11 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code12 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code13 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code14 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code16 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code7 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code8 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.literalService_code9 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code0 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code1 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code15 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code2 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code3 _root_.OAI.Algorithms.SubexponentialSAT.SubexpPostfixControl.pushLoop_code4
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

end SubexponentialSAT.ListRegisterProgram

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_ArithmeticExpressionSupport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.dyadicWord_value _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Filter.keep_clauseCode _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

namespace SubexponentialSAT.ArithmeticExpressionSupport

open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls

theorem bits_value (n : ℕ) : BinaryArithmetic.toNat n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp []
  | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      cases b <;> simp [BinaryArithmetic.toNat, ih, Nat.bit, Nat.add_comm]

end SubexponentialSAT.ArithmeticExpressionSupport

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_RecordPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.cleared_stack_self _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_five _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_reg_six _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_four _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_one _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_three _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_two _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFMembership.copied_stack_zero _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_equivalent _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_reverse _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_stacks _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseRelationsProgram.combined_strict _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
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

end SubexponentialSAT.RecordPrograms

end OAI.Algorithms
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_VisitedTape
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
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
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_bank _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_front _root_.OAI.Algorithms.SubexponentialSAT.ExecBranchControllerSupport.state_regs _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecClauseDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecCleanLiteralsProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.clean_state _root_.OAI.Algorithms.SubexponentialSAT.ExecLiteralDedupProgram.state_output _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_port _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.ParametersProgram.state_regs _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.dyadicWord_value _root_.OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram.unread_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Concrete components of the sharp clause/core search from Appendix A.
The guard counts actual framed literals and executes the preserving subset tester.
The complete search and its polynomial resource bound are developed separately below. -/


namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.EncodingLength

theorem length_perm {α : Type*} (enc : α → List Bool)
    {xs ys : List α} (h : xs.Perm ys) :
    (Encoding.encodeList enc xs).length = (Encoding.encodeList enc ys).length := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [Encoding.length_encodeList_cons, ih]
  | swap a b xs => simp only [Encoding.length_encodeList_cons]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem length_reverse {α : Type*} (enc : α → List Bool) (xs : List α) :
    (Encoding.encodeList enc xs.reverse).length = (Encoding.encodeList enc xs).length :=
  length_perm enc (List.reverse_perm xs)

theorem length_le_of_sublist {α : Type*} (enc : α → List Bool)
    {xs ys : List α} (h : xs.Sublist ys) :
    (Encoding.encodeList enc xs).length ≤ (Encoding.encodeList enc ys).length := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a h ih =>
      rw [Encoding.length_encodeList_cons]
      omega
  | cons_cons a h ih =>
      rw [Encoding.length_encodeList_cons, Encoding.length_encodeList_cons]
      omega

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.EncodingLength

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram

open OAI.Algorithms.SubexponentialSAT.BitProgram OAI.Algorithms.SubexponentialSAT.StructuredCalls

theorem masked_sublist {α : Type*} (mask : List Bool) (C : List α) :
    (masked mask C).Sublist C := by
  induction C generalizing mask with
  | nil => exact .slnil
  | cons x xs ih =>
    simp only [masked]
    split
    · exact .cons_cons x (ih mask.tail)
    · exact .cons x (ih mask.tail)

theorem rawCandidate_spec {α : Type*} (k : ℕ) (F : List (List α)) (c : ℕ) (H : List α)
    (h : (c, H) ∈ rawCandidates k F) :
    ∃ C ∈ F, C.length = c ∧ H.Sublist C := by
  obtain ⟨C, hC, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨mask, _, hp⟩ := List.mem_map.mp hm
  obtain ⟨hc, hH⟩ := Prod.mk.inj hp
  exact ⟨C, hC, hc, hH ▸ masked_sublist mask C⟩

namespace Filter

theorem formulaCode_records (F : Formula) :
    formulaCode F = Encoding.encodeList id (records F) := by
  induction F with
  | nil => rfl
  | cons C F ih => simpa [formulaCode, records, Encoding.encodeList] using ih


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


end Filter

namespace Selector

theorem mem_passes (k c h : ℕ) (mask : List Bool) :
    (c, h, mask) ∈ passes k ↔ 2 ≤ c ∧ c ≤ k ∧ 1 ≤ h ∧ h < c ∧ mask.length = k := by
  simp only [passes, List.mem_flatMap, List.mem_range, List.mem_map, mem_masks]
  constructor
  · rintro ⟨i, hi, j, hj, m, hm, he⟩
    cases he
    exact ⟨by omega, by omega, by omega, by omega, hm⟩
  · rintro ⟨hc, hck, hh, hhc, hm⟩
    refine ⟨c - 2, by omega, c - 1 - h, by omega, mask, hm, ?_⟩
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, True.intro⟩

theorem passes_pairwise (k : ℕ) :
    (passes k).Pairwise (fun p q => p.1 ≤ q.1 ∧ (p.1 = q.1 → q.2.1 ≤ p.2.1)) := by
  rw [passes, List.pairwise_flatMap]
  constructor
  · intro i hi
    rw [List.pairwise_flatMap]
    constructor
    · intro j hj
      rw [List.pairwise_map]
      exact List.pairwise_of_forall (by intros; exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩)
    · apply List.pairwise_lt_range.imp
      intro j j' hjj' p hp q hq
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hq
      exact ⟨Nat.le_refl _, by intro; dsimp; omega⟩
  · apply List.pairwise_lt_range.imp
    intro i i' hii' p hp q hq
    obtain ⟨j, hj, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j', hj', hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hq
    exact ⟨by dsimp; omega, by dsimp; omega⟩

/-- Every strictly preferable width/core-size phase occurs before a winning phase,
independently of mask and clause ties within that phase. -/
theorem higher_priority_mem_before {k : ℕ} {before after : List (ℕ × ℕ × List Bool)}
    {winner candidate : ℕ × ℕ × List Bool}
    (hsplit : passes k = before ++ winner :: after) (hmem : candidate ∈ passes k)
    (hbetter : candidate.1 < winner.1 ∨
      candidate.1 = winner.1 ∧ winner.2.1 < candidate.2.1) :
    candidate ∈ before := by
  have horder := passes_pairwise k
  rw [hsplit, List.pairwise_append] at horder
  rw [hsplit, List.mem_append, List.mem_cons] at hmem
  rcases hmem with hb | he | ha
  · exact hb
  · subst candidate
    omega
  · have hle := (List.pairwise_cons.mp horder.2.1).1 candidate ha
    rcases hbetter with hwidth | ⟨heq, hcore⟩
    · omega
    · have hc := hle.2 heq.symm
      omega


theorem clear_eval (port : Fin 24) (d : Data) :
    Eval (clear port) (2 * (d.stacks port).length + 3) d
      ⟨readRegs d.regs 0 1 none, Function.update d.stacks port []⟩ := by
  apply Eval.call
  exact ListRegisterProgram.clear_run port (0 : Fin 24) 1 d.regs d.stacks

theorem widthFamily_eq (F : Formula) (width : List Bool) :
    widthFamily F width = (F.filter fun C => decide (C.length = BinaryArithmetic.toNat width)).reverse := by
  simp only [widthFamily, Filter.result, ExecCNF.subset, Bool.and_true]

theorem mem_widthFamily (F : Formula) (C : Clause) (width : List Bool) :
    C ∈ widthFamily F width ↔ C ∈ F ∧ C.length = BinaryArithmetic.toNat width := by
  simp [widthFamily_eq]

/-- The two streaming reversals cancel. No family is duplicated in the output. -/
theorem selectedFamily_widthFamily (F : Formula) (H : Clause) (width : List Bool) :
    selectedFamily (widthFamily F width) H width =
      selectedRaw F (BinaryArithmetic.toNat width) H := by
  simp only [selectedFamily, Filter.result, widthFamily_eq, List.filter_reverse,
    List.reverse_reverse, selectedRaw, List.filter_filter]
  congr 1
  funext C
  cases decide (C.length = BinaryArithmetic.toNat width) <;> cases ExecCNF.subset H C <;> rfl
theorem clearMany_eval (ports : List (Fin 24)) (bound : ℕ) (d : Data)
    (hbound : ∀ port ∈ ports, (d.stacks port).length ≤ bound) :
    ∃ t ≤ ports.length * (2 * bound + 3), ∃ e : Data,
      Eval (clearMany ports) t d e ∧ e.stacks = eraseWords ports d.stacks ∧
      (∀ i : Fin 24, i ≠ 0 → i ≠ 1 → e.regs i = d.regs i) := by
  induction ports generalizing d with
  | nil => exact ⟨0, by simp, d, .base (.skip d), by funext i; simp [eraseWords], fun _ _ _ => rfl⟩
  | cons port rest ih =>
    let a : Data := ⟨readRegs d.regs 0 1 none, Function.update d.stacks port []⟩
    have ha := clear_eval port d
    have hab (p : Fin 24) (hp : p ∈ rest) : (a.stacks p).length ≤ bound := by
      by_cases heq : p = port
      · subst p; simp [a]
      · simpa [a, heq] using hbound p (by simp [hp])
    obtain ⟨t, ht, e, he, hes, her⟩ := ih a hab
    refine ⟨2 * (d.stacks port).length + 3 + t, ?_, e, ha.seq he, ?_, ?_⟩
    · have hp := hbound port (by simp)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · rw [hes]
      funext i
      by_cases heq : i = port
      · subst i; simp [eraseWords, a]
      · by_cases hi : i ∈ rest <;> simp [eraseWords, a, hi, heq]
    · intro i hi0 hi1
      simpa [a, readRegs, hi0, hi1] using her i hi0 hi1

theorem unread_length_le (test : List Bool → Bool) (records : List (List Bool)) :
    (RecordPrograms.unread test records []).length ≤ (Encoding.encodeList id records).length := by
  induction records with
  | nil => simp [RecordPrograms.unread]
  | cons bits rest ih =>
    rw [Encoding.length_encodeList_cons]
    simp only [RecordPrograms.unread, List.append_nil]
    split <;> omega

theorem ScanEffect.frame {F : Formula} {mask width size threshold bits : List Bool}
    {before after : Data} (h : ScanEffect F mask width size threshold bits before after)
    (i : Fin 24) (hi9 : i ≠ 9) (hi12 : i ≠ 12) : after.stacks i = before.stacks i := by
  obtain ⟨C, _, _, hs⟩ := h.shape
  simp [hs, hi9, hi12]

theorem scan_visits_frame {F : Formula} {mask width size threshold : List Bool}
    {records : List (List Bool)} {before after : Data}
    (h : RecordPrograms.Visits (scanTest F mask width size threshold)
      (ScanEffect F mask width size threshold) records before after)
    (i : Fin 24) (hi9 : i ≠ 9) (hi12 : i ≠ 12) : after.stacks i = before.stacks i := by
  induction h with
  | nil base => rfl
  | hit _ he => exact he.frame i hi9 hi12
  | miss _ he _ ih => exact ih.trans (he.frame i hi9 hi12)

theorem scan_visits_hit {F : Formula} {mask width size threshold : List Bool}
    {records : List (List Bool)} {before after : Data}
    (h : RecordPrograms.Visits (scanTest F mask width size threshold)
      (ScanEffect F mask width size threshold) records before after)
    (hfound : records.any (scanTest F mask width size threshold) = true) :
    ∃ C ∈ F, accepted F C mask width size threshold = true ∧
      after.stacks 9 = Filter.clauseCode (masked mask C) ∧
      after.stacks 12 = Filter.formulaCode (selectedFamily F (masked mask C) width) := by
  induction h with
  | nil base => simp at hfound
  | hit ht he =>
    obtain ⟨C, hCF, rfl, hs⟩ := he.shape
    have htrue : accepted F C mask width size threshold = true := by simpa [scanTest] using ht
    exact ⟨C, hCF, htrue, by simp [hs, htrue], by simp [hs, htrue]⟩
  | miss ht _ _ ih => exact ih (by simpa [List.any_cons, ht] using hfound)

theorem scan_visits_miss {F : Formula} {mask width size threshold : List Bool}
    {records : List (List Bool)} {before after : Data}
    (h : RecordPrograms.Visits (scanTest F mask width size threshold)
      (ScanEffect F mask width size threshold) records before after)
    (hfound : records.any (scanTest F mask width size threshold) = false)
    (h9 : before.stacks 9 = []) (h12 : before.stacks 12 = []) :
    after.stacks = before.stacks := by
  induction h with
  | nil base => rfl
  | hit ht _ => simp [List.any_cons, ht] at hfound
  | @miss bits rest base middle next ht he _ ih =>
    obtain ⟨C, _, rfl, hs⟩ := he.shape
    have hfalse : accepted F C mask width size threshold = false := by simpa [scanTest] using ht
    have heq : _ = _ := hs
    rw [hfalse] at heq
    simp only [Bool.false_eq_true, ite_false, if_false] at heq
    have h9update : Function.update base.stacks 9 [] = base.stacks := by
      rw [← h9, Function.update_eq_self]
    have h12update : Function.update base.stacks 12 [] = base.stacks := by
      rw [← h12, Function.update_eq_self]
    rw [h9update, h12update] at heq
    exact (ih (by simpa [List.any_cons, ht] using hfound)
      (by simpa only [heq] using h9) (by simpa only [heq] using h12)).trans heq

theorem scan_any_eq (F : Formula) (mask width size threshold : List Bool) :
    (Filter.records F).any (scanTest F mask width size threshold) =
      F.any (fun C => accepted F C mask width size threshold) := by
  simp [Filter.records, List.any_map, Function.comp_def, scanTest]

theorem clauseCode_masked_length_le (mask : List Bool) (C : Clause) :
    (Filter.clauseCode (masked mask C)).length ≤ (Filter.clauseCode C).length :=
  EncodingLength.length_le_of_sublist id (masked_sublist mask C)

theorem formulaCode_selectedFamily_length_le (F : Formula) (H : Clause) (width : List Bool) :
    (Filter.formulaCode (selectedFamily F H width)).length ≤ (Filter.formulaCode F).length := by
  unfold selectedFamily Filter.formulaCode
  rw [EncodingLength.length_reverse]
  exact EncodingLength.length_le_of_sublist Filter.clauseCode List.filter_sublist

theorem clauseCode_member_length_le (F : Formula) (C : Clause) (h : C ∈ F) :
    (Filter.clauseCode C).length ≤ (Filter.formulaCode F).length := by
  have hh := Filter.member_length_le (Filter.records F) (Filter.clauseCode C)
    (List.mem_map.mpr ⟨C, h, rfl⟩)
  simpa only [← Filter.formulaCode_records] using hh

theorem candidateBound_le (F : Formula) (C : Clause) (mask width size threshold : List Bool)
    (hC : C ∈ F) :
    candidateBound F C mask width size threshold ≤ 2000 * scanVolume F mask width size threshold ^ 3 := by
  let L := scanVolume F mask width size threshold
  have hCsize := clauseCode_member_length_le F C hC
  have hHsize := clauseCode_masked_length_le mask C
  have hSsize := formulaCode_selectedFamily_length_le F (masked mask C) width
  have hL : 1 ≤ L := by dsimp [L, scanVolume]; omega
  have hH : (Filter.clauseCode (masked mask C)).length + size.length + 1 ≤ L := by
    dsimp [L, scanVolume]; omega
  have hF : (Filter.clauseCode (masked mask C)).length + (Filter.formulaCode F).length +
      width.length + 1 ≤ L := by dsimp [L, scanVolume]; omega
  have hS : (Filter.formulaCode (selectedFamily F (masked mask C) width)).length +
      threshold.length + 1 ≤ L := by dsimp [L, scanVolume]; omega
  have hHpow := Nat.pow_le_pow_left hH 2
  have hFpow := Nat.pow_le_pow_left hF 3
  have hSpow := Nat.pow_le_pow_left hS 2
  have hsq : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL (by decide)
  have hlin : L ≤ L ^ 3 := Nat.le_self_pow (by decide) L
  have hsmall : (Filter.formulaCode F).length + mask.length + 1 ≤ L := by
    dsimp [L, scanVolume]; omega
  unfold candidateBound prepareCandidateBound checkCandidateBound CoreMaskProgram.runtimeBound
  change _ ≤ 2000 * L ^ 3
  dsimp only [Filter.clauseCode] at *
  omega

theorem scan_budget_le (F : Formula) (mask width size threshold : List Bool) :
    3 + RecordPrograms.budget (scanCost F mask width size threshold) (Filter.records F) ≤
      3000 * scanVolume F mask width size threshold ^ 4 := by
  let L := scanVolume F mask width size threshold
  have hcost (bits : List Bool) (hbits : bits ∈ Filter.records F) :
      scanCost F mask width size threshold bits ≤ 0 * bits.length + 2000 * L ^ 3 := by
    obtain ⟨C, hCF, rfl⟩ := List.mem_map.mp hbits
    simpa only [scanCost, Filter.decodeClause_clauseCode, Nat.zero_mul, Nat.zero_add] using
      candidateBound_le F C mask width size threshold hCF
  have hb := RecordPrograms.program_budget_le_input
    (scanCost F mask width size threshold) (Filter.records F) 0 (2000 * L ^ 3) hcost
  have hcode : ProgramEncoding.encodeRecords (Filter.records F) = Filter.formulaCode F := by
    exact (Filter.formulaCode_records F).symm
  rw [hcode] at hb
  simp only [Nat.zero_add] at hb
  have hL : 1 ≤ L := by dsimp [L, scanVolume]; omega
  have hlen : (Filter.formulaCode F).length + 1 ≤ L := by dsimp [L, scanVolume]; omega
  have hmul := Nat.mul_le_mul_left (2000 * L ^ 3 + 17) hlen
  have hlin : L ≤ L ^ 4 := Nat.le_self_pow (by decide) L
  have heq : (2000 * L ^ 3 + 17) * L = 2000 * L ^ 4 + 17 * L := by ring
  rw [heq] at hmul
  change _ ≤ 3000 * L ^ 4
  omega

theorem phase_eval (F : Formula) (base : List Bool) (c h : ℕ) (mask : List Bool)
    (d : Data) (hd : Boundary F base d) :
    ∃ word : List Bool, ∃ t ≤ phaseBound F base c h mask, ∃ e : Data,
      Eval (phase c h mask) t d e ∧
      BinaryArithmetic.toNat word = BinaryArithmetic.toNat base ^ (c - h) ∧
      word.length ≤ 1 + (c - h) * base.length ∧
      (∀ i : Fin 24, i ≠ 9 → i ≠ 12 → e.stacks i = d.stacks i) ∧
      e.regs 23 = (widthFamily F c.bits).any
        (fun C => accepted (widthFamily F c.bits) C mask c.bits h.bits word) ∧
      (e.regs 23 = false → e.stacks = d.stacks) ∧
      (e.regs 23 = true → ∃ C ∈ widthFamily F c.bits,
        accepted (widthFamily F c.bits) C mask c.bits h.bits word = true ∧
        e.stacks 9 = Filter.clauseCode (masked mask C) ∧
        e.stacks 12 = Filter.formulaCode (selectedRaw F c (masked mask C))) := by
  let Fc := widthFamily F c.bits
  have hw (i : Fin 9) : d.stacks (Fin.castAdd 15 i) = [] := by
    apply hd.scratch
    · intro heq; have hh := congrArg Fin.val heq; change i.val = 13 at hh; have := i.isLt; omega
    · intro heq; have hh := congrArg Fin.val heq; change i.val = 19 at hh; have := i.isLt; omega
  obtain ⟨u, hu, a, ha, has, _⟩ := familyInit_eval_q684 F c.bits d hd.formula_word hw
    (hd.scratch 9 (by decide) (by decide)) (hd.scratch 10 (by decide) (by decide))
    (hd.scratch 11 (by decide) (by decide)) (hd.scratch 12 (by decide) (by decide))
    (hd.scratch 16 (by decide) (by decide)) (hd.scratch 18 (by decide) (by decide))
  have haw (i : Fin 9) : a.stacks (Fin.castAdd 15 i) = [] := by
    rw [has, update_high_apply_low _ 18 _ i (by decide),
      update_high_apply_low _ 16 _ i (by decide)]
    exact hw i
  obtain ⟨v, hv, word, b, hb, hbs, hval, hlen, _⟩ := parameterInit_eval (c - h) h.bits base
    (Filter.formulaCode Fc) a
    (by simp [has, hd.parameter_word]) (by simp [has, Fc])
    (by simpa [has] using hd.scratch 20 (by decide) (by decide))
    (by simpa [has] using hd.scratch 10 (by decide) (by decide))
    (by simpa [has] using hd.scratch 17 (by decide) (by decide))
    (by simpa [has] using hd.scratch 14 (by decide) (by decide)) haw
  have hready : ScanReady Fc c.bits h.bits word b := by
    constructor
    · simp [hbs, has]
    · simp [hbs]
    · simp [hbs]
    · simp [hbs, has, Fc]
    · intro i
      have hi14 : Fin.castAdd 11 i ≠ (14 : Fin 24) := by
        intro he; have hh := congrArg Fin.val he; change i.val = 14 at hh; have := i.isLt; omega
      have hi17 : Fin.castAdd 11 i ≠ (17 : Fin 24) := by
        intro he; have hh := congrArg Fin.val he; change i.val = 17 at hh; have := i.isLt; omega
      have hi20 : Fin.castAdd 11 i ≠ (20 : Fin 24) := by
        intro he; have hh := congrArg Fin.val he; change i.val = 20 at hh; have := i.isLt; omega
      have hi18 : Fin.castAdd 11 i ≠ (18 : Fin 24) := by
        intro he; have hh := congrArg Fin.val he; change i.val = 18 at hh; have := i.isLt; omega
      have hi16 : Fin.castAdd 11 i ≠ (16 : Fin 24) := by
        intro he; have hh := congrArg Fin.val he; change i.val = 16 at hh; have := i.isLt; omega
      have hi13 : Fin.castAdd 11 i ≠ (13 : Fin 24) := by
        intro he; have hh := congrArg Fin.val he; change i.val = 13 at hh; have := i.isLt; omega
      have hi19 : Fin.castAdd 11 i ≠ (19 : Fin 24) := by
        intro he; have hh := congrArg Fin.val he; change i.val = 19 at hh; have := i.isLt; omega
      simpa [hbs, has, hi14, hi17, hi20, hi18, hi16] using hd.scratch _ hi13 hi19
  obtain ⟨w, next, hwtime, hmiss, hvisits, hscan⟩ := scan_eval Fc mask c.bits h.bits word b
    hready (b.regs 21) (b.regs 22) (b.regs 23)
  have hstart : RecordPrograms.state ports b (b.regs 21) (b.regs 22) (b.regs 23)
      (Filter.formulaCode Fc) [] = b := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · simp [ports, hbs]
    · simpa [ports, hbs, has] using hd.scratch 15 (by decide) (by decide)
  rw [hstart] at hscan
  let test := scanTest Fc mask c.bits h.bits word
  let found := (Filter.records Fc).any test
  let z := RecordPrograms.state ports next false true found
    (RecordPrograms.unread test (Filter.records Fc) []) []
  change Eval (RecordPrograms.iterate ports (candidate mask)) w b z at hscan
  have hframe := scan_visits_frame hvisits
  let L := phaseVolume F base c h mask
  have hvolume : scanVolume Fc mask c.bits h.bits word ≤ L := by
    dsimp [scanVolume, L, phaseVolume, Fc]
    omega
  have hwbound : w ≤ 3000 * L ^ 4 :=
    hwtime.trans ((scan_budget_le Fc mask c.bits h.bits word).trans
      (Nat.mul_le_mul_left 3000 (Nat.pow_le_pow_left hvolume 4)))
  have hzbound (i : Fin 24) (hi : i ∈ ([14, 18, 16, 20, 17] : List (Fin 24))) :
      (z.stacks i).length ≤ L := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · have hh := unread_length_le test (Filter.records Fc)
      rw [← Filter.formulaCode_records] at hh
      change (RecordPrograms.unread test (Filter.records Fc) []).length ≤ L
      dsimp [L, phaseVolume, Fc] at *
      omega
    all_goals simp only [z, RecordPrograms.state, ports, Function.update_apply]
    all_goals rw [hframe _ (by decide) (by decide)]
    all_goals simp only [hbs, has, Function.update_apply]
    all_goals norm_num
    all_goals dsimp [L, phaseVolume, Fc] at *; omega
  obtain ⟨x, hx, e, he, hes, her⟩ := clearMany_eval [14, 18, 16, 20, 17] L z hzbound
  have hef (i : Fin 24) (hi9 : i ≠ 9) (hi12 : i ≠ 12) : e.stacks i = d.stacks i := by
    rw [hes]
    by_cases hi : i ∈ ([14, 18, 16, 20, 17] : List (Fin 24))
    · simp only [eraseWords, hi, ite_true, if_true]
      symm
      apply hd.scratch
      · intro h; subst i; simp at hi
      · intro h; subst i; simp at hi
    · have hi14 : i ≠ 14 := by intro h; subst i; simp at hi
      have hi18 : i ≠ 18 := by intro h; subst i; simp at hi
      have hi16 : i ≠ 16 := by intro h; subst i; simp at hi
      have hi20 : i ≠ 20 := by intro h; subst i; simp at hi
      have hi17 : i ≠ 17 := by intro h; subst i; simp at hi
      by_cases hi15 : i = 15
      · subst i
        simpa [eraseWords, z, RecordPrograms.state, ports] using
          (hd.scratch 15 (by decide) (by decide)).symm
      · simp only [eraseWords, hi, ite_false, if_false, z, RecordPrograms.state, ports,
          Function.update_apply, hi14, hi15, ite_false]
        rw [hframe i hi9 hi12]
        simp [hbs, has, hi14, hi18, hi16, hi20, hi17]
  have he9 : e.stacks 9 = next.stacks 9 := by simp [hes, eraseWords, z, RecordPrograms.state, ports]
  have he12 : e.stacks 12 = next.stacks 12 := by simp [hes, eraseWords, z, RecordPrograms.state, ports]
  have he23 : e.regs 23 = found := by
    simpa [z, RecordPrograms.state, ports] using her 23 (by decide) (by decide)
  refine ⟨word, u + (v + (w + x)), ?_, e, ha.seq (hb.seq (hscan.seq he)),
    hval, hlen, hef, ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hx
    unfold phaseBound
    dsimp [Fc] at hv
    dsimp [L] at hwbound hx
    omega
  · exact he23.trans (scan_any_eq Fc mask c.bits h.bits word)
  · intro hfalse
    have hn := scan_visits_miss hvisits (he23.symm.trans hfalse)
      (hready.scratch 9) (hready.scratch 12)
    funext i
    by_cases hi9 : i = 9
    · subst i; rw [he9, hn]; simp [hbs, has]
    by_cases hi12 : i = 12
    · subst i; rw [he12, hn]; simp [hbs, has]
    exact hef i hi9 hi12
  · intro htrue
    obtain ⟨C, hCF, hacc, h9, h12⟩ := scan_visits_hit hvisits (he23.symm.trans htrue)
    refine ⟨C, hCF, hacc, he9.trans h9, ?_⟩
    simpa only [ArithmeticExpressionSupport.bits_value] using
      he12.trans (h12.trans (congrArg Filter.formulaCode (selectedFamily_widthFamily F (masked mask C) c.bits)))

theorem accepted_eq_passCandidate (F : Formula) (base word : List Bool) (c h : ℕ)
    (mask : List Bool) (hword : BinaryArithmetic.toNat word = BinaryArithmetic.toNat base ^ (c - h))
    (C : Clause) :
    accepted (widthFamily F c.bits) C mask c.bits h.bits word =
      passCandidate F (BinaryArithmetic.toNat base) (c, h, mask) C := by
  have hcount := congrArg List.length (selectedFamily_widthFamily F (masked mask C) c.bits)
  simp only [selectedFamily, List.length_reverse, ArithmeticExpressionSupport.bits_value] at hcount
  simp only [accepted, ArithmeticExpressionSupport.bits_value, hword, hcount, passCandidate]

theorem phase_eval_natural (F : Formula) (base : List Bool) (p : ℕ × ℕ × List Bool)
    (d : Data) (hd : Boundary F base d) :
    ∃ t ≤ phaseBound F base p.1 p.2.1 p.2.2, ∃ e : Data,
      Eval (phase p.1 p.2.1 p.2.2) t d e ∧
      (∀ i : Fin 24, i ≠ 9 → i ≠ 12 → e.stacks i = d.stacks i) ∧
      e.regs 23 = passFound F (BinaryArithmetic.toNat base) p ∧
      (e.regs 23 = false → e.stacks = d.stacks) ∧
      (e.regs 23 = true → ∃ C ∈ widthFamily F p.1.bits,
        passCandidate F (BinaryArithmetic.toNat base) p C = true ∧
        e.stacks 9 = Filter.clauseCode (masked p.2.2 C) ∧
        e.stacks 12 = Filter.formulaCode (selectedRaw F p.1 (masked p.2.2 C))) := by
  obtain ⟨word, t, ht, e, he, hval, _, hframe, hfound, hmiss, hhit⟩ :=
    phase_eval F base p.1 p.2.1 p.2.2 d hd
  have hh (C : Clause) := accepted_eq_passCandidate F base word p.1 p.2.1 p.2.2 hval C
  refine ⟨t, ht, e, he, hframe, ?_, hmiss, ?_⟩
  · simpa only [hh, passFound] using hfound
  · intro htrue
    obtain ⟨C, hC, hacc, hs9, hs12⟩ := hhit htrue
    exact ⟨C, hC, (hh C).symm.trans hacc, hs9, hs12⟩

theorem chain_stop (commands : List Code) (d : Data) (hfound : d.regs 23 = true) :
    ∃ t ≤ 1, Eval (chain commands) t d d := by
  cases commands with
  | nil => exact ⟨0, by decide, .base (.skip d)⟩
  | cons head tail => exact ⟨1, by decide, .ite_true hfound (.base (.skip d))⟩

theorem chain_eval (F : Formula) (base : List Bool) (ps : List (ℕ × ℕ × List Bool))
    (d : Data) (hd : Boundary F base d) (hfalse : d.regs 23 = false) :
    ∃ t ≤ chainBudget F base ps, ∃ e : Data,
      Eval (chain (ps.map fun p => phase p.1 p.2.1 p.2.2)) t d e ∧
      (∀ i : Fin 24, i ≠ 9 → i ≠ 12 → e.stacks i = d.stacks i) ∧
      e.regs 23 = ps.any (passFound F (BinaryArithmetic.toNat base)) ∧
      (e.regs 23 = false → e.stacks = d.stacks) ∧
      (e.regs 23 = true → SearchHit F (BinaryArithmetic.toNat base) ps e) := by
  induction ps generalizing d with
  | nil =>
    refine ⟨0, by simp [chainBudget], d, .base (.skip d), fun _ _ _ => rfl, ?_,
      fun _ => rfl, ?_⟩
    · simpa using hfalse
    · intro hh; simp [hfalse] at hh
  | cons p ps ih =>
    obtain ⟨u, hu, a, ha, haframe, hafound, hamiss, hahit⟩ := phase_eval_natural F base p d hd
    cases hh : a.regs 23 with
    | false =>
      have has := hamiss hh
      have haBoundary : Boundary F base a := by
        constructor
        · simpa only [has] using hd.formula_word
        · simpa only [has] using hd.parameter_word
        · simpa only [has] using hd.scratch
      obtain ⟨v, hv, e, he, heframe, hefound, hemiss, hehit⟩ := ih a haBoundary hh
      refine ⟨u + v + 1, ?_, e, Eval.ite_false hfalse (ha.seq he), ?_, ?_, ?_, ?_⟩
      · simp only [chainBudget, List.map_cons, List.sum_cons, List.length_cons] at *
        omega
      · intro i hi9 hi12
        exact (heframe i hi9 hi12).trans (haframe i hi9 hi12)
      · simp only [List.any_cons, ← hafound, hh, Bool.false_or]
        exact hefound
      · intro hf
        exact (hemiss hf).trans has
      · intro ht
        obtain ⟨before, chosen, after, C, hsplit, hfailed, hC, hacc, h9, h12⟩ := hehit ht
        refine ⟨p :: before, chosen, after, C, ?_, ?_, hC, hacc, h9, h12⟩
        · simp only [List.cons_append, hsplit]
        · intro q hq
          rcases List.mem_cons.mp hq with heq | hrest
          · subst q; exact hafound.symm.trans hh
          · exact hfailed q hrest
    | true =>
      obtain ⟨v, hv, he⟩ := chain_stop (ps.map fun p => phase p.1 p.2.1 p.2.2) a hh
      obtain ⟨C, hC, hacc, h9, h12⟩ := hahit hh
      refine ⟨u + v + 1, ?_, a, Eval.ite_false hfalse (ha.seq he), haframe, ?_, ?_, ?_⟩
      · simp only [chainBudget, List.map_cons, List.sum_cons, List.length_cons]
        omega
      · simp [List.any_cons, ← hafound, hh]
      · intro hf; simp [hh] at hf
      · intro _
        exact ⟨[], p, ps, C, rfl, by simp, hC, hacc, h9, h12⟩

theorem rawCandidate_witness {α : Type*} (k : ℕ) (F : List (List α)) (c : ℕ) (H : List α)
    (h : (c, H) ∈ rawCandidates k F) :
    ∃ C ∈ F, ∃ mask, mask.length = k ∧ C.length = c ∧ masked mask C = H := by
  obtain ⟨C, hCF, hC⟩ := List.mem_flatMap.mp h
  obtain ⟨mask, hm, heq⟩ := List.mem_map.mp hC
  obtain ⟨hc, hH⟩ := Prod.mk.inj heq
  exact ⟨C, hCF, mask, (mem_masks mask k).mp hm, hc, hH⟩

theorem rawCandidate_failure (k : ℕ) (F : Formula) (M c : ℕ) (H : Clause)
    (hraw : (c, H) ∈ rawCandidates k F)
    (hfail : ∀ mask, mask.length = k → passFound F M (c, H.length, mask) = false) :
    (selectedRaw F c H).length < M ^ (c - H.length) := by
  obtain ⟨C, hCF, mask, hm, hc, hH⟩ := rawCandidate_witness k F c H hraw
  have hmem : C ∈ widthFamily F c.bits := by
    rw [mem_widthFamily]
    simpa only [ArithmeticExpressionSupport.bits_value] using And.intro hCF hc
  have hn := List.any_eq_false.mp (hfail mask hm) C hmem
  simpa [passCandidate, hH, Nat.not_le] using hn

theorem SearchHit.priority (k : ℕ) (F : Formula) (M : ℕ) (e : Data)
    (hwidth : ∀ C ∈ F, C.length ≤ k) (hit : SearchHit F M (passes k) e) :
    ∃ c H, RawPriority k F M c H ∧ e.stacks 9 = Filter.clauseCode H ∧
      e.stacks 12 = Filter.formulaCode (selectedRaw F c H) := by
  obtain ⟨before, ⟨c, h, mask⟩, after, C, hsplit, hfailed, hC, hacc, h9, h12⟩ := hit
  have hp : (c, h, mask) ∈ passes k := by rw [hsplit]; simp
  obtain ⟨hc2, hck, hhpos, hhproper, hmask⟩ := (mem_passes k c h mask).mp hp
  have hCF : C ∈ F ∧ C.length = c := by
    simpa only [mem_widthFamily, ArithmeticExpressionSupport.bits_value] using hC
  have hparts : (masked mask C).length = h ∧
      M ^ (c - h) ≤ (selectedRaw F c (masked mask C)).length := by
    simpa only [passCandidate, Bool.and_eq_true, decide_eq_true_eq] using hacc
  refine ⟨c, masked mask C, ?_, h9, h12⟩
  constructor
  · apply List.mem_flatMap.mpr
    refine ⟨C, hCF.1, List.mem_map.mpr ⟨mask, (mem_masks mask k).mpr hmask, ?_⟩⟩
    simp [hCF.2]
  · omega
  · omega
  · simpa only [hparts.1] using hparts.2
  · intro d core hraw hpos hproper hdc
    have hdwidth : d ≤ k := by
      obtain ⟨D, hD, hlen, _⟩ := rawCandidate_spec k F d core hraw
      rw [← hlen]
      exact hwidth D hD
    apply rawCandidate_failure k F M d core hraw
    intro other hother
    have hpm : (d, core.length, other) ∈ passes k :=
      (mem_passes k d core.length other).mpr ⟨by omega, hdwidth, hpos, hproper, hother⟩
    exact hfailed _ (higher_priority_mem_before hsplit hpm (Or.inl hdc))
  · intro core hraw hlarge hproper
    apply rawCandidate_failure k F M c core hraw
    intro other hother
    have hpm : (c, core.length, other) ∈ passes k :=
      (mem_passes k c core.length other).mpr ⟨hc2, hck, by omega, hproper, hother⟩
    exact hfailed _ (higher_priority_mem_before hsplit hpm (Or.inr ⟨rfl, by change h < core.length; omega⟩))

theorem passes_failure (k : ℕ) (F : Formula) (M : ℕ)
    (hwidth : ∀ C ∈ F, C.length ≤ k)
    (hfail : (passes k).any (passFound F M) = false)
    (c : ℕ) (H : Clause) (hraw : (c, H) ∈ rawCandidates k F)
    (hpos : 0 < H.length) (hproper : H.length < c) :
    (selectedRaw F c H).length < M ^ (c - H.length) := by
  have hcwidth : c ≤ k := by
    obtain ⟨C, hC, hc, _⟩ := rawCandidate_spec k F c H hraw
    rw [← hc]
    exact hwidth C hC
  apply rawCandidate_failure k F M c H hraw
  intro mask hmask
  have hm : (c, H.length, mask) ∈ passes k :=
    (mem_passes k c H.length mask).mpr ⟨by omega, hcwidth, hpos, hproper, hmask⟩
  simpa only [Bool.not_eq_true] using List.any_eq_false.mp hfail _ hm

theorem command_eval_q684_oai (k : ℕ) (F : Formula) (base : List Bool) (d : Data)
    (hd : Boundary F base d) (hwidth : ∀ C ∈ F, C.length ≤ k) :
    ∃ t ≤ 1 + chainBudget F base (passes k), ∃ e : Data,
      Eval (command k) t d e ∧
      (∀ i : Fin 24, i ≠ 9 → i ≠ 12 → e.stacks i = d.stacks i) ∧
      (e.regs 23 = false → e.stacks = d.stacks ∧
        ∀ c H, (c, H) ∈ rawCandidates k F → 0 < H.length → H.length < c →
          (selectedRaw F c H).length < BinaryArithmetic.toNat base ^ (c - H.length)) ∧
      (e.regs 23 = true → ∃ c H, RawPriority k F (BinaryArithmetic.toNat base) c H ∧
        e.stacks 9 = Filter.clauseCode H ∧
        e.stacks 12 = Filter.formulaCode (selectedRaw F c H)) := by
  let a : Data := ⟨Function.update d.regs 23 false, d.stacks⟩
  have ha : Eval (atom (.set 23 false)) 1 d a := .base (.atom _ _)
  obtain ⟨t, ht, e, he, hframe, hfound, hmiss, hhit⟩ := chain_eval F base (passes k) a
      ⟨hd.formula_word, hd.parameter_word, hd.scratch⟩ (by simp [a])
  refine ⟨1 + t, by omega, e, ha.seq he, hframe, ?_, ?_⟩
  · intro hf
    refine ⟨hmiss hf, ?_⟩
    exact passes_failure k F (BinaryArithmetic.toNat base) hwidth (hfound.symm.trans hf)
  · intro hf
    exact (hhit hf).priority k F (BinaryArithmetic.toNat base) e hwidth

end Selector

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram
end

theorem solution : type_of% @OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.command_eval_q684_oai := @OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.command_eval_q684_oai
