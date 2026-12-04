-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.group
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:50:42.687375+00:00
-- url     : https://prove2.me/submissions/6535bf03-8eb9-4c64-a08c-65c2c2c97662

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Init
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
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
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WithBot
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_e2.hex_fa.Def_OAIQ684E037
import Theorems.hex_b0.hex_65.Thm_OAI_Computability_VPVNP_CompressorRecords_BlockProgram_directory_rows
import Theorems.hex_43.hex_5f.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkHeaderGreedyPackets_header_walk

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word code for the greedy descriptor choices

A vertex's record contains a fixed number of forbidden expressions. Each
expression is the xor of the words named by its row of pointers. A color
test uses one pointer to the neighbor's current assignment. The tag tests
in Appendix C use the arc displacement, up to two increments, and the
neighbor's current offset. Zero terms can be supplied by a shared zero cell.
The instruction table is fixed once the degree and row arity are fixed.

Starting from candidate zero, each pass increments the candidate exactly
when it occurs among the forbidden expressions. The length of that list
bounds the number of passes needed, including when entries are repeated.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

private theorem Run.nil (s : Word w) (m : Memory w) (rs : Regs w 8) :
    Run s m [] rs rs 0 0 := ⟨[], rfl, rfl, rfl⟩

private theorem Run.append {s : Word w} {m : Memory w} {a b : Code}
    {r t u : Regs w 8} {sa sb pa pb : ℕ}
    (ha : Run s m a r t sa pa) (hb : Run s m b t u sb pb) :
    Run s m (a ++ b) r u (sa + sb) (pa + pb) := by
  obtain ⟨es, he, hse, hpe⟩ := ha
  obtain ⟨fs, hf, hsf, hpf⟩ := hb
  refine ⟨es ++ fs, by simp [trace_append, he, hf], by simp [hse, hsf], ?_⟩
  simp [probes_append, hpe, hpf]

private theorem fetch_run (s : Word w) (m : Memory w) (n : ℕ) (rs : Regs w 8)
    (hu : rs 1 = 1) :
    ∃ out, Run s m (fetch n) rs out (4 * n) (2 * n) ∧
      out 3 = (readExpression m n (rs 3) (rs 4)).1 ∧
      out 4 = (readExpression m n (rs 3) (rs 4)).2 ∧
      ∀ i : Fin 8, i ≠ 3 → i ≠ 4 → i ≠ 7 → out i = rs i := by
  induction n generalizing rs with
  | zero => exact ⟨rs, Run.nil s m rs, rfl, rfl, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let ptr := rs 3
    let addr := m ptr.val
    let val := m addr.val
    let v := BinaryOp.bitXor.eval (rs 4) val
    let mid := Function.update (Function.update (Function.update rs (7 : Fin 8) val) 4 v) 3 (ptr + 1)
    have hmid : Run s m fetchOne rs mid 4 2 := by
      refine ⟨[.read ptr addr, .read addr val, .tick, .tick], ?_, rfl, rfl⟩
      simp (config := { decide := true }) [fetchOne, trace, Op.effect, BinaryOp.eval, hu,
        mid, ptr, addr, val, v, Function.update]
    obtain ⟨out, ho, h3, h4, hk⟩ := ih mid (by simpa [mid] using hu)
    refine ⟨out, ?_, ?_, ?_, fun i a b c => ?_⟩
    · simpa [fetch, Nat.mul_succ, Nat.add_comm] using hmid.append ho
    · simpa [readExpression, mid, ptr, addr, val, v] using h3
    · simpa [readExpression, mid, ptr, addr, val, v] using h4
    · rw [hk i a b c]; simp [mid, Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne c]

private theorem quotient_ne (a b : Word w) :
    BinaryOp.div.eval (a - b) (a - b) = if a = b then 0 else 1 := by
  by_cases he : a = b
  · simp [he, BinaryOp.eval]
  · have h : (a - b).val ≠ 0 := by
      intro hz
      exact he (sub_eq_zero.mp (Fin.ext hz))
    simp [BinaryOp.eval, he, Nat.div_self (Nat.pos_of_ne_zero h)]
    rfl

private theorem compare_run (s : Word w) (m : Memory w) (rs : Regs w 8) :
    ∃ out, Run s m compareWord rs out 3 0 ∧
      out 6 = (if rs 2 = rs 4 then 0 else rs 6) ∧
      ∀ i : Fin 8, i ≠ 5 → i ≠ 6 → out i = rs i := by
  let val := BinaryOp.div.eval (rs 2 - rs 4) (rs 2 - rs 4)
  let out := Function.update (Function.update rs (5 : Fin 8) val) 6 (rs 6 * val)
  refine ⟨out, ⟨[.tick, .tick, .tick], ?_, rfl, rfl⟩, ?_, fun i h5 h6 => ?_⟩
  · simp (config := { decide := true }) [trace, Op.effect, compareWord, val, out, BinaryOp.eval,
      Function.update]
  · by_cases h : rs 2 = rs 4 <;> simp [out, val, quotient_ne, h]
  · simp [out, Function.update_of_ne h5, Function.update_of_ne h6]

private theorem scan_run (s : Word w) (m : Memory w) (arity n : ℕ) (rs : Regs w 8)
    (hu : rs 1 = 1) :
    ∃ out, Run s m (scan arity n) rs out ((4 * arity + 4) * n) (2 * arity * n) ∧
      out 6 = (if rs 2 ∈ readRows m arity n (rs 3) then 0 else rs 6) ∧
      ∀ i : Fin 8, i < 3 → out i = rs i := by
  induction n generalizing rs with
  | zero => exact ⟨rs, Run.nil s m rs, by simp [readRows], fun _ _ => rfl⟩
  | succ n ih =>
    let reset := Function.update rs (4 : Fin 8) 0
    have hreset : Run s m [.constant 4 0] rs reset 1 0 := ⟨[.tick], rfl, rfl, rfl⟩
    obtain ⟨f, hf, hp, hv, hfk⟩ := fetch_run s m arity reset (by simpa [reset] using hu)
    have fp : f 3 = (readExpression m arity (rs 3) 0).1 := by simpa [reset] using hp
    have fv : f 4 = (readExpression m arity (rs 3) 0).2 := by simpa [reset] using hv
    have fkeep (i : Fin 8) (h : i < 3 ∨ i = 6) : f i = rs i := by
      have h3 : i ≠ 3 := by omega
      have h4 : i ≠ 4 := by omega
      have h7 : i ≠ 7 := by omega
      rw [hfk i h3 h4 h7]; simp [reset, Function.update_of_ne h4]
    obtain ⟨c, hc, hc6, hck⟩ := compare_run s m f
    have ck (i : Fin 8) (h : i < 3) : c i = rs i :=
      (hck i (by omega) (by omega)).trans (fkeep i (.inl h))
    obtain ⟨out, ho, ho6, hok⟩ := ih c ((ck 1 (by decide)).trans hu)
    refine ⟨out, ?_, ?_, fun i hi => (hok i hi).trans (ck i hi)⟩
    · have h := ((hreset.append hf).append hc).append ho
      convert h using 1 <;> first | rfl | ring
    · rw [ho6, hc6, ck 2 (by decide), hck 3 (by decide) (by decide), fp,
        fkeep 2 (.inl (by decide)), fkeep 6 (.inr rfl), fv]
      simp only [readRows, List.mem_cons]
      split_ifs <;> simp_all


private theorem pass_run (s : Word w) (m : Memory w) (arity n : ℕ) (rs : Regs w 8)
    (hu : rs 1 = 1) :
    ∃ out, Run s m (pass arity n) rs out ((4 * arity + 4) * n + 4) (2 * arity * n) ∧
      out 2 = (if rs 2 ∈ readRows m arity n (rs 0) then rs 2 + 1 else rs 2) ∧
      out 0 = rs 0 ∧ out 1 = rs 1 := by
  let reset := Function.update (Function.update rs (3 : Fin 8) (rs 0)) 6 (rs 1)
  have hr : Run s m [.copy 3 0, .copy 6 1] rs reset 2 0 := by
    refine ⟨[.tick, .tick], ?_, rfl, rfl⟩
    simp [trace, Op.effect, reset]
  obtain ⟨c, hc, h6, hk⟩ := scan_run s m arity n reset (by simpa [reset] using hu)
  have keep (i : Fin 8) (hi : i < 3) : c i = rs i := by
    rw [hk i hi]; simp [reset, Function.update_of_ne (show i ≠ 3 by omega),
      Function.update_of_ne (show i ≠ 6 by omega)]
  have hflag : c 6 = if rs 2 ∈ readRows m arity n (rs 0) then 0 else 1 := by
    simpa [reset, hu] using h6
  let diff := c 1 - c 6
  let out := Function.update (Function.update c (6 : Fin 8) diff) 2 (c 2 + diff)
  have ht : Run s m [.binary .sub 6 1 6, .binary .add 2 2 6] c out 2 0 := by
    refine ⟨[.tick, .tick], ?_, rfl, rfl⟩
    simp [trace, Op.effect, out, diff, BinaryOp.eval]
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · convert (hr.append hc).append ht using 1 <;> first | rfl | omega
  · by_cases h : rs 2 ∈ readRows m arity n (rs 0) <;>
      simp [out, diff, hflag, keep 1 (by decide), keep 2 (by decide), hu, h]
  · simpa [out] using keep 0 (by decide)
  · simpa [out] using keep 1 (by decide)

private theorem mem_values (x : Word w) (xs : List (Word w)) :
    x.val ∈ xs.map Fin.val ↔ x ∈ xs  := by
  constructor
  · intro h
    obtain ⟨y, hy, hval⟩ := List.mem_map.mp h
    rwa [← Fin.ext hval]
  · exact List.mem_map_of_mem

private theorem passes_run (s : Word w) (m : Memory w) (arity n j : ℕ) (rs : Regs w 8)
    (hu : rs 1 = 1) (hfit : (rs 2).val + j < 2 ^ w) :
    ∃ out, Run s m (passes arity n j) rs out (((4 * arity + 4) * n + 4) * j)
      (2 * arity * n * j) ∧
      (out 2).val = climb ((readRows m arity n (rs 0)).map Fin.val) j (rs 2).val := by
  induction j generalizing rs with
  | zero => exact ⟨rs, Run.nil s m rs, rfl⟩
  | succ j ih =>
    obtain ⟨c, hc, h2, h0, h1⟩ := pass_run s m arity n rs hu
    have hv : (c 2).val = if (rs 2).val ∈ (readRows m arity n (rs 0)).map Fin.val
        then (rs 2).val + 1 else (rs 2).val := by
      simp only [mem_values, h2]
      split_ifs with h
      · have hone : (1 : Word w).val = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        rw [Fin.val_add, hone, Nat.mod_eq_of_lt (by omega)]
      · rfl
    have hfit' : (c 2).val + j < 2 ^ w := by rw [hv]; split <;> omega
    obtain ⟨out, ho, hval⟩ := ih c (h1.trans hu) hfit'
    refine ⟨out, ?_, ?_⟩
    · simpa [passes, Nat.mul_succ, Nat.add_comm] using hc.append ho
    · rw [hval, h0, hv, climb]

/-- The block reads from the descriptor address in register zero. The stated
event counts include all row dereferences, even for a repeated forbidden word. -/
theorem choose_trace (s : Word w) (m : Memory w) (arity n : ℕ) (rs : Regs w 8)
    (hfit : n < 2 ^ w) :
    ∃ es out, trace Fin.elim0 s (choose arity n) rs m = some (es, out, m) ∧
      es.length = 2 + ((4 * arity + 4) * n + 4) * n ∧
      countProbes es = 2 * arity * n * n ∧
      (out 2).val = climb ((readRows m arity n (rs 0)).map Fin.val) n 0 := by
  let init := Function.update (Function.update rs (1 : Fin 8) 1) 2 0
  have hi : Run s m [.constant 1 1, .constant 2 0] rs init 2 0 := ⟨[.tick, .tick], rfl, rfl, rfl⟩
  obtain ⟨out, ho, hv⟩ := passes_run s m arity n n init (by simp [init]) (by simpa [init] using hfit)
  obtain ⟨es, he, hl, hp⟩ := hi.append ho
  exact ⟨es, out, he, hl, by simpa using hp, by simpa [init] using hv⟩

theorem visit_native (m : Memory w) (base v : Word w) (arity n : ℕ) (hfit : n < 2 ^ w)
    (hvalue : climb ((readRows m arity n (base + 1 + 1)).map Fin.val) n 0 = v.val) :
    Visit m base arity n v := by
  let init : Regs w 8 := Function.update (Function.update (Function.update (fun _ => 0) (0 : Fin 8) base) 1 1) 0 (base + 1 + 1)
  have hhead : trace Fin.elim0 base visitHead (fun _ : Fin 8 => 0) m =
      some ([.tick, .tick, .tick, .tick], init, m) := by
    simp (config := {decide := true}) [visitHead, trace, Op.effect, BinaryOp.eval, init, Function.update]
    rfl
  obtain ⟨es, c, hc, hl, hp, hv⟩ := choose_trace base m arity n init hfit
  have cv : c 2 = v := Fin.ext (by simpa [init, hvalue] using hv)
  let a := m base.val
  let next := m (base + 1).val
  let tailEvents : List (Event w) := [.tick, .read base a, .tick, .tick, .read (base + 1) next, .write a v]
  let out := Function.update (Function.update (Function.update (Function.update (Function.update c (7 : Fin 8) base) 5 a)
    1 1) 7 (base + 1)) 4 next
  let final := writeMemory m a v
  have ht : trace Fin.elim0 base visitTail c m = some (tailEvents, out, final) := by
    simp (config := {decide := true}) [visitTail, trace, Op.effect, BinaryOp.eval, a, next, tailEvents, cv,
      out, final, Function.update]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  let events := ([.tick, .tick, .tick, .tick] ++ es) ++ tailEvents
  have he : trace Fin.elim0 base (visitCode arity n) (fun _ : Fin 8 => 0) m = some (events, out, final) := by
    simp [visitCode, trace_append, hhead, hc, ht, events]
  refine ⟨events, ?_, trace_after he, ?_, ?_⟩
  · let M := visitMachine w arity n
    change execute M.program (1 + (visitCode arity n).length)
      ⟨M.entry, base, fun _ => 0, fun _ => 0⟩ m [] = _
    dsimp only [M, visitMachine]
    rw [execute_template, run_eq_trace, he]
    simp [out, next]
  · simp [events, tailEvents, hl]; omega
  · simp [events, probes_append, tailEvents, countProbes, hp]; omega

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyInit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Emitting greedy operand rows from the level's slot tables

Outgoing and incoming mate arrays are indexed by `vertex * degree + port`.
Each cell contains the packed vertex and port at the opposite incidence.
Displacements use the outgoing slot index. Labels use the vertex index.
The row initializer reads exactly one mate, obtains the neighbor by division,
and writes the one or four operand addresses used by the greedy visitor.

Registers 0–7 carry the vertex index, destination cursor, degree, outgoing
and incoming table bases, displacement base, assignment base and zero cell.
The finite public table holds the local slot numbers and is common to all
vertices and all compression levels of the same degree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.SlotGraph

variable {V : Type*} {N w d : ℕ}

private theorem port_fit (order : V ≃ Fin N) (e : V × Fin d) (fit : N * d ≤ 2 ^ w) :
    (order e.1).val * d + e.2.val < 2 ^ w := by
  have h := Nat.mul_le_mul_right d (Nat.succ_le_of_lt (order e.1).isLt)
  rw [Nat.succ_mul] at h
  have := e.2.isLt
  omega

private theorem packed_eq {T : PortTables w} {G : SlotGraph V d} {order : V ≃ Fin N}
    {m : Memory w} (rep : T.Represents G order m) (x : V) (i : Fin d) :
    vertexNumber order x * T.degree + slotNumbers w d i.castSucc = portNumber order (x, i) := by
  apply Fin.ext
  have hi : i.val < 2 ^ w := i.isLt.trans (rep.degree ▸ T.degree.isLt)
  have hx := (order x).isLt.trans_le rep.vertices
  have hp := port_fit order (x, i) rep.fits
  have hmul : (order x).val * d < 2 ^ w := (Nat.le_add_right ..).trans_lt hp
  simp [vertexNumber, slotNumbers, portNumber, Fin.val_add, Fin.val_mul, rep.degree,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hmul, Nat.mod_eq_of_lt hp]

private theorem unpack_eq {T : PortTables w} {G : SlotGraph V d} {order : V ≃ Fin N}
    {m : Memory w} (rep : T.Represents G order m) (e : V × Fin d) :
    BinaryOp.div.eval (portNumber order e) T.degree = vertexNumber order e.1 := by
  have hpos : 0 < d := Nat.zero_lt_of_lt e.2.isLt
  have hv : (portNumber (w := w) order e).val = (order e.1).val * d + e.2.val :=
    Nat.mod_eq_of_lt (port_fit order e rep.fits)
  change Fin.ofNat _ ((portNumber (w := w) order e).val / T.degree.val) = _
  rw [hv, rep.degree, Nat.mul_comm (order e.1).val d, Nat.mul_add_div hpos, Nat.div_eq_of_lt e.2.isLt, Nat.add_zero]
  rfl

private theorem mate_trace (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (m : Memory w) (rep : T.Represents G order m) (s dest : Word w) (rs : Regs w 13)
    (x : V) (t : Bool × Fin d) (h : RowInput T (vertexNumber order x) dest rs) :
    ∃ es out, trace (slotNumbers w d) s (loadMate t.1 t.2) rs m = some (es, out, m) ∧
      es.length = 8 ∧ countProbes es = 1 ∧
      RowInput T (vertexNumber order x) dest out ∧ out 11 = 1 ∧
      out 8 = portNumber order (arcOf G x t) ∧ out 9 = vertexNumber order (neighbor G x t) := by
  obtain ⟨out, i⟩ := t
  have hpack := packed_eq rep x i
  cases out
  all_goals
    simp (config := {decide := true}) [loadMate, trace, Op.effect, BinaryOp.eval, Function.update,
      countProbes, h.vertex, h.degree, h.outgoing, h.incoming, hpack, rep.outgoing, rep.incoming,
      arcOf, neighbor]
  all_goals
    refine ⟨⟨h.vertex, h.dest, h.degree, h.outgoing, h.incoming, h.shifts, h.labels, h.zero⟩, rfl, ?_⟩
    exact unpack_eq rep _

theorem tagOperands_addresses (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (x : V) (t : TagTests d) :
    (tagOperands t).map (operandAddress T G order x t.1) = tagPointers G (T.addresses order) x t := by
  obtain ⟨⟨out, i⟩, a | ⟨a, b⟩⟩ := t
  · cases out <;> cases a <;> rfl
  · cases out <;> cases a <;> cases b <;> rfl


private theorem count_append (es fs : List (Event w)) :
    countProbes (es ++ fs) = countProbes es + countProbes fs := by
  induction es with
  | nil => simp [countProbes]
  | cons e es ih => cases e <;> simp [countProbes, ih, Nat.add_assoc]

private theorem emit_trace (s : Word w) (m : Memory w) (rs : Regs w 13)
    (one : rs 11 = 1) (a : Operand d) :
    ∃ es out, trace (slotNumbers w d) s (emitOperand a) rs m =
      some (es, out, writeMemory m (rs 1) (regValue rs a)) ∧
      es.length = (emitOperand a).length ∧ countProbes es = 1 ∧ out 1 = rs 1 + 1 ∧
      ∀ i : Fin 13, i ≠ 1 → i ≠ 10 → i ≠ 12 → out i = rs i := by
  cases a
  case' increment remote i => cases remote
  all_goals
    simp (config := {decide := true}) [trace, Op.effect, emitOperand, valueCode, BinaryOp.eval, one,
      regValue, countProbes, Function.update]
    intro i h1 h10 h12
    simp_all

private theorem emit_list (s : Word w) (m : Memory w) (rs : Regs w 13)
    (one : rs 11 = 1) (args : List (Operand d)) :
    ∃ es out, trace (slotNumbers w d) s (args.flatMap emitOperand) rs m =
        some (es, out, writeRow m (rs 1) (args.map (regValue rs))) ∧
      es.length = (args.flatMap emitOperand).length ∧ countProbes es = args.length ∧
      out 1 = advance (rs 1) args.length ∧
      ∀ i : Fin 13, i ≠ 1 → i ≠ 10 → i ≠ 12 → out i = rs i := by
  induction args generalizing m rs with
  | nil => exact ⟨[], rs, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  | cons a args ih =>
    obtain ⟨es, mid, he, hl, hp, hd, keep⟩ := emit_trace s m rs one a
    have hval : regValue (d := d) mid = regValue rs := by
      funext b
      cases b
      case' increment remote i => cases remote
      all_goals simp (config := {decide := true}) [regValue, keep]
    obtain ⟨fs, out, hf, hfl, hfp, hout, finalKeep⟩ := ih (writeMemory m (rs 1) (regValue rs a)) mid
      ((keep 11 (by decide) (by decide) (by decide)).trans one)
    refine ⟨es ++ fs, out, ?_, by simp [hl, hfl], by simp [count_append, hp, hfp, Nat.add_comm], ?_,
      fun i h1 h10 h12 => (finalKeep i h1 h10 h12).trans (keep i h1 h10 h12)⟩
    · simp only [List.flatMap_cons, trace_append, he, Option.bind_some, hf, Option.map_some,
        List.map_cons, writeRow, hd, hval]
    · simpa [advance, hd] using hout

/-- The machine reads one directed mate and writes exactly the specified operand
row. No later lookup in this row depends on the overwritten external cells. -/
theorem initRow_trace (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (m : Memory w) (rep : T.Represents G order m) (s dest : Word w) (rs : Regs w 13)
    (x : V) (t : Bool × Fin d) (h : RowInput T (vertexNumber order x) dest rs) (args : List (Operand d)) :
    ∃ es out, trace (slotNumbers w d) s (initRow t args) rs m =
        some (es, out, writeRow m dest (args.map (operandAddress T G order x t))) ∧
      es.length = (initRow t args).length ∧ countProbes es = 1 + args.length ∧
      RowInput T (vertexNumber order x) (advance dest args.length) out := by
  obtain ⟨es, mid, hm, hl, hp, mi, hu, h8, h9⟩ := mate_trace T G order m rep s dest rs x t h
  have hval : regValue mid = operandAddress T G order x t := by
    funext a
    cases a
    case' increment remote i => cases remote
    all_goals simp only [regValue, operandAddress, mi.zero, mi.shifts, mi.labels, mi.degree, mi.vertex,
      Bool.false_eq_true, ↓reduceIte, h8, h9, packed_eq rep]
  obtain ⟨fs, out, hf, hfl, hfp, hout, hk⟩ := emit_list s m mid hu args
  refine ⟨es ++ fs, out, ?_, ?_, by simp [count_append, hp, hfp], ?_⟩
  · simp [initRow, trace_append, hm, hf, mi.dest, hval]
  · simp [initRow, loadMate, hl, hfl]; omega
  · constructor
    all_goals first
      | simpa [mi.dest] using hout
      | rw [hk _ (by decide) (by decide) (by decide)]; first
          | exact mi.vertex | exact mi.degree | exact mi.outgoing | exact mi.incoming
          | exact mi.shifts | exact mi.labels | exact mi.zero

theorem initRow_length_le (t : Bool × Fin d) (args : List (Operand d)) :
    (initRow t args).length ≤ 8 + 6 * args.length := by
  suffices (args.flatMap emitOperand).length ≤ 6 * args.length by
    rw [initRow, List.length_append, show (loadMate t.1 t.2).length = 8 by rfl]
    omega
  induction args with
  | nil => simp
  | cons a args ih =>
    have ha : (emitOperand a).length ≤ 6 := by cases a <;> simp [emitOperand, valueCode]
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega


theorem keep_tables (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (m : Memory w) (dest : Word w) (words : List (Word w)) (fit : dest.val + words.length ≤ 2 ^ w)
    (rep : T.Represents G order m) (free : T.Free (d := d) order dest.val words.length) :
    T.Represents G order (writeRow m dest words) := by
  refine ⟨rep.degree, rep.fits, rep.vertices, fun e => ?_, fun e => ?_⟩
  · rw [writeRow_outside _ _ _ _ fit (free e T.outgoing (by simp))]
    exact rep.outgoing e
  · rw [writeRow_outside _ _ _ _ fit (free e T.incoming (by simp))]
    exact rep.incoming e

theorem advance_val (dest : Word w) (n : ℕ) (fit : dest.val + n < 2 ^ w) :
    (advance dest n).val = dest.val + n := by
  induction n generalizing dest with
  | zero => simp [advance]
  | succ n ih =>
    have hv := next_val dest (by omega)
    rw [advance, ih _ (by omega), hv]; omega

private theorem advance_add (dest : Word w) (a b : ℕ) :
    advance dest (a + b) = advance (advance dest a) b := by
  induction a generalizing dest with
  | zero => simp [advance]
  | succ a ih => rw [Nat.succ_add, advance, advance, ih]

theorem writeRow_append (m : Memory w) (dest : Word w) (xs ys : List (Word w)) :
    writeRow m dest (xs ++ ys) = writeRow (writeRow m dest xs) (advance dest xs.length) ys := by
  induction xs generalizing m dest with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, writeRow, List.length_cons, advance, ih]

theorem initRows_trace (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (s : Word w) (x : V) (rows : OperandRows d) (m : Memory w) (dest : Word w) (rs : Regs w 13)
    (h : RowInput T (vertexNumber order x) dest rs) (rep : T.Represents G order m)
    (fit : dest.val + (rowWords T G order x rows).length < 2 ^ w)
    (free : T.Free (d := d) order dest.val (rowWords T G order x rows).length) :
    let words := rowWords T G order x rows
    ∃ es out, trace (slotNumbers w d) s (initRows rows) rs m =
        some (es, out, writeRow m dest words) ∧
      es.length = (initRows rows).length ∧ countProbes es = rows.length + words.length ∧
      RowInput T (vertexNumber order x) (advance dest words.length) out := by
  induction rows generalizing m dest rs with
  | nil => exact ⟨[], rs, rfl, rfl, rfl, h⟩
  | cons row rows ih =>
    dsimp only
    obtain ⟨t, args⟩ := row
    let words := args.map (operandAddress T G order x t)
    let rest := rowWords T G order x rows
    have hwords : rowWords T G order x ((t, args) :: rows) = words ++ rest := rfl
    have len : words.length = args.length := List.length_map _
    rw [hwords, List.length_append] at fit free
    have hd : (advance dest words.length).val = dest.val + words.length := advance_val dest _ (by omega)
    have left : T.Free (d := d) order dest.val words.length := fun e b hb => by
      obtain hl | hr := free e b hb
      · exact Or.inl hl
      · exact Or.inr (by omega)
    have right : T.Free (d := d) order (advance dest words.length).val rest.length := fun e b hb => by
      obtain hl | hr := free e b hb
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    obtain ⟨es, mid, he, hl, hp, hm⟩ := initRow_trace T G order m rep s dest rs x t h args
    obtain ⟨fs, out, hf, hfl, hfp, ho⟩ := ih (writeRow m dest words) (advance dest words.length) mid
      (by simpa only [len] using hm) (keep_tables T G order m dest words (by omega) rep left)
      (by change (advance dest words.length).val + rest.length < _; omega) right
    refine ⟨es ++ fs, out, ?_, ?_, ?_, ?_⟩
    · simp only [initRows, List.flatMap_cons, hwords, writeRow_append, trace_append, he,
        Option.bind_some]
      change (trace (slotNumbers w d) s (initRows rows) mid (writeRow m dest words)).map _ = _
      rw [hf]; rfl
    · simp only [List.length_append, hl, hfl, initRows, List.flatMap_cons]
    · rw [count_append, hp, hfp, hwords, List.length_append, List.length_cons, len]
      change 1 + args.length + (rows.length + rest.length) = _
      omega
    · simpa only [hwords, List.length_append, advance_add] using ho

theorem initRows_length_le (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (x : V) (rows : OperandRows d) :
    (initRows rows).length ≤ 8 * rows.length + 6 * (rowWords T G order x rows).length := by
  induction rows with
  | nil => simp [initRows, rowWords]
  | cons row rows ih =>
    change ((initRow row.1 row.2) ++ initRows rows).length ≤
      8 * (rows.length + 1) + 6 * ((row.2.map _ ++ rowWords T G order x rows).length)
    rw [List.length_append, List.length_append, List.length_map, Nat.mul_add, Nat.mul_add]
    have h := initRow_length_le row.1 row.2
    omega

theorem rowWords_color (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N) (x : V) :
    rowWords T G order x (colorOperandRows d) = (colorRows G x (T.addresses (d := d) order).label).flatten := by
  simp [rowWords, colorOperandRows, colorRows, operandAddress, PortTables.addresses,
    Function.comp_def, List.flatMap_def]

theorem rowWords_tag (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N) (x : V) :
    rowWords T G order x (tagOperandRows d) =
      ((tagTests d).map (tagPointers G (T.addresses order) x)).flatten := by
  simp [rowWords, tagOperandRows, Function.comp_def, List.flatMap_def, tagOperands_addresses]

theorem rowWords_color_length (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N) (x : V) :
    (rowWords T G order x (colorOperandRows d)).length = 2 * d := by
  simp [rowWords, colorOperandRows, List.flatMap_map]

theorem rowWords_tag_length (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N) (x : V) :
    (rowWords T G order x (tagOperandRows d)).length = (tagTests d).length * 4 := by
  have h (t : TagTests d) : (tagOperands t).length = 4 := by
    obtain ⟨⟨b,i⟩, a | ⟨a,c⟩⟩ := t <;> rfl
  simp [rowWords, tagOperandRows, List.flatMap_map, h]

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCursor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Level-zero records of the compressor

Six parallel columns are indexed by a base or actual port number. At either
granularity the outgoing column stores an incoming port, and the incoming
column gives the unique outgoing port. Two additional columns give the base
arc's displacement and the actual arc's width. Every cell in these columns
has a direct address in the current level. To query a width at an incoming
port, follow that port's incoming entry into the width column.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM CursorNetwork Compression CursorRAM

namespace IncidenceDirectory

variable {w a l : ℕ}

theorem Represents.greedy {T : IncidenceDirectory w} {X : State a l} {m : Memory w}
    (rep : T.Represents X m) (labels zero : Word w)
    (hd : 2^a < 2^w) (hfit : Fintype.card X.Base * 2^a ≤ 2^w) :
    (T.greedyTables a labels zero).Represents X.slots.base X.baseIndex m where
  degree := Nat.mod_eq_of_lt hd
  fits := hfit
  vertices := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)).trans hfit
  outgoing := rep.baseOut
  incoming := rep.baseIn

end IncidenceDirectory

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelCalendar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online controller for repeated descriptor phases

The finite controller contains the planner tags for an initial sequence and
for one compression block. On each entry it reads the current ordinal and
the total number of phases. A quotient and remainder recover the current
block and its phase. The controller writes the planner tag and returns the address of the
current block header. The subsequent row launch increments the ordinal.
At the total it accepts. The same finite instruction table serves every block count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.LevelCalendar

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w d : ℕ}

theorem Calendar.block_phase (A : Calendar d) (t : ℕ) (i : Fin A.block.length) :
    A.phase (A.initial.length + t*A.block.length+i.val) = A.initial.length+i.val ∧
    A.level (A.initial.length + t*A.block.length+i.val) = t := by
  have hi := i.isLt
  simp only [Calendar.phase, Calendar.level, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_mod_of_lt hi]
  simp only [show ¬ A.initial.length+(t*A.block.length+i.val) < A.initial.length by omega, ↓reduceIte]
  rw [Nat.mul_comm t, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
  trivial

end CompressorRecords.Schedule.LevelCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical header operands for online compressor recipes

Each recipe enters at the first level of its block. A fixed substep offset
and the runtime level stride select the input or output header. Scalar,
incidence, and scratch-array operands use the published pointer cells. The
directory holds exactly the rows visited by the calendar, which may occupy
less space than the polynomial bound reserved in the capacity calculation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.LevelFields

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

variable {L : DescriptorSpace.Layout} {first : ℕ} {pub : Fin 5 → Word w} {state : Word w}
    {m : Memory w}

theorem eval_calendar_entry {d : ℕ} (A : Schedule.LevelCalendar.Calendar d) (pub : Fin 5 → Word w)
    (m : Memory w) (L : DescriptorSpace.Layout)
    (dir : pub 1 = ((directoryBase L) : Word w)) (pitch : A.rowPitch = L.shape.arity + 3)
    (total : m (pub 3).val = ((directoryRows L) : Word w))
    (strideEq : m (pub 1 - 1).val = ((levelWords L) : Word w)) :
    Entry L (A.levelsPerBlock*A.level (m (pub 2).val).val) pub
      (Schedule.LevelCalendar.header A pub m) m := by
  refine ⟨?_,strideEq⟩
  unfold Schedule.LevelCalendar.header
  rw [dir, pitch, total, ← dir, strideEq, dir]
  simp only [levelStart, levelsBase, Nat.cast_add, Nat.cast_mul]
  ring

end CompressorRecords.LevelFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBlockPlanner
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling a finite block of native scans

Each phase contains its worker and exactly the expressions for that worker's
public bank. The phase's position in the program determines the tag written
by its planner. The initial sequence and one complete block determine the
instruction table. The number of repeated blocks enters through the runtime
row count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockPlanner

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe PrimedStackRAM Schedule
open scoped Fin.CommRing

namespace Script

variable (A : Script)

theorem calendar_total (t : ℕ) : (Schedule.Online.calendar A.plan).total t =
    A.initial.length+t*A.block.length := by
  simp [Schedule.Online.calendar, Schedule.LevelCalendar.recipeCalendar,
    Schedule.LevelCalendar.Calendar.total]

theorem block_phase (t : ℕ) (j : Fin A.block.length) :
    (Schedule.Online.calendar A.plan).phase (A.initial.length+t*A.block.length+j.val) =
      (j.natAdd A.initial.length).val ∧
    (Schedule.Online.calendar A.plan).level (A.initial.length+t*A.block.length+j.val) = t := by
  let K := Schedule.Online.calendar A.plan
  have hb : K.block.length = A.block.length :=
    by simp [K,Schedule.Online.calendar,Schedule.LevelCalendar.recipeCalendar]
  have hi : K.initial.length = A.initial.length :=
    by simp [K,Schedule.Online.calendar,Schedule.LevelCalendar.recipeCalendar]
  simpa only [hb,hi,Fin.val_cast,Fin.val_natAdd] using K.block_phase t (j.cast hb.symm)

end Script

end CompressorRecords.BlockPlanner

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological source kernels in external memory

The native descriptor recipe consists of heterogeneous kernels, with
each segment starting from the data memory produced by the preceding one.
Packets retain the source ordinal, actual input memory and report list
when the online dispatcher inserts its control calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords
open BurstRAM

theorem SourceWalk.append {w : ℕ} {J : Type*} {source : J → Memory w → List (Report w) → Prop}
    {is js : List J} {m : Memory w} {rs ts : List (Report w)}
    (h : SourceWalk source is m rs) (h' : SourceWalk source js (after m (eventLog rs)) ts) :
    SourceWalk source (is++js) m (rs++ts) := by
  induction h with
  | done => exact h'
  | @next j is m xs ys hx _ ih =>
    rw [after_append] at h'
    simpa only [List.cons_append,List.append_assoc] using SourceWalk.next hx (ih h')

theorem SourceWalk.singleton {w : ℕ} {J : Type*} {source : J → Memory w → List (Report w) → Prop}
    {i : J} {m : Memory w} {rs : List (Report w)} (h : source i m rs) :
    SourceWalk source [i] m rs := by simpa using SourceWalk.next h (SourceWalk.done _)

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological publication of selected compressor level headers

The input header of each substep begins in terminal format. The first visit
relabels it in place using the selected pass. The second visit computes the
output state's terminal scalars. The third visits the new header and writes
its incidence and table pointers using the initial level's capacities.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockHeaderRun

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe DescriptorSpace LevelFields
open scoped Fin.CommRing

variable {w a b : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
  {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

variable (v : SelectedLevel B f hf)

theorem reports_after (L : Layout) (i j : ℕ) (m : Memory w) :
    after m (eventLog (reports v L i j m)) = finalMemory v L i j m := by
  simp [reports,eventLog,after,List.foldl_append,finalMemory,outputMemory,inputMemory]

end CompressorRecords.BlockHeaderRun

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceLaunch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical launch certificate for the current script phase -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM Schedule BlockPlanner DescriptorSpace

variable {w : ℕ} (A : Script) (base : Word w)
local notation "g₀" => arity A.catalog
local notation "P₀" => Workspace.ports g₀ base

/-- Public field evaluation is all that a typed source stage needs to supply
to identify its computed runtime launch. -/
theorem launch_of_evaluation (L : Layout) (hg : g₀=L.shape.arity) (hb : base.val=L.base) (fit : levelStart L 0 < 2^w)
    (m : Memory w) (v : Visit A w) (room : (m (P₀).ordinal.val).val < directoryRows L)
    (active : m (P₀).ordinal.val < m (P₀).rows.val)
    (st : A.operand base m v.phase (A.visit v.phase).initial = v.start)
    (stop : A.operand base m v.phase (A.visit v.phase).stop = v.stop)
    (args : ∀ i, A.operand base m v.phase ((A.visit v.phase).params i) = v.params i) : v.Launch P₀ m := by
  have eq : evaluated A base m v.phase v.fuel v.choices = v := by
    cases v
    simp_all [evaluated]
    exact funext args
  exact eq ▸ evaluated_launch A base L hg hb fit m v.phase v.fuel v.choices room active

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderPacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native header packets at their actual script occurrences -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.HeaderPacket

open BurstRAM PhaseRecipe BlockPlanner BlockHeaderRun DescriptorSpace SourceTransport SourceOnline
open scoped Fin.CommRing

variable {w : ℕ}

theorem attach_runs {L : Layout} (A : Script) (j : Fin A.size) {v pub s m rs fuel bits}
    (occurrence : A.visit j = v) (h : Run (w := w) L pub s v m rs fuel bits) :
    (attach A j pub s m fuel bits).Runs m rs := by
  subst v
  exact h.execute

theorem attach_checked {L : Layout} (A : Script) (j : Fin A.size) {v pub s m rs fuel bits}
    (occurrence : A.visit j = v) (h : Run (w := w) L pub s v m rs fuel bits) (cap : ℕ)
    (recipe : (A.plan.recipes j).2.code.length+1+2*Schedule.Online.N A.size A.size+5 ≤ cap)
    (clock : fuel+3+4*((A.catalog j).params+1)+2*Schedule.Online.N A.size A.size+5 ≤ cap) :
    Checked A L cap ⟨attach A j pub s m fuel bits,m,rs⟩ := by
  subst v
  exact ⟨h.positive,recipe,clock,h.progress,h.read,h.write⟩

open Compression LevelFields

end CompressorRecords.HeaderPacket

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Indexed memory and complete greedy scans

The mutable assignments occupy one word per base vertex. Each fixed-stride
record following those cells contains the assignment's address, the address
of the next record, and the operand pointers read by the native visit. This
layout permits the same fixed instruction table to visit the entire base.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM Compression Compression.SlotGraph

variable {w N width : ℕ} {V A : Type*}

namespace WalkLayout

variable (L : WalkLayout w N width)

theorem initialMemory_label (ptrs : Fin N → List (Word w)) (outside : Memory w)
    (i : Fin N) : L.initialMemory ptrs outside (L.label i).val = 0 := by
  rw [label_val, initialMemory_label_offset]

theorem initialMemory_field (ptrs : Fin N → List (Word w)) (outside : Memory w)
    (i : Fin N) {t : ℕ} (ht : t < 2 + width) :
    L.initialMemory ptrs outside (L.origin + N + i.val * (2 + width) + t) =
      ((L.record ptrs i)[t]?).getD 0 := by
  let z := L.origin + N + i.val * (2 + width) + t
  have hsub : z - (L.origin + N) = i.val * (2 + width) + t := by dsimp [z]; omega
  have hd : (i.val * (2 + width) + t) / (2 + width) = i.val := by
    rw [Nat.mul_comm i.val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero]
  change L.initialMemory ptrs outside z = _
  simp only [initialMemory, ite_eq_right (show ¬z < L.origin by dsimp [z]; omega),
    ite_eq_right (show ¬z < L.origin + N by dsimp [z]; omega), hsub, hd, dite_eq_left i.isLt,
    Nat.mul_add_mod_of_lt ht]

private theorem stores_read (m : Memory w) (start : ℕ) (xs : List (Word w))
    (fit : start + xs.length ≤ 2 ^ w) (h : ∀ t : Fin xs.length, m (start + t.val) = xs[t.val]) :
    Stores m (Fin.ofNat _ start) xs := by
  induction xs generalizing start with
  | nil => trivial
  | cons x xs ih =>
    have hstart : start < 2 ^ w := by simp only [List.length_cons] at fit; omega
    constructor
    · simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt hstart, Fin.val_zero, Nat.add_zero,
        List.getElem_cons_zero] using h 0
    · have hadd : (Fin.ofNat _ start : Word w) + 1 = Fin.ofNat _ (start + 1) := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod]
      rw [hadd]
      apply ih (start + 1) (by simp only [List.length_cons] at fit; omega)
      intro t
      simpa [Nat.add_assoc, Nat.add_comm 1] using h t.succ

/-- Writes to the assignment cells preserve all descriptor headers and pointers. -/
theorem Represents.record {ptrs : Fin N → List (Word w)} {outside m : Memory w}
    {encode : A → Word w} {order : V ≃ Fin N} {f : V → A}
    (rep : L.Represents (L.initialMemory ptrs outside) m encode order f)
    (size : ∀ i, (ptrs i).length = width) (i : Fin N) :
    Stores m (L.base i.val) (L.record ptrs i) := by
  have len : (L.record ptrs i).length = 2 + width := by simp [WalkLayout.record, size]; omega
  apply stores_read
  · rw [len]
    have h := Nat.mul_le_mul_right (2 + width) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at h
    have := L.fits
    omega
  · intro t
    have ht : t.val < 2 + width := len ▸ t.isLt
    rw [rep.frame _ (.inr (by omega)), L.initialMemory_field ptrs outside i ht,
      List.getElem?_eq_getElem t.isLt, Option.getD_some]

end WalkLayout
end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyPrepare
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.color_limit _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.tag_limit _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing a greedy vertex record in a fresh burst call

Eight header words in external memory identify the current level's mate,
displacement and assignment arrays, its first record, and the record stride.
One finite instruction table uses the persistent vertex index to initialize_
its label, write the two header fields and emit all operand rows. It returns
the next vertex index. The public slot-number table is independent of the
graph, the current level and the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression

variable {V : Type*} {N w width d : ℕ}

private theorem index_add (a b : ℕ) :
    (Fin.ofNat _ a : Word w) + Fin.ofNat _ b = Fin.ofNat _ (a + b) := by
  apply Fin.ext
  simp only [Fin.val_ofNat, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem index_mul (a b : ℕ) :
    (Fin.ofNat _ a : Word w) * Fin.ofNat _ b = Fin.ofNat _ (a * b) := by
  apply Fin.ext
  simp only [Fin.val_ofNat, Fin.val_mul, Nat.mod_mul_mod, Nat.mul_mod_mod]

private theorem base_index (L : WalkLayout w N width) (i : ℕ) :
    L.base 0 + Fin.ofNat _ i * Fin.ofNat _ (2 + width) = L.base i := by
  simp only [WalkLayout.base, Nat.zero_mul, Nat.add_zero, index_mul, index_add]

private theorem base_next (L : WalkLayout w N width) (i : ℕ) :
    L.base i + Fin.ofNat _ (2 + width) = L.base (i+1) := by
  simp only [WalkLayout.base, index_add, Nat.succ_mul, Nat.add_assoc]

private theorem header_written (L : WalkLayout w N width) (T : PortTables w)
    (m : Memory w) (i : Fin N) (d : ℕ) (rs : Regs w 13) (labels : T.labels = Fin.ofNat _ L.origin)
    (h : RowInput T (Fin.ofNat _ i.val) 0 rs) (unit : rs 11 = 1)
    (first : rs 8 = L.base 0) (stride : rs 9 = Fin.ofNat _ (2+width)) :
    ∃ es out, trace (slotNumbers w d) (Fin.ofNat _ i.val) (putHeader d) rs m =
        some (es, out, writeRow (writeMemory m (L.label i) 0) (L.base i.val) [L.label i, L.base (i.val+1)]) ∧
      es.length = 10 ∧ countProbes es = 3 ∧
      RowInput T (Fin.ofNat _ i.val) (L.base i.val + 1 + 1) out := by
  have hl : T.labels + (Fin.ofNat _ i.val) = L.label i := by rw [labels, index_add]; rfl
  simp (config := {decide := true}) [-Fin.ofNat_eq_cast, putHeader, trace, Op.effect, BinaryOp.eval, countProbes, Function.update,
    writeRow, h.vertex, h.labels, unit, first, stride, base_index, base_next, hl]
  exact ⟨h.vertex, rfl, h.degree, h.outgoing, h.incoming, h.shifts, h.labels, h.zero⟩

theorem GraphOutside.free {L : WalkLayout w N width} {T : PortTables w} {order : V ≃ Fin N}
    (g : GraphOutside (d := d) L T order) (start size : ℕ)
    (hstart : L.origin ≤ start) (hend : start + size ≤ L.limit) :
    T.Free (d := d) order start size := by
  intro e b hb
  obtain h | h := g e b hb
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem base_bounds (L : WalkLayout w N width) (i : Fin N) :
    (L.base i.val).val = L.origin + N + i.val * (2 + width) ∧
    (L.base i.val).val + (2 + width) ≤ L.limit := by
  have h := Nat.mul_le_mul_right (2 + width) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  have := L.fits
  have hv : L.origin + N + i.val * (2 + width) < 2 ^ w := by omega
  refine ⟨Nat.mod_eq_of_lt hv, ?_⟩
  change (L.origin + N + i.val * (2 + width)) % (2 ^ w) + (2 + width) ≤ L.origin + N + N * (2 + width)
  rw [Nat.mod_eq_of_lt hv]
  omega

/-- Installing a vertex record from loaded controls. Both the low-address
initializer and the scheduler's frame-based initializer run this same suffix. -/
theorem prepareBody_trace (L : WalkLayout w N width) (T : PortTables w) (G : SlotGraph V d)
    (order : V ≃ Fin N) (rows : OperandRows d) (m : Memory w) (i : Fin N)
    (labels : T.labels = Fin.ofNat _ L.origin) (rep : T.Represents G order m)
    (space : L.limit < 2 ^ w) (outside : GraphOutside (d := d) L T order)
    (size : (rowWords T G order (order.symm i) rows).length = width)
    (r : Regs w 13) (hr : RowInput T (Fin.ofNat _ i.val) 0 r) (hu : r 11 = 1)
    (hfirst : r 8 = L.base 0) (hstride : r 9 = Fin.ofNat _ (2+width)) :
    let ptrs := fun k : Fin N ↦ rowWords T G order (order.symm k) rows
    ∃ es last, trace (slotNumbers w d) (Fin.ofNat _ i.val) (prepareBody rows) r m =
        some (es, last, writeRow (writeMemory m (L.label i) 0) (L.base i.val) (L.record ptrs i)) ∧
      last 0 = Fin.ofNat _ (i.val+1) ∧ es.length ≤ 12 + 8*rows.length + 6*width ∧
      countProbes es = 3 + rows.length + width := by
  let s : Word w := Fin.ofNat _ i.val
  let b := L.base i.val
  let dest := b + 1 + 1
  let header := [L.label i, L.base (i.val+1)]
  let cleared := writeMemory m (L.label i) 0
  let mid := writeRow cleared b header
  let ptrs := fun k : Fin N => rowWords T G order (order.symm k) rows
  have hlen : (ptrs i).length = width := size
  obtain ⟨bs, bound⟩ := base_bounds L i
  change b.val = _ at bs
  change b.val + (2 + width) ≤ _ at bound
  have hd : dest.val = b.val + 2 := advance_val b 2 (by omega)
  have labBounds : (L.label i).val + 1 ≤ L.limit := by
    simp only [WalkLayout.label_val, WalkLayout.limit]
    have := i.isLt
    omega
  have repClear : T.Represents G order cleared := keep_tables T G order m (L.label i) [0]
    (by change (L.label i).val + 1 ≤ 2^w; omega) rep
    (outside.free _ 1 (by simp) labBounds)
  have repMid : T.Represents G order mid := keep_tables T G order cleared b header
    (by change b.val + 2 ≤ 2 ^ w; omega) repClear (outside.free _ 2 (by omega) (by omega))
  obtain ⟨bEvents, r', hb, hlb, hpb, hr'⟩ := header_written L T m i d r labels hr hu hfirst hstride
  have input : RowInput T (vertexNumber order (order.symm i)) dest r' := by
    simpa [vertexNumber, dest, b] using hr'
  obtain ⟨c, r'', hc, hlc, hpc, hr''⟩ := initRows_trace T G order s (order.symm i) rows mid dest r'
    input repMid (by rw [size]; omega) (outside.free _ _ (by omega) (by rw [size]; omega))
  let final := writeRow mid dest (ptrs i)
  let res := Fin.ofNat (2 ^ w) (i.val + 1)
  have hr0 : r'' 0 = s := by simpa [s, vertexNumber] using hr''.vertex
  have hres : s + 1 = res := index_add i.val 1
  let last := Function.update (Function.update r'' (11 : Fin 13) 1) 0 res
  have ht : trace (slotNumbers w d) s (nextVertex d) r'' final =
      some ([.tick, .tick], last, final) := by
    simp (config := {decide := true}) [-Fin.ofNat_eq_cast, nextVertex, trace, Op.effect, BinaryOp.eval, last, hr0]
    change Function.update (Function.update r'' (11 : Fin 13) 1) 0 (s + 1) = _
    rw [hres]
  let es := (bEvents ++ c) ++ [.tick, .tick]
  have he : trace (slotNumbers w d) s (prepareBody rows) r m = some (es, last, final) := by
    change trace (slotNumbers w d) s (putHeader d) r m = some (bEvents, r', mid) at hb
    change trace (slotNumbers w d) s (initRows rows) r' mid = some (c, r'', final) at hc
    simp [prepareBody, trace_append, hb, hc, ht, es]
  have hfinal : final = writeRow cleared b (L.record ptrs i) := by
    change writeRow (writeRow cleared b header) dest (ptrs i) = writeRow cleared b (header ++ ptrs i)
    rw [writeRow_append]
    rfl
  have hcBound := initRows_length_le T G order (order.symm i) rows
  rw [size] at hcBound hpc
  refine ⟨es, last, hfinal ▸ he, by simp [last, res], ?_, ?_⟩
  · simp [es, hlb, hlc]; omega
  · simp [es, probes_append, hpb, hpc, countProbes]; omega

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing the greedy directory in external memory

After the first `k` calls, the first `k` mutable labels and the first `k`
records agree with the complete directory. The remaining words still have
their original values. In particular, each call sees the original control
words and both directed mate arrays.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.WalkLayout

open BurstRAM BurstRAM.PrivateRAM Compression Compression.SlotGraph

variable {w N width d : ℕ} {V C : Type*}
variable (L : WalkLayout w N width)

private theorem stores_iff_fields (m : Memory w) (p : Word w) (xs : List (Word w))
    (fit : p.val + xs.length ≤ 2 ^ w) :
    Stores m p xs ↔ ∀ t : Fin xs.length, m (p.val + t.val) = xs[t.val] := by
  induction xs generalizing p with
  | nil => simp [Stores]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [Stores]
    | cons y ys =>
      have hn : (p + 1).val = p.val + 1 := by
        simp only [List.length_cons] at fit
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 ^ w),
          Nat.mod_eq_of_lt (by omega)]
      rw [Stores, ih _ (by simp only [hn, List.length_cons] at *; omega)]
      simp [Fin.forall_fin_succ, hn, Nat.add_assoc, Nat.add_comm 1]

/-- One complete row write, including the zero label, advances the memory invariant. -/
theorem write_prefixMemory (ptrs : Fin N → List (Word w)) (outside : Memory w)
    (size : ∀ i, (ptrs i).length = width) (i : Fin N) :
    writeRow (writeMemory (L.prefixMemory ptrs outside i.val) (L.label i) 0)
      (L.base i.val) (L.record ptrs i) = L.prefixMemory ptrs outside (i.val + 1) := by
  let p := L.origin + N + i.val * (2 + width)
  have bound := Nat.mul_le_mul_right (2 + width) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at bound
  have fit := L.fits
  have hv : (L.base i.val).val = p := Nat.mod_eq_of_lt (by omega)
  have len : (L.record ptrs i).length = 2 + width := by simp [record, size]; omega
  have hfit : (L.base i.val).val + (L.record ptrs i).length ≤ 2 ^ w := by
    rw [hv, len]; dsimp [p]; omega
  funext z
  by_cases hz : p ≤ z ∧ z < p + (2 + width)
  · let t := z - p
    have ht : t < 2 + width := by dsimp [t]; omega
    have eq : z = p + t := by dsimp [t]; omega
    let m := writeMemory (L.prefixMemory ptrs outside i.val) (L.label i) 0
    have stored := (stores_iff_fields _ _ _ hfit).mp (writeRow_stores m _ _ hfit)
      ⟨t, by simpa only [len] using ht⟩
    rw [hv, ← eq] at stored
    rw [stored, prefixMemory, ite_eq_left (Or.inr ⟨by dsimp [p] at hz; omega,
      by rw [Nat.succ_mul]; dsimp [p] at hz; omega⟩), eq]
    rw [L.initialMemory_field ptrs outside i ht, List.getElem?_eq_getElem (len ▸ ht),
      Option.getD_some]
  · rw [writeRow_outside _ _ _ _ hfit (by rw [hv, len]; omega)]
    by_cases hl : z = (L.label i).val
    · subst z
      rw [writeMemory, ite_eq_left rfl, prefixMemory, ite_eq_left (Or.inl (by rw [label_val]; omega)),
        L.initialMemory_label]
    · rw [writeMemory, ite_eq_right hl]
      unfold prefixMemory
      rw [label_val] at hl
      dsimp [p] at hz
      rw [Nat.succ_mul]
      congr 1
      apply propext
      omega

/-- Partial installation preserves every word outside the walk allocation. -/
theorem prefixMemory_outside (ptrs : Fin N → List (Word w)) (outside : Memory w)
    {k z : ℕ} (hk : k ≤ N) (hz : z < L.origin ∨ L.limit ≤ z) :
    L.prefixMemory ptrs outside k z = outside z := by
  have h := Nat.mul_le_mul_right (2 + width) hk
  unfold limit at hz
  exact ite_eq_right (by omega)

/-- The prefix writes preserve the two mate arrays supplied to the initializer. -/
theorem prefixMemory_tables (ptrs : Fin N → List (Word w)) (outside : Memory w)
    {k : ℕ} {T : PortTables w} {G : SlotGraph V d} {order : V ≃ Fin N} (hk : k ≤ N)
    (rep : T.Represents G order outside) (free : GraphOutside (d := d) L T order) :
    T.Represents G order (L.prefixMemory ptrs outside k) := by
  refine ⟨rep.degree, rep.fits, rep.vertices, fun e ↦ ?_, fun e ↦ ?_⟩
  · rw [prefixMemory_outside L ptrs outside hk (free e _ (by simp)), rep.outgoing]
  · rw [prefixMemory_outside L ptrs outside hk (free e _ (by simp)), rep.incoming]

end CompressorRecords.Greedy.WalkLayout

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyRelocated
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.color_limit _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.tag_limit _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Greedy preparation from an active scheduler frame

The worker receives the slot numbers followed by eight current-level controls.
It loads those controls into registers and runs the shared native record writer.
Both color and tag directories use the same placement of public operands.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.Relocated

open BurstRAM BurstRAM.PrivateRAM Compression PrimedStackRAM

variable {w N width d : ℕ} {V : Type*}

private theorem loaded (L : WalkLayout w N width) (T : PortTables w) (m : Memory w)
    (s : Word w) (d : ℕ) :
    ∃ es rs, trace (publicWords d L T) s (loadControls d) (fun _ ↦ 0) m = some (es,rs,m) ∧
      es.length = 10 ∧ countProbes es = 0 ∧ RowInput T s 0 rs ∧ rs 11 = 1 ∧
      rs 8 = L.base 0 ∧ rs 9 = Fin.ofNat _ (2+width) := by
  simp (config := {decide := true}) [loadControls,trace,Op.effect,countProbes,Function.update,
    publicWords,Fin.addCases_right]
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

private theorem trace_slots {r : ℕ} (L : WalkLayout w N width) (T : PortTables w)
    (s : Word w) (ops : List (Op r (d+1))) (rs : Regs w r) (m : Memory w) :
    trace (publicWords d L T) s (ops.map (PrimedCounter.renameOp id (Fin.castAdd 8))) rs m =
      trace (slotNumbers w d) s ops rs m := by
  induction ops generalizing rs m with
  | nil => rfl
  | cons op ops ih =>
    have effect : (PrimedCounter.renameOp id (Fin.castAdd 8) op).effect (publicWords d L T) s rs m =
        op.effect (slotNumbers w d) s rs m := by
      cases op <;> first | rfl | simp [PrimedCounter.renameOp,Op.effect,publicWords]
    simp only [List.map_cons,trace,effect,ih]

/-- A frame-based preparation call writes the same label and record as the
original greedy initializer, including the pointer to the next record. -/
theorem prepare_one (L : WalkLayout w N width) (T : PortTables w) (G : SlotGraph V d)
    (order : V ≃ Fin N) (rows : OperandRows d) (m : Memory w) (i : Fin N)
    (labels : T.labels = Fin.ofNat _ L.origin) (rep : T.Represents G order m)
    (space : L.limit < 2^w) (outside : GraphOutside (d := d) L T order)
    (size : (rowWords T G order (order.symm i) rows).length = width) :
    let P := ((preparePass rows).table.instantiate w (publicWords d L T)).program
    let ptrs := fun k : Fin N ↦ rowWords T G order (order.symm k) rows
    ∃ es, execute P (1+(prepareCode rows).length) (P.start (Fin.ofNat _ i.val)) m [] =
        some ⟨es,some (Fin.ofNat _ (i.val+1))⟩ ∧
      after m es = writeRow (writeMemory m (L.label i) 0) (L.base i.val) (L.record ptrs i) ∧
      es.length ≤ 22+8*rows.length+6*width ∧ countProbes es = 3+rows.length+width := by
  let s : Word w := Fin.ofNat _ i.val
  obtain ⟨a,r,ha,hla,hpa,hr,hu,hfirst,hstride⟩ := loaded L T m s d
  obtain ⟨b,last,hb,hresult,hlen,hprobes⟩ :=
    prepareBody_trace L T G order rows m i labels rep space outside size r hr hu hfirst hstride
  have he : trace (publicWords d L T) s (prepareCode rows) (fun _ ↦ 0) m =
      some (a++b,last,writeRow (writeMemory m (L.label i) 0) (L.base i.val)
        (L.record (fun k ↦ rowWords T G order (order.symm k) rows) i)) := by
    rw [prepareCode,trace_append,ha]
    simp only [Option.bind_some,trace_slots]
    rw [hb]; rfl
  refine ⟨a++b,?_,trace_after he,?_,?_⟩
  · let M := (template (prepareCode rows) 0).instantiate w (publicWords d L T)
    change execute M.program (1+(prepareCode rows).length) ⟨M.entry,s,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
    dsimp only [M]
    rw [execute_template,run_eq_trace,he]
    simp [hresult]
  · rw [List.length_append,hla]; omega
  · rw [probes_append,hpa,hprobes,Nat.zero_add]

open scoped Fin.CommRing

end CompressorRecords.Greedy.Relocated

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing and reading the current compressor level

The initializer derives both greedy operand directories from the evolving level's
forward and inverse mate arrays. The color reader follows label pointers. The tag
reader additionally uses the zero and outgoing displacement cells already present
in that level. These arrays may occur anywhere outside the current output region.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.WalkLayout

open BurstRAM Compression Compression.SlotGraph

variable {w N width d j : ℕ} {V : Type*}

private theorem assignment_addresses (L : WalkLayout w N width) (T : PortTables w)
    (order : V ≃ Fin N) (h : T.labels = Fin.ofNat _ L.origin) :
    (T.addresses (d := d) order).label = L.label ∘ order := by
  funext x
  apply Fin.ext
  simp only [PortTables.addresses, WalkLayout.label, vertexNumber, h, Fin.val_add, Fin.val_ofNat,
    Nat.mod_add_mod, Nat.add_mod_mod, Function.comp_apply]

end CompressorRecords.Greedy.WalkLayout

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedyLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fresh storage for the shrinking step's color and tag assignments

Both directed mate arrays and the original lane displacement stay in the
input incidence directory. New storage contains the two complete assignment
directories, one projected tag per outgoing base port, and a shared zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy

variable {w a l : ℕ}

theorem tables_rep {X : State a l} {T : IncidenceDirectory w} {m : Memory w} (rep : T.Represents X m)
    (labels zero disps : Word w) (degree : 2 ^ a < 2 ^ w) (baseFits : Fintype.card X.Base * 2 ^ a ≤ 2 ^ w) :
    (tables T a labels zero disps).Represents X.slots.base X.baseIndex m := by
  have h := rep.greedy labels zero degree baseFits
  exact ⟨h.degree,h.fits,h.vertices,h.outgoing,h.incoming⟩

theorem OldBelow.graphOutside {X : State a l} {T : IncidenceDirectory w} {origin width : ℕ}
    (h : OldBelow X T origin) (L : WalkLayout w (Fintype.card X.Base) width) (hle : origin ≤ L.origin)
    (labels zero disps : Word w) : GraphOutside (d := 2 ^ a) L (tables T a labels zero disps) X.baseIndex := by
  intro e b hb
  change b ∈ [T.baseOut,T.baseIn] at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Or.inl ((h.cell 0 _ (basePort_lt X e)).trans_le hle)
  · obtain rfl := List.mem_singleton.mp hb
    exact Or.inl ((h.cell 1 _ (basePort_lt X e)).trans_le hle)


end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkTagColumn
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extracting the shrinking tag increments from the displacement column

Before the greedy tag scan, each base port contributes the tag component of its
old displacement. The worker skips the residual lane bits by division, takes
the low tag bits, and writes a separate column in base-port order. A final call
initializes the zero operand used for absent increments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTagColumn

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression
open scoped Fin.CommRing

variable {w a g : ℕ}

theorem row_native (p : Fin 5 → Word w) (i : Word w) (m : Memory w) :
    let P := (extractPass.table.instantiate w p).program
    execute P 14 (P.start i) m [] = some (row p i m) := by
  let M := (template extractOps 0).instantiate w p
  change execute M.program (1+extractOps.length) ⟨M.entry, i, fun _ ↦ 0, fun _ ↦ 0⟩ m [] = _
  rw [execute_template]
  simp (config := {decide := true}) [extractOps, run, Op.run, Op.effect, Function.update, BinaryOp.eval,
    row, extract, Report.prepend]

theorem scan_native (p : Fin 5 → Word w) (i n : ℕ) (m : Memory w) :
    let P := (extractPass.table.instantiate w p).program
    runSegment P 14 (some (i : Word w)) m (List.replicate n []) = some (scan p i n m) := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [List.replicate_succ, runSegment, row_native]
    change (runSegment _ _ (some ((i : Word w)+1)) _ _).map _ = _
    rw [← Nat.cast_add_one, ih]
    rfl

section Dispatcher

open OrdinalRun Schedule SourceTransport

private theorem row_footprints (p : Fin 5 → Word w) (m : Memory w) {i B : ℕ} (hi : i < B) :
    Reads (InColumn (p 0) B) (row p (i : Word w) m).events ∧
      Writes (InColumn (p 1) B) (row p (i : Word w) m).events := by
  constructor <;> intro a v h
  · obtain ⟨rfl,_⟩ := (by simpa [row] using h : a = p 0+(i : Word w) ∧ v = _)
    exact ⟨i,hi,rfl⟩
  · obtain ⟨rfl,_⟩ := (by simpa [row] using h : a = p 1+(i : Word w) ∧ v = _)
    exact ⟨i,hi,rfl⟩

/-- The shift scan reads only old base displacements and writes only extracted tags. -/
theorem scan_footprints (p : Fin 5 → Word w) (B : ℕ) (m : Memory w) :
    Reads (InColumn (p 0) B) (eventLog (scan p 0 B m)) ∧
      Writes (InColumn (p 1) B) (eventLog (scan p 0 B m)) := by
  let P := (extractPass.table.instantiate w p).program
  let cursor (i : ℕ) : Word w := i
  apply OrdinalRun.footprint P 14 cursor B (fun _ _ => True) _ _ _ 0 _ m _ (by simp) trivial
    (scan_native p 0 B m)
  intro j hj m _ bits r h
  have eqn := (execute_prefix_unique (row_native p (cursor j) m)
    (show execute P 14 (P.start (cursor j)) m ([] ++ bits) = some r from h)).2
  subst r
  obtain ⟨rd,wr⟩ := row_footprints p m hj
  exact ⟨by simp [cursor,row],trivial,rd,wr⟩

/-- The zero initializer has no read dependency and writes just its own cell. -/
theorem zero_footprints (p : Fin 5 → Word w) :
    Reads (fun _ => False) (eventLog [zeroRow p]) ∧
      Writes (fun x => x = (p 2).val) (eventLog [zeroRow p]) := by
  constructor <;> intro a v h
  · simp [eventLog, zeroRow] at h
  · obtain ⟨rfl,_⟩ := (by simpa [eventLog,zeroRow] using h : a = p 2 ∧ v = 0)
    rfl

end Dispatcher

end CompressorRecords.ShrinkTagColumn

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyLevelPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Planning the ordered greedy scans for a shrinking level

The initializer receives the current level's base mate pointers in its public
frame. The color and tag labels occupy separate arenas, each immediately
followed by its fixed-stride records. A read starts at the first record and
stops at the address just past the last record.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyLevelPlan

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe BlockPlanner Greedy
open scoped Fin.CommRing

variable {w : ℕ} {pub : Fin 5 → Word w} {state : Word w} {m : Memory w}
variable {shape : DescriptorSpace.Shape} {step a n g start : ℕ} {origin : Expr} {T : IncidenceDirectory w}

variable (h : Reads shape step a origin pub state m n g start T)

include h

private theorem prepare_values {width : ℕ} (rows : OperandRows (2 ^ a)) (disps labels zero : Expr)
    (L : WalkLayout w n width) (hl : labels.eval pub state m = (L.origin : Word w)) :
    let v := prepare shape step width rows disps labels zero
    let bank := GreedyArena.tables T a (L.origin : Word w) (zero.eval pub state m) (disps.eval pub state m)
    v.initial.eval pub state m = 0 ∧ v.stop.eval pub state m = (n : Word w) ∧
      (fun j ↦ (v.params j).eval pub state m) = Relocated.publicWords (2 ^ a) L bank := by
  refine ⟨rfl, h.vertices, funext fun j ↦ ?_⟩
  cases j using Fin.addCases with
  | left i => simp [prepare, Relocated.publicWords, slotNumbers, Expr.eval]
  | right i =>
    simp only [prepare, Relocated.publicWords, Fin.addCases_right]
    fin_cases i
    · exact h.degree
    · exact h.incidence 0
    · exact h.incidence 1
    · rfl
    · exact hl
    · rfl
    · change (firstRecord step labels).eval pub state m = L.base 0
      rw [eval_firstRecord h _ _ hl, WalkLayout.base, Nat.zero_mul, Nat.add_zero]
      rfl
    · rfl

private theorem read_values {width : ℕ} (arity tests : ℕ) (labels : Expr)
    (L : WalkLayout w n width) (hl : labels.eval pub state m = (L.origin : Word w)) :
    let v := read step arity tests width labels
    v.initial.eval pub state m = L.base 0 ∧ v.stop.eval pub state m = L.base n ∧
      (fun j ↦ (v.params j).eval pub state m) = Fin.elim0 := by
  exact ⟨by
    change (firstRecord step labels).eval pub state m = L.base 0
    rw [eval_firstRecord h _ _ hl, WalkLayout.base, Nat.zero_mul, Nat.add_zero]
    rfl,
    eval_recordsEnd h _ _ _ hl, funext fun j ↦ Fin.elim0 j⟩

private theorem projection_values :
    (fun j ↦ (projectionParams shape step a origin j).eval pub state m) =
      ShrinkTagColumn.params T a g (GreedyArena.shiftBase start n a : Word w) (GreedyArena.zeroCell start n a : Word w) := by
  funext j
  fin_cases j
  · exact h.incidence 2
  · exact eval_shiftBase h
  · exact eval_zeroAddress h
  · exact h.residual
  · rfl

theorem extractShifts_values :
    let v := extractShifts shape step a origin
    v.initial.eval pub state m = 0 ∧ v.stop.eval pub state m = ((n * 2 ^ a : ℕ) : Word w) ∧
      (fun j ↦ (v.params j).eval pub state m) =
        ShrinkTagColumn.params T a g (GreedyArena.shiftBase start n a : Word w) (GreedyArena.zeroCell start n a : Word w) := by
  refine ⟨rfl, ?_, projection_values h⟩
  change (LevelFields.vertices step).eval pub state m * (LevelFields.degree step).eval pub state m = _
  rw [h.vertices, h.degree, Nat.cast_mul]

theorem publishZero_values :
    let v := publishZero shape step a origin
    v.initial.eval pub state m = 0 ∧ v.stop.eval pub state m = 1 ∧
      (fun j ↦ (v.params j).eval pub state m) =
        ShrinkTagColumn.params T a g (GreedyArena.shiftBase start n a : Word w) (GreedyArena.zeroCell start n a : Word w) :=
  ⟨rfl, rfl, projection_values h⟩

variable (room : GreedyArena.greedyStop start n a < 2 ^ w)

theorem colorPrepare_values :
    let L := GreedyArena.colorLayout w start n a room
    let bank := GreedyArena.tables T a (start : Word w) (GreedyArena.zeroCell start n a : Word w) T.shift
    let v := colorPrepare shape step a origin
    v.initial.eval pub state m = 0 ∧ v.stop.eval pub state m = (n : Word w) ∧
      (fun j ↦ (v.params j).eval pub state m) = Relocated.publicWords (2 ^ a) L bank := by
  have shift : (LevelFields.incidence shape step 2).eval pub state m = T.shift := h.incidence 2
  simpa only [colorPrepare, GreedyArena.colorLayout, GreedyArena.colorBase, eval_zeroAddress h, shift] using prepare_values h (colorOperandRows (2 ^ a))
    (LevelFields.incidence shape step 2) origin (zeroAddress step a origin) (GreedyArena.colorLayout w start n a room) h.origin

theorem colorRead_values :
    let L := GreedyArena.colorLayout w start n a room
    let v := colorRead step a origin
    v.initial.eval pub state m = L.base 0 ∧ v.stop.eval pub state m = L.base n ∧
      (fun j ↦ (v.params j).eval pub state m) = Fin.elim0 :=
  read_values h _ _ origin _ h.origin

theorem tagPrepare_values :
    let L := GreedyArena.tagLayout w start n a room
    let bank := GreedyArena.tables T a (GreedyArena.offsetBase start n a : Word w)
      (GreedyArena.zeroCell start n a : Word w) (GreedyArena.shiftBase start n a : Word w)
    let v := tagPrepare shape step a origin
    v.initial.eval pub state m = 0 ∧ v.stop.eval pub state m = (n : Word w) ∧
      (fun j ↦ (v.params j).eval pub state m) = Relocated.publicWords (2 ^ a) L bank := by
  simpa only [tagPrepare, GreedyArena.tagLayout, eval_zeroAddress h, eval_shiftBase h] using prepare_values h (tagOperandRows (2 ^ a))
    (shiftBase step a origin) (offsetBase step a origin) (zeroAddress step a origin)
    (GreedyArena.tagLayout w start n a room) (eval_offsetBase h)

theorem tagRead_values :
    let L := GreedyArena.tagLayout w start n a room
    let v := tagRead step a origin
    v.initial.eval pub state m = L.base 0 ∧ v.stop.eval pub state m = L.base n ∧
      (fun j ↦ (v.params j).eval pub state m) = Fin.elim0 :=
  read_values h _ _ (offsetBase step a origin) _ (eval_offsetBase h)

end CompressorRecords.GreedyLevelPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLogAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Read and write bounds for native report lists

The bounds compose when report lists are concatenated. A scan that writes
one cell at each ordinal accesses exactly its addressed column.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM SourceTransport
open scoped Fin.CommRing

variable {w : ℕ}

theorem LogAccess.mono {rd wr rd' wr' : ℕ → Prop} {rs : List (Report w)}
    (r : LogAccess rd wr rs) (reads : ∀ x, rd x → rd' x) (writes : ∀ x, wr x → wr' x) :
    LogAccess rd' wr' rs := ⟨fun a v h ↦ reads _ (r.1 a v h), fun a v h ↦ writes _ (r.2 a v h)⟩

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPrepareHeaderAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.color_limit _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.tag_limit _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addresses touched by the relocated greedy initializer

The control-word prefix runs entirely in registers. The next block clears
one label and writes the two words at the beginning of the vertex record.
The final block increments the private cursor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.PrepareAccess

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport Compression
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (putHeader)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (index_add)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (base_index)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (base_next)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (base_bounds)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (nextVertex)

variable {w N width d : ℕ} {V : Type*}

theorem head (L : WalkLayout w N width) (T : PortTables w) (m : Memory w) (i : Fin N)
    (rs : Regs w 13) (labels : T.labels = Fin.ofNat _ L.origin)
    (input : RowInput T (Fin.ofNat _ i.val) 0 rs) (unit : rs 11 = 1)
    (first : rs 8 = L.base 0) (stride : rs 9 = Fin.ofNat _ (2+width))
    {es : List (Event w)} {out : Regs w 13} {mem : Memory w}
    (run : trace (slotNumbers w d) (Fin.ofNat _ i.val) (putHeader d) rs m = some (es,out,mem)) :
    Reads (fun _ ↦ False) es ∧ Writes (Interval L.origin L.limit) es := by
  have lab : T.labels+Fin.ofNat _ i.val = L.label i := by rw [labels,index_add]; rfl
  have x : es = [.tick,.tick,.tick,.tick,.write (L.label i) 0,.write (L.base i.val) (L.label i),
      .tick,.tick,.write (L.base i.val+1) (L.base (i.val+1)),.tick] := by
    have h := congrArg (fun v ↦ v.map Prod.fst) run
    simpa (config := {decide := true}) [-Fin.ofNat_eq_cast,putHeader,trace,Op.effect,
      BinaryOp.eval,Function.update,input.vertex,input.labels,unit,first,stride,base_index,base_next,lab] using h.symm
  rw [x]
  obtain ⟨hb,fit⟩ := base_bounds L i
  have hl : Interval L.origin L.limit (L.label i).val := by
    rw [Interval,L.label_val]; unfold WalkLayout.limit; have := i.isLt; omega
  have hf : L.limit ≤ 2^w := L.fits
  have one : (L.base i.val+1).val = (L.base i.val).val+1 := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2^w),Nat.mod_eq_of_lt (by omega)]
  constructor <;> intro a v h
  · simp at h
  · simp only [List.mem_cons,List.not_mem_nil,or_false,false_or,reduceCtorEq,Event.write.injEq] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact hl
    · exact ⟨by omega,by omega⟩
    · rw [Interval,one]; exact ⟨by omega,by omega⟩

theorem append {rd wr : ℕ → Prop} {es fs : List (Event w)} (p : Reads rd es ∧ Writes wr es)
    (q : Reads rd fs ∧ Writes wr fs) : Reads rd (es++fs) ∧ Writes wr (es++fs) :=
  ⟨fun a v h ↦ (List.mem_append.mp h).elim (p.1 a v) (q.1 a v),
   fun a v h ↦ (List.mem_append.mp h).elim (p.2 a v) (q.2 a v)⟩

end CompressorRecords.Greedy.PrepareAccess

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPrepareRowsAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses of greedy row preparation

Each row reads the chosen incidence's mate and then writes the operand
addresses in order. The addresses written into the row may name shifts or
labels. The preparer itself only accesses the two mate arrays and its own
consecutive destination cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.PrepareAccess

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression SourceTransport

open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (valueCode)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (packed_eq)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (mate_trace)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (emit_trace)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (emit_list)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (regValue)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (next_val)

variable {V : Type*} {N w d : ℕ}

private theorem split_trace {r k : ℕ} {pub : Fin k → Word w} {s : Word w} {left right : List (Op r k)}
    {rs mid last : Regs w r} {m midMem finalMem : Memory w} {es logs : List (Event w)}
    (h₁ : trace pub s left rs m = some (es,mid,midMem))
    (h : trace pub s (left++right) rs m = some (logs,last,finalMem)) :
    ∃ fs, trace pub s right mid midMem = some (fs,last,finalMem) ∧ logs = es++fs := by
  rw [trace_append,h₁] at h
  simp only [Option.bind_some, Option.map_eq_some_iff] at h
  obtain ⟨⟨fs,last',final'⟩,ht,he⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨fs,ht,rfl⟩

private theorem operand (s : Word w) (m : Memory w) (rs : Regs w 13) (a : Operand d)
    (rd : ℕ → Prop) {es out m'} (run : trace (slotNumbers w d) s (emitOperand a) rs m = some (es,out,m')) :
    Reads rd es ∧ Writes (fun z ↦ z = (rs 1).val) es := by
  have ht := congrArg (Option.map Prod.fst) run
  cases a
  case' increment remote i => cases remote
  all_goals simp (config := {decide := true}) [trace, Op.effect, valueCode, emitOperand,
    BinaryOp.eval, Function.update] at ht
  all_goals rw [← ht]
  all_goals simp [Reads, Writes, List.mem_cons, Event.write.injEq]

private theorem operands (s : Word w) (m : Memory w) (rs : Regs w 13) (one : rs 11 = 1)
    (args : List (Operand d)) (rd : ℕ → Prop) (fit : (rs 1).val+args.length < 2^w)
    {es out m'} (run : trace (slotNumbers w d) s (args.flatMap emitOperand) rs m = some (es,out,m')) :
    Reads rd es ∧ Writes (fun z ↦ (rs 1).val ≤ z ∧ z < (rs 1).val+args.length) es := by
  induction args generalizing m rs es out m' with
  | nil =>
    have h : es = [] := (Prod.mk.inj (Option.some.inj run)).1.symm
    simp [h, Reads, Writes]
  | cons a args ih =>
    obtain ⟨head,mid,hh,_,_,hd,keep⟩ := emit_trace s m rs one a
    obtain ⟨tail,ht,rfl⟩ := split_trace hh run
    have hv : (mid 1).val = (rs 1).val+1 := hd ▸ next_val (rs 1) (by simp at fit; omega)
    have h₁ := operand s m rs a rd hh
    have h₂ := ih _ mid ((keep 11 (by decide) (by decide) (by decide)).trans one)
      (by simp only [List.length_cons] at fit; omega) ht
    constructor
    · intro x v h
      exact (List.mem_append.mp h).elim (h₁.1 x v) (h₂.1 x v)
    · intro x v h
      simp only [List.length_cons]
      rcases List.mem_append.mp h with hx | hx
      · have := h₁.2 x v hx
        omega
      · have := h₂.2 x v hx
        omega

private theorem mate (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (s : Word w) (x : V) (t : Bool × Fin d) (m : Memory w) (dest : Word w) (rs : Regs w 13)
    (h : RowInput T (vertexNumber order x) dest rs) (rep : T.Represents G order m)
    (rd wr : ℕ → Prop)
    (cells : ∀ e : V × Fin d, ∀ b ∈ [T.outgoing,T.incoming], rd (b+portNumber order e).val)
    {es out m'} (run : trace (slotNumbers w d) s (loadMate t.1 t.2) rs m = some (es,out,m')) :
    Reads rd es ∧ Writes wr es := by
  have ht := congrArg (Option.map Prod.fst) run
  obtain ⟨b,i⟩ := t
  have packed := packed_eq rep x i
  cases b
  all_goals simp (config := {decide := true}) [loadMate, trace, Op.effect, BinaryOp.eval,
    Function.update, h.vertex, h.degree, h.outgoing, h.incoming, packed] at ht
  all_goals rw [← ht]
  all_goals constructor
  all_goals intro a v ha
  all_goals simp only [List.mem_cons, List.not_mem_nil, Event.read.injEq, reduceCtorEq,
    false_or, or_false] at ha
  all_goals first
    | exact ha.elim
    | obtain ⟨ha,_⟩ := ha; subst a; exact cells (x,i) _ (by simp)

private theorem row (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N) (s : Word w)
    (x : V) (t : Bool × Fin d) (args : List (Operand d)) (m : Memory w) (dest : Word w) (rs : Regs w 13)
    (h : RowInput T (vertexNumber order x) dest rs) (rep : T.Represents G order m)
    (fit : dest.val+args.length < 2^w) (rd : ℕ → Prop)
    (cells : ∀ e : V × Fin d, ∀ b ∈ [T.outgoing,T.incoming], rd (b+portNumber order e).val)
    {es out m'} (run : trace (slotNumbers w d) s (initRow t args) rs m = some (es,out,m')) :
    Reads rd es ∧ Writes (fun z ↦ dest.val ≤ z ∧ z < dest.val+args.length) es := by
  obtain ⟨head,mid,hh,_,_,hi,h₁,_⟩ := mate_trace T G order m rep s dest rs x t h
  obtain ⟨tail,ht,rfl⟩ := split_trace hh run
  let wr := fun z ↦ dest.val ≤ z ∧ z < dest.val+args.length
  have hhead := mate T G order s x t m dest rs h rep rd wr cells hh
  have htail := operands s m mid h₁ args rd (hi.dest ▸ fit) ht
  rw [hi.dest] at htail
  exact ⟨fun a v ha ↦ (List.mem_append.mp ha).elim (hhead.1 a v) (htail.1 a v),
    fun a v ha ↦ (List.mem_append.mp ha).elim (hhead.2 a v) (htail.2 a v)⟩

/-- The complete initializer reads only at directed mate cells and writes
only in the half-open interval of the actual row words. -/
theorem rows (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N) (s : Word w)
    (x : V) (rows : OperandRows d) (m : Memory w) (dest : Word w) (rs : Regs w 13)
    (h : RowInput T (vertexNumber order x) dest rs) (rep : T.Represents G order m)
    (fit : dest.val+(rowWords T G order x rows).length < 2^w)
    (free : T.Free (d := d) order dest.val (rowWords T G order x rows).length)
    (rd : ℕ → Prop) (cells : ∀ e : V × Fin d, ∀ b ∈ [T.outgoing,T.incoming], rd (b+portNumber order e).val)
    {es out m'} (run : trace (slotNumbers w d) s (initRows rows) rs m = some (es,out,m')) :
    Reads rd es ∧ Writes (fun z ↦ dest.val ≤ z ∧ z < dest.val+(rowWords T G order x rows).length) es := by
  induction rows generalizing m dest rs es out m' with
  | nil =>
    have hnil : es = [] := (Prod.mk.inj (Option.some.inj run)).1.symm
    simp [hnil, Reads, Writes]
  | cons one tail ih =>
    obtain ⟨t,args⟩ := one
    let words := args.map (operandAddress T G order x t)
    let rest := rowWords T G order x tail
    have hwords : (rowWords T G order x ((t,args)::tail)).length = words.length+rest.length :=
      List.length_append
    rw [hwords] at fit free ⊢
    have len : words.length = args.length := List.length_map _
    have hd : (advance dest words.length).val = dest.val+words.length := advance_val _ _ (by omega)
    have left : T.Free (d := d) order dest.val words.length := by
      intro e b hb
      have := free e b hb
      omega
    have right : T.Free (d := d) order (advance dest words.length).val rest.length := by
      intro e b hb
      have := free e b hb
      omega
    obtain ⟨head,mid,hh,_,_,hmid⟩ := initRow_trace T G order m rep s dest rs x t h args
    obtain ⟨next,ht,rfl⟩ := split_trace hh run
    have hhead := row T G order s x t args m dest rs h rep (by omega) rd cells hh
    have htail := ih (writeRow m dest words) (advance dest words.length) mid (len ▸ hmid)
      (keep_tables T G order m dest words (by omega) rep left)
      (by change (advance dest words.length).val+rest.length < _; omega) right ht
    constructor
    · intro a v ha
      exact (List.mem_append.mp ha).elim (hhead.1 a v) (htail.1 a v)
    · intro a v ha
      rcases List.mem_append.mp ha with h₁ | h₂
      · have := hhead.2 a v h₁
        omega
      · have hv := htail.2 a v h₂
        change (advance dest words.length).val ≤ a.val ∧ a.val < (advance dest words.length).val+rest.length at hv
        omega

end CompressorRecords.Greedy.PrepareAccess

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPrepareVisitAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.color_limit _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.tag_limit _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Memory accesses of one relocated greedy record writer

The public control-word loader and the final cursor increment have no
external probes. The header and operand writers stay inside the current
walk layout, and the only external reads are the two mate tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.PrepareAccess

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport Compression
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (header_written)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (base_bounds)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (nextVertex)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (putHeader)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.PrepareAccess (split_trace)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.Relocated (loaded)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.Relocated (loadControls)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.Relocated (trace_slots)

variable {w N width d : ℕ} {V : Type*}

private theorem body (L : WalkLayout w N width) (T : PortTables w) (G : SlotGraph V d)
    (order : V ≃ Fin N) (rows' : OperandRows d) (m : Memory w) (i : Fin N)
    (labels : T.labels = Fin.ofNat _ L.origin) (rep : T.Represents G order m)
    (space : L.limit < 2^w) (free : GraphOutside (d := d) L T order)
    (size : (rowWords T G order (order.symm i) rows').length = width)
    (rd : ℕ → Prop) (cells : ∀ e : V × Fin d, ∀ b ∈ [T.outgoing,T.incoming], rd (b+portNumber order e).val)
    (rs : Regs w 13) (input : RowInput T (Fin.ofNat _ i.val) 0 rs) (unit : rs 11 = 1)
    (first : rs 8 = L.base 0) (stride : rs 9 = Fin.ofNat _ (2+width))
    {es out last} (run : trace (slotNumbers w d) (Fin.ofNat _ i.val) (prepareBody rows') rs m =
      some (es,out,last)) : Reads rd es ∧ Writes (Interval L.origin L.limit) es := by
  let s := Fin.ofNat (2^w) i.val
  let b := L.base i.val
  let dest := b+1+1
  let mid := writeRow (writeMemory m (L.label i) 0) b [L.label i,L.base (i.val+1)]
  obtain ⟨bs,bend⟩ := base_bounds L i
  change b.val = _ at bs
  change b.val+(2+width) ≤ L.limit at bend
  have hd : dest.val = b.val+2 := advance_val b 2 (by omega)
  obtain ⟨hs,hregs,hRun,_,_,hstate⟩ := header_written L T m i d rs labels input unit first stride
  change trace (slotNumbers w d) s (putHeader d) rs m = some (hs,hregs,mid) at hRun
  have hacc := head L T m i rs labels input unit first stride hRun
  have table (e : V × Fin d) (x : Word w) (hx : x ∈ [T.outgoing,T.incoming]) :
      mid (x+portNumber order e).val = m (x+portNumber order e).val := by
    rw [← trace_after hRun]
    apply SourceTransport.after_outside m hacc.2
    have := free e x hx
    rintro ⟨ha,hb⟩; omega
  have rep' : T.Represents G order mid :=
    ⟨rep.degree,rep.fits,rep.vertices,fun e ↦ (table e _ (by simp)).trans (rep.outgoing e),
      fun e ↦ (table e _ (by simp)).trans (rep.incoming e)⟩
  have hin : RowInput T (vertexNumber order (order.symm i)) dest hregs := by
    simpa only [vertexNumber,Equiv.apply_symm_apply] using hstate
  have wordsFit : dest.val+(rowWords T G order (order.symm i) rows').length < 2^w := by rw [size]; omega
  have wordsFree := free.free dest.val (rowWords T G order (order.symm i) rows').length (by omega) (by rw [size]; omega)
  obtain ⟨ms,mregs,mRun,_,_,_⟩ := initRows_trace T G order s (order.symm i) rows' mid dest hregs hin rep' wordsFit wordsFree
  have macc := rows T G order s (order.symm i) rows' mid dest hregs hin rep' wordsFit wordsFree rd cells mRun
  change trace _ s ((putHeader d ++ initRows rows') ++ nextVertex d) rs m = _ at run
  rw [List.append_assoc] at run
  obtain ⟨ts,tRun,rfl⟩ := split_trace hRun run
  obtain ⟨ns,nRun,rfl⟩ := split_trace mRun tRun
  have no : countProbes ns = 0 := by
    have h := congrArg (fun z ↦ z.map (countProbes ∘ Prod.fst)) nRun
    simpa (config := {decide := true}) [nextVertex,trace,Op.effect,BinaryOp.eval,Function.update,countProbes] using h.symm
  apply append ⟨fun a v h ↦ (hacc.1 a v h).elim,hacc.2⟩
  apply append _ (FlowFootprint.bounds_of_noProbes rd (Interval L.origin L.limit) no)
  refine ⟨macc.1,fun a v h ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := macc.2 a v h
  rw [size] at h₂
  exact ⟨by omega,by omega⟩

/-- Native single vertex visit and the complete bounds on its external addresses. -/
theorem one (L : WalkLayout w N width) (T : PortTables w) (G : SlotGraph V d)
    (order : V ≃ Fin N) (rows' : OperandRows d) (m : Memory w) (i : Fin N)
    (labels : T.labels = Fin.ofNat _ L.origin) (rep : T.Represents G order m)
    (space : L.limit < 2^w) (free : GraphOutside (d := d) L T order)
    (size : (rowWords T G order (order.symm i) rows').length = width)
    (rd : ℕ → Prop) (cells : ∀ e : V × Fin d, ∀ b ∈ [T.outgoing,T.incoming], rd (b+portNumber order e).val) :
    let P := ((Relocated.preparePass rows').table.instantiate w (Relocated.publicWords d L T)).program
    ∃ es, execute P (1+(Relocated.prepareCode rows').length) (P.start (Fin.ofNat _ i.val)) m [] =
      some ⟨es,some (Fin.ofNat _ (i.val+1))⟩ ∧ Reads rd es ∧ Writes (Interval L.origin L.limit) es := by
  let s := Fin.ofNat (2^w) i.val
  obtain ⟨a,r,ha,_,hpa,hr,hu,hfirst,hstride⟩ := loaded L T m s d
  obtain ⟨b,last,hb,hresult,_,_⟩ := prepareBody_trace L T G order rows' m i labels rep space free size r hr hu hfirst hstride
  have acc := append (FlowFootprint.bounds_of_noProbes rd (Interval L.origin L.limit) hpa)
    (body L T G order rows' m i labels rep space free size rd cells r hr hu hfirst hstride hb)
  refine ⟨a++b,?_,acc⟩
  let M := (template (Relocated.prepareCode rows') 0).instantiate w (Relocated.publicWords d L T)
  change execute M.program (1+(Relocated.prepareCode rows').length) ⟨M.entry,s,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
  dsimp only [M]
  rw [execute_template,run_eq_trace,Relocated.prepareCode,trace_append,ha]
  simp only [Option.bind_some,trace_slots,s,hb,Option.map_some,hresult,List.append_nil]

end CompressorRecords.Greedy.PrepareAccess

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPrepareScanAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.color_limit _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.tag_limit _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # External accesses of the complete greedy preparation sweep

Each row writer leaves the old mate tables readable for the next row.
The external address bounds therefore hold throughout the native scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.PrepareAccess

open BurstRAM SourceTransport Compression
open scoped Fin.CommRing

variable {w N width d : ℕ} {V : Type*}

theorem scan (L : WalkLayout w N width) (T : PortTables w) (G : SlotGraph V d)
    (order : V ≃ Fin N) (rows' : OperandRows d) (m : Memory w)
    (labels : T.labels = Fin.ofNat _ L.origin) (rep : T.Represents G order m)
    (space : L.limit < 2^w) (free : GraphOutside (d := d) L T order)
    (size : ∀ i : Fin N, (rowWords T G order (order.symm i) rows').length = width)
    (rd : ℕ → Prop) (cells : ∀ e : V × Fin d, ∀ b ∈ [T.outgoing,T.incoming], rd (b+portNumber order e).val)
    (rs : List (Report w))
    (run : runSegment ((Relocated.preparePass rows').table.instantiate w (Relocated.publicWords d L T)).program
      (1+(Relocated.prepareCode rows').length) (some 0) m (List.replicate N []) = some rs) :
    LogAccess rd (Interval L.origin L.limit) rs := by
  let P := ((Relocated.preparePass rows').table.instantiate w (Relocated.publicWords d L T)).program
  let fuel := 1+(Relocated.prepareCode rows').length
  apply OrdinalRun.footprint P fuel (Fin.ofNat (2^w)) N (fun _ ↦ T.Represents G order) rd
    (Interval L.origin L.limit) _ 0 _ m rs (by simp) rep run
  intro j hj mem hRep bits row executed
  let i : Fin N := ⟨j,hj⟩
  obtain ⟨es,he,read,write⟩ := one L T G order rows' mem i labels hRep space free (size i) rd cells
  have eq := (execute_prefix_unique he (show execute P fuel (P.start (Fin.ofNat _ j)) mem ([]++bits) =
    some row from executed)).2
  subst row
  have keep (e : V × Fin d) (b : Word w) (hb : b ∈ [T.outgoing,T.incoming]) :
      after mem es (b+portNumber order e).val = mem (b+portNumber order e).val := by
    apply SourceTransport.after_outside mem write
    have := free e b hb
    rintro ⟨x,y⟩; omega
  exact ⟨rfl,⟨hRep.degree,hRep.fits,hRep.vertices,fun e ↦ (keep e _ (by simp)).trans (hRep.outgoing e),
    fun e ↦ (keep e _ (by simp)).trans (hRep.incoming e)⟩,read,write⟩

end CompressorRecords.Greedy.PrepareAccess

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing the shrinking placement directory from the old incidence table

The tag extraction visits the old outgoing slots and initializes the zero
operand. A color scan and an offset scan then fill their disjoint fresh
directories. The full old displacement word remains available to the
placement worker, while the offset worker sees only the projected tag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy
open scoped Fin.CommRing

variable {w a g : ℕ}

private theorem shifted_port (X : ShrinkingState a g) (origin : ℕ)
    (room : greedyStop origin (Fintype.card X.Base) a < 2 ^ w) (e : X.Base × Fin (2 ^ a)) :
    (CursorRAM.encode w (shiftBase origin (Fintype.card X.Base) a) + IncidenceDirectory.basePort X e).val =
      shiftBase origin (Fintype.card X.Base) a + (IncidenceDirectory.baseOrder X e).val := by
  rw [IncidenceDirectory.basePort_number]
  exact destCell origin _ a w _ room (IncidenceDirectory.baseOrder X e).isLt


namespace Run

variable {X : ShrinkingState a g} {T : IncidenceDirectory w} {origin : ℕ} {m : Memory w} (r : Run X T origin m)

theorem post_reports : after m (eventLog r.reports) = r.post := by
  simp only [reports, eventLog, List.flatMap_append, after, List.foldl_append]
  rfl

end Run

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyProjectionAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Memory used to prepare the shrinking tag operands

The first pass reads the old displacement column and writes the projected
tags. The second pass publishes their zero operand. Both label computations
can still read the old directed incidence tables afterward.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena.Run

open BurstRAM Compression Greedy
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena (projection_frame)

variable {w a g origin : ℕ} {X : ShrinkingState a g} {T : IncidenceDirectory w} {m : Memory w}
variable (r : Run X T origin m)
local notation "N" => Fintype.card X.Base
local notation "D" => (2:ℕ)^a
local notation "limit" => greedyStop origin (Fintype.card X.Base) a
local notation "project" => projectionWords T origin (Fintype.card X.Base) a g

include r in
theorem projection_access (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val) :
    LogAccess (fun z ↦ lo ≤ z ∧ z < limit) (fun z ↦ origin ≤ z ∧ z < limit)
      (ShrinkTagColumn.scan project 0 (N*D) m) := by
  obtain ⟨h₁,h₂,h₃⟩ := bounds origin N a
  change origin+N ≤ _ at h₁
  have fit := r.room
  have old : T.shift.val+N*D ≤ origin := (Nat.add_le_add_left (Nat.mul_le_mul_right D
    (Nat.le_mul_of_pos_right N (Nat.two_pow_pos (packingLaneBits a g)))) _).trans (r.old 2)
  have dst : (project 1).val = shiftBase origin N a := Nat.mod_eq_of_lt (by omega)
  apply LogAccess.mono (ShrinkTagColumn.scan_footprints project (N*D) m)
  · rintro z ⟨i,hi,rfl⟩
    change lo ≤ (T.shift + (i : Word w)).val ∧ (T.shift + (i : Word w)).val < _
    rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
    exact ⟨(low 2).trans (Nat.le_add_right ..),by omega⟩
  · rintro z ⟨i,hi,rfl⟩
    change origin ≤ (project 1+(i : Word w)).val ∧ (project 1+(i : Word w)).val < _
    rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod,dst,Nat.mod_eq_of_lt (by omega)]; omega

include r in
theorem zero_access (lo : ℕ) :
    LogAccess (fun z ↦ lo ≤ z ∧ z < limit) (fun z ↦ origin ≤ z ∧ z < limit)
      [ShrinkTagColumn.zeroRow project] := by
  have h := bounds origin N a
  change origin+N ≤ _ ∧ _ at h
  have fit := r.room
  have zero : (project 2).val = zeroCell origin N a := Nat.mod_eq_of_lt (Nat.lt_of_succ_lt fit)
  apply LogAccess.mono (ShrinkTagColumn.zero_footprints project)
  · exact fun _ hf ↦ hf.elim
  · rintro z rfl; rw [zero]; change origin ≤ shiftBase origin N a+N*D ∧ shiftBase origin N a+N*D < limit; omega

include r in
private theorem degreeFits : D < 2^w := by
  have h := bounds origin N a
  change origin+N ≤ _ ∧ _ at h
  have nd := r.old.baseFits
  have fit := r.room
  exact (Nat.le_mul_of_pos_left _ (Fintype.card_pos : 0<N)).trans_lt (nd.trans_lt (by omega))

include r in
theorem projected_incidence : T.Represents X (projectedMemory X T origin m) := by
  have h := bounds origin N a
  change origin+N ≤ _ ∧ _ at h
  exact r.old.preserve r.input fun z hz ↦ projection_frame X T origin m r.room r.projection z (by omega)

theorem color_incidence : T.Represents X r.color.post := r.old.preserve r.projected_incidence fun z hz ↦
  r.color.frame z (.inl hz)

include r in
theorem color_tables : (colorTables T origin N a).Represents X.slots.base X.baseIndex
    (projectedMemory X T origin m) := by
  have h := bounds origin N a
  change origin+N ≤ _ ∧ _ at h
  have fit := r.room
  exact tables_rep r.projected_incidence _ _ _ r.degreeFits (r.old.baseFits.trans (by omega))

theorem offset_tables : (tagTables T origin N a).Represents X.slots.base X.baseIndex r.color.post := by
  have h := bounds origin N a
  change origin+N ≤ _ ∧ _ at h
  have fit := r.room
  exact tables_rep r.color_incidence _ _ _ r.degreeFits (r.old.baseFits.trans (by omega))

end CompressorRecords.GreedyArena.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyRecordRanges
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Addresses stored in the color and offset operand records

The color records point to labels in their own arena. The offset records
point to offset labels, projected displacements or the common zero cell.
All of these lie in the newly allocated greedy region.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy
open scoped Fin.CommRing

private theorem tagPointers_range {V : Type*} {w d : ℕ} (rd : ℕ → Prop) (G : SlotGraph V d)
    (A : TagAddresses V d w) (x : V) (t : SlotGraph.TagTests d)
    (zero : rd A.zero.val) (disp : ∀ e, rd (A.displacement e).val) (label : ∀ x, rd (A.label x).val) :
    ∀ u ∈ tagPointers G A x t, rd u.val := by
  have incr (y : V) (i : Option (Fin d)) : rd (A.increment y i).val := by
    cases i with
    | none => exact zero
    | some i => exact disp (y,i)
  obtain ⟨⟨b,i⟩,j | ⟨j,k⟩⟩ := t <;> cases b
  all_goals
    intro u hu
    simp only [tagPointers,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> first | exact zero | exact disp _ | exact incr _ _ | exact label _

namespace Run

variable {w a g origin : ℕ} {X : ShrinkingState a g} {T : IncidenceDirectory w}
    {m : Memory w} (r : Run X T origin m)
local notation "n" => Fintype.card X.Base
local notation "L" => colorLayout w origin n a r.room
local notation "K" => tagLayout w origin n a r.room

open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout (assignment_addresses)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena (shifted_port)
include r

/-- Every color operand is the address of a label in the fresh color array. -/
theorem color_pointer_range (x : X.Base) (u : Word w)
    (hu : u ∈ rowWords (colorTables T origin n a) X.slots.base X.baseIndex x (colorOperandRows (2^a))) :
    origin ≤ u.val ∧ u.val < origin+n := by
  rw [rowWords_color, assignment_addresses (d := 2^a) L _ _ rfl] at hu
  obtain ⟨z, hz, huz⟩ := List.mem_flatten.mp hu
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hz
  obtain rfl := List.mem_singleton.mp huz
  change origin ≤ ((L).label _).val ∧ ((L).label _).val < origin+n
  rw [WalkLayout.label_val]
  exact ⟨Nat.le_add_right .., Nat.add_lt_add_left (X.baseIndex _).isLt _⟩

/-- Every offset operand points to an offset label, a projected displacement
word or the common zero word, all within the same fresh allocation. -/
theorem tag_pointer_range (x : X.Base) (u : Word w)
    (hu : u ∈ rowWords (tagTables T origin n a) X.slots.base X.baseIndex x (tagOperandRows (2^a))) :
    origin ≤ u.val ∧ u.val < greedyStop origin n a := by
  rw [rowWords_tag] at hu
  obtain ⟨z, hz, huz⟩ := List.mem_flatten.mp hu
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hz
  have hb := bounds origin n a
  change origin+n ≤ _ ∧ _ at hb
  have room := r.room
  apply tagPointers_range (fun v ↦ origin ≤ v ∧ v < greedyStop origin n a) _ _ _ _ _ _ _ _ huz
  · change origin ≤ zeroCell origin n a % (2^w) ∧ zeroCell origin n a % (2^w) < greedyStop origin n a
    rw [Nat.mod_eq_of_lt (Nat.lt_of_succ_lt room)]
    change origin ≤ shiftBase origin n a+n*2^a ∧ shiftBase origin n a+n*2^a < greedyStop origin n a
    omega
  · intro e
    change origin ≤ (CursorRAM.encode w (shiftBase origin n a) + IncidenceDirectory.basePort X e).val ∧
      (CursorRAM.encode w (shiftBase origin n a) + IncidenceDirectory.basePort X e).val < greedyStop origin n a
    rw [shifted_port X origin room e]
    have he := (IncidenceDirectory.baseOrder X e).isLt
    change _ < n*2^a at he
    omega
  · intro y
    rw [assignment_addresses (d := 2^a) K _ _ rfl]
    simp only [Function.comp_apply, WalkLayout.label_val]
    have hy := (X.baseIndex y).isLt
    change origin ≤ offsetBase origin n a + (X.baseIndex y).val ∧ offsetBase origin n a + (X.baseIndex y).val < greedyStop origin n a
    omega

end Run

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyVisitAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Addresses accessed by the greedy record reader

Every forbidden operand is fetched in two reads, first from the pointer row
and then from the addressed cell. The search repeats those reads from the
same first pointer. At the end it reads the two header words and writes the
chosen value to the destination named in the header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport

open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (fetchOne)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (fetch)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (compareWord)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (compare_run)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (scan)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (pass)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (passes)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (visitHead)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (visitTail)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (advance_add)

variable {w : ℕ}

private theorem AccessRun.append {s : Word w} {m : Memory w} {rd wr : ℕ → Prop}
    {ops more : List (Op 8 0)} {regs mid out : Regs w 8}
    (left : AccessRun s m rd wr ops regs mid) (right : AccessRun s m rd wr more mid out) :
    AccessRun s m rd wr (ops ++ more) regs out := by
  obtain ⟨es, he, rd₁, wr₁⟩ := left
  obtain ⟨fs, hf, rd₂, wr₂⟩ := right
  exact ⟨es ++ fs, by simp [trace_append, he, hf],
    fun a v h ↦ (List.mem_append.mp h).elim (rd₁ a v) (rd₂ a v),
    fun a v h ↦ (List.mem_append.mp h).elim (wr₁ a v) (wr₂ a v)⟩

private theorem AccessRun.quiet {s : Word w} {m : Memory w} {rd wr : ℕ → Prop}
    {ops : List (Op 8 0)} {regs out : Regs w 8} {es : List (Event w)}
    (run : trace Fin.elim0 s ops regs m = some (es,out,m)) (quiet : countProbes es = 0) :
    AccessRun s m rd wr ops regs out := ⟨es, run, FlowFootprint.bounds_of_noProbes rd wr quiet⟩

private theorem fetch_access (s : Word w) (m : Memory w) (rd wr : ℕ → Prop) (n : ℕ)
    (regs : Regs w 8) (one : regs 1 = 1) (pointers : PointerReads m rd (regs 3) n) :
    ∃ out, AccessRun s m rd wr (fetch n) regs out ∧ out 0 = regs 0 ∧ out 1 = 1 ∧
      out 3 = advance (regs 3) n := by
  induction n generalizing regs with
  | zero => exact ⟨regs, .quiet (es := []) rfl rfl, rfl, one, rfl⟩
  | succ n ih =>
    let ptr := regs 3
    let addr := m ptr.val
    let val := m addr.val
    let xor := BinaryOp.bitXor.eval (regs 4) val
    let mid := Function.update (Function.update (Function.update regs (7 : Fin 8) val) 4 xor) 3 (ptr + 1)
    have head : AccessRun s m rd wr fetchOne regs mid := by
      refine ⟨[.read ptr addr, .read addr val, .tick, .tick], ?_, ?_, ?_⟩
      · simp (config := {decide := true}) [fetchOne, trace, Op.effect, BinaryOp.eval, one,
          mid, ptr, addr, val, xor, Function.update]
      · intro a v h
        simp only [List.mem_cons, List.not_mem_nil, Event.read.injEq, reduceCtorEq, or_false] at h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        exacts [(pointers 0 (by omega)).1, (pointers 0 (by omega)).2]
      · intro a v h; simp at h
    have rest : PointerReads m rd (mid 3) n := by
      intro j hj
      simpa only [mid, Function.update_self, ptr, advance] using pointers (j+1) (by omega)
    obtain ⟨out, run, h₀, h₁, h₃⟩ := ih mid (by simpa [mid] using one) rest
    exact ⟨out, head.append run, by simpa [mid] using h₀, h₁, by simpa [mid, ptr, advance] using h₃⟩

private theorem scan_access (s : Word w) (m : Memory w) (rd wr : ℕ → Prop) (arity n : ℕ)
    (regs : Regs w 8) (one : regs 1 = 1) (pointers : PointerReads m rd (regs 3) (arity*n)) :
    ∃ out, AccessRun s m rd wr (scan arity n) regs out ∧ out 0 = regs 0 ∧ out 1 = 1 := by
  induction n generalizing regs with
  | zero => exact ⟨regs, .quiet (es := []) rfl rfl, rfl, one⟩
  | succ n ih =>
    let reset := Function.update regs (4 : Fin 8) 0
    have head : AccessRun s m rd wr [.constant 4 0] regs reset := .quiet (es := [.tick]) rfl rfl
    have row : PointerReads m rd (reset 3) arity := by
      intro j hj
      simpa [reset] using pointers j (by rw [Nat.mul_succ]; omega)
    obtain ⟨f, fetchRun, f₀, f₁, f₃⟩ := fetch_access s m rd wr arity reset (by simpa [reset] using one) row
    obtain ⟨c, ⟨es, he, _, noProbes⟩, _, keeps⟩ := compare_run s m f
    have compareRun : AccessRun s m rd wr compareWord f c := .quiet he noProbes
    have next : c 3 = advance (regs 3) arity := by
      simpa [reset] using (keeps 3 (by decide) (by decide)).trans f₃
    have remaining : PointerReads m rd (c 3) (arity*n) := by
      intro j hj
      rw [next, ← advance_add]
      exact pointers _ (by rw [Nat.mul_succ]; omega)
    obtain ⟨out, tail, c₀, c₁⟩ := ih c ((keeps 1 (by decide) (by decide)).trans f₁) remaining
    exact ⟨out, ((head.append fetchRun).append compareRun).append tail,
      by simpa [reset] using c₀.trans ((keeps 0 (by decide) (by decide)).trans f₀), c₁⟩

private theorem pass_access (s : Word w) (m : Memory w) (rd wr : ℕ → Prop) (arity n : ℕ)
    (regs : Regs w 8) (one : regs 1 = 1) (pointers : PointerReads m rd (regs 0) (arity*n)) :
    ∃ out, AccessRun s m rd wr (pass arity n) regs out ∧ out 0 = regs 0 ∧ out 1 = 1 := by
  let reset := Function.update (Function.update regs (3 : Fin 8) (regs 0)) 6 (regs 1)
  have head : AccessRun s m rd wr [.copy 3 0, .copy 6 1] regs reset := by
    apply AccessRun.quiet (es := [.tick, .tick]) _ rfl
    simp [reset, trace, Op.effect]
  obtain ⟨c, scanRun, c₀, c₁⟩ := scan_access s m rd wr arity n reset
    (by simpa [reset] using one) (by simpa [reset] using pointers)
  let diff := c 1 - c 6
  let out := Function.update (Function.update c (6 : Fin 8) diff) 2 (c 2 + diff)
  have tail : AccessRun s m rd wr [.binary .sub 6 1 6, .binary .add 2 2 6] c out := by
    apply AccessRun.quiet (es := [.tick, .tick]) _ rfl
    simp [trace, Op.effect, BinaryOp.eval, diff, out]
  exact ⟨out, (head.append scanRun).append tail, by simpa [out, reset] using c₀,
    by simpa [out] using c₁⟩

private theorem passes_access (s : Word w) (m : Memory w) (rd wr : ℕ → Prop) (arity n j : ℕ)
    (regs : Regs w 8) (one : regs 1 = 1) (pointers : PointerReads m rd (regs 0) (arity*n)) :
    ∃ out, AccessRun s m rd wr (passes arity n j) regs out := by
  induction j generalizing regs with
  | zero => exact ⟨regs, .quiet (es := []) rfl rfl⟩
  | succ j ih =>
    obtain ⟨mid, head, m₀, m₁⟩ := pass_access s m rd wr arity n regs one pointers
    obtain ⟨out, tail⟩ := ih mid m₁ (m₀ ▸ pointers)
    exact ⟨out, head.append tail⟩

/-- Read and write support of the native visitor, including the indirect
operand reads of every search pass. Addresses advance in word arithmetic. -/
theorem visit_access (m : Memory w) (base : Word w) (arity n : ℕ) (rd wr : ℕ → Prop)
    (header : rd base.val) (next : rd (base+1).val)
    (words : ∀ j < arity*n, rd (advance (base+1+1) j).val ∧ rd (m (advance (base+1+1) j).val).val)
    (dest : wr (m base.val).val) (r : Report w)
    (native : execute (visitMachine w arity n).program (1 + (visitCode arity n).length)
      ((visitMachine w arity n).program.start base) m [] = some r) :
    Reads rd r.events ∧ Writes wr r.events := by
  let reset := Function.update (Function.update (Function.update (fun _ : Fin 8 => (0 : Word w)) 0 base) 1 1)
    0 (base+1+1)
  have head : AccessRun base m rd wr visitHead (fun _ ↦ 0) reset := by
    apply AccessRun.quiet (es := [.tick,.tick,.tick,.tick]) _ rfl
    simp (config := {decide := true}) [visitHead, trace, Op.effect, BinaryOp.eval, reset, Function.update]
    rfl
  let start := Function.update (Function.update reset (1 : Fin 8) 1) 2 0
  have init : AccessRun base m rd wr [.constant 1 1,.constant 2 0] reset start :=
    .quiet (es := [.tick,.tick]) rfl rfl
  obtain ⟨c, passesRun⟩ := passes_access base m rd wr arity n n start (by simp [start])
    (by simpa [start, reset] using words)
  obtain ⟨es, he, esRead, esWrite⟩ := head.append (init.append passesRun)
  let addr := m base.val
  let resume := m (base+1).val
  let out := Function.update (Function.update (Function.update (Function.update
    (Function.update c (7 : Fin 8) base) 5 addr) 1 1) 7 (base+1)) 4 resume
  let tail : List (Event w) := [.tick, .read base addr, .tick, .tick, .read (base+1) resume, .write addr (c 2)]
  have ht : trace Fin.elim0 base visitTail c m = some (tail, out, writeMemory m addr (c 2)) := by
    simp (config := {decide := true}) [visitTail, trace, Op.effect, BinaryOp.eval, addr, resume, out,
      tail, Function.update]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  have full : trace Fin.elim0 base (visitCode arity n) (fun _ ↦ 0) m =
      some (es ++ tail, out, writeMemory m addr (c 2)) := by
    change trace Fin.elim0 base (visitHead ++ choose arity n) (fun _ ↦ 0) m = _ at he
    simp only [visitCode, trace_append, he, ht, Option.bind_some, Option.map_some]
  let M := visitMachine w arity n
  change execute M.program (1 + (visitCode arity n).length) ⟨M.entry, base, fun _ ↦ 0, fun _ ↦ 0⟩ m [] = _ at native
  dsimp only [M, visitMachine] at native
  rw [execute_template, run_eq_trace, full] at native
  have events : es ++ tail = r.events := by simpa using congrArg Report.events (Option.some.inj native)
  rw [← events]
  constructor
  · intro a v h
    rcases List.mem_append.mp h with h | h
    · exact esRead a v h
    · simp only [tail, List.mem_cons, List.not_mem_nil, Event.read.injEq, reduceCtorEq,
        or_false, false_or] at h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [header, next]
  · intro a v h
    rcases List.mem_append.mp h with h | h
    · exact esWrite a v h
    · simp only [tail, List.mem_cons, List.not_mem_nil, Event.write.injEq, reduceCtorEq,
        or_false, false_or] at h
      exact h.1 ▸ dest

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyWalkValid
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dispatcher guards for the greedy record readers

Every call writes its vertex's label, reads the next cursor from the immutable
record header and leaves the active dispatcher frame intact. Consequently
the guard continues through all records and stops at the first address past
the directory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.WalkLayout

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w N width q : ℕ}

private theorem base_lt_stop (L : WalkLayout w N width) (space : L.limit < 2 ^ w) (i : Fin N) :
    L.base i.val < L.base N := by
  have h : L.origin + N + i.val * (2 + width) < L.limit :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right i.isLt (by omega)) _
  change (L.origin + N + i.val * (2 + width)) % (2 ^ w) < L.limit % (2 ^ w)
  rwa [Nat.mod_eq_of_lt (h.trans space), Nat.mod_eq_of_lt space]

private theorem has_visit (m : Memory w) (base : Word w) (arity n : ℕ) (fit : n < 2 ^ w) :
    ∃ value, Visit m base arity n value := by
  obtain ⟨_, regs, _, _, _, h⟩ := choose_trace base m arity n (fun _ ↦ base + 1 + 1) fit
  exact ⟨regs 2, visit_native m base _ arity n fit h.symm⟩

/-- Induction along the actual reader reports. At each boundary the immutable
directory still supplies the next cursor and the memory outside the labels is
unchanged from the prepared input. -/
private theorem read_induction (L : WalkLayout w N width)
    (ptrs : Fin N → List (Word w)) (outside : Memory w) (arity n : ℕ)
    (size : ∀ i, (ptrs i).length = width) (space : L.limit < 2 ^ w) (fit : n < 2 ^ w)
    (Q : Word w → Memory w → List (Report w) → Prop)
    (done : ∀ m, fixedOutsideLabels L (L.initialMemory ptrs outside) m → Q (L.base N) m [])
    (step : ∀ (i : Fin N) m (r : Report w) rs,
      fixedOutsideLabels L (L.initialMemory ptrs outside) m → L.base i.val < L.base N →
      r.result = some (L.base (i.val + 1)) → Q (L.base (i.val + 1)) (after m r.events) rs →
      Q (L.base i.val) m (r :: rs))
    (rs : List (Report w)) (native : runSegment (visitMachine w arity n).program
      (1 + (visitCode arity n).length) (some (L.base 0)) (L.initialMemory ptrs outside)
      (List.replicate N []) = some rs) :
    Q (L.base 0) (L.initialMemory ptrs outside) rs := by
  let initial := L.initialMemory ptrs outside
  let fixed := fixedOutsideLabels L initial
  let M := (visitMachine w arity n).program
  let fuel := 1 + (visitCode arity n).length
  have loop (left k : ℕ) (stop : k + left = N) (m : Memory w) (keep : fixed m)
      (reports : List (Report w))
      (run : runSegment M fuel (some (L.base k)) m (List.replicate left []) = some reports) :
      Q (L.base k) m reports := by
    induction left generalizing k m reports with
    | zero =>
      have empty : [] = reports := Option.some.inj run
      subst reports
      simp only [Nat.add_zero] at stop
      subst k
      exact done m keep
    | succ left ih =>
      let i : Fin N := ⟨k, by omega⟩
      let labels (j : Fin N) := m (L.label j).val
      have rep : L.Represents initial m id (Equiv.refl (Fin N)) labels := ⟨fun _ ↦ rfl, keep⟩
      obtain ⟨dest, next, _⟩ := rep.record L size i
      obtain ⟨v, es, he, hm, _⟩ := has_visit m (L.base k) arity n fit
      rw [show m (L.base k).val = L.label i from dest] at hm
      rw [show m (L.base k + 1).val = L.base (k + 1) from next] at he
      have nextKeep : fixed (after m es) := by
        intro z hz
        rw [hm]
        have away : z ≠ (L.label i).val := by rw [L.label_val]; have := i.isLt; omega
        exact (ite_eq_right away).trans (keep z hz)
      rw [List.replicate_succ, runSegment, he] at run
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp run
      exact step i m _ tail keep (base_lt_stop L space i) rfl (ih (k+1) (by omega) _ nextKeep _ ht)
  exact loop N 0 (Nat.zero_add _) initial (fun _ _ ↦ rfl) rs native

end CompressorRecords.Greedy.WalkLayout

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyReaderAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External memory touched by the greedy readers

As the cursor advances through the directory, only the labels can change.
The immutable row fields determine both the direct field reads and the
addresses of the indirect operand reads.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy SourceTransport
open scoped Fin.CommRing

namespace Assignment

variable {w N width d arity n : ℕ} {V A : Type*}
variable {L : WalkLayout w N width} {T : PortTables w} {G : SlotGraph V d} {order : V ≃ Fin N}
    {rows : OperandRows d} {m : Memory w} {encode : A → Word w} {label : V → A}

open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout (has_visit)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy (base_bounds)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout (stores_iff_fields)

/-- Reads in each prepared row are direct header or pointer reads, or indirect
reads at one of the row's operand addresses. Writes affect only label cells. -/
theorem read_access (r : Assignment L T G order rows arity n m encode label)
    (size : ∀ i : Fin N, (rowWords T G order (order.symm i) rows).length = width)
    (used : arity*n = width) (fit : n < 2^w) (space : L.limit < 2^w)
    (rd wr : ℕ → Prop)
    (dir : ∀ z, L.origin ≤ z → z < L.limit → rd z)
    (ptr : ∀ i : Fin N, ∀ p ∈ rowWords T G order (order.symm i) rows, rd p.val)
    (labels : ∀ i : Fin N, wr (L.label i).val) :
    LogAccess rd wr r.reads := by
  let ptrs := fun i : Fin N ↦ rowWords T G order (order.symm i) rows
  let initial := L.initialMemory ptrs m
  let fixed (mem : Memory w) := ∀ z, z < L.origin ∨ L.origin+N ≤ z → mem z = initial z
  let P := (visitMachine w arity n).program
  let fuel := 1+(visitCode arity n).length
  have scan (left k : ℕ) (stop : k+left = N) (mem : Memory w) (keep : fixed mem)
      (rs : List (Report w)) (run : runSegment P fuel (some (L.base k)) mem (List.replicate left []) = some rs) :
      LogAccess rd wr rs := by
    induction left generalizing k mem rs with
    | zero =>
      have empty : [] = rs := Option.some.inj run
      subst rs
      exact ⟨fun _ _ h ↦ False.elim (List.not_mem_nil h), fun _ _ h ↦ False.elim (List.not_mem_nil h)⟩
    | succ left ih =>
      let i : Fin N := ⟨k, by omega⟩
      let b := L.base k
      have repr : L.Represents initial mem id (Equiv.refl (Fin N)) (fun j ↦ mem (L.label j).val) :=
        ⟨fun _ ↦ rfl,keep⟩
      obtain ⟨dst, next, stored⟩ := repr.record L size i
      obtain ⟨bs, bound⟩ := base_bounds L i
      change b.val = _ at bs
      change b.val+(2+width) ≤ L.limit at bound
      have b1 : (b+1).val = b.val+1 := advance_val b 1 (by omega)
      have b2 : (b+1+1).val = b.val+2 := advance_val b 2 (by omega)
      have values := (stores_iff_fields mem (b+1+1) (ptrs i) (by rw [b2,size i]; omega)).mp stored
      have args (j : ℕ) (hj : j < arity*n) :
          rd (advance (b+1+1) j).val ∧ rd (mem (advance (b+1+1) j).val).val := by
        have pos : j < width := used ▸ hj
        have addr : (advance (b+1+1) j).val = (b+1+1).val+j := advance_val _ _ (by omega)
        rw [addr]
        refine ⟨dir _ (by omega) (by omega), ?_⟩
        have idx : j < (ptrs i).length := (size i).symm ▸ pos
        rw [values ⟨j,idx⟩]
        exact ptr i _ (List.getElem_mem idx)
      obtain ⟨v, es, he, hm, _⟩ := has_visit mem b arity n fit
      have access := Greedy.visit_access mem b arity n rd wr (dir _ (by omega) (by omega))
        (dir _ (by omega) (by omega)) args (dst ▸ labels i) _ he
      rw [show mem b.val = L.label i from dst] at hm
      rw [show mem (b+1).val = L.base (k+1) from next] at he
      rw [List.replicate_succ,runSegment,he] at run
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp run
      have nextKeep : fixed (after mem es) := by
        intro z hz
        rw [hm]
        have away : z ≠ (L.label i).val := by rw [WalkLayout.label_val]; have := i.isLt; omega
        exact (ite_eq_right away).trans (keep z hz)
      obtain ⟨tr, tw⟩ := ih _ (by omega) _ nextKeep _ ht
      exact ⟨fun a v ha ↦ (List.mem_append.mp ha).elim (access.1 a v) (tr a v),
        fun a v ha ↦ (List.mem_append.mp ha).elim (access.2 a v) (tw a v)⟩
  apply scan N 0 (Nat.zero_add _) initial (fun _ _ ↦ rfl)
  simpa only [r.prepMemory] using r.readRun

end Assignment

namespace Run

variable {w a g origin : ℕ} {X : ShrinkingState a g} {T : IncidenceDirectory w}
    {m : Memory w} (r : Run X T origin m)
local notation "n" => Fintype.card X.Base

/-- Both direct record reads and indirect color-label reads are above the
old-column lower bound. Every write is to the fresh greedy allocation. -/
theorem color_read_access (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val) :
    LogAccess (fun z ↦ lo ≤ z ∧ z < greedyStop origin n a)
      (fun z ↦ origin ≤ z ∧ z < greedyStop origin n a) r.color.reads := by
  have ho := r.old 0
  have hl := low 0
  have hb := bounds origin n a
  change origin+n ≤ _ ∧ _ at hb
  have room := r.room
  apply r.color.read_access (fun i ↦ rowWords_color_length _ _ _ _) (Nat.one_mul _)
    (colorFits origin n a w Fintype.card_pos r.room)
    (by change offsetBase origin n a < 2^w; omega)
  · intro z hz hz'
    change origin ≤ z at hz
    change z < offsetBase origin n a at hz'
    exact ⟨by omega, by omega⟩
  · intro i p hp
    have range := r.color_pointer_range _ _ hp
    exact ⟨by omega, by omega⟩
  · intro i
    rw [WalkLayout.label_val]
    change origin ≤ origin+i.val ∧ origin+i.val < greedyStop origin n a
    have := i.isLt
    exact ⟨by omega, by omega⟩

/-- The offset reader dereferences only offset labels, projected displacement
words and the shared zero, and writes within the fresh allocation. -/
theorem tag_read_access (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val) :
    LogAccess (fun z ↦ lo ≤ z ∧ z < greedyStop origin n a)
      (fun z ↦ origin ≤ z ∧ z < greedyStop origin n a) r.offsets.reads := by
  have ho := r.old 0
  have hl := low 0
  have hb := bounds origin n a
  change origin+n ≤ _ ∧ _ at hb
  have room := r.room
  have big := Nat.le_mul_of_pos_left (2+4*WalkLayout.tagCount (2^a)) (Fintype.card_pos (α := X.Base))
  have fit : WalkLayout.tagCount (2^a) < 2^w := by
    unfold shiftBase at hb
    omega
  apply r.offsets.read_access (fun i ↦ by rw [rowWords_tag_length,tagTests_length,Nat.mul_comm]) rfl fit
    (by change shiftBase origin n a < 2^w; omega)
  · intro z hz hz'
    change offsetBase origin n a ≤ z at hz
    change z < shiftBase origin n a at hz'
    exact ⟨by omega, by omega⟩
  · intro i p hp
    have range := r.tag_pointer_range _ _ hp
    exact ⟨by omega, range.2⟩
  · intro i
    rw [WalkLayout.label_val]
    change origin ≤ offsetBase origin n a+i.val ∧ offsetBase origin n a+i.val < greedyStop origin n a
    have := i.isLt
    exact ⟨by omega, by omega⟩

end Run

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPrepareProgress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cursor progress of the native greedy preparation scans

Each call starts at the index of its vertex and returns the following index.
The memory before that call contains the prepared prefix of the directory.
This gives the exclusive stop guard for both the color and offset scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy SourceOnline
open scoped Fin.CommRing

namespace Assignment

variable {w N width d arity n : ℕ} {V A : Type*}
variable {L : WalkLayout w N width} {T : PortTables w} {G : SlotGraph V d} {order : V ≃ Fin N}
    {rows : OperandRows d} {m : Memory w} {encode : A → Word w} {label : V → A}

/-- In a native preparation scan, every reported return advances to the next
vertex and the final cursor reaches the exclusive vertex count. -/
theorem prep_progress (r : Assignment L T G order rows arity n m encode label)
    (labels : T.labels = Fin.ofNat _ L.origin) (rep : T.Represents G order m)
    (space : L.limit < 2 ^ w) (outside : GraphOutside (d := d) L T order)
    (size : ∀ i : Fin N, (rowWords T G order (order.symm i) rows).length = width) :
    Progress (N : Word w) 0 r.prep := by
  let ptrs := fun i : Fin N ↦ rowWords T G order (order.symm i) rows
  let mem := L.prefixMemory ptrs m
  let P := ((Relocated.preparePass rows).table.instantiate w (Relocated.publicWords d L T)).program
  let fuel := 1 + (Relocated.prepareCode rows).length
  have fit : N < 2 ^ w := by unfold WalkLayout.limit at space; omega
  have loop (left k : ℕ) (stop : k + left = N) (rs : List (Report w))
      (run : runSegment P fuel (some (Fin.ofNat _ k)) (mem k) (List.replicate left []) = some rs) :
      Progress (N : Word w) (Fin.ofNat _ k) rs := by
    induction left generalizing k rs with
    | zero =>
      have empty : [] = rs := Option.some.inj run
      subst rs
      simp only [Nat.add_zero] at stop
      subst k
      exact .done le_rfl
    | succ left ih =>
      let i : Fin N := ⟨k, by omega⟩
      obtain ⟨es, he, hm, _, _⟩ := Relocated.prepare_one L T G order rows (mem k) i labels
        (L.prefixMemory_tables ptrs m i.isLt.le rep outside) space outside (size i)
      have next : after (mem k) es = mem (k+1) := hm.trans (L.write_prefixMemory ptrs m size i)
      rw [List.replicate_succ, runSegment, he] at run
      change (runSegment P fuel (some (Fin.ofNat _ (k+1))) (after (mem k) es)
        (List.replicate left [])).map _ = some rs at run
      rw [next] at run
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp run
      refine .next (next := Fin.ofNat _ (k+1)) ?_ rfl (ih _ (by omega) _ ht)
      change k % (2 ^ w) < N % (2 ^ w)
      rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ w), Nat.mod_eq_of_lt fit]
      omega
  have zero : Fin.ofNat _ 0 = (0 : Word w) := Fin.ext (Nat.zero_mod _)
  rw [← zero]
  apply loop N 0 (Nat.zero_add N)
  rw [show mem 0 = m from L.prefixMemory_zero ptrs m, zero]
  exact r.prepRun

end Assignment

namespace Run

variable {w a g origin : ℕ} {X : ShrinkingState a g} {T : IncidenceDirectory w}
    {m : Memory w} (r : Run X T origin m)

open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena (projection_frame)

include r in
private theorem projected_below (z : ℕ) (hz : z < origin) : projectedMemory X T origin m z = m z := by
  have hb := bounds origin (Fintype.card X.Base) a
  change origin + _ ≤ _ ∧ _ at hb
  exact projection_frame X T origin m r.room r.projection z (by omega)

/-- Progress for the color initializer on the memory left by tag projection. -/
theorem color_prepare_progress : Progress ((Fintype.card X.Base : ℕ) : Word w) 0 r.color.prep := by
  let n := Fintype.card X.Base
  have hb := bounds origin n a
  change origin + n ≤ _ ∧ _ at hb
  have room : greedyStop origin n a < 2 ^ w := r.room
  have colorFit := colorFits origin n a w Fintype.card_pos room
  have baseFit := r.old.baseFits.trans (by omega : origin ≤ 2 ^ w)
  have preRep := r.old.preserve r.input (projected_below r)
  exact r.color.prep_progress rfl (tables_rep preRep _ _ _ (by omega) baseFit)
    (by change offsetBase origin n a < 2 ^ w; omega)
    (r.old.graphOutside _ le_rfl _ _ _) (fun i ↦ rowWords_color_length _ _ _ _)

/-- Progress for the offset initializer on the memory left by the color reader. -/
theorem tag_prepare_progress : Progress ((Fintype.card X.Base : ℕ) : Word w) 0 r.offsets.prep := by
  let n := Fintype.card X.Base
  have hb := bounds origin n a
  change origin + n ≤ _ ∧ _ at hb
  have room : greedyStop origin n a < 2 ^ w := r.room
  have colorFit := colorFits origin n a w Fintype.card_pos room
  have baseFit := r.old.baseFits.trans (by omega : origin ≤ 2 ^ w)
  have colorBelow (z : ℕ) (hz : z < origin) : r.color.post z = m z :=
    (r.color.frame z (.inl hz)).trans (projected_below r z hz)
  have colorRep := r.old.preserve r.input colorBelow
  exact r.offsets.prep_progress rfl (tables_rep colorRep _ _ _ (by omega) baseFit)
    (by change shiftBase origin n a < 2 ^ w; omega)
    (r.old.graphOutside _ (by change origin ≤ offsetBase origin n a; omega) _ _ _)
    (fun i ↦ by rw [rowWords_tag_length, tagTests_length, Nat.mul_comm])

end Run

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyReadProgress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cursor progress of the native greedy readers

The immutable header of each color or offset record supplies the address of
the next record. The last header returns the exclusive bound. These are the
cursor comparisons used to replay the native reports in the online schedule.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy SourceOnline

namespace Assignment

open _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout (read_induction)

variable {w N width d arity n : ℕ} {V A : Type*}
variable {L : WalkLayout w N width} {T : PortTables w} {G : SlotGraph V d} {order : V ≃ Fin N}
    {rows : OperandRows d} {m : Memory w} {encode : A → Word w} {label : V → A}

/-- The actual reader advances by one directory record per report, even if
there are no scheduler control cells in its input memory. -/
theorem read_progress (r : Assignment L T G order rows arity n m encode label)
    (size : ∀ i : Fin N, (rowWords T G order (order.symm i) rows).length = width)
    (space : L.limit < 2 ^ w) (fit : n < 2 ^ w) :
    Progress (L.base N) (L.base 0) r.reads := by
  have native := r.readRun
  rw [r.prepMemory] at native
  exact read_induction L _ m arity n size space fit (fun st _ rs ↦ Progress (L.base N) st rs)
    (fun _ _ ↦ .done le_rfl) (fun _ _ _ _ _ active ret tail ↦ .next active ret tail) _ native

end Assignment

namespace Run

variable {w a g origin : ℕ} {X : ShrinkingState a g} {T : IncidenceDirectory w}
    {m : Memory w} (r : Run X T origin m)

local notation "N" => Fintype.card X.Base

/-- Cursor guards for the native color reader in the shrinking run. -/
theorem color_read_progress :
    let L := colorLayout w origin N a r.room
    Progress (L.base N) (L.base 0) r.color.reads := by
  have hb := bounds origin N a
  have room := r.room
  exact r.color.read_progress (fun _ ↦ rowWords_color_length _ _ _ _)
    (by rw [color_limit]; omega) (colorFits origin N a w Fintype.card_pos room)

/-- Cursor guards for the native offset reader in the shrinking run. -/
theorem tag_read_progress :
    let L := tagLayout w origin N a r.room
    Progress (L.base N) (L.base 0) r.offsets.reads := by
  have hb := bounds origin N a
  have room := r.room
  have fit := (packingTagBits_sufficient (2 ^ a)).trans_le (Nat.pow_le_pow_right (by decide) r.tagFit)
  exact r.offsets.read_progress (fun _ ↦ by rw [rowWords_tag_length, tagTests_length, Nat.mul_comm])
    (by rw [tag_limit]; omega) fit

end Run

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyVisitWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.Slots.incidentBaseEquiv_val _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Six consecutive native visits that compute the shrinking directory

The tag projection and zero publication precede the color directory. Both
offset visits begin in the post-memory of the color reader. Each packet keeps
its exact native program, public parameters, cursor interval and choice tapes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyVisit

open BurstRAM PrivateRAM Compression BlockPlanner PhaseRecipe Greedy GreedyArena
open scoped Fin.CommRing

theorem visits_eq (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr) :
    stages.map (visit shape step a origin) = GreedyLevelPlan.visits shape step a origin := rfl

variable {w a g z : ℕ} {X : GreedyArena.ShrinkingState a g} {T : IncidenceDirectory w}
  {m : Memory w} (r : GreedyArena.Run X T z m)

theorem fuel_pos (j : Stage) : 0 < fuel a j := by cases j <;> simp [fuel]

/-- These equalities identify the worker ABI at any memory in which the
descriptor parameters have their specified values. -/
theorem values {shape : DescriptorSpace.Shape} {step : ℕ} {origin : Expr} {pub : Fin 5 → Word w}
    {state : Word w} {input : Memory w}
    (h : GreedyLevelPlan.Reads shape step a origin pub state input (n (X := X)) g z T) (j : Stage) :
    let v := visit shape step a origin j
    v.initial.eval pub state input = start r j ∧ v.stop.eval pub state input = stop r j ∧
      (fun i => (v.params i).eval pub state input) = params r shape step origin j := by
  cases j with
  | extract => exact GreedyLevelPlan.extractShifts_values h
  | zero => exact GreedyLevelPlan.publishZero_values h
  | colorPrepare => exact GreedyLevelPlan.colorPrepare_values h r.room
  | colorRead => exact GreedyLevelPlan.colorRead_values h r.room
  | tagPrepare => exact GreedyLevelPlan.tagPrepare_values h r.room
  | tagRead => exact GreedyLevelPlan.tagRead_values h r.room

private theorem projection_progress (p : Fin 5 → Word w) (i len : ℕ) (input : Memory w) (fit : i+len < 2^w) :
    SourceOnline.Progress ((i+len : ℕ) : Word w) (i : Word w) (ShrinkTagColumn.scan p i len input) := by
  induction len generalizing i input with
  | zero => exact .done le_rfl
  | succ len ih =>
    have hnext := ih (i+1) (after input (ShrinkTagColumn.row p (i : Word w) input).events) (by omega)
    rw [show i+1+len = i+(len+1) by omega] at hnext
    refine .next (next := ((i+1 : ℕ) : Word w)) ?_ ?_ hnext
    · change i%(2^w) < (i+(len+1))%(2^w)
      rw [Nat.mod_eq_of_lt (by omega : i < 2^w),Nat.mod_eq_of_lt fit]; omega
    · simp [ShrinkTagColumn.row]

private theorem zeroOutput :
    after (packetInput r .zero) (eventLog (packetReports r .zero)) = packetInput r .colorPrepare :=
  (SourceWalk.after_append m (packetReports r .extract) (packetReports r .zero)).symm

theorem source_at (shape : DescriptorSpace.Shape) (step : ℕ) (origin : Expr) (j : Stage) :
    Source r shape step origin j (packetInput r j) (packetReports r j) := by
  cases j with
  | extract =>
    refine ⟨r.projection.extractRun,?_⟩
    have room := r.room
    change GreedyArena.shiftBase z (n (X := X)) a + (n (X := X))*2^a + 1 < 2^w at room
    simpa [stop,start,packetReports] using projection_progress (project (X := X) (T := T) (z := z))
      0 ((n (X := X))*2^a) m (by omega)
  | zero =>
    have hpos : 1 < 2^w := by
      have room := r.room
      change GreedyArena.shiftBase z (n (X := X)) a + (n (X := X))*2^a + 1 < 2^w at room
      omega
    refine ⟨r.projection.zeroRun,.next (next := 1) ?_ rfl (.done le_rfl)⟩
    change 0%(2^w) < 1%(2^w); rw [Nat.zero_mod,Nat.mod_eq_of_lt hpos]; decide
  | colorPrepare => exact ⟨r.color.prepRun,r.color_prepare_progress⟩
  | colorRead => exact ⟨r.color.readRun,r.color_read_progress⟩
  | tagPrepare => exact ⟨r.offsets.prepRun,r.tag_prepare_progress⟩
  | tagRead => exact ⟨r.offsets.readRun,r.tag_read_progress⟩

/-- Each stage names its own input memory and report slice in the walk. -/
theorem indexed_walk (shape : DescriptorSpace.Shape) (step : ℕ) (origin : Expr) :
    SourceWalk (fun j input rs => input = packetInput r j ∧ rs = packetReports r j ∧
      Source r shape step origin j input rs) stages m r.reports := by
  let P := fun j input rs => input = packetInput r j ∧ rs = packetReports r j ∧ Source r shape step origin j input rs
  have row (j : Stage) : P j (packetInput r j) (packetReports r j) := ⟨rfl,rfl,source_at r shape step origin j⟩
  have rest : SourceWalk P [.colorPrepare,.colorRead,.tagPrepare,.tagRead] (packetInput r .colorPrepare)
      (r.color.prep ++ (r.color.reads ++ (r.offsets.prep ++ r.offsets.reads))) :=
    SourceWalk.next (row .colorPrepare) (SourceWalk.next (row .colorRead)
      (SourceWalk.next (row .tagPrepare) (SourceWalk.singleton (row .tagRead))))
  rw [← zeroOutput r] at rest
  have whole := SourceWalk.next (row .extract) (SourceWalk.next (row .zero) rest)
  change SourceWalk P stages m (((((packetReports r .extract ++ packetReports r .zero) ++
    r.color.prep) ++ r.color.reads) ++ r.offsets.prep) ++ r.offsets.reads)
  simp only [List.append_assoc]
  exact whole

end CompressorRecords.GreedyVisit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPacketFootprints
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical memory bounds for the six greedy packets

The color and offset initializers read the old forward and inverse mate
columns and write their own directories. Together with tag projection,
zero publication and the two readers, each stage reads from the level
data and writes only into the fresh greedy allocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Compression Greedy GreedyArena
open scoped Fin.CommRing

variable {w a g origin : ℕ} {X : ShrinkingState a g} {T : IncidenceDirectory w}
    {m : Memory w} (r : GreedyArena.Run X T origin m)

local notation "N" => Fintype.card X.Base
local notation "limit" => greedyStop origin N a

namespace GreedyArena.Run

include r in
private theorem mate_cells (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val)
    (e : X.Base × Fin (2^a)) (b : Word w) (hb : b ∈ [T.baseOut, T.baseIn]) :
    PrepareAccess.Interval lo limit (b + portNumber X.baseIndex e).val := by
  have col (c : Fin 6) : PrepareAccess.Interval lo limit (T.column c + portNumber X.baseIndex e).val := by
    have idx : (portNumber (w := w) X.baseIndex e).val < N * 2^a := by
      change (IncidenceDirectory.basePort (w := w) X e).val < _
      rw [IncidenceDirectory.basePort_number]
      exact (Nat.mod_le _ _).trans_lt (IncidenceDirectory.baseOrder X e).isLt
    have bound := r.old c
    have mul := Nat.mul_le_mul_right (2^a) (Nat.le_mul_of_pos_right N (Nat.two_pow_pos (packingLaneBits a g)))
    have room := r.room
    have h := bounds origin N a
    change origin+N ≤ _ ∧ _ at h
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
    exact ⟨(low c).trans (Nat.le_add_right ..), by omega⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact col 0
  · obtain rfl := List.mem_singleton.mp hb
    exact col 1

/-- The relocated color initializer reads old mates and writes only its fresh
color labels, headers and operand pointers. -/
theorem color_prepare_access (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val) :
    LogAccess (PrepareAccess.Interval lo limit) (PrepareAccess.Interval origin limit) r.color.prep := by
  let L := colorLayout w origin N a r.room
  let U := colorTables T origin N a
  have h := bounds origin N a
  change origin+N ≤ _ ∧ _ at h
  have room := r.room
  have src := PrepareAccess.scan L U X.slots.base X.baseIndex (colorOperandRows (2^a))
    (projectedMemory X T origin m) rfl r.color_tables
    (by change offsetBase origin N a < 2^w; omega) (r.old.graphOutside L le_rfl _ _ _)
    (fun _ ↦ rowWords_color_length _ _ _ _) (PrepareAccess.Interval lo limit) (mate_cells r lo low) _ r.color.prepRun
  exact src.mono (fun _ hz ↦ hz) (fun x ⟨h₁,h₂⟩ ↦ by
    change origin ≤ x at h₁
    change x < offsetBase origin N a at h₂
    exact ⟨h₁, by omega⟩)

/-- The offset initializer follows the same old mate columns and writes its
disjoint offset directory. -/
theorem tag_prepare_access (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val) :
    LogAccess (PrepareAccess.Interval lo limit) (PrepareAccess.Interval origin limit) r.offsets.prep := by
  let L := tagLayout w origin N a r.room
  let U := tagTables T origin N a
  have h := bounds origin N a
  change origin+N ≤ _ ∧ _ at h
  have room := r.room
  have src := PrepareAccess.scan L U X.slots.base X.baseIndex (tagOperandRows (2^a))
    r.color.post rfl r.offset_tables
    (by change shiftBase origin N a < 2^w; omega)
    (r.old.graphOutside L (by change origin ≤ offsetBase origin N a; omega) _ _ _)
    (fun _ ↦ by rw [rowWords_tag_length, tagTests_length, Nat.mul_comm]) (PrepareAccess.Interval lo limit)
    (mate_cells r lo low) _ r.offsets.prepRun
  exact src.mono (fun _ hz ↦ hz) (fun x ⟨h₁,h₂⟩ ↦ by
    change offsetBase origin N a ≤ x at h₁
    change x < shiftBase origin N a at h₂
    exact ⟨by omega, by omega⟩)

end GreedyArena.Run

namespace GreedyVisit

/-- Per-packet memory bounds in native execution order. The lower read bound
may be any common lower bound for the six old incidence columns. -/
theorem packet_access (lo : ℕ) (low : ∀ c, lo ≤ (T.column c).val) (j : Stage) :
    LogAccess (PrepareAccess.Interval lo limit) (PrepareAccess.Interval origin limit) (packetReports r j) := by
  cases j with
  | extract => exact r.projection_access lo low
  | zero => exact r.zero_access lo
  | colorPrepare => exact r.color_prepare_access lo low
  | colorRead => exact r.color_read_access lo low
  | tagPrepare => exact r.tag_prepare_access lo low
  | tagRead => exact r.tag_read_access lo low

end GreedyVisit

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPlannerFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reads of the six greedy launch recipes

The recipes use the pitch word, three scalar fields, three old incidence
heads, and the selected table head. The locations are computed relative to
the first level of the block at the actual visit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyVisit

open BurstRAM PhaseRecipe BlockPlanner DescriptorSpace Greedy
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (firstRecord)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (recordsEnd)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (controls)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (prepare)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (read)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (projectionParams)

variable {w : ℕ}

theorem planner_reads (D : ℕ → Prop) (pub : Fin 5 → Word w) (s : Word w) (mem : Memory w)
    (F : Shape) (step a : ℕ) (origin : Expr)
    (vert : (LevelFields.vertices step).ReadsFrom D pub s mem)
    (degree : (LevelFields.degree step).ReadsFrom D pub s mem)
    (resid : (LevelFields.residualLanes step).ReadsFrom D pub s mem)
    (inc : ∀ j : Fin 6, (LevelFields.incidence F step j).ReadsFrom D pub s mem)
    (base : origin.ReadsFrom D pub s mem) (j : Stage) :
    HeaderOperands.Supported D pub s mem (visit F step a origin j) := by
  have first (l : Expr) (hl : l.ReadsFrom D pub s mem) : (firstRecord step l).ReadsFrom D pub s mem := ⟨hl,vert⟩
  have ending (width : ℕ) (l : Expr) (hl : l.ReadsFrom D pub s mem) :
      (recordsEnd step width l).ReadsFrom D pub s mem := ⟨first l hl,vert,trivial⟩
  have off : (GreedyLevelPlan.offsetBase step a origin).ReadsFrom D pub s mem := ending _ _ base
  have shift : (GreedyLevelPlan.shiftBase step a origin).ReadsFrom D pub s mem := ending _ _ off
  have zero : (GreedyLevelPlan.zeroAddress step a origin).ReadsFrom D pub s mem := ⟨shift,vert,degree⟩
  have proj (k : Fin 5) : (projectionParams F step a origin k).ReadsFrom D pub s mem := by
    fin_cases k <;> first | exact inc 2 | exact shift | exact zero | exact resid | trivial
  have init {d : ℕ} (width : ℕ) (rows : OperandRows d) (disps labels z : Expr)
      (hd : disps.ReadsFrom D pub s mem) (hl : labels.ReadsFrom D pub s mem) (hz : z.ReadsFrom D pub s mem) :
      HeaderOperands.Supported D pub s mem (prepare F step width rows disps labels z) := by
    refine ⟨trivial,vert,?_⟩
    intro k
    cases k using Fin.addCases with
    | left i => simp only [prepare, Fin.addCases_left]; trivial
    | right i =>
      simp only [prepare,Fin.addCases_right]
      fin_cases i <;> first | exact degree | exact inc 0 | exact inc 1 | exact hd | exact hl | exact hz | exact first _ hl | trivial
  have reader (k n width : ℕ) (labels : Expr) (hl : labels.ReadsFrom D pub s mem) :
      HeaderOperands.Supported D pub s mem (read step k n width labels) :=
    ⟨first _ hl,ending _ _ hl,fun i => Fin.elim0 i⟩
  cases j with
  | extract => exact ⟨trivial,⟨vert,degree⟩,proj⟩
  | zero => exact ⟨trivial,trivial,proj⟩
  | colorPrepare => exact init _ _ _ _ _ (inc 2) base zero
  | colorRead => exact reader _ _ _ _ base
  | tagPrepare => exact init _ _ _ _ _ shift off zero
  | tagRead => exact reader _ _ _ _ off

end CompressorRecords.GreedyVisit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPacketWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Evaluating each greedy packet in its own source memory

The old level scalars, incidence heads and table pointer are below the
greedy workspace. The six native workers preserve that prefix. Their
dynamic launch expressions consequently read the same inputs at each
stage, even after earlier workers have written the two directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyVisit

open BurstRAM Compression DescriptorSpace PhaseRecipe SourceTransport
open scoped Fin.CommRing

variable {w a g z : ℕ} {X : GreedyArena.ShrinkingState a g} {T : IncidenceDirectory w}
  {m : Memory w}

private theorem transfer {D : ℕ → Prop} {pub : Fin 5 → Word w} {s : Word w} {input : Memory w}
    (e : Expr) (same : ∀ x < z, input x = m x)
    (low : e.ReadsFrom (· < z) pub s m) (reads : e.ReadsFrom D pub s m) :
    e.eval pub s input = e.eval pub s m ∧ e.ReadsFrom D pub s input := by
  induction e with
  | lit | publicWord | state => exact ⟨rfl,trivial⟩
  | load e ih =>
    obtain ⟨addr,hr⟩ := ih low.1 reads.1
    exact ⟨(congrArg (fun x : Word w => input x.val) addr).trans (same _ low.2),hr,addr ▸ reads.2⟩
  | binary op e f he hf =>
    obtain ⟨er,es⟩ := he low.1 reads.1
    obtain ⟨fr,fs⟩ := hf low.2 reads.2
    exact ⟨congrArg₂ op.eval er fr,es,fs⟩

theorem fuel_le (j : Stage) : fuel a j ≤ maxFuel a := by
  apply List.single_le_sum
  · exact fun _ _ => Nat.zero_le _
  exact List.mem_map.mpr ⟨j,by cases j <;> decide,rfl⟩

/-- Turn the six actual native kernels into header-relative source packets.
The only memory facts used about their traces are the two access bounds. -/
theorem packet_walk (r : GreedyArena.Run X T z m) (L : Layout) (shape : Shape) (step : ℕ)
    (origin : Expr) (pub : Fin 5 → Word w) (s : Word w) (D : ℕ → Prop)
    (initial : GreedyLevelPlan.Reads shape step a origin pub s m (Fintype.card X.Base) g z T)
    (low : ∀ j, HeaderOperands.Supported (· < z) pub s m (visit shape step a origin j))
    (supported : ∀ j, HeaderOperands.Supported D pub s m (visit shape step a origin j))
    (floor : levelStart L 0 ≤ z)
    (reads : ∀ j, Reads (levelStart L 0 ≤ ·) (eventLog (packetReports r j)))
    (writes : ∀ j, Writes (z ≤ ·) (eventLog (packetReports r j))) (bound : ℕ) (budget : maxFuel a ≤ bound) :
    SourceWalk (fun v input rs => ∃ f bits, f ≤ bound ∧ HeaderPacket.Run L pub s v input rs f bits ∧
      HeaderOperands.Supported D pub s input v)
      (GreedyLevelPlan.visits shape step a origin) m r.reports := by
  let P := fun j input rs => input = packetInput r j ∧ rs = packetReports r j ∧ Source r shape step origin j input rs
  have lift {js : List Stage} {input : Memory w} {rs : List (Report w)} (walk : SourceWalk P js input rs)
      (same : ∀ x < z, input x=m x) :
      SourceWalk (fun v input rs => ∃ f bits, f ≤ bound ∧ HeaderPacket.Run L pub s v input rs f bits ∧
        HeaderOperands.Supported D pub s input v)
        (js.map (visit shape step a origin)) input rs := by
    induction walk with
    | done => exact .done _
    | @next j js cur head tail stage _ ih =>
      obtain ⟨_,rfl,hsrc⟩ := stage
      obtain ⟨ha,hb,hc⟩ := values r initial j
      have hi := transfer _ same (low j).initial (supported j).initial
      have hs := transfer _ same (low j).stop (supported j).stop
      have hp k := transfer _ same ((low j).params k) ((supported j).params k)
      have hargs : (fun k => ((visit shape step a origin j).params k).eval pub s cur) =
          params r shape step origin j := (funext fun k => (hp k).1).trans hc
      have srun : HeaderPacket.Run L pub s (visit shape step a origin j) cur (packetReports r j) (fuel a j) (choices X j) := by
        refine ⟨fuel_pos _,?_,?_,reads j,fun x v hx => floor.trans (writes j x v hx)⟩
        · dsimp only
          rw [hargs,hi.1,ha]; exact hsrc.native
        · rw [hi.1,ha,hs.1,hb]; exact hsrc.progress
      exact .next ⟨_,_,(fuel_le j).trans budget,srun,⟨hi.2,hs.2,fun k => (hp k).2⟩⟩
        (ih (fun x hx => (after_outside cur (writes j) (Nat.not_le_of_lt hx)).trans (same x hx)))
  rw [← visits_eq]
  exact lift (indexed_walk r shape step origin) (fun _ _ => rfl)

end CompressorRecords.GreedyVisit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkGreedyHeaderValues
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The greedy workers' physical input header after a shrinking substep

The three header calls publish the selected input scalars, initialize_ the
next level and publish its array heads. The old incidence heads, table-zero
pointer and pitch lie outside those writes. All fields used by the shrinking
planner lie strictly below its first scratch address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkGreedyHeaderValues

open BurstRAM Compression DescriptorSpace BlockHeaderRun ShrinkBlockInputs
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
  (B : S.Templates) (i : Fin S.steps) {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g))
  (T : IncidenceDirectory w)

variable {i X T} {L : Layout} {first start : ℕ} {pub : Fin 5 → Word w} {st : Word w}
  {m m' : Memory w}

theorem Header.keep_below (h : Header i X T L first start pub st m)
    (same : ∀ x < start, m' x = m x) : Header i X T L first start pub st m' :=
  ⟨h.raw.keep_below h.fieldsBelow same, ⟨h.entry.pointer,(same _ h.pitchBelow).trans h.entry.pitch⟩,
    h.fieldsBelow,h.pitchBelow,h.strideFits⟩

theorem Header.reads_at (h : Header i X T L first start pub st m)
    (same : ∀ x < start, m' x = m x) :
    GreedyLevelPlan.Reads (BlockProgram.geometry B) i.val (a i) (BlockProgram.arena B i.val 0)
      pub st m' (Fintype.card X.Base) g start T := by
  have h' := h.keep_below same
  exact (ShrinkHeaderReads.Header.reads B h'.raw h'.entry).1

variable (f : B.Entry → R) (hf : B.IsSolution f) (i X) (sel : SelectedScore.Selection B X)
  (tape : List Bool) (base : Word w) (positions blocks : ℕ)
local notation "lay" => BlockProgram.layout B base.val positions blocks
local notation "v" => PairSimulation.TraversalRows.shrinkLevel B f hf i X sel tape

/-- Read the actual old heads through the relabel/advance/publication call
sequence, using its published input fields and its three write intervals. -/
theorem post_header (T : IncidenceDirectory w) (first : ℕ) (old new : Fin (lay).levels)
    (hOld : old.val = first+i.val) (hNew : new.val = old.val+1) (m : Memory w)
    (run : Substep v lay old new (by change 6 ≤ 54; decide) m)
    (fit : endAddress lay < 2^w) (pub : Fin 5 → Word w) (st : Word w)
    (entry : LevelFields.Entry lay first pub st m) (pitch : (pub 1-1).val < levelStart lay old)
    (heads : ∀ c : Fin 6, m (incidenceHead lay old c) = T.column c)
    (scratch : m (tableHead lay old (0 : Fin 6)) = (tableBase lay old (0 : Fin 6) : Word w)) :
    Header i X T lay first (tableBase lay old (0 : Fin 6)) pub st (finalMemory v lay old new m) := by
  let here := levelStart lay old
  let next := levelStart lay new
  let post := finalMemory v lay old new m
  have sz : (lay).shape.scalarFields = 54 := rfl
  have ts : (lay).shape.tables = 6 := rfl
  have words : 66 ≤ levelWords lay := by simp only [levelWords,levelHeaderWords,sz,ts]; omega
  have step : next = here+levelWords lay := by simp [here,next,hNew,levelStart,Nat.succ_mul,Nat.add_assoc]
  have fitNext : next < 2^w := by
    change levelStart lay new < _; rw [hNew]; exact level_room lay fit old
  have room : here+60 < 2^w := by omega
  have fieldBelow : here+60 < tableBase lay old (0 : Fin 6) := by
    simp only [tableBase,arrayBase,incidenceStart,levelHeaderWords,sz,ts,Fin.val_zero,Nat.zero_mul,Nat.add_zero]
    change here+60 < here+66+6*slotCapacity lay
    omega
  have keep (j : ℕ) (lo : 6 ≤ j) (hi : j ≤ 60) : post (here+j) = m (here+j) := by
    apply run.outside
    · right; change here+6 ≤ here+j; omega
    · left; change here+j < next; omega
    · left; change here+j < next+(lay).shape.scalarFields; omega
  have hpitch : post (pub 1-1).val = m (pub 1-1).val := by
    change (pub 1-1).val < here at pitch
    apply run.outside
    · exact .inl pitch
    · left; change (pub 1-1).val < next; omega
    · left; change (pub 1-1).val < next+(lay).shape.scalarFields; omega
  refine ⟨?_,⟨entry.pointer,hpitch.trans entry.pitch⟩,hOld ▸ fieldBelow,?_,by omega⟩
  · have now := run.input
    refine ⟨hOld ▸ room,hOld ▸ now.vertices,hOld ▸ now.degree,hOld ▸ now.lanes,
      hOld ▸ now.residual,?_,?_⟩
    · intro c
      rw [← hOld]
      apply (keep (54+c.val) (by omega) (by have := c.isLt; omega)).trans
      simpa only [incidenceHead,sz,here,Nat.add_assoc] using heads c
    · rw [← hOld]
      apply (keep 60 (by decide) le_rfl).trans
      simpa only [tableHead,sz,Fin.val_zero,Nat.add_zero,Nat.add_assoc] using scratch
  · change (pub 1-1).val < here at pitch
    omega

end CompressorRecords.ShrinkGreedyHeaderValues

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkGreedyPlannerSupport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Operand footprints from the published shrinking header -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkHeaderGreedyPackets

open BurstRAM Compression BlockPlanner DescriptorSpace
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {w g start first : ℕ} (X : GreedyArena.ShrinkingState (ShrinkBlockInputs.a i) g)
  {T : IncidenceDirectory w} {L : Layout} {pub : Fin 5 → Word w} {s : Word w} {m : Memory w}

theorem operand_support (h : ShrinkHeaderReads.Header i X T start L first m)
    (entry : LevelFields.Entry L first pub s m) (D : ℕ → Prop) (pitch : D (pub 1-1).val)
    (cells : ∀ n ≤ 60, D (levelStart L (first+i.val)+n)) (j : GreedyVisit.Stage) :
    HeaderOperands.Supported D pub s m (GreedyVisit.visit (BlockProgram.geometry B) i.val (ShrinkBlockInputs.a i)
      (BlockProgram.arena B i.val 0) j) := by
  have field (n : ℕ) (hn : n ≤ 60) : (LevelFields.scalar i.val n).ReadsFrom D pub s m :=
    GreedyVisit.scalar_support D L first i.val n entry pitch (cells n hn) ((Nat.add_le_add_left hn _).trans_lt h.room)
  exact GreedyVisit.planner_reads D pub s m (BlockProgram.geometry B) i.val (ShrinkBlockInputs.a i)
    (BlockProgram.arena B i.val 0) (field 0 (by decide)) (field 1 (by decide)) (field 3 (by decide))
    (fun c => field (54+c.val) (by have := c.isLt; omega)) (field 60 le_rfl) j

end CompressorRecords.ShrinkHeaderGreedyPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWindowPrepared
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing script-window packets from their source operands

During online planning the recipe sees the same persistent data and
level stride as the physical source computation. Its block-header state
is determined by the actual calendar ordinal. Structural read footprints
therefore suffice to replay each operand formula and to obtain the typed
worker launch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Schedule BlockPlanner DescriptorSpace SourceTransport PhaseRecipe
open scoped Fin.CommRing

theorem PhaseRecipe.Expr.eval_eq_of_reads {w : ℕ} {data : ℕ → Prop} {pub : Fin 5 → Word w} {s : Word w}
    {m m' : Memory w} (e : Expr) (reads : e.ReadsFrom data pub s m) (h : Agree data m m') :
    e.eval pub s m = e.eval pub s m' := by
  induction e with
  | lit | publicWord | state => rfl
  | load a ih =>
    change m (a.eval pub s m).val = m' (a.eval pub s m').val
    exact (h _ reads.2).trans (congrArg (fun i : Word w ↦ m' i.val) (ih reads.1))
  | binary op a b ih₁ ih₂ => exact congrArg₂ op.eval (ih₁ reads.1) (ih₂ reads.2)

namespace BlockPlanner.Window

variable {w : ℕ} {A : Script} {visits : List BlockPlanner.Visit} (W : Window A visits)
variable (L : Layout) (base : Word w)
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "H" => levelStart L 0
local notation "gap" => Fin.val (Schedule.Ports.directory pt - 1)

open _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineFootprint (port_bounds)
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script (field_addresses)

private theorem calendar_agree (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base)
    (fit : H < 2^w) (ref m : Memory w) (j : Fin A.size) (suffix : Agree (H ≤ ·) ref m)
    (rows : ref (pt).rows.val = m (pt).rows.val) (pitch : ref gap = m gap) :
    Agree (operandRegion A L base) ref (Online.calendarMemory (d := A.size) pt m j) := by
  obtain ⟨hdir,_,ht,_⟩ := port_bounds A L base hg hb fit
  have hd : directoryBase L ≤ H := by
    change directoryBase L ≤ levelsBase L + 0*levelWords L
    dsimp only [levelsBase]; omega
  have hf : base.val + (11 + arity A.catalog) < 2^w := by
    rw [hb,hg]; exact (by dsimp only [directoryBase,plannerTag,frameBase] at hd; omega)
  have hv := field_addresses (arity A.catalog) base hf
  have gapval : gap = directoryBase L - 1 := by
    rw [Fin.val_sub_one_of_ne_zero]
    · rw [hdir]
    · intro h
      have h₀ : directoryBase L = 0 := hdir.symm.trans (h ▸ rfl)
      simp [directoryBase,plannerTag,frameBase] at h₀
  intro x hx
  rcases hx with rfl | rfl | h
  · have hne : (pt).rows.val ≠ (pt).tag.val := by rw [hv.2.2.1,hv.1]; omega
    simpa only [Online.calendarMemory,writeMemory,ite_eq_right hne] using rows
  · have hne : gap ≠ (pt).tag.val := by rw [gapval,ht]; dsimp only [directoryBase,plannerTag,frameBase]; omega
    simpa only [Online.calendarMemory,writeMemory,ite_eq_right hne] using pitch
  · have hne : x ≠ (pt).tag.val := by
      rw [ht]; dsimp only [directoryBase,plannerTag,frameBase] at hd; omega
    simpa only [Online.calendarMemory,writeMemory,ite_eq_right hne] using suffix x h

/-- The same packet is launched in every scheduler memory satisfying the
actual ordinal, row count, pitch and persistent-data invariants. -/
theorem prepared (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base) (fit : H < 2^w)
    (i : Fin visits.length) (t : ℕ) (p : SourceWalk.Packet (SourceOnline.Visit A w) w)
    (ref : Memory w) (raw : Agree (H ≤ ·) ref p.input)
    (total : ref (pt).rows.val = (directoryRows L : Word w)) (pitch : ref gap = (levelWords L : Word w))
    (live : A.initial.length+t*A.block.length+(W.position i).val < directoryRows L)
    (ev : Evaluated W L base i t ref p.stage) :
    SourceOnline.Prepared A L base (A.initial.length+t*A.block.length+(W.position i).val) (directoryRows L) p := by
  intro m suffix ord rows _ stride
  have active : m (pt).ordinal.val < m (pt).rows.val := Fin.lt_def.mpr (ord ▸ rows ▸ live)
  have room := ord ▸ live
  have count : m (pt).rows.val = (directoryRows L : Word w) := by
    apply Fin.ext; rw [Fin.val_natCast,← rows,Nat.mod_eq_of_lt (m _).isLt]
  have phase := A.block_phase t (W.position i)
  have pc : p.stage.phase = (W.position i).natAdd A.initial.length := ev.index
  refine ⟨phase.1.trans (congrArg Fin.val pc.symm),?_⟩
  have hdir := (port_bounds A L base hg hb fit).1
  have dir : (pt).data 1 = (directoryBase L : Word w) := by
    change (pt).directory = _; apply Fin.ext; rw [Fin.val_natCast,← hdir,Nat.mod_eq_of_lt (pt).directory.isLt]
  have entry := LevelFields.eval_calendar_entry (Online.calendar A.plan) (pt).data m L dir
    (show (Online.calendar A.plan).rowPitch = L.shape.arity+3 from congrArg (·+3) hg) count stride
  have state : A.recipeState base m = (levelStart L (A.levelsPerBlock*t) : Word w) := by
    change LevelCalendar.header (Online.calendar A.plan) (pt).data m = _
    have ptr := entry.pointer
    change LevelCalendar.header (Online.calendar A.plan) (pt).data m =
      (levelStart L (A.levelsPerBlock*(Online.calendar A.plan).level (m (pt).ordinal.val).val) : Word w) at ptr
    rwa [ord,phase.2] at ptr
  have ag := calendar_agree L base hg hb fit ref m p.stage.phase
    (fun x h ↦ (raw x h).trans (suffix x h)) (total.trans count.symm) (pitch.trans stride.symm)
  have same (e : Expr) (r : e.ReadsFrom (operandRegion A L base) (pt).data (levelStart L (A.levelsPerBlock*t)) ref) :
      A.operand base m p.stage.phase e = e.eval (pt).data (levelStart L (A.levelsPerBlock*t)) ref := by
    unfold Script.operand
    rw [state]; exact (e.eval_eq_of_reads r ag).symm
  apply SourceOnline.launch_of_evaluation A base L hg hb fit m p.stage room active
  · exact (same _ ev.startReads).trans ev.start
  · exact (same _ ev.stopReads).trans ev.stop
  · intro j; exact (same _ (ev.paramReads j)).trans (ev.params j)

end BlockPlanner.Window
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWindowPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checked chronological packets of an installed block window

Each stage runs with its own actual input memory. Source writes lie above
the controller words, so the row count and pitch stay valid throughout the
window. The native online launcher reads the same operands at the stage's
actual repeated-block ordinal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockPlanner.Window

open BurstRAM Schedule DescriptorSpace PhaseRecipe SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {A : Script} {visits : List BlockPlanner.Visit} (W : Window A visits)
variable (L : Layout) (base : Word w) (t : ℕ)
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "pub" => Schedule.Ports.data pt
local notation "st" => (levelStart L (A.levelsPerBlock*t) : Word w)
local notation "D" => operandRegion A L base
local notation "H" => levelStart L 0
local notation "gap" => Fin.val (Schedule.Ports.directory pt - 1)
local notation "Pkt" => SourceWalk.Packet (SourceOnline.Visit A w) w

theorem indices_map : (indices W).map A.visit = visits := by
  rw [indices,List.map_ofFn,show A.visit ∘ W.index = visits.get from funext W.visit]
  exact List.ofFn_get _

theorem ordinal_index (j : Fin visits.length) : ordinal (A:=A) t (W.index j) =
    A.initial.length+t*A.block.length+(W.position j).val := by
  simp only [ordinal,index,Fin.val_natAdd,Nat.add_sub_cancel_left]

private theorem attached (hg : arity A.catalog = L.shape.arity) (hb : base.val=L.base) (fit : H < 2^w)
    (j : Fin visits.length) (fuel : ℕ) (bits : List (List Bool)) (raw : Memory w) (rs : List (Report w))
    (rows : raw (pt).rows.val = (directoryRows L : Word w)) (stride : raw gap = (levelWords L : Word w))
    (live : ordinal (A:=A) t (W.index j) < directoryRows L)
    (supp : HeaderOperands.Supported D pub st raw (A.visit (W.index j))) :
    let p : Pkt := ⟨HeaderPacket.attach A (W.index j) pub st raw fuel bits,raw,rs⟩
    SourceOnline.Prepared A L base (ordinal (A:=A) t p.stage.phase) (directoryRows L) p := by
  intro p
  rw [show p.stage.phase = W.index j from rfl,W.ordinal_index]
  apply W.prepared L base hg hb fit j t p raw (fun _ _ => rfl) rows stride ((W.ordinal_index t j) ▸ live)
  exact ⟨rfl,rfl,rfl,fun _ => rfl,supp.initial,supp.stop,supp.params⟩

open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script (field_addresses)

/-- Attach native reports to the global catalog, preserving their exact
chronology and proving the launch condition in every matching live memory. -/
theorem packets (hg : arity A.catalog = L.shape.arity) (hb : base.val=L.base) (fit : H < 2^w)
    (cap bound : ℕ) (m : Memory w) (rs : List (Report w))
    (walk : SourceWalk (Raw (A:=A) L base t bound) visits m rs)
    (rows : m (pt).rows.val = (directoryRows L : Word w)) (stride : m gap = (levelWords L : Word w))
    (live : ∀ j : Fin visits.length, ordinal (A:=A) t (W.index j) < directoryRows L)
    (rc : ∀ j ∈ W.indices, (A.plan.recipes j).2.code.length+1+2*Online.N A.size A.size+5 ≤ cap)
    (dc : ∀ j ∈ W.indices, bound+3+4*((A.catalog j).params+1)+2*Online.N A.size A.size+5 ≤ cap) :
    ∃ ps : List Pkt, SourceWalk.Chronological SourceOnline.Visit.Runs m ps ∧
      ps.map (fun p => p.stage.phase)=W.indices ∧ ps.flatMap SourceWalk.Packet.reports=rs ∧
      ∀ p ∈ ps, SourceOnline.Checked A L cap p ∧
        SourceOnline.Prepared A L base (ordinal (A:=A) t p.stage.phase) (directoryRows L) p := by
  have bounds := lowCells (A:=A) L base hg hb fit
  have loop (js : List (Fin A.size)) (inside : ∀ j ∈ js, j ∈ W.indices) (mem : Memory w) (logs : List (Report w))
      (raw : SourceWalk (Raw (A:=A) L base t bound) (js.map A.visit) mem logs)
      (nr : mem (pt).rows.val=(directoryRows L : Word w)) (np : mem gap=(levelWords L : Word w)) :
      ∃ ps : List Pkt, SourceWalk.Chronological SourceOnline.Visit.Runs mem ps ∧
        ps.map (fun p => p.stage.phase)=js ∧ ps.flatMap SourceWalk.Packet.reports=logs ∧
        ∀ p ∈ ps, SourceOnline.Checked A L cap p ∧
          SourceOnline.Prepared A L base (ordinal (A:=A) t p.stage.phase) (directoryRows L) p := by
    induction js generalizing mem logs with
    | nil => cases raw; exact ⟨[],trivial,rfl,rfl,by simp⟩
    | cons j js ih =>
      cases raw with
      | @next _ _ _ head tail current rest =>
        obtain ⟨fuel,bits,hfuel,run,supp⟩ := current
        have hj := inside j List.mem_cons_self
        obtain ⟨k,hk⟩ := List.mem_ofFn.mp hj
        let p : Pkt := ⟨HeaderPacket.attach A j pub st mem fuel bits,mem,head⟩
        have next (x : ℕ) (hx : x < H) : p.output x = mem x := after_outside _ run.write (Nat.not_le_of_lt hx)
        obtain ⟨ps,hchron,hphase,hreports,hall⟩ := ih (fun j h => inside j (List.mem_cons_of_mem _ h))
          p.output tail rest ((next _ bounds.1).trans nr) ((next _ bounds.2).trans np)
        refine ⟨p::ps,⟨rfl,HeaderPacket.attach_runs A j rfl run,hchron⟩,congrArg (j::·) hphase,
          congrArg (head++·) hreports,?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · refine ⟨HeaderPacket.attach_checked A j rfl run cap (rc j hj) (by have := dc j hj; omega),?_⟩
          subst j
          exact attached W L base t hg hb fit k fuel bits mem head nr np (live k) supp
        · exact hall q hq
  exact loop W.indices (fun _ h => h) m rs ((W.indices_map).symm ▸ walk) rows stride

/-- Package the proved launches at consecutive ordinals for appending this
window to preceding and succeeding source groups. -/
theorem group (hg : arity A.catalog = L.shape.arity) (hb : base.val=L.base) (fit : H < 2^w)
    (cap bound : ℕ) (m : Memory w) (rs : List (Report w))
    (walk : SourceWalk (Raw (A:=A) L base t bound) visits m rs)
    (rows : m (pt).rows.val = (directoryRows L : Word w)) (stride : m gap = (levelWords L : Word w))
    (live : ∀ j : Fin visits.length, ordinal (A:=A) t (W.index j) < directoryRows L)
    (rc : ∀ j ∈ W.indices, (A.plan.recipes j).2.code.length+1+2*Online.N A.size A.size+5 ≤ cap)
    (dc : ∀ j ∈ W.indices, bound+3+4*((A.catalog j).params+1)+2*Online.N A.size A.size+5 ≤ cap) :
    ∃ ps : List Pkt, SourceOnline.Group A L base cap (A.initial.length+t*A.block.length+W.before.length)
      (directoryRows L) m ps ∧ ps.map (fun p => p.stage.phase)=W.indices ∧
      ps.flatMap SourceWalk.Packet.reports=rs := by
  obtain ⟨ps,chron,labels,reports,checked⟩ := W.packets L base t hg hb fit cap bound m rs walk rows stride live rc dc
  refine ⟨ps,⟨chron,fun p hp => (checked p hp).1,?_⟩,labels,reports⟩
  intro j
  have len : ps.length=visits.length := by simpa only [indices,List.length_map,List.length_ofFn] using congrArg List.length labels
  let i : Fin visits.length := j.cast len
  have phase : ps[j.val].stage.phase=W.index i := by
    have h := List.getElem_of_eq (i:=j.val) labels (by simpa only [List.length_map] using j.isLt)
    simp only [indices,List.getElem_map,List.getElem_ofFn] at h
    exact h.trans (congrArg W.index (Fin.ext rfl))
  have eqn : ordinal (A:=A) t ps[j.val].stage.phase = A.initial.length+t*A.block.length+W.before.length+j.val := by
    rw [phase,W.ordinal_index]
    simp only [Window.position,i,Fin.val_cast,Nat.add_assoc]
  exact eqn ▸ (checked _ (List.getElem_mem ..)).2

end CompressorRecords.BlockPlanner.Window

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkHeaderGreedyPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Online source packets for the shrinking header and greedy assignment

The global calendar first relabels the old level, publishes the next header
and its pointers, then executes the six greedy kernels. All nine visits use
their computed operands and actual source traces. The post-memory is the
typed greedy result used by the subsequent placement and rank scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkHeaderGreedyPackets

open BurstRAM Compression BlockPlanner DescriptorSpace BlockHeaderRun SourceTransport
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
  (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps) {g : ℕ}
  (X : GreedyArena.ShrinkingState (ShrinkBlockInputs.a i) g)
  (sel : SelectedScore.Selection B X) (tape : List Bool)
local notation "v" => PairSimulation.TraversalRows.shrinkLevel B f hf i X sel tape
local notation "script₀" => BlockProgram.script B
variable {w : ℕ} (base : Word w) (positions blocks t : ℕ)
local notation "L" => BlockProgram.layout B (Fin.val base) positions blocks
local notation "pt" => Workspace.ports (Schedule.arity (BlockPlanner.Script.catalog script₀)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first₀" => BlockPlanner.Script.levelsPerBlock script₀*t
local notation "st" => (levelStart L first₀ : Word w)
local notation "H" => levelStart L 0
local notation "W" => window B i

theorem group_oai (old new : Fin (L).levels) (hOld : first₀+i.val=old.val) (hNew : old.val+1=new.val)
    (m : Memory w) (sub : Substep v L old new (by change 6 ≤ 54; decide) m)
    (T : IncidenceDirectory w)
    (r : GreedyArena.Run X T (tableBase L old (0 : Fin 6)) (finalMemory v L old new m))
    (heads : ∀ c : Fin 6, m (incidenceHead L old c)=T.column c)
    (scratch : m (tableHead L old (0 : Fin 6))=(tableBase L old (0 : Fin 6) : Word w))
    (low : ∀ c, H ≤ (T.column c).val)
    (fit : endAddress L < 2^w)
    (rows : m (pt).rows.val=(directoryRows L : Word w)) (pitch : m ((pt).directory-1).val=(levelWords L : Word w))
    (ht : t < blocks) (cap : ℕ) (hc : clock B i ≤ cap) :
    ∃ ps : List (SourceOnline.Packet script₀ w),
      SourceOnline.Group script₀ L base cap ((script₀).initial.length+t*(script₀).block.length+(BlockIndex.earlier B i).length)
        (directoryRows L) m ps ∧ ps.map (fun p => p.stage.phase)=(W).indices ∧
      ps.flatMap SourceWalk.Packet.reports=reports v L old new m++r.reports ∧
      SourceOnline.post m ps=r.post := by
  let origin := tableBase L old (0 : Fin 6)
  let D := Window.operandRegion script₀ L base
  have hH : H < 2^w := (levelStart_mono L (Nat.zero_le (L).levels)).trans_lt fit
  have cells := Window.lowCells (A:=script₀) L base (BlockProgram.layout_arity B ..).symm rfl hH
  have atOld : H ≤ levelStart L old := levelStart_mono L (Nat.zero_le _)
  have entry : LevelFields.Entry L first₀ pub st m := ⟨rfl,pitch⟩
  have head : BlockHeaderPlan.firstHeader.eval pub st m=header w L 0 :=
    BlockHeaderPlan.firstHeader_eval L base m st (Fin.ofNat_val_eq_self base).symm rows
  have headersRun := header_walk B f hf i X sel tape base positions blocks t old new hOld (by omega) m sub fit entry head
    (cells.2.trans_le atOld) (cells.1.trans_le atOld) (fuelBound B i) (Nat.le_max_left ..)
  have geom := ShrinkGreedyHeaderValues.post_header B i X f hf sel tape base positions blocks T first₀ old new
    hOld.symm hNew.symm m sub fit pub st entry (cells.2.trans_le atOld) heads scratch
  have initial := geom.reads_at B (fun _ _ => rfl)
  have lo := levelStart_mono L (Nat.zero_le (first₀+i.val))
  have lowSupp := operand_support B i X geom.raw geom.entry (· < origin) geom.pitchBelow
    (fun j hj => by have hi := geom.fieldsBelow; change _ < tableBase L old (0 : Fin 6); omega)
  have supp := operand_support B i X geom.raw geom.entry D (.inr (.inl rfl))
    (fun j _ => Or.inr (Or.inr (lo.trans (Nat.le_add_right ..))))
  have floor : H ≤ origin := by have h := geom.fieldsBelow; exact lo.trans ((Nat.le_add_right ..).trans h.le)
  have access := GreedyVisit.packet_access r H low
  have tailRun := GreedyVisit.packet_walk r L (BlockProgram.geometry B) i.val (BlockProgram.arena B i.val 0)
    pub st D initial lowSupp supp floor (fun j a x he => ((access j).1 a x he).1)
    (fun j a x he => ((access j).2 a x he).1) (fuelBound B i) (Nat.le_max_right ..)
  have totalRun : SourceWalk (Window.Raw (A:=script₀) L base t (fuelBound B i)) (visits B i) m
      (reports v L old new m++r.reports) := by
    apply headersRun.append
    rw [reports_after]; exact tailRun
  have live (j : Fin (visits B i).length) : Window.ordinal (A:=script₀) t ((W).index j) < directoryRows L := by
    rw [(W).ordinal_index,BlockProgram.directory_rows,(script₀).calendar_total]
    have hj := ((W).position j).isLt
    have hmul := Nat.mul_le_mul_right (script₀).block.length ht
    rw [Nat.succ_mul] at hmul
    omega
  let rowTime (j : Fin (script₀).size) := ((script₀).plan.recipes j).2.code.length+1+2*Schedule.Online.N (script₀).size (script₀).size+5
  let dataTime (j : Fin (script₀).size) := fuelBound B i+3+4*(((script₀).catalog j).params+1)+2*Schedule.Online.N (script₀).size (script₀).size+5
  have time (j : Fin (script₀).size) (hj : j ∈ (W).indices) : rowTime j + dataTime j ≤ clock B i := by
    apply List.single_le_sum (fun _ _ => Nat.zero_le _)
    exact List.mem_map.mpr ⟨j,hj,rfl⟩
  obtain ⟨ps,group_oai,phases,logs⟩ := (W).group L base t (BlockProgram.layout_arity B ..).symm rfl hH cap
    (fuelBound B i) m _ totalRun rows pitch live (fun j hj => (Nat.le_add_right ..).trans ((time j hj).trans hc))
    (fun j hj => (Nat.le_add_left ..).trans ((time j hj).trans hc))
  refine ⟨ps,group_oai,phases,logs,?_⟩
  rw [SourceOnline.post,logs,SourceWalk.after_append,reports_after]
  exact r.post_reports

end CompressorRecords.ShrinkHeaderGreedyPackets

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.group_oai.{u_1, u_2} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.group_oai.{u_1, u_2}
