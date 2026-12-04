-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.header_walk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:28:59.088339+00:00
-- url     : https://prove2.me/submissions/ba2ec432-3bdd-4a8a-b147-a74e8da9080e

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
import Definitions.hex_65.hex_79.Def_OAIQ684E031
import Definitions.hex_bb.hex_ed.Def_OAIQ684E010
import Definitions.hex_12.hex_2a.Def_OAIQ684E011
import Definitions.hex_81.hex_88.Def_OAIQ684E012

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPhaseRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling current-level formulas to native row planners

Expressions can read the level pointer, the five controller ports, and memory
at computed addresses. The compiler allocates disjoint output registers and
reuses a bounded scratch interval between formulas. Natural literals are
synthesized from their binary digits using word additions. Every read finishes
before the row writer installs its first field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe
open scoped Fin.CommRing

variable {w r g : ℕ}

private theorem readCount_append (a b : List (Assign r 5)) : readCount (a++b) = readCount a + readCount b := by
  simp [readCount]

private theorem digits_reads (dst one : Fin r) (n : ℕ) : readCount (digits dst one n) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [digits]
    by_cases hn : n = 0
    · simp [hn,readCount,RHS.reads]
    · have h := ih (n/2) (by omega)
      by_cases hb : n%2 = 0 <;> simp only [hn,hb,↓reduceIte,readCount_append,h] <;> rfl

theorem Expr.compile_reads (e : Expr) (slot : ℕ → Fin r) (start : ℕ) :
    ((e.compile slot start).map fun a ↦ a.rhs.reads).sum = e.loads := by
  change readCount _ = _
  induction e generalizing start with
  | lit n => rw [Expr.compile,readCount_append,digits_reads]; rfl
  | state | publicWord _ => rfl
  | load a ih => rw [Expr.compile,readCount_append,ih]; rfl
  | binary op a b ha hb => rw [Expr.compile,readCount_append,readCount_append,ha,hb]; rfl

end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFormulaRow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native publication of a consecutive row of computed descriptor fields

The finite program evaluates the destination and all field expressions against
entry memory before performing any store. The program works at every word width
and its instruction and probe counts depend only on the expressions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseRecipe

open BurstRAM BurstRAM.PrivateRAM RowRecipe
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.emit)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.out)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.formulas)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (emit_list)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (run)

namespace FormulaRow

variable {g w : ℕ} (R : FormulaRow g)

private theorem eval_param (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) (j : Fin (g+4)) :
    R.recipe.values pub s m (Phase.out R.carrier (paramIndex j)) =
      Expr.eval pub s m (Fin.cons (α := fun _ ↦ Expr) R.dest R.fields j) := by
  change run pub s m (((List.finRange (g+4)).map paramIndex).flatMap (Phase.emit R.carrier)) _ _ = _
  rw [emit_list]
  have h : paramIndex j ∈ (List.finRange (g+4)).map paramIndex :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  rw [ite_eq_left h]
  simp only [paramIndex, Phase.formulas, Fin.cons_succ, carrier]

theorem recipe_address (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) :
    R.recipe.address pub s m = R.dest.eval pub s m := by
  exact R.eval_param pub s m 0

theorem recipe_words (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) :
    R.recipe.words pub s m = List.ofFn (fun j ↦ (R.fields j).eval pub s m) := by
  rw [Recipe.words, Recipe.fields]
  simp only [List.map_cons, List.map_ofFn]
  conv_rhs => rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
  change R.recipe.values pub s m (Phase.out R.carrier (paramIndex (0 : Fin (g+3)).succ)) ::
    R.recipe.values pub s m (Phase.out R.carrier (paramIndex (0 : Fin (g+2)).succ.succ)) ::
    R.recipe.values pub s m (Phase.out R.carrier (paramIndex (0 : Fin (g+1)).succ.succ.succ)) ::
    List.ofFn (fun j : Fin g ↦ R.recipe.values pub s m
      (Phase.out R.carrier (paramIndex j.succ.succ.succ.succ))) = _
  simp only [eval_param, Fin.cons_succ]

end FormulaRow

end CompressorRecords.PhaseRecipe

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
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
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

private theorem span (L : Layout) (i : ℕ) :
    levelStart L i + L.shape.scalarFields ≤ levelStart L (i+1) := by
  change levelsBase L + i*levelWords L + L.shape.scalarFields ≤ levelsBase L + (i+1)*levelWords L
  have h : L.shape.scalarFields ≤ levelWords L := by unfold levelWords levelHeaderWords; omega
  rw [Nat.succ_mul]; omega

private theorem fit_fields (L : Layout) (i : Fin L.levels) (fit : endAddress L < 2^w) :
    levelStart L i + L.shape.scalarFields < 2^w := (span L i).trans_lt (level_room L fit i)

private theorem header_val (L : Layout) (i : Fin L.levels) (fit : endAddress L < 2^w) :
    (header w L i).val = levelStart L i := Nat.mod_eq_of_lt (by have := fit_fields L i fit; omega)

variable (v : SelectedLevel B f hf)

private theorem raw_formula (row : FormulaRow 3) (src dest : Expr) (pub : Fin 5 → Word w)
    (state : Word w) (m : Memory w) (fuel : ℕ) :
    let M := (row.recipe.table.instantiate w (scalarPorts (dest.eval pub state m))).program
    rawCall (BlockHeaderPlan.formula row src dest) pub state m fuel =
      execute M fuel (M.start (src.eval pub state m)) m [] := by
  have bank : (fun j : Fin 5 ↦ ((BlockHeaderPlan.formula row src dest).params j).eval pub state m) =
      scalarPorts (dest.eval pub state m) := by
    funext j; fin_cases j <;> rfl
  exact congrArg (fun data : Fin 5 → Word w ↦
    let M := (row.recipe.table.instantiate w data).program
    execute M fuel (M.start (src.eval pub state m)) m []) bank

private theorem raw_heads (F : Shape) (dst : Expr) (pub : Fin 5 → Word w)
    (state : Word w) (m : Memory w) (fuel : ℕ) :
    let bank := headPorts (dst.eval pub state m) (BlockHeaderPlan.firstHeader.eval pub state m)
    let M := ((DescriptorHeads.publisher F).recipe.table.instantiate w bank).program
    rawCall (BlockHeaderPlan.heads F dst) pub state m fuel = execute M fuel (M.start 0) m [] := by
  have bank : (fun j : Fin 5 ↦ ((BlockHeaderPlan.heads F dst).params j).eval pub state m) =
      headPorts (dst.eval pub state m) (BlockHeaderPlan.firstHeader.eval pub state m) := by
    funext j; fin_cases j <;> rfl
  exact congrArg (fun data : Fin 5 → Word w ↦
    let M := ((DescriptorHeads.publisher F).recipe.table.instantiate w data).program
    execute M fuel (M.start 0) m []) bank

private theorem firstHeader_keep (pub : Fin 5 → Word w) (state : Word w) (m out : Memory w)
    (h : out (pub 3).val = m (pub 3).val) :
    BlockHeaderPlan.firstHeader.eval pub state out = BlockHeaderPlan.firstHeader.eval pub state m := by
  simp only [BlockHeaderPlan.firstHeader,Expr.add,Expr.sub,Expr.mul,Expr.eval,h]

/-- The three native executions use exactly the public operands and cursors of
the compiled block plan. The two directory control cells lie before the level
headers and survive the preceding raw visits. -/
theorem Substep.visits {L : Layout} {i j : Fin L.levels} {six : 6 ≤ L.shape.scalarFields} {m : Memory w}
    (run : Substep v L i j six m) (first step : ℕ) (old : first+step = i.val) (new : first+(step+1) = j.val)
    (pub : Fin 5 → Word w) (state : Word w) (entry : Entry L first pub state m)
    (hFirst : BlockHeaderPlan.firstHeader.eval pub state m = header w L 0)
    (pitch : (pub 1-1).val < levelStart L i) (count : (pub 3).val < levelStart L i) :
    let ls := BlockHeaderPlan.substep L.shape step (Scalars.ofOrigin v.origin)
    let src := header w L i
    let dst := header w L j
    let m₁ := inputMemory v L i m
    let m₂ := outputMemory v L i j m
    rawCall (ls[0]'(by simp [ls])) pub state m ((inputRow v).recipe.code.length+1) =
        some (scalarReport (inputRow v) src src m) ∧
      rawCall (ls[1]'(by simp [ls])) pub state m₁ ((outputRow v).recipe.code.length+1) =
        some (scalarReport (outputRow v) src dst m₁) ∧
      rawCall (ls[2]'(by simp [ls])) pub state m₂ ((DescriptorHeads.publisher L.shape).recipe.code.length+1) =
        some (headReport L j m₂) := by
  let m₁ := inputMemory v L i m
  let m₂ := outputMemory v L i j m
  have before := levelStart_mono L (show i.val ≤ j.val by omega)
  have eq₁ (x : ℕ) (hx : x < levelStart L i) : m₁ x = m x := run.relabel.2.2.2.2.1 x (.inl hx)
  have eq₂ (x : ℕ) (hx : x < levelStart L i) : m₂ x = m x :=
    (run.advance.2.2.2.2.1 x (.inl (by omega))).trans (eq₁ _ hx)
  have e₁ : Entry L first pub state m₁ := ⟨entry.pointer,(eq₁ _ pitch).trans entry.pitch⟩
  have e₂ : Entry L first pub state m₂ := ⟨entry.pointer,(eq₂ _ pitch).trans entry.pitch⟩
  have oldAt {mem : Memory w} (e : Entry L first pub state mem) :
      (atLevel step).eval pub state mem = header w L i := old ▸ eval_atLevel e step
  have newAt {mem : Memory w} (e : Entry L first pub state mem) :
      (atLevel (step+1)).eval pub state mem = header w L j := new ▸ eval_atLevel e (step+1)
  refine ⟨?_,?_,?_⟩
  · change rawCall (BlockHeaderPlan.formula (inputRow v) (atLevel step) (atLevel step)) _ _ _ _ = _
    rw [raw_formula,oldAt entry]; exact run.relabel.1
  · change rawCall (BlockHeaderPlan.formula (outputRow v) (atLevel step) (atLevel (step+1))) pub state m₁ _ = _
    rw [raw_formula,newAt e₁,oldAt e₁]; exact run.advance.1
  · change rawCall (BlockHeaderPlan.heads L.shape (atLevel (step+1))) pub state m₂ _ = _
    rw [raw_heads,newAt e₂,firstHeader_keep pub state m m₂ (eq₂ _ count),hFirst]
    exact run.heads.execute

end CompressorRecords.BlockHeaderRun

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFormulaFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses accessed by a compiled formula row

A load first evaluates its address in entry memory. The compiler's scratch
register then contains exactly that address when the read executes. After
the destination and field expressions finish, the row writer stores one
word at each consecutive machine address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (run)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (compile_value)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.formulas)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.scratch)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.slot)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.emit)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (room)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (slot_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (storeLog)
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (eval_cost)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (FormulaRow.carrier)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (FormulaRow.paramIndex)

variable {w r k g : ℕ}

private theorem log_append (pub : Fin k → Word w) (s : Word w) (m : Memory w)
    (as bs : List (Assign r k)) (rs : Regs w r) :
    (evaluate pub s m (as++bs) rs).1 =
      (evaluate pub s m as rs).1 ++ (evaluate pub s m bs (evaluate pub s m as rs).2).1 := by
  induction as generalizing rs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,evaluate,ih]

private theorem reads_append {data : ℕ → Prop} {es fs : List (Event w)}
    (h : Reads data es) (h' : Reads data fs) : Reads data (es++fs) :=
  fun a v ha => (List.mem_append.mp ha).elim (h a v) (h' a v)

private theorem compile_safe (data : ℕ → Prop) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (e : Expr) (h : e.ReadsFrom data pub s m) (slot : ℕ → Fin r) (cap start : ℕ)
    (enough : start+e.slots ≤ cap) (inj : ∀ i < cap, ∀ j < cap, slot i = slot j → i = j)
    (rs : Regs w r) : Reads data (evaluate pub s m (e.compile slot start) rs).1 := by
  induction e generalizing start rs with
  | lit n =>
    apply (FlowFootprint.bounds_of_noProbes data data _).1
    rw [(eval_cost ..).2, Expr.compile_reads]; rfl
  | state | publicWord _ =>
    simp [Expr.compile,evaluate,RHS.event,Reads]
  | load a ih =>
    rw [Expr.compile,log_append]
    apply reads_append (ih h.1 start enough rs)
    intro addr v ha
    have atSlot := compile_value pub s m a slot cap start rs enough inj
    simp only [evaluate,RHS.event,List.mem_singleton,Event.read.injEq] at ha
    change addr = run pub s m (a.compile slot start) rs (slot start) ∧ _ at ha
    rw [ha.1,atSlot]
    exact h.2
  | binary op a b ha hb =>
    have bounds : start+max a.slots (1+b.slots) ≤ cap := enough
    rw [Expr.compile,log_append,log_append]
    apply reads_append (reads_append (ha h.1 start (by omega) rs) (hb h.2 (start+1) (by omega) _))
    simp [evaluate,RHS.event,Reads]

private theorem emitted_safe (data : ℕ → Prop) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (P : Phase g) (js : List (Fin (g+4))) (ok : ∀ j ∈ js, (Phase.formulas P j).ReadsFrom data pub s m)
    (rs : Regs w P.registerCount) :
    Reads data (evaluate pub s m (js.flatMap (Phase.emit P)) rs).1 := by
  induction js generalizing rs with
  | nil => simp [evaluate,Reads]
  | cons j js ih =>
    rw [List.flatMap_cons,log_append]
    apply reads_append _ (ih (fun i hi => ok i (List.mem_cons_of_mem _ hi)) _)
    rw [Phase.emit,log_append]
    refine reads_append ?_ ?_
    · apply compile_safe data pub s m _ (ok j (List.mem_cons_self)) (Phase.slot P) (Phase.scratch P) 0
        (by simpa only [Nat.zero_add] using room P j)
      intro i hi j hj he
      have eqn := congrArg Fin.val he
      rw [slot_val P hi,slot_val P hj] at eqn
      omega
    · simp [evaluate,RHS.event,Reads]

private theorem store_no_reads (data : ℕ → Prop) (dest : Word w) (vs : List (Word w)) :
    Reads data (storeLog dest vs) := by
  induction vs generalizing dest with
  | nil => simp [storeLog,Reads]
  | cons v vs ih =>
    intro a x hx
    apply ih (dest+1) a x
    simpa [storeLog] using hx

private theorem eval_no_writes (data : ℕ → Prop) (pub : Fin k → Word w) (s : Word w) (m : Memory w)
    (ls : List (Assign r k)) (rs : Regs w r) : Writes data (evaluate pub s m ls rs).1 := by
  induction ls generalizing rs with
  | nil => simp [evaluate,Writes]
  | cons a ls ih =>
    intro addr v hv
    obtain ⟨dst,rhs⟩ := a
    apply ih (Function.update rs dst (rhs.value pub s m rs)) addr v
    cases rhs <;> simpa [evaluate,RHS.event] using hv

private theorem store_writes (data : ℕ → Prop) (dest : Word w) (vs : List (Word w))
    (cells : ∀ i : Fin vs.length, data (dest+(i.val : Word w)).val) : Writes data (storeLog dest vs) := by
  induction vs generalizing dest with
  | nil => simp [storeLog,Writes]
  | cons v vs ih =>
    intro a x hx
    simp only [storeLog,List.mem_cons,Event.write.injEq,reduceCtorEq,false_or] at hx
    rcases hx with ⟨rfl,rfl⟩ | hx
    · simpa only [Fin.val_zero,Nat.cast_zero,add_zero] using cells 0
    · apply ih (dest+1) _ a x hx
      intro i
      simpa only [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1 : Word w)] using cells i.succ

namespace FormulaRow

variable (R : FormulaRow g) (data : ℕ → Prop) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)

/-- Every external read of the actual formula-row report is justified by
a load in the destination expression or in one of the field expressions. -/
theorem report_reads (dest : R.dest.ReadsFrom data pub s m)
    (fields : ∀ i, (R.fields i).ReadsFrom data pub s m) :
    Reads data (R.recipe.report pub s m).events := by
  have safe : Reads data (evaluate pub s m R.recipe.lines (fun _ => 0)).1 := by
    apply emitted_safe data pub s m (FormulaRow.carrier R)
    intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    simp only [FormulaRow.carrier,Phase.formulas,FormulaRow.paramIndex,Fin.cons_succ]
    cases i using Fin.cases with
    | zero => exact dest
    | succ i => exact fields i
  intro a v h
  simp only [Recipe.report,List.mem_append,List.mem_cons,List.not_mem_nil,reduceCtorEq,
    or_false] at h
  exact h.elim (safe a v) (store_no_reads data _ _ a v)

/-- Stores use machine-word addition, even when a row wraps at the end of
the address space. -/
theorem report_writes (cells : ∀ i : Fin (g+3), data (R.dest.eval pub s m + (i.val : Word w)).val) :
    Writes data (R.recipe.report pub s m).events := by
  have safe : Writes data (storeLog (R.recipe.address pub s m) (R.recipe.words pub s m)) := by
    rw [recipe_address,recipe_words]
    apply store_writes
    intro i
    exact cells ⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩
  intro a v h
  simp only [Recipe.report,List.mem_append,List.mem_cons,List.not_mem_nil,reduceCtorEq,
    or_false] at h
  exact h.elim (eval_no_writes data pub s m _ _ a v) (safe a v)

end FormulaRow
end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Read and write addresses of the compressor's header visits

All reads of the initial scalar publisher come from the immutable cursor
bank in level zero. The relabel and successor workers read the old header.
The head publisher reads the new level's dimensions and level zero's
capacity. Their report logs can therefore be replayed on memories agreeing
from the first level header onwards.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockHeaderFootprint

open BurstRAM Compression PhaseRecipe DescriptorSpace BlockHeaderRun SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.Scalars (fields)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.Scalars (nextVertices)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorHeads (loadAt)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorHeads (rowCount)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorHeads (capacity)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorHeads (firstColumn)

variable {w a b c : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
  {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

private theorem room (L : Layout) (i : Fin L.levels) (fit : endAddress L < 2^w) :
    levelStart L i+levelHeaderWords L < 2^w := by
  have h := level_room L fit i
  have eqn : levelStart L (i.val+1) = levelStart L i + levelWords L := by
    simp [levelStart,Nat.succ_mul,Nat.add_assoc]
  rw [eqn] at h
  unfold levelWords at h
  omega

private theorem data_cell (L : Layout) (i : Fin L.levels) (fit : endAddress L < 2^w)
    {j : ℕ} (hj : j < levelHeaderWords L) : Data L (header w L i + (j : Word w)).val := by
  have h := room L i fit
  change levelStart L 0 ≤ (((levelStart L i : ℕ) : Word w)+(j : Word w)).val
  rw [← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  exact (levelStart_mono L (Nat.zero_le i.val)).trans (Nat.le_add_right ..)

private theorem header_from (L : Layout) (base : Word w) (pub : Fin 5 → Word w) (m : Memory w)
    (j : ℕ) (h : Data L (base+(j : Word w)).val) : (Expr.header j).ReadsFrom (Data L) pub base m :=
  ⟨⟨trivial,trivial⟩,h⟩

private theorem fields_from (p : Scalars.Pass a b) (x y z : Expr) (data : ℕ → Prop)
    (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (hx : x.ReadsFrom data pub s m) (hy : y.ReadsFrom data pub s m) (hz : z.ReadsFrom data pub s m)
    (j : Fin 6) : (fields p x y z j).ReadsFrom data pub s m := by
  fin_cases j <;> simp [fields,Expr.div,Expr.ReadsFrom,hx,hy,hz]

private theorem scalar_writes (L : Layout) (i : Fin L.levels) (fit : endAddress L < 2^w)
    (six : 6 ≤ L.shape.scalarFields) (src : Word w) (m : Memory w) (row : FormulaRow 3)
    (dest : row.dest = .publicWord 0) :
    Writes (Data L) (scalarReport row src (header w L i) m).events := by
  apply row.report_writes
  intro j
  rw [dest]
  change Data L (header w L i+(j.val : Word w)).val
  exact data_cell L i fit (by have := j.isLt; unfold levelHeaderWords; omega)

theorem advance_scalar (L : Layout) (i j : Fin L.levels) (six : 6 ≤ L.shape.scalarFields)
    (fit : endAddress L < 2^w) (p : Scalars.Pass a b) (q : Scalars.Pass b c) (m : Memory w) :
    let es := (scalarReport (Scalars.advanceRow p q) (header w L i) (header w L j) m).events
    Reads (Data L) es ∧ Writes (Data L) es := by
  let pub := scalarPorts (header w L j)
  let src := header w L i
  have load (x : ℕ) (hx : x < 6) : (Expr.header x).ReadsFrom (Data L) pub src m :=
    header_from L src pub m x (data_cell L i fit (by unfold levelHeaderWords; omega))
  have count : (nextVertices p).ReadsFrom (Data L) pub src m := by
    cases p with
    | shrink => exact ⟨load 0 (by decide),trivial⟩
    | refresh => exact ⟨load 0 (by decide),load 1 (by decide)⟩
    | terminal => exact load 0 (by decide)
  constructor
  · apply (Scalars.advanceRow p q).report_reads
    · trivial
    · exact fields_from q _ _ _ _ pub src m count (load 4 (by decide)) (load 3 (by decide))
  · exact scalar_writes L j fit six src m _ rfl

theorem heads (L : Layout) (i : Fin L.levels) (six : 6 ≤ L.shape.scalarFields) (fit : endAddress L < 2^w)
    (m : Memory w) : Reads (Data L) (headReport L i m).events ∧ Writes (Data L) (headReport L i m).events := by
  let z : Fin L.levels := ⟨0, by have := i.isLt; omega⟩
  let pub := headPorts (header w L i) (header w L 0)
  have old (j : ℕ) (hj : j < 3) : (loadAt 0 j).ReadsFrom (Data L) pub 0 m :=
    ⟨⟨trivial,trivial⟩,data_cell L i fit (by unfold levelHeaderWords; omega)⟩
  have first (j : ℕ) (hj : j < 3) : (loadAt 1 j).ReadsFrom (Data L) pub 0 m :=
    ⟨⟨trivial,trivial⟩,data_cell L z fit (by unfold levelHeaderWords; omega)⟩
  have nr : rowCount.ReadsFrom (Data L) pub 0 m := ⟨⟨old 0 (by decide),old 2 (by decide)⟩,old 1 (by decide)⟩
  have nc : (capacity L.shape).ReadsFrom (Data L) pub 0 m := ⟨⟨first 0 (by decide),first 2 (by decide)⟩,trivial⟩
  have col : (firstColumn L.shape).ReadsFrom (Data L) pub 0 m := ⟨trivial,trivial⟩
  constructor
  · apply (DescriptorHeads.publisher L.shape).report_reads
    · exact ⟨trivial,trivial⟩
    · intro j
      change (if j.val < 6 then _ else _ : Expr).ReadsFrom (Data L) pub 0 m
      by_cases hj : j.val < 6
      · rw [ite_eq_left hj]; exact ⟨col,⟨trivial,nr⟩⟩
      · rw [ite_eq_right hj]; exact ⟨⟨col,⟨trivial,nc⟩⟩,⟨trivial,⟨nc,trivial⟩⟩⟩
  · apply (DescriptorHeads.publisher L.shape).report_writes
    intro j
    change Data L (header w L i+(L.shape.scalarFields : Word w)+(j.val : Word w)).val
    rw [show header w L i+(L.shape.scalarFields : Word w)+(j.val : Word w) =
      header w L i+((L.shape.scalarFields+j.val : ℕ) : Word w) by simp [add_assoc]]
    exact data_cell L i fit (by unfold levelHeaderWords; have := j.isLt; omega)

end CompressorRecords.BlockHeaderFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderPacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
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

theorem singleton {L : Layout} {v : BlockPlanner.Visit} {pub : Fin 5 → Word w} {s : Word w}
    {m : Memory w} {r : Report w} {fuel : ℕ} (positive : 0 < fuel)
    (run : rawCall v pub s m fuel = some r)
    (step : v.initial.eval pub s m < v.stop.eval pub s m)
    (ret : r.result = some (v.stop.eval pub s m))
    (rd : Reads (levelStart L 0 ≤ ·) r.events) (wr : Writes (levelStart L 0 ≤ ·) r.events) :
    Run L pub s v m [r] fuel [[]] := by
  refine ⟨positive,?_,.next step ret (.done le_rfl),?_,?_⟩
  · dsimp only
    rw [runSegment]
    change (match rawCall v pub s m fuel with
      | none => none
      | some rep => (some ([] : List (Report w))).map (rep :: ·)) = _
    rw [run]; rfl
  · simpa only [eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil] using rd
  · simpa only [eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil] using wr

private theorem succ_active (src : Word w) (fit : src.val+1 < 2^w) : src < src+1 := by
  have hi : 1 < 2^w := by omega
  apply Fin.lt_def.mpr
  change src.val < (src.val + (1 % 2^w)) % 2^w
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt fit]
  omega

theorem formula (L : Layout) (row : FormulaRow 3) (source dest : PhaseRecipe.Expr)
    (pub : Fin 5 → Word w) (s src dst : Word w) (m : Memory w)
    (he : source.eval pub s m = src) (fit : src.val+1 < 2^w)
    (run : rawCall (BlockHeaderPlan.formula row source dest) pub s m (row.recipe.code.length+1) =
      some (scalarReport row src dst m))
    (read : Reads (levelStart L 0 ≤ ·) (scalarReport row src dst m).events)
    (write : Writes (levelStart L 0 ≤ ·) (scalarReport row src dst m).events) :
    Run L pub s (BlockHeaderPlan.formula row source dest) m [scalarReport row src dst m]
      (row.recipe.code.length+1) [[]] := by
  apply singleton (Nat.succ_pos _) run _ _ read write
  · change source.eval pub s m < source.eval pub s m + ((1 : ℕ) : Word w)
    rw [he,Nat.cast_one]; exact succ_active src fit
  · change some (src+1) = some (source.eval pub s m + ((1 : ℕ) : Word w))
    rw [he,Nat.cast_one]

theorem heads {L : Layout} {i : Fin L.levels} (six : 6 ≤ L.shape.scalarFields) (fit : endAddress L < 2^w)
    (dest : PhaseRecipe.Expr) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (run : rawCall (BlockHeaderPlan.heads L.shape dest) pub s m ((DescriptorHeads.publisher L.shape).recipe.code.length+1)
      = some (headReport L i m)) :
    Run L pub s (BlockHeaderPlan.heads L.shape dest) m [headReport L i m]
      ((DescriptorHeads.publisher L.shape).recipe.code.length+1) [[]] := by
  obtain ⟨rd,wr⟩ := BlockHeaderFootprint.heads L i six fit m
  have headRoom := DescriptorSpace.level_room L fit i
  have two : 1 < 2^w := by
    unfold levelStart levelsBase directoryBase plannerTag frameBase at headRoom
    omega
  apply singleton (Nat.succ_pos _) run _ _ rd wr
  · change 0 % 2^w < 1 % 2^w
    rw [Nat.zero_mod,Nat.mod_eq_of_lt two]; decide
  · change some ((0 : Word w)+1) = some ((1 : ℕ) : Word w)
    simp

open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (fit_fields)
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (header_val)

open Compression LevelFields

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates} {R : Type*}
  [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

theorem substep (v : SelectedLevel B f hf) {L : Layout} {i j : Fin L.levels} {six : 6 ≤ L.shape.scalarFields}
    {m : Memory w} (run : Substep v L i j six m) (fit : endAddress L < 2^w)
    (first step : ℕ) (old : first+step = i.val) (new : first+(step+1) = j.val)
    (pub : Fin 5 → Word w) (s : Word w) (entry : Entry L first pub s m)
    (head : BlockHeaderPlan.firstHeader.eval pub s m = header w L 0)
    (pitch : (pub 1-1).val < levelStart L i) (count : (pub 3).val < levelStart L i) :
    let ls := BlockHeaderPlan.substep L.shape step (Scalars.ofOrigin v.origin)
    let src := header w L i
    let dst := header w L j
    let mid := inputMemory v L i m
    let next := outputMemory v L i j m
    Run L pub s (ls[0]'(by simp [ls])) m [scalarReport (inputRow v) src src m] ((inputRow v).recipe.code.length+1) [[]] ∧
      Run L pub s (ls[1]'(by simp [ls])) mid [scalarReport (outputRow v) src dst mid] ((outputRow v).recipe.code.length+1) [[]] ∧
      Run L pub s (ls[2]'(by simp [ls])) next [headReport L j next] ((DescriptorHeads.publisher L.shape).recipe.code.length+1) [[]] := by
  obtain ⟨r₁,r₂,r₃⟩ := run.visits v first step old new pub s entry head pitch count
  let mid := inputMemory v L i m
  have e₁ : Entry L first pub s mid :=
    ⟨entry.pointer,(run.relabel.2.2.2.2.1 _ (.inl pitch)).trans entry.pitch⟩
  have src : ∀ {mem : Memory w}, Entry L first pub s mem → (atLevel step).eval pub s mem = header w L i :=
    fun e ↦ old ▸ eval_atLevel e step
  have room : (header w L i).val+1 < 2^w := by
    rw [header_val L i fit]
    have := fit_fields L i fit
    omega
  obtain ⟨rd₁,wr₁⟩ := BlockHeaderFootprint.advance_scalar L i i six fit (.terminal v.inputExponent)
    (Scalars.ofOrigin v.origin) m
  obtain ⟨rd₂,wr₂⟩ := BlockHeaderFootprint.advance_scalar L i j six fit (Scalars.ofOrigin v.origin)
    (.terminal v.outputExponent) mid
  exact ⟨formula L _ _ _ pub s _ _ m (src entry) room r₁ rd₁ wr₁,
    formula L _ _ _ pub s _ _ mid (src e₁) room r₂ rd₂ wr₂,heads (i := j) six fit _ pub s _ r₃⟩

end CompressorRecords.HeaderPacket

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorHeaderOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Planner reads for the initial and substep header visits

The first-header formula reads the row count. Level offsets read the pitch.
Only the cursor planner loads additional words, namely its six scalar inputs
in the permanent first-level frame. These facts apply to each reference
memory at which the corresponding visit is prepared.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.HeaderOperands

open BurstRAM PhaseRecipe BlockPlanner BlockHeaderRun DescriptorSpace
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (fit_fields)

variable {w : ℕ} (D : ℕ → Prop) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)

private theorem first (rows : D (pub 3).val) : BlockHeaderPlan.firstHeader.ReadsFrom D pub s m :=
  ⟨trivial,⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial,rows⟩⟩

private theorem atLevel (pitch : D (pub 1-1).val) (i : ℕ) : (LevelFields.atLevel i).ReadsFrom D pub s m :=
  ⟨trivial,trivial,⟨trivial,trivial⟩,pitch⟩

private theorem formula {g : ℕ} (r : FormulaRow g) (src dest : Expr) (hs : src.ReadsFrom D pub s m)
    (hd : dest.ReadsFrom D pub s m) : Supported D pub s m (BlockHeaderPlan.formula r src dest) := by
  refine ⟨hs,⟨hs,trivial⟩,?_⟩
  intro i
  fin_cases i <;> first | exact hd | trivial

private theorem heads (F : Shape) (dest : Expr) (hd : dest.ReadsFrom D pub s m)
    (rows : D (pub 3).val) : Supported D pub s m (BlockHeaderPlan.heads F dest) := by
  refine ⟨trivial,trivial,?_⟩
  intro i
  fin_cases i <;> first | exact hd | exact first D pub s m rows | trivial

/-- At any substep the two scalar publishers need only the runtime pitch.
The pointer publisher also reads the row count to locate the first level. -/
theorem substep (F : Shape) {a b : ℕ} (step : ℕ) (p : Scalars.Pass a b) (rows : D (pub 3).val)
    (pitch : D (pub 1-1).val) (v : Visit) (hv : v ∈ BlockHeaderPlan.substep F step p) :
    Supported D pub s m v := by
  rcases List.mem_cons.mp hv with rfl|hv
  · exact formula D pub s m _ _ _ (atLevel D pub s m pitch step) (atLevel D pub s m pitch step)
  rcases List.mem_cons.mp hv with rfl|hv
  · exact formula D pub s m _ _ _ (atLevel D pub s m pitch step) (atLevel D pub s m pitch (step+1))
  obtain rfl := List.mem_singleton.mp hv
  exact heads D pub s m _ _ (atLevel D pub s m pitch (step+1)) rows

end CompressorRecords.HeaderOperands

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkHeaderVisitWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Three chronological header packets for an actual shrinking level -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkHeaderGreedyPackets

open BurstRAM Compression BlockPlanner DescriptorSpace BlockHeaderRun
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
  (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps) {g : ℕ}
  (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
  (sel : SelectedScore.Selection B X) (tape : List Bool)
local notation "v" => PairSimulation.TraversalRows.shrinkLevel B f hf i X sel tape
local notation "script₀" => BlockProgram.script B
variable {w : ℕ} (base : Word w) (positions blocks t : ℕ)
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pub" => Schedule.Ports.data (Workspace.ports (Schedule.arity (BlockPlanner.Script.catalog script₀)) base)
local notation "st" => (levelStart L (BlockPlanner.Script.levelsPerBlock script₀*t) : Word w)

set_option maxHeartbeats 600000 in
theorem header_walk_oai (old new : Fin (L).levels) (hOld : (script₀).levelsPerBlock*t+i.val=old.val)
    (hNew : (script₀).levelsPerBlock*t+(i.val+1)=new.val) (m : Memory w)
    (run : Substep v L old new (by change 6 ≤ 54; decide) m) (fit : endAddress L < 2^w)
    (entry : LevelFields.Entry L ((script₀).levelsPerBlock*t) pub st m)
    (head : BlockHeaderPlan.firstHeader.eval pub st m=header w L 0)
    (pitch : (pub 1-1).val < levelStart L old) (count : (pub 3).val < levelStart L old)
    (bound : ℕ) (enough : headerClock B i ≤ bound) :
    SourceWalk (Window.Raw (A:=script₀) L base t bound) (headers B i) m (reports v L old new m) := by
  let mid := inputMemory v L old m
  let next := outputMemory v L old new m
  let r₀ := scalarReport (inputRow v) (header w L old) (header w L old) m
  let r₁ := scalarReport (outputRow v) (header w L old) (header w L new) mid
  let r₂ := headReport L new next
  let q := headers B i
  have qlen : q.length=3 := rfl
  have hq₀ : 0 < q.length := by omega
  have hq₁ : 1 < q.length := by omega
  have hq₂ : 2 < q.length := by omega
  obtain ⟨h₀,h₁,h₂⟩ := HeaderPacket.substep v run fit ((script₀).levelsPerBlock*t) i.val hOld hNew pub st entry head pitch count
  have support (mem : Memory w) (j : Fin q.length) :
      HeaderOperands.Supported (Window.operandRegion script₀ L base) pub st mem q[j.val] :=
    HeaderOperands.substep _ _ _ _ _ _ _ (.inl rfl) (.inr (.inl rfl)) _ (List.getElem_mem ..)
  have c₀ : (inputRow v).recipe.code.length+1 ≤ bound := by
    change (inputRow v).recipe.code.length+(outputRow v).recipe.code.length+
      (DescriptorHeads.publisher (L).shape).recipe.code.length+1 ≤ bound at enough
    omega
  have c₁ : (outputRow v).recipe.code.length+1 ≤ bound := by
    change (inputRow v).recipe.code.length+(outputRow v).recipe.code.length+
      (DescriptorHeads.publisher (L).shape).recipe.code.length+1 ≤ bound at enough
    omega
  have c₂ : (DescriptorHeads.publisher (L).shape).recipe.code.length+1 ≤ bound := by
    change (inputRow v).recipe.code.length+(outputRow v).recipe.code.length+
      (DescriptorHeads.publisher (L).shape).recipe.code.length+1 ≤ bound at enough
    omega
  change SourceWalk _ [q[0],q[1],q[2]] m ([r₀]++([r₁]++[r₂]))
  refine SourceWalk.next (rs:=[r₀]) ⟨_,_,c₀,h₀,support m ⟨0,hq₀⟩⟩ ?_
  simp only [eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  refine SourceWalk.next (rs:=[r₁]) ⟨_,_,c₁,h₁,support mid ⟨1,hq₁⟩⟩ ?_
  simp only [eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact SourceWalk.singleton ⟨_,_,c₂,h₂,support next ⟨2,hq₂⟩⟩

end CompressorRecords.ShrinkHeaderGreedyPackets

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.header_walk_oai.{u_1, u_2} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.header_walk_oai.{u_1, u_2}
