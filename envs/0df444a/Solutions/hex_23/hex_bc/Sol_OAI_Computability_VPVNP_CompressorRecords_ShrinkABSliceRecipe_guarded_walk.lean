-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe.guarded_walk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:32:02.591416+00:00
-- url     : https://prove2.me/submissions/6f45610c-d2f5-46fd-b783-067371927db0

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
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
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
import Definitions.hex_a1.hex_c9.Def_OAIQ684E016
import Theorems.hex_13.hex_96.Thm_OAI_Computability_VPVNP_CompressorRecords_SliceRAM_IndexedPair_visit_native

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded incidence lists in the descriptor scans

The third scan of Appendix E appends old-position and role identifiers to bounded lists at
their new owners. In the first scan the same operation records members of each wire bundle.
The arrays store the count and the contiguous identifier slots separately. The code below
executes one insertion in the burst RAM. Its three external probes and seven instructions
are independent of the payload width described by the identifier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Under the row address bounds, the post-state represents the old list followed by the
new identifier, in the order in which the outer scan visits its incidences. -/
theorem appendRecord_represents {mem : Memory w} {count row cap value : Word w}
    {xs : List (Word w)} (hrep : rowRepresents mem count row xs)
    (hcap : xs.length < cap.val) (hfit : row.val + cap.val ≤ 2 ^ w)
    (hdisjoint : count.val < row.val ∨ row.val + cap.val ≤ count.val) :
    rowRepresents
      (writeMemory (writeMemory mem (row + mem count.val) value)
        count (mem count.val + 1)) count row (xs ++ [value]) := by
  obtain ⟨hlen, hvals⟩ := hrep
  have hadd : (row + mem count.val).val = row.val + xs.length := by
    rw [Fin.val_add, hlen, Nat.mod_eq_of_lt (by omega)]
  have hplus : (mem count.val + 1).val = xs.length + 1 := by
    have hv := cap.isLt
    have h1 : 1 % (2^w) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, Fin.val_one' _, h1, hlen, Nat.mod_eq_of_lt (by omega)]
  constructor
  · simp [writeMemory, hplus]
  · intro i
    have hi : i.val < xs.length + 1 := by simpa using i.isLt
    have hne : row.val + i.val ≠ count.val := by omega
    simp only [writeMemory, ite_eq_right hne]
    by_cases hpre : i.val < xs.length
    · have hx : row.val + i.val ≠ (row + mem count.val).val := by omega
      rw [ite_eq_right hx, List.getElem_append_left hpre]
      exact hvals ⟨i.val, hpre⟩
    · have hi' : i.val = xs.length := by omega
      have he : row.val + i.val = (row + mem count.val).val := by omega
      rw [ite_eq_left he, List.getElem_append_right (by omega)]
      simp [hi']

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interval records for the compressor

Appendix E scans the widths in each of two ordered concatenations, then
intersects their fields in absolute coordinates. The output records name a
source and a target field and give their respective offsets and common length.
These computations never enumerate the individual bits of a payload.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open Compression.PackingData

/-- The field at a list position stores its width and the sum of all previous widths. -/
theorem fieldsFrom_get (ws : List ℕ) (index start i : ℕ) (hi : i < ws.length) :
    (fieldsFrom index start ws)[i]'(by simpa using hi) =
      ⟨index + i, start + (ws.take i).sum, ws[i]⟩ := by
  induction ws generalizing index start i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => simp [fieldsFrom]
    | succ i =>
      have h : i < ws.length := by simpa using hi
      simp [fieldsFrom, ih (index + 1) (start + w) i h, Nat.add_assoc, Nat.add_comm 1]

/-- All indices and interval endpoints stay inside the two running totals. -/
theorem fieldsFrom_bounds {ws : List ℕ} {index start : ℕ} {f : Field}
    (h : f ∈ fieldsFrom index start ws) :
    index ≤ f.index ∧ f.index < index + ws.length ∧
      start ≤ f.start ∧ f.start + f.width ≤ start + ws.sum := by
  induction ws generalizing index start with
  | nil => simp [fieldsFrom] at h
  | cons w ws ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.length_cons, List.sum_cons]
      omega

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlatRowOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading local worker operands in a whole-level scan

For each parameter and for the local cursor, the prologue computes
`base + globalRow * stride`, optionally reads the word there, and adds a
fixed offset. The source-worker registers remain zero until its body starts.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.FlatRows

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

open _root_.OAI.Computability.VPVNP.CompressorRecords.Frame (update_left)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Frame (update_right)
open _root_.OAI.Computability.VPVNP.LiveStageLink (probe_append)
open _root_.OAI.Computability.VPVNP.LiveStageLink (bits_append)

variable {w r k : ℕ}

theorem update_ordinary (core : Fin r → Word w) (cache : Fin (k+1) → Word w) (temps : Fin 3 → Word w)
    (j : Fin r) (v : Word w) :
    Function.update (registers core cache temps) (ordinary k j) v = registers (Function.update core j v) cache temps := by
  exact update_left ..

theorem update_slot (core : Fin r → Word w) (cache : Fin (k+1) → Word w) (temps : Fin 3 → Word w)
    (j : Fin (k+1)) (v : Word w) :
    Function.update (registers core cache temps) (slot r j) v = registers core (Function.update cache j v) temps := by
  simp only [registers,slot,update_right,update_left]

theorem update_scratch (core : Fin r → Word w) (cache : Fin (k+1) → Word w) (temps : Fin 3 → Word w)
    (j : Fin 3) (v : Word w) :
    Function.update (registers core cache temps) (scratch r k j) v = registers core cache (Function.update temps j v) := by
  simp only [registers,scratch,update_right]

variable (load : Fin (k+1) → Bool) (p : Public k w) (s : Word w) (m : Memory w)

private theorem operand_trace (j : Fin (k+1)) (core : Fin r → Word w) (cache : Fin (k+1) → Word w)
    (temps : Fin 3 → Word w) (hs : temps 0 = s) :
    trace p s (operand r load j) (registers core cache temps) m =
      some (operandEvents load p s m j,
        registers core (Function.update cache j (value load p s m j))
          (Function.update temps 1 (p (field j 2))),m) := by
  cases hl : load j <;>
    simp (config := {decide := true}) [operand,operandEvents,value,hl,trace,Op.effect,BinaryOp.eval,addr,
      update_slot,update_scratch,Function.update_idem,hs]

private theorem trace_list (is : List (Fin (k+1))) (core : Fin r → Word w) (cache : Fin (k+1) → Word w)
    (temps : Fin 3 → Word w) (hs : temps 0 = s) :
    ∃ tmp, trace p s (is.flatMap (operand r load)) (registers core cache temps) m =
      some (is.flatMap (operandEvents load p s m),
        registers core (loadList load p s m is cache) (Function.update temps 1 tmp),m) := by
  induction is generalizing cache temps with
  | nil =>
    have h : loadList load p s m [] cache = cache := by funext j; simp [loadList]
    exact ⟨temps 1,by simp [trace,h]⟩
  | cons j is ih =>
    let v := value load p s m
    let temps' := Function.update temps 1 (p (field j 2))
    obtain ⟨tmp,hr⟩ := ih (Function.update cache j (v j)) temps' (by simpa [temps'] using hs)
    have h : loadList load p s m is (Function.update cache j (v j)) =
        loadList load p s m (j::is) cache := by
      funext t
      by_cases ht : t ∈ is <;> by_cases he : t = j <;> simp [loadList,Function.update,ht,he,v]
    refine ⟨tmp,?_⟩
    simp only [List.flatMap_cons,trace_append,operand_trace load p s m j core cache temps hs,Option.bind_some]
    change (trace p s (is.flatMap (operand r load)) (registers core (Function.update cache j (v j)) temps') m).map _ = _
    rw [hr]; simp [h,temps',Function.update_idem]

theorem prologue_trace :
    trace p s (prologue r load) (fun _ => 0) m =
      some (events load p s m,registers (fun _ : Fin r => 0) (value load p s m) ![s,1,s+1],m) := by
  let zero : Fin 3 → Word w := fun _ => 0
  let z : Fin (k+1) → Word w := fun _ => 0
  let core : Fin r → Word w := fun _ => 0
  let tmp := Function.update zero 0 s
  have hz : (fun _ => (0 : Word w)) = registers core z zero := by
    funext i; cases i using Fin.addCases with
    | left j => simp [registers,core]
    | right j => cases j using Fin.addCases <;> simp [registers,z,zero]
  obtain ⟨v,hr⟩ := trace_list load p s m (List.finRange _) core z tmp (by simp [tmp])
  have full : loadList load p s m (List.finRange (k+1)) z = value load p s m := by funext j; simp [loadList]
  rw [full] at hr
  have hlast : Function.update (Function.update tmp 1 (1 : Word w)) 2 (s+1) = ![s,1,s+1] := by
    funext j; fin_cases j <;> simp [tmp,Function.update]
  rw [hz]
  simp only [prologue,trace_append,trace,Op.effect,update_scratch,Option.bind_some,pure,bind]
  change ((trace p s ((List.finRange (k+1)).flatMap (operand r load)) (registers core z tmp) m).map _).bind _ = _
  rw [hr]
  simp only [Option.map_some,Option.bind_some,update_scratch,registers_scratch,BinaryOp.eval,Function.update_idem]
  simp [events,core,tmp,Function.update]
  exact congrArg (registers core (value load p s m)) hlast

theorem prologue_length : (prologue r load).length = 3+7*(k+1) := by
  have h (is : List (Fin (k+1))) : (is.flatMap (operand r load)).length = 7*is.length := by
    induction is with
    | nil => simp
    | cons j is ih => simp [operand,ih,Nat.mul_succ]
  simp [prologue,h]; omega

theorem events_cost :
    (events load p s m).length = 3+7*(k+1) ∧
      countProbes (events load p s m) ≤ k+1 ∧ after m (events load p s m) = m ∧
      choiceBits (events load p s m) = [] := by
  have h (is : List (Fin (k+1))) :
      (is.flatMap (operandEvents load p s m)).length = 7*is.length ∧
      countProbes (is.flatMap (operandEvents load p s m)) ≤ is.length ∧
      after m (is.flatMap (operandEvents load p s m)) = m ∧
      choiceBits (is.flatMap (operandEvents load p s m)) = [] := by
    induction is with
    | nil => exact ⟨rfl,le_rfl,rfl,rfl⟩
    | cons j js ih =>
      obtain ⟨hlen,hprobe,hmem,hbits⟩ := ih
      change (List.flatMap (operandEvents load p s m) js).foldl BurstRAM.update m = m at hmem
      cases hj : load j <;>
        simp [operandEvents,hj,countProbes,choiceBits,after,BurstRAM.update,Nat.mul_succ,hlen,hbits,hmem] <;> omega
  obtain ⟨hl,hp,hm,hb⟩ := h (List.finRange (k+1))
  simp only [List.length_finRange] at hl hp
  simp only [events,List.length_append,List.length_cons,List.length_nil,probe_append,bits_append,
    countProbes,choiceBits,after,List.foldl_append,List.foldl_cons,List.foldl_nil,BurstRAM.update,hl,hb] at *
  exact ⟨by omega,by omega,hm,rfl⟩

end CompressorRecords.FlatRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlatRowWorker
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_callback _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_entry _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed whole-level worker for repeated local descriptor calls

The original worker runs with the computed public operands and local cursor.
A successful return advances the global row cursor, while choice streams,
external effects and rejection agree with the original body.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.FlatRows

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open _root_.OAI.Computability.VPVNP.PrimedStackRAM (contains_indexed)

variable {w p r k : ℕ} (T : Template p r k) (load : Fin (k+1) → Bool)

private theorem resize_twice {b f : ℕ} (op : Instr b p r k) (h : b ≤ f) :
    (op.resize f).resize w = op.resize w := by
  cases op with
  | constant reg v t =>
    have hlt : v.val < 2^f := v.isLt.trans_le (Nat.pow_le_pow_right (by decide) h)
    simp [Instr.resize,Nat.mod_eq_of_lt hlt]
  | _ => rfl

private theorem body_code (pub : Public k w) (i : Fin p) :
    ((compile T load).instantiate w pub).code (bodyPC (r := r) load i) = liftOp load ((T.code i).resize w) := by
  let n := (prologue r load).length
  have hlt : ¬ n+i.val < n := by omega
  have hb : n+i.val-n < p := by rw [Nat.add_sub_cancel_left]; exact i.isLt
  change ((compile T load).code (bodyPC load i)).resize w = _
  simp only [compile,bodyPC]
  change ((if hp : n+i.val < n then _ else if h : n+i.val-n < p then _ else _ : Instr (max 2 T.literalWidth) (PCs p r load) (Registers r k) (Params k))).resize w = _
  rw [dite_eq_right hlt,dite_eq_left hb]
  have he : (⟨n+i.val-n,hb⟩ : Fin p) = i := Fin.ext (Nat.add_sub_cancel_left ..)
  rw [he]
  have h (op : Instr T.literalWidth p r k) :
      (liftOp load (op.resize (max 2 T.literalWidth))).resize w = liftOp load (op.resize w) := by
    have hw := resize_twice (w := w) op (le_max_right 2 T.literalWidth)
    rw [← hw]
    generalize op.resize (max 2 T.literalWidth) = op'
    cases op' <;> rfl
  exact h _

private theorem pre_contains (pub : Public k w) :
    Contains ((compile T load).instantiate w pub) (badPC load)
      (prePC T load 0) (prologue r load) (bodyPC load T.entry) := by
  have last : prePC T load (Fin.last (prologue r load).length) = bodyPC load T.entry := by simp [prePC]
  rw [← last]
  apply contains_indexed _ _ _ (prePC T load)
  intro i
  have hpre : (prePC T load i.castSucc).val = i.val := by simp [prePC,i.isLt]
  change ((compile T load).code (prePC T load i.castSucc)).resize w = _
  simp only [compile,hpre,dite_eq_left i.isLt]
  exact resize_twice _ (le_max_left 2 T.literalWidth)

private theorem bad_code (pub : Public k w) :
    ((compile T load).instantiate w pub).code (badPC load) = .reject := by
  let n := (prologue r load).length
  change ((compile T load).code (badPC load)).resize w = _
  simp only [compile,badPC,Fin.val_last]
  change ((if hp : n+p < n then _ else if h : n+p-n < p then _ else _ : Instr (max 2 T.literalWidth) (PCs p r load) (Registers r k) (Params k))).resize w = _
  rw [dite_eq_right (by omega),dite_eq_right (by omega)]; rfl

private theorem body_step (pub : Public k w) (s : Word w) (v : Fin k → Word w) (c : Config w p r) :
    ((compile T load).instantiate w pub).program.step (liftConfig load s v c) =
      mapAction s (liftConfig load s v) ((T.instantiate w v).program.step c) := by
  change (((compile T load).instantiate w pub).code (bodyPC load c.pc)).run _ _ = mapAction _ _ (((T.code c.pc).resize w).run v c)
  rw [body_code]
  generalize (T.code c.pc).resize w = op
  cases op <;> simp only [liftOp,Instr.run,liftConfig,mapAction,Config.put,Config.store,
    registers_ordinary,registers_slot,registers_scratch,Fin.snoc_castSucc,Fin.snoc_last,update_ordinary,Function.comp_def]
  all_goals first | rfl | (split <;> rfl) | (congr 1; funext b; cases b <;> rfl)

private theorem body_run (pub : Public k w) (s : Word w) (v : Fin k → Word w) (f : ℕ)
    (c : Config w p r) (m : Memory w) (bs : List Bool) :
    execute ((compile T load).instantiate w pub).program f (liftConfig load s v c) m bs =
      (execute (T.instantiate w v).program f c m bs).map (result s) := by
  induction f generalizing c m bs with
  | zero => rfl
  | succ f ih =>
    rw [execute,body_step,execute]
    cases h : (T.instantiate w v).program.step c <;> simp only [mapAction,Function.comp_apply]
    all_goals first
      | rfl
      | (split <;> rfl)
      | (rw [ih]; simp [Option.map_map,result,Report.prepend,Function.comp_def])
      | (cases bs <;> simp [ih,Option.map_map,result,Report.prepend,Function.comp_def])

/-- A successful local call contributes exactly its original events after the
operand prologue. Rejection and its accepted branch stream are preserved. -/
theorem execute_flat (pub : Public k w) (s : Word w) (m : Memory w) (bs : List Bool) (f : ℕ) :
    let vals := value load pub s m
    let src := (T.instantiate w (fun j => vals j.castSucc)).program
    let flat := ((compile T load).instantiate w pub).program
    execute flat (f+(3+7*(k+1))) (flat.start s) m bs =
      (execute src f (src.start (vals (Fin.last k))) m bs).map (fun rep =>
        ⟨events load pub s m ++ rep.events,rep.result.map (fun _ => s+1)⟩) := by
  intro vals src flat
  have init : flat.start s = ⟨prePC T load 0,s,fun _ => 0,fun _ => 0⟩ := rfl
  rw [init,← prologue_length (r := r) load,
    (pre_contains T load pub).execute (bad_code T load pub),run_eq_trace,prologue_trace]
  simp only [Option.bind_some]
  have full : Fin.snoc (fun j : Fin k => vals j.castSucc) (vals (Fin.last k)) = vals := by
    funext j; cases j using Fin.lastCases <;> simp
  have exactConfig : (⟨bodyPC load T.entry,s,registers (fun _ => 0) vals ![s,1,s+1],fun _ => 0⟩ :
      Config w (PCs p r load) (Registers r k)) =
      liftConfig load s (fun j => vals j.castSucc) (src.start (vals (Fin.last k))) := by
    simp only [liftConfig,src,Machine.program,Template.instantiate,full]
  change ((execute _ f (⟨bodyPC load T.entry,s,registers (fun _ => 0) vals ![s,1,s+1],fun _ => 0⟩ : Config w (PCs p r load) (Registers r k)) m bs).map _) = _
  rw [exactConfig,body_run]
  simp [Option.map_map,result,Function.comp_def]
  rfl

end CompressorRecords.FlatRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlatRowScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Visiting every bundle in one online calendar stage

The persistent cursor of a calendar visit is the bundle ordinal. Its report
updates that bundle's bank and advances the cursor. A finite stage list may
therefore transpose the fixed per-bundle operations while retaining the
input columns and every previously completed bank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.FlatRows

open BurstRAM

variable {w R : ℕ} {C J : Type*}

theorem scan (P : BurstRAM.Program w C) (fuel : ℕ) (R : ℕ)
    (shared : Memory w → Prop) (bank : Fin R → ℕ → Prop)
    (apart : ∀ {i j : Fin R}, i ≠ j → ∀ x, bank i x → ¬ bank j x)
    (before done : Fin R → Memory w → Prop)
    (keepBefore : ∀ i m out, before i m → (∀ x, bank i x → out x = m x) → before i out)
    (keepDone : ∀ i m out, done i m → (∀ x, bank i x → out x = m x) → done i out)
    (one : ∀ i : Fin R, ∀ m, shared m → before i m →
      ∃ r, execute P fuel (P.start (Fin.ofNat _ i.val)) m [] = some r ∧
        r.result = some (Fin.ofNat _ (i.val+1)) ∧ shared (after m r.events) ∧ done i (after m r.events) ∧
        ∀ x, ¬ bank i x → after m r.events x = m x)
    (m : Memory w) (hshared : shared m) (ready : ∀ i, before i m) :
    ∃ rs, runSegment P fuel (some 0) m (List.replicate R []) = some rs ∧
      endState (some 0) rs = some (Fin.ofNat _ R) ∧ rs.length = R ∧
      shared (after m (eventLog rs)) ∧ (∀ i, done i (after m (eventLog rs))) ∧
      ∀ x, (∀ i, ¬ bank i x) → after m (eventLog rs) x = m x := by
  have sweep (k len : ℕ) (room : k+len ≤ R) (mem : Memory w)
      (hs : shared mem) (rows : ∀ i : Fin R, (if i.val < k then done i mem else before i mem)) :
      ∃ rs, runSegment P fuel (some (Fin.ofNat _ k)) mem (List.replicate len []) = some rs ∧
        endState (some (Fin.ofNat _ k)) rs = some (Fin.ofNat _ (k+len)) ∧ rs.length = len ∧
        shared (after mem (eventLog rs)) ∧
        (∀ i : Fin R, if i.val < k+len then done i (after mem (eventLog rs)) else before i (after mem (eventLog rs))) ∧
        ∀ x, (∀ i, ¬ bank i x) → after mem (eventLog rs) x = mem x := by
    induction len generalizing k mem with
    | zero => exact ⟨[],rfl,rfl,rfl,hs,rows,fun _ _ => rfl⟩
    | succ len ih =>
      let i : Fin R := ⟨k,by omega⟩
      obtain ⟨r,exec,ret,shared',row,frame⟩ := one i mem hs (by simpa [i] using rows i)
      let post := after mem r.events
      have status (j : Fin R) : if j.val < k+1 then done j post else before j post := by
        by_cases eq : j = i
        · subst j; simpa [i,post] using row
        · have hv : j.val ≠ k := fun e => eq (Fin.ext e)
          have preserve (x) (hx : bank j x) : post x = mem x := frame x (apart eq x hx)
          by_cases lt : j.val < k
          · rw [ite_eq_left (by omega)]
            exact keepDone _ _ _ (by simpa only [ite_eq_left lt] using rows j) preserve
          · rw [ite_eq_right (by omega)]
            exact keepBefore _ _ _ (by simpa only [ite_eq_right lt] using rows j) preserve
      obtain ⟨tail,run,end',size,hs',rows',outside⟩ := ih (k+1) (by omega) post shared' status
      have replay : after mem (eventLog (r::tail)) = after post (eventLog tail) := by
        change List.foldl update mem (r.events ++ eventLog tail) = _
        rw [List.foldl_append]; rfl
      refine ⟨r::tail,?_,?_,by simp [size],replay ▸ hs',?_,?_⟩
      · rw [List.replicate_succ,runSegment,exec]
        simp only [ret,i,run,Option.map_some,post] at *
      · change endState r.result tail = _
        rw [ret,end',show k+1+len = k+(len+1) by omega]
      · intro j; rw [replay,show k+(len+1) = k+1+len by omega]; exact rows' j
      · intro x hx; exact (congrFun replay x).trans ((outside x hx).trans (frame x (hx i)))
  obtain ⟨rs,run,hend,hlen,hs,rows,frame⟩ := sweep 0 R (by omega) m hshared (by simpa using ready)
  exact ⟨rs,run,by simpa using hend,hlen,hs,fun i => by simpa using rows i,frame⟩

/-- Compose the calendar visits in their actual list order, retaining the
post-memory for all stages. -/
theorem walk {source : J → Memory w → List (Report w) → Prop}
    (js : List J) (inv : ℕ → Memory w → Prop) (start : ℕ) (m : Memory w) (hm : inv start m)
    (step : ∀ i : Fin js.length, ∀ m, inv (start+i.val) m →
      ∃ rs, source js[i.val] m rs ∧ inv (start+i.val+1) (after m (eventLog rs))) :
    ∃ rs, SourceWalk source js m rs ∧ inv (start+js.length) (after m (eventLog rs)) := by
  induction js generalizing m start with
  | nil => exact ⟨[],.done _,hm⟩
  | cons j js ih =>
    obtain ⟨head,hh,hn⟩ := step 0 m (by simpa using hm)
    obtain ⟨tail,ht,hf⟩ := ih (start+1) _ hn (fun i m h => by
      simpa only [List.getElem_cons_succ,Fin.val_succ,show start+(i.val+1) = start+1+i.val by omega] using
        step i.succ m (by simpa only [Fin.val_succ,show start+(i.val+1) = start+1+i.val by omega] using h))
    refine ⟨head++tail,.next hh ht,?_⟩
    rw [SourceWalk.after_append,List.length_cons,show start+(js.length+1) = start+1+js.length by omega]
    exact hf

end CompressorRecords.FlatRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceAdjacencyNative
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Indexing the copy records incident to each field

In the Appendix E interval scan, each candidate has a three-word output frame.
A second scan reads the length from this frame. For a positive length it appends
the candidate number to the adjacency lists of both fields. Rows are allocated
with one possible reference per opposite field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM

open BurstRAM BurstRAM.PrivateRAM

variable {w : ℕ}

theorem adjEvents_after (pub : Fin 7 → Word w) (mem : Memory w) (k : Word w) :
    after mem (adjEvents pub mem k) = adjUpdate pub mem k := by
  by_cases h : mem (adjFrameLength pub k).val = 0 <;>
    simp only [adjEvents, adjUpdate, h, ↓reduceIte] <;> rfl

theorem adjEvents_work (pub : Fin 7 → Word w) (mem : Memory w) (k : Word w) :
    countProbes (adjEvents pub mem k) = (if mem (adjFrameLength pub k).val = 0 then 1 else 7) ∧
      (adjEvents pub mem k).length + 1 = (if mem (adjFrameLength pub k).val = 0 then 12 else 36) := by
  by_cases h : mem (adjFrameLength pub k).val = 0 <;>
    simp only [adjEvents, h, ↓reduceIte] <;> exact ⟨rfl,rfl⟩

open Fin.NatCast

private theorem divWord (x y : Word w) : ((x.val / y.val : ℕ) : Word w) = x / y :=
  Fin.ext (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self ..) x.isLt))

private theorem modWord (x y : Word w) : ((x.val % y.val : ℕ) : Word w) = x % y :=
  Fin.ext (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le ..) x.isLt))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem adjVisit_native (pub : Fin 7 → Word w) (mem : Memory w) (k : Word w) :
    let M := adjTemplate.instantiate w pub
    execute M.program 36 (M.program.start k) mem [] = some ⟨adjEvents pub mem k, some (k + 1)⟩ := by
  dsimp only
  by_cases h : mem (adjFrameLength pub k).val = 0 <;>
    simp only [adjEvents, h, ↓reduceIte] <;>
    simp only [adjFrameLength] at h <;>
    simp (config := {decide := true}) [h, adjTemplate, Template.instantiate, Machine.program,
      execute, Instr.resize, Instr.run, Config.put, BinaryOp.eval, Function.update,
      adjFrameLength, adjOldCount, adjOldRow, adjNewCount, adjNewRow, adjAppend,
      appendEvents, Report.prepend, divWord, modWord]

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceAdjacencyRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Endpoint rows of the copy-slice scan

A bounded row records all nonempty frame identifiers at an endpoint in scan order.
For a rectangular table the opposite coordinate injects the retained frames of
one row into its slot range.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM

open BurstRAM

variable {w : ℕ}

theorem adjPrefix_succ (length owner : ℕ → ℕ) (v k : ℕ) :
    adjPrefix w length owner v (k+1) = adjPrefix w length owner v k ++
      (if length k ≠ 0 ∧ owner k = v then [Fin.ofNat (2^w) k] else []) := by
  by_cases h : length k ≠ 0 ∧ owner k = v <;> simp [adjPrefix, List.range_succ, h]

namespace AdjBank

/-- Appending to one row preserves the other rows and every external cell. -/
theorem append_step {B : AdjBank w} (hf : B.Fits) {length owner : ℕ → ℕ} {k : ℕ}
    {mem : Memory w} (h : B.Represents mem length owner k) {v id : Word w}
    (hv : v < B.size) (ho : owner k = v.val) (hid : id = Fin.ofNat (2^w) k)
    (hne : length k ≠ 0)
    (cap : ∀ u : Word w, u < B.size → (adjPrefix w length owner u.val (k+1)).length ≤ B.cap.val) :
    let newMem := writeMemory (writeMemory mem (B.row v + mem (B.count v).val) id)
      (B.count v) (mem (B.count v).val + 1)
    B.Represents newMem length owner (k+1) ∧
      ∀ x, ¬ B.Inside x → newMem x = mem x := by
  dsimp only
  have hprefix : adjPrefix w length owner v.val (k+1) = adjPrefix w length owner v.val k ++ [id] := by
    rw [adjPrefix_succ, ite_eq_left ⟨hne, ho⟩, hid]
  have hc := cap v hv
  simp only [hprefix, List.length_append, List.length_singleton] at hc
  have hr := h v hv
  have hcap : (mem (B.count v).val).val < B.cap.val := by rw [hr.1]; omega
  have hcount := count_val hf hv
  have hrow := row_val hf hv
  have hmax := row_bound hv
  have hfit := hf.rowsFit
  have hsep := hf.countsBeforeRows
  have hv' := Fin.lt_def.mp hv
  have hslot : (B.row v + mem (B.count v).val).val = (B.row v).val + (mem (B.count v).val).val := by
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro u hu
    by_cases he : u = v
    · subst u
      rw [hprefix]
      exact appendRecord_represents (cap := B.cap) hr (by omega) (by omega) (Or.inl (by omega))
    · have huv : v.val ≠ u.val := fun eq => he (Fin.ext eq.symm)
      have huPrefix : adjPrefix w length owner u.val (k+1) = adjPrefix w length owner u.val k := by
        simp [adjPrefix_succ, ho, huv]
      rw [huPrefix]
      have huCap := cap u hu
      rw [huPrefix] at huCap
      have huC := count_val hf hu
      have huR := row_val hf hu
      have hu' := Fin.lt_def.mp hu
      have hpre := h u hu
      constructor
      · simpa only [writeMemory, ite_eq_right (show (B.count u).val ≠ (B.count v).val by omega),
          ite_eq_right (show (B.count u).val ≠ (B.row v + mem (B.count v).val).val by omega)] using hpre.1
      · intro i
        have hi := i.isLt
        have apart : u.val * B.cap.val + B.cap.val ≤ v.val * B.cap.val ∨
            v.val * B.cap.val + B.cap.val ≤ u.val * B.cap.val := by
          rcases lt_or_gt_of_ne huv with hlt | hlt
          · exact Or.inr (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right B.cap.val (Nat.succ_le_of_lt hlt))
          · exact Or.inl (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right B.cap.val (Nat.succ_le_of_lt hlt))
        simpa only [writeMemory, ite_eq_right (show (B.row u).val + i.val ≠ (B.count v).val by omega),
          ite_eq_right (show (B.row u).val + i.val ≠ (B.row v + mem (B.count v).val).val by omega)] using hpre.2 i
  · intro x hx
    simp only [Inside, not_or, not_and_or, not_le, not_lt] at hx
    simp only [writeMemory, ite_eq_right (show x ≠ (B.count v).val by omega),
      ite_eq_right (show x ≠ (B.row v + mem (B.count v).val).val by omega)]

end AdjBank

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceAdjacency
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native construction of both endpoint directories for copy slices

Scan the rectangular output frames of Appendix E in row-major order. A nonempty
frame appends its identifier to the row for its source and the row for its
target. The stored counts delimit the meaningful portions of both directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM

open BurstRAM BurstRAM.PrivateRAM

variable {w : ℕ}

private theorem oldFits {pub : Fin 7 → Word w} (a : AdjRegions pub) : (oldBank pub).Fits := by
  have := a.oldBeforeNewCounts
  have := a.countsBeforeFrames
  have := a.framesBeforeRefs
  exact ⟨by change (pub 3).val + (pub 1).val ≤ (pub 4).val; omega,
    a.oldBeforeNewRefs.trans (pub 6).isLt.le⟩

private theorem newFits {pub : Fin 7 → Word w} (a : AdjRegions pub) : (newBank pub).Fits := by
  have := a.countsBeforeFrames
  have := a.framesBeforeRefs
  have ht := a.oldBeforeNewRefs
  change (pub 4).val + (pub 1).val * (pub 0).val ≤ (pub 6).val at ht
  exact ⟨by change (pub 5).val + (pub 0).val ≤ (pub 6).val; omega, a.refsFit⟩

private theorem banks_disjoint {pub : Fin 7 → Word w} (a : AdjRegions pub) (x : ℕ)
    (ho : (oldBank pub).Inside x) (hn : (newBank pub).Inside x) : False := by
  have := a.oldBeforeNewCounts
  have := a.countsBeforeFrames
  have := a.framesBeforeRefs
  have h := a.oldBeforeNewRefs
  simp only [oldBank, newBank, AdjBank.Inside, AdjBank.stop] at ho hn h
  omega

/-- Every frame word retains its offsets or length throughout the adjacency pass. -/
theorem AdjAt.frame_eq {pub : Fin 7 → Word w} (bounds : AdjRegions pub)
    {length : ℕ → ℕ} {initial mem : Memory w} {k : ℕ} (h : AdjAt pub length initial mem k)
    {x : ℕ} (lo : (pub 2).val ≤ x) (hi : x < (pub 2).val + 3*((pub 1).val*(pub 0).val)) :
    mem x = initial x := by
  have := bounds.framesBeforeRefs
  have := bounds.countsBeforeFrames
  have := bounds.oldBeforeNewCounts
  have ho := bounds.oldBeforeNewRefs
  change (pub 4).val + (pub 1).val * (pub 0).val ≤ (pub 6).val at ho
  exact h.outside x (by simp only [oldBank, AdjBank.Inside]; omega)
    (by simp only [newBank, AdjBank.Inside]; omega)

theorem adjFrameLength_val {pub : Fin 7 → Word w} (bounds : AdjRegions pub)
    {id : Word w} (hk : id.val < (pub 1).val * (pub 0).val) :
    (adjFrameLength pub id).val = (pub 2).val + 3 * id.val + 2 := by
  have hfit := bounds.framesBeforeRefs
  have hlt := (pub 4).isLt
  have h3 : (3 : Word w).val = 3 := by
    change 3 % (2^w) = 3
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (2 : Word w).val = 2 := by
    change 2 % (2^w) = 2
    exact Nat.mod_eq_of_lt (by omega)
  rw [adjFrameLength, Fin.val_add, Fin.val_add, Fin.val_mul, h3, h2,
    Nat.mod_eq_of_lt (show 3 * id.val < 2^w by omega),
    Nat.mod_eq_of_lt (show (pub 2).val + 3*id.val < 2^w by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem current_length {pub : Fin 7 → Word w} (bounds : AdjRegions pub)
    {length : ℕ → ℕ} {initial mem : Memory w}
    (frames : ∀ t, t < (pub 1).val * (pub 0).val → (initial ((pub 2).val + 3*t+2)).val = length t)
    {id : Word w} (hk : id.val < (pub 1).val * (pub 0).val) (h : AdjAt pub length initial mem id.val) :
    (mem (adjFrameLength pub id).val).val = length id.val := by
  rw [adjFrameLength_val bounds hk, h.frame_eq bounds (by omega) (by omega)]
  exact frames _ hk

private theorem adjAt_step {pub : Fin 7 → Word w} (bounds : AdjRegions pub)
    {length : ℕ → ℕ} {initial mem : Memory w}
    (frames : ∀ t, t < (pub 1).val * (pub 0).val → (initial ((pub 2).val + 3*t+2)).val = length t)
    {id : Word w} (hk : id.val < (pub 1).val * (pub 0).val) (h : AdjAt pub length initial mem id.val) :
    AdjAt pub length initial (adjUpdate pub mem id) (id.val+1) := by
  have hlen := current_length bounds frames hk h
  have hzero : mem (adjFrameLength pub id).val = 0 ↔ length id.val = 0 := by
    rw [← hlen]
    exact ⟨fun he => by simp [he], fun h => Fin.ext (by simpa using h)⟩
  by_cases hz : length id.val = 0
  · rw [adjUpdate, ite_eq_left (hzero.mpr hz)]
    exact ⟨fun v hv => by simpa [adjPrefix_succ, hz] using h.oldRows v hv,
      fun v hv => by simpa [adjPrefix_succ, hz] using h.newRows v hv, h.outside⟩
  rw [adjUpdate, ite_eq_right (mt hzero.mp hz)]
  let i := id / pub 0
  let j := id % pub 0
  let O := oldBank pub
  let N := newBank pub
  have hn : 0 < (pub 0).val := by
    by_contra! he
    rw [show (pub 0).val = 0 by omega, Nat.mul_zero] at hk
    omega
  have hi : i < O.size := (Nat.div_lt_iff_lt_mul hn).mpr hk
  have hj : j < N.size := Nat.mod_lt _ hn
  have hid : id = Fin.ofNat (2^w) id.val := Fin.ext (Nat.mod_eq_of_lt id.isLt).symm
  have ocap (k : ℕ) (hbound : k ≤ (pub 1).val * (pub 0).val) (v : Word w) :
      (adjPrefix w length (· / (pub 0).val) v.val k).length ≤ O.cap.val :=
    adjPrefix_old_le length hbound
  have ncap (k : ℕ) (hbound : k ≤ (pub 1).val * (pub 0).val) (v : Word w) :
      (adjPrefix w length (· % (pub 0).val) v.val k).length ≤ N.cap.val :=
    adjPrefix_new_le length hbound
  let middle := adjAppend mem (O.count i) (O.row i) id
  obtain ⟨ho, hmo⟩ := AdjBank.append_step (oldFits bounds) h.oldRows hi rfl hid hz
    (fun v _ => ocap _ hk v)
  change O.Represents middle length (· / (pub 0).val) (id.val+1) at ho
  change ∀ x, ¬ O.Inside x → middle x = mem x at hmo
  have hnRows : N.Represents middle length (· % (pub 0).val) id.val :=
    AdjBank.represents_congr (newFits bounds) h.newRows (fun v _ => ncap _ hk.le v)
      (fun x hx => hmo x (fun ho => banks_disjoint bounds x ho hx))
  obtain ⟨hn', hmn⟩ := AdjBank.append_step (newFits bounds) hnRows hj rfl hid hz
    (fun v _ => ncap _ hk v)
  exact ⟨AdjBank.represents_congr (oldFits bounds) ho (fun v _ => ocap _ hk v)
      (fun x hx => hmn x (banks_disjoint bounds x hx)), hn',
    fun x xo xn => (hmn x xn).trans ((hmo x xo).trans (h.outside x xo xn))⟩

private theorem adjNonempty_succ (length : ℕ → ℕ) (k steps : ℕ) :
    adjNonempty length k (steps+1) = (if length k = 0 then 0 else 1) +
      adjNonempty length (k+1) steps := by
  by_cases hz : length k = 0 <;> simp [adjNonempty, List.range'_succ, hz, Nat.add_comm]

/-- A segment of the native program visits all consecutive identifiers starting at `k`.
The total cost counts calls and probes, and the instruction total counts each return. -/
theorem adjSegment_run {pub : Fin 7 → Word w} (bounds : AdjRegions pub)
    {length : ℕ → ℕ} {initial mem : Memory w}
    (frames : ∀ t, t < (pub 1).val * (pub 0).val → (initial ((pub 2).val + 3*t+2)).val = length t)
    {k : ℕ} (h : AdjAt pub length initial mem k) (steps : ℕ)
    (hb : k + steps ≤ (pub 1).val * (pub 0).val) :
    let M := adjTemplate.instantiate w pub
    let idx := Fin.ofNat (2^w)
    ∃ rs, runSegment M.program 36 (some (idx k)) mem (List.replicate steps []) = some rs ∧
      AdjAt pub length initial (after mem (eventLog rs)) (k + steps) ∧
      endState (some (idx k)) rs = some (idx (k+steps)) ∧ rs.length = steps ∧
      RAMBuckets.cost Report.probes rs = 2*steps + 6*adjNonempty length k steps ∧
      (rs.map fun r => r.events.length + 1).sum = 12*steps + 24*adjNonempty length k steps := by
  let M := adjTemplate.instantiate w pub
  let idx := Fin.ofNat (2^w)
  have hfit := bounds.framesBeforeRefs
  have hspace := (pub 4).isLt
  induction steps generalizing k mem with
  | zero => exact ⟨[], rfl, h, rfl, rfl, by simp [RAMBuckets.cost, adjNonempty],
      by simp [adjNonempty]⟩
  | succ s ih =>
    have hi : (idx k).val = k := Nat.mod_eq_of_lt (by omega)
    have hnext : idx k + 1 = idx (k+1) := by
      apply Fin.ext
      rw [Fin.val_add, hi, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2^w by omega)]
      rfl
    let r : Report w := ⟨adjEvents pub mem (idx k), some (idx k + 1)⟩
    have hlen := current_length bounds frames (id := idx k) (by omega) (hi ▸ h)
    rw [hi] at hlen
    have hzero : mem (adjFrameLength pub (idx k)).val = 0 ↔ length k = 0 := by
      rw [← hlen]
      exact ⟨fun he => by simp [he], fun h => Fin.ext (by simpa using h)⟩
    have hp := adjAt_step bounds frames (id := idx k) (by omega) (hi ▸ h)
    rw [hi] at hp
    obtain ⟨rs, hr, hp', he, hl, hc, hw⟩ := ih hp (by omega)
    have ha : k + (s+1) = k+1+s := by omega
    refine ⟨r :: rs, ?_, ?_, ?_, by simp [hl], ?_, ?_⟩
    · change runSegment M.program 36 (some (idx k)) mem (List.replicate (s+1) []) = _
      rw [List.replicate_succ, runSegment, adjVisit_native]
      simp only [hnext, adjEvents_after]
      rw [hr]
      simp only [Option.map_some, r, hnext]
    · have hm : after mem (eventLog (r :: rs)) =
          after (adjUpdate pub mem (idx k)) (eventLog rs) := by
        change List.foldl update mem (r.events ++ eventLog rs) = _
        rw [List.foldl_append]
        change after (after mem (adjEvents pub mem (idx k))) (eventLog rs) = _
        rw [adjEvents_after]
      rw [hm, ha]
      exact hp'
    · change endState (some (idx k + 1)) rs = _
      rw [hnext, he, ha]
    · have hp := (adjEvents_work pub mem (idx k)).1
      change r.probes = _ at hp
      rw [RAMBuckets.cost, hp, hc, adjNonempty_succ]
      by_cases hz : length k = 0 <;> simp [hzero, hz] <;> omega
    · have hp := (adjEvents_work pub mem (idx k)).2
      change r.events.length + 1 = _ at hp
      rw [List.map_cons, List.sum_cons, hp, hw, adjNonempty_succ]
      by_cases hz : length k = 0 <;> simp [hzero, hz] <;> omega

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlicePairVisit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Indexed RAM visits for the interval scan

The persistent word enumerates the Cartesian product in source-major order.
One call reads both fields from the external start and width arrays. It stores
the two offsets and length of a nonempty copy in the pair's three-word slot.
For an empty copy it writes zero in the length cell, even when the slot
initially contains arbitrary words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM.IndexedPair

open BurstRAM BurstRAM.PrivateRAM Compression.PackingData

variable {w : ℕ}

theorem oldIndex_val (p : Fin 6 → Word w) (k : Word w) :
    (oldIndex p k).val = k.val / (p 0).val :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self ..) k.isLt)

theorem newIndex_val (p : Fin 6 → Word w) (k : Word w) :
    (newIndex p k).val = k.val % (p 0).val :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le ..) k.isLt)

theorem base_val (p : Fin 6 → Word w) (k : Word w) (ha : (p 5).val + 3*k.val < 2^w) :
    (base p k).val = (p 5).val + 3*k.val := by
  have hmul : ((3 : Word w) * k).val = 3*k.val := by
    change ((3 % (2^w)) * k.val) % (2^w) = _
    rw [Nat.mod_mul_mod, Nat.mod_eq_of_lt (by omega)]
  rw [base, Fin.val_add, hmul, Nat.mod_eq_of_lt ha]

theorem report_cost (p : Fin 6 → Word w) (k : Word w) (m : Memory w) (s : CopySlice) :
    (report p k m s).probes = (if s.length = 0 then 5 else 7) ∧
      (report p k m s).events.length + 1 = (if s.length = 0 then 34 else 38) := by
  by_cases h : s.length = 0 <;> simp only [report, stores, h, ↓reduceIte] <;> exact ⟨rfl, rfl⟩

theorem report_after (p : Fin 6 → Word w) (k : Word w) (m : Memory w) (s : CopySlice) :
    let a := base p k
    after m (report p k m s).events = if s.length = 0 then writeMemory m (a+1+1) 0 else
      writeMemory (writeMemory (writeMemory m a (Fin.ofNat _ s.sourceOffset))
        (a+1) (Fin.ofNat _ s.targetOffset)) (a+1+1) (Fin.ofNat _ s.length) := by
  by_cases h : s.length = 0 <;> simp only [report, stores, h, ↓reduceIte] <;> rfl

set_option maxRecDepth 4096 in
private theorem execute_reads (p : Fin 6 → Word w) (k : Word w) (m : Memory w) (fuel : ℕ) :
    let M := table.instantiate w p
    execute M.program (fuel + 24) (M.program.start k) m [] =
      (execute M.program fuel ⟨0, k, registers p k m, fun _ => 0⟩ m []).map
        (fun r => ⟨reads p k m ++ r.events, r.result⟩) := by
  simp (config := { decide := true }) [execute, Machine.program, table, Template.instantiate,
    Instr.run, Instr.resize, Config.put, BinaryOp.eval, Report.prepend, Function.comp_def,
    reads, oldIndex, newIndex]
  congr 4
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 600000 in
private theorem execute_stores (p : Fin 6 → Word w) (k : Word w) (m : Memory w)
    (rs : Fin 15 → Word w) (h₁ : rs 12 = rs 11 + 1) (h₂ : rs 13 = rs 11 + 1 + 1) :
    let M := table.instantiate w p
    let lo := if rs 0 < rs 2 then rs 2 else rs 0
    let e₁ := rs 0 + rs 1
    let e₂ := rs 2 + rs 3
    execute M.program 14 ⟨0, k, rs, fun _ => 0⟩ m [] =
      some ⟨wordStores (rs 11) (rs 0) (rs 2) lo (if e₁ < e₂ then e₁ else e₂), some (rs 14)⟩ := by
  dsimp only
  by_cases hl : rs 0 < rs 2 <;> by_cases hh : rs 0 + rs 1 < rs 2 + rs 3 <;>
    simp only [wordStores, hl, hh, ↓reduceIte]
  all_goals
    split <;> rename_i hc <;>
    simp (config := { decide := true }) [table, Template.instantiate, Machine.program,
      execute, Instr.resize, Instr.run, Config.put, BinaryOp.eval, Function.update,
      hl, hh, hc, h₁, h₂, Report.prepend]

end CompressorRecords.SliceRAM.IndexedPair

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlicePreparation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the interval-scan workspace

The workspace consists, in order, of two totals, two incidence-count arrays
and two field-start arrays. A single clearing sweep initializes both totals
and both count arrays. Two prefix sweeps then produce the starts from the
original external width arrays. The pair records begin immediately after this
workspace.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem clearVisit_native (base i : Word w) (mem : Memory w) :
    let M := (template clearOps 0).instantiate w (fun _ => base)
    execute M.program 8 (M.program.start i) mem [] = some (clearReport base i) := by
  let M := (template clearOps 0).instantiate w (fun _ => base)
  change execute M.program (1 + clearOps.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace]
  simp (config := { decide := true }) [clearOps, trace, Op.effect, BinaryOp.eval,
    Function.update, clearReport]
  rfl

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scheduling the compressor's interval records

The source-major Cartesian scan uses one persistent pair number. Its quotient
and remainder select source and target fields in their two external arrays.
The output frame for that pair consists of three words, two offsets and a
length. Empty intersections have length zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceSchedule

open BurstRAM BurstRAM.PrivateRAM Compression.PackingData

private theorem fields_eq_ofFn (ws : List ℕ) :
    fieldsFrom 0 0 ws = List.ofFn (fun i : Fin ws.length => fieldAt ws i) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have h : i < ws.length := by simpa using hi
  simp [fieldsFrom_get ws 0 0 i h, fieldAt]

private theorem emitted_succ (old new : List ℕ) (k t : ℕ) :
    emitted old new k (t+1) =
      (if (sliceAt old new k).length = 0 then 0 else 1) + emitted old new (k+1) t := by
  simp only [emitted, List.range'_succ, List.map_cons, List.countP_cons, intersectFields, sliceAt]
  split <;> simp [Nat.add_comm, *]

variable {w : ℕ}

private theorem frame_outside (m : Memory w) (a : ℕ) (s : CopySlice) (x : ℕ)
    (hx : x < a ∨ a + 3 ≤ x) : writeFrame m a s x = m x := by
  simp [writeFrame, show x ≠ a by omega, show x ≠ a+1 by omega, show x ≠ a+2 by omega]

private theorem field_bounds (ws : List ℕ) (i : ℕ) (hi : i < ws.length) :
    (fieldAt ws i).start + (fieldAt ws i).width ≤ ws.sum := by
  have h : fieldAt ws i ∈ fieldsFrom 0 0 ws := by
    rw [fields_eq_ofFn]
    exact List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩
  simpa using (fieldsFrom_bounds h).2.2.2

private theorem indices_lt {m n k : ℕ} (h : k < m*n) :
    k / n < m ∧ k % n < n := by
  have hn : 0 < n := by by_contra! hn; rw [show n = 0 by omega, Nat.mul_zero] at h; omega
  exact ⟨(Nat.div_lt_iff_lt_mul hn).mpr h, Nat.mod_lt k hn⟩

private theorem pair_bounds (old new : List ℕ) (k : ℕ) (hk : k < old.length * new.length) :
    let p := pairAt old new k
    p.1.start + p.1.width ≤ old.sum ∧ p.2.start + p.2.width ≤ new.sum :=
  ⟨field_bounds _ _ (indices_lt hk).1, field_bounds _ _ (indices_lt hk).2⟩

private theorem slice_fits (old new : List ℕ) (k : ℕ) (hk : k < old.length * new.length)
    (hs : old.sum < 2^w) (ht : new.sum < 2^w) :
    let s := sliceAt old new k
    s.sourceOffset < 2^w ∧ s.targetOffset < 2^w ∧ s.length < 2^w := by
  have hb := pair_bounds old new k hk
  dsimp only [sliceAt, copySlice]
  dsimp only at hb
  omega

private theorem frame_step {old new : List ℕ} {p : Fin 6 → Word w} {initial mem : Memory w}
    {k : ℕ} (reg : FrameSpace p old.length new.length) (hs : old.sum < 2^w)
    (ht : new.sum < 2^w) (hk : k < old.length * new.length) (h : FramesAt p old new initial mem k) :
    FramesAt p old new initial (writeFrame mem ((p 5).val + 3*k) (sliceAt old new k)) (k+1) := by
  let a := (p 5).val + 3*k
  let s := sliceAt old new k
  let post := writeFrame mem a s
  have sameInput (t : Fin 4) (i : ℕ) (hi : i < (if t.val < 2 then old.length else new.length)) :
      post ((p t.succ.castSucc).val + i) = mem ((p t.succ.castSucc).val + i) := by
    apply frame_outside
    have := reg.apart t
    dsimp only [a]
    omega
  obtain ⟨hf₀,hf₁,hf₂⟩ := slice_fits old new k hk hs ht
  constructor
  · constructor
    · intro i hi; exact (congrArg Fin.val (sameInput 0 i hi)).trans (h.inputs.oldStart i hi)
    · intro i hi; exact (congrArg Fin.val (sameInput 1 i hi)).trans (h.inputs.oldWidth i hi)
    · intro i hi; exact (congrArg Fin.val (sameInput 2 i hi)).trans (h.inputs.newStart i hi)
    · intro i hi; exact (congrArg Fin.val (sameInput 3 i hi)).trans (h.inputs.newWidth i hi)
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [frame_outside _ _ _ _ (Or.inl (by omega)), h.lengths j hj]
    · simp [writeFrame, Fin.ofNat, Nat.mod_eq_of_lt hf₂]
  · intro j hj hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [frame_outside _ _ _ _ (Or.inl (by omega)), frame_outside _ _ _ _ (Or.inl (by omega))]
      exact h.offsets j hj hp
    · simp [writeFrame, hp.ne', Fin.ofNat, Nat.mod_eq_of_lt hf₀, Nat.mod_eq_of_lt hf₁]
  · intro x hx
    rw [frame_outside _ _ _ _ (by omega), h.outside x (by omega)]

open SliceRAM.IndexedPair

private theorem read_inputs {p : Fin 6 → Word w} {old new : List ℕ} {mem : Memory w}
    (reg : FrameSpace p old.length new.length) (h : Inputs p old new mem)
    (id : Word w) (hk : id.val < old.length * new.length) :
    let f := pairAt old new id.val
    (mem (p 1 + oldIndex p id).val).val = f.1.start ∧
    (mem (p 2 + oldIndex p id).val).val = f.1.width ∧
    (mem (p 3 + newIndex p id).val).val = f.2.start ∧
    (mem (p 4 + newIndex p id).val).val = f.2.width := by
  obtain ⟨hi,hj⟩ := indices_lt hk
  have hd : (oldIndex p id).val = id.val / new.length := by
    change (id.val / (p 0).val) % (2^w) = _
    rw [reg.targetCount, Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt id.isLt)]
  have hm : (newIndex p id).val = id.val % new.length := by
    change (id.val % (p 0).val) % (2^w) = _
    rw [reg.targetCount, Nat.mod_eq_of_lt ((Nat.mod_le _ _).trans_lt id.isLt)]
  have addr (t : Fin 4) (v : Word w)
      (hv : v.val < (if t.val < 2 then old.length else new.length)) :
      (p t.succ.castSucc + v).val = (p t.succ.castSucc).val + v.val := by
    have := reg.inputsFit t
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  have a₀ : (p 1 + oldIndex p id).val = (p 1).val + (oldIndex p id).val := addr 0 _ (hd ▸ hi)
  have a₁ : (p 2 + oldIndex p id).val = (p 2).val + (oldIndex p id).val := addr 1 _ (hd ▸ hi)
  have a₂ : (p 3 + newIndex p id).val = (p 3).val + (newIndex p id).val := addr 2 _ (hm ▸ hj)
  have a₃ : (p 4 + newIndex p id).val = (p 4).val + (newIndex p id).val := addr 3 _ (hm ▸ hj)
  rw [a₀, a₁, a₂, a₃]
  simp [hd, hm, pairAt, fieldAt, hi, hj, h.oldStart _ hi, h.oldWidth _ hi, h.newStart _ hj, h.newWidth _ hj]

private theorem after_indexed {p : Fin 6 → Word w} {old new : List ℕ}
    (reg : FrameSpace p old.length new.length) (mem : Memory w) (id : Word w)
    (hk : id.val < old.length * new.length) (s : CopySlice) :
    after mem (report p id mem s).events = writeFrame mem ((p 5).val + 3*id.val) s := by
  let a := (p 5).val + 3*id.val
  have hf := reg.framesFit
  have h1 : (1 : Word w).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2^w by omega)]
  have hb : (base p id).val = a := base_val p id (by omega)
  have hb₁ : (base p id+1).val = a+1 := by
    rw [Fin.val_add, hb, h1, Nat.mod_eq_of_lt (by dsimp [a]; omega)]
  have hb₂ : (base p id+1+1).val = a+2 := by
    rw [Fin.val_add, hb₁, h1, Nat.mod_eq_of_lt (by dsimp [a]; omega)]
  rw [report_after]
  funext x
  by_cases hz : s.length = 0 <;> by_cases h₀ : x = a <;> by_cases h₁ : x = a + 1 <;>
    by_cases h₂ : x = a + 2 <;>
    simp [writeFrame, writeMemory, hb, hb₁, hb₂, ← show a = (p 5).val + 3*id.val from rfl,
      hz, h₀, h₁, h₂]

/-- A contiguous segment of actual pair calls carries the linear pair cursor
and writes every completed frame. The scan starts from arbitrary prior contents
of its unused output slots. -/
theorem frameSegment_run {p : Fin 6 → Word w} {old new : List ℕ}
    (reg : FrameSpace p old.length new.length) (hs : old.sum < 2^w) (ht : new.sum < 2^w)
    {initial mem : Memory w} {k : ℕ} (h : FramesAt p old new initial mem k)
    (t : ℕ) (htot : k+t ≤ old.length * new.length) :
    let M := table.instantiate w p
    let idx := Fin.ofNat (2^w)
    ∃ rs, runSegment M.program 38 (some (idx k)) mem (List.replicate t []) = some rs ∧
      FramesAt p old new initial (after mem (eventLog rs)) (k+t) ∧
      endState (some (idx k)) rs = some (idx (k+t)) ∧ rs.length = t ∧
      (rs.map Report.probes).sum = 5*t + 2*emitted old new k t ∧
      (rs.map fun r => r.events.length+1).sum = 34*t + 4*emitted old new k t := by
  let idx := Fin.ofNat (2^w)
  let M := table.instantiate w p
  induction t generalizing k mem with
  | zero => exact ⟨[],rfl,by simpa [after,eventLog] using h,rfl,rfl,by simp [emitted],by simp [emitted]⟩
  | succ t ih =>
    have hk : k < old.length * new.length := by omega
    have hv : (idx k).val = k := Nat.mod_eq_of_lt (hk.trans reg.cursorFit)
    have hn : idx k + 1 = idx (k+1) := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2^w by have := reg.cursorFit; omega), hv]
      rfl
    obtain ⟨h₀,h₁,h₂,h₃⟩ := read_inputs reg h.inputs (idx k) (by simpa only [hv] using hk)
    rw [hv] at h₀ h₁ h₂ h₃
    have hb := pair_bounds old new k hk
    dsimp only at hb
    have hs' : slice p (idx k) mem = sliceAt old new k := by
      simp only [slice, h₀, h₁, h₂, h₃, sliceAt]
    have hvst := visit_native p (idx k) mem (by rw [h₀,h₁]; omega) (by rw [h₂,h₃]; omega)
    rw [hs'] at hvst
    let r := report p (idx k) mem (sliceAt old new k)
    have hnext := frame_step reg hs ht hk h
    have hm := after_indexed reg mem (idx k) (by simpa only [hv] using hk) (sliceAt old new k)
    rw [hv] at hm
    change after mem r.events = _ at hm
    obtain ⟨rs,hr,hf,he,hlen,hcost,hinst⟩ := ih (hm ▸ hnext) (by omega)
    have hresult : r.result = some (idx (k+1)) := congrArg some hn
    refine ⟨r::rs,?_,?_,?_,by simp [hlen],?_,?_⟩
    · change runSegment M.program 38 (some (idx k)) mem (List.replicate (t+1) []) = _
      rw [List.replicate_succ, runSegment, hvst]
      change (runSegment M.program 38 r.result (after mem r.events) (List.replicate t [])).map _ = _
      rw [hresult,hr]; rfl
    · have hl : after mem (eventLog (r :: rs)) = after (after mem r.events) (eventLog rs) := by
        change List.foldl BurstRAM.update mem (r.events ++ eventLog rs) = _
        rw [List.foldl_append]; rfl
      simpa only [hl, show k+(t+1)=k+1+t by omega] using hf
    · change endState r.result rs = _
      rw [hresult, he, show k+1+t = k+(t+1) by omega]
    · have hc := (report_cost p (idx k) mem (sliceAt old new k)).1
      change r.probes = _ at hc
      simp only [List.map_cons, List.sum_cons, hcost, hc, emitted_succ]
      split <;> omega
    · have hc := (report_cost p (idx k) mem (sliceAt old new k)).2
      change r.events.length + 1 = _ at hc
      simp only [List.map_cons, List.sum_cons, hinst, hc, emitted_succ]
      split <;> omega

open SliceRAM

end CompressorRecords.SliceSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceIndexedStarts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interval frames from precomputed field starts

The sorted shrinking-bundle tables already contain field starts. Read them
directly during the pair scan, then index each positive frame at both ends.
A row occupies consecutive count cells, frames and endpoint-reference cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.IndexedStarts

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SliceRAM SliceSchedule

variable {w : ℕ}

private theorem pair_space {input : Fin 4 → Word w} {B : Word w} {m n : ℕ}
    (h : Space input B m n) : FrameSpace (pair input B m n) m n := by
  have hf := h.fits
  unfold capacity at hf
  have hb : ((pair input B m n) 5).val = B.val+m+n := Nat.mod_eq_of_lt (by omega)
  constructor
  · exact Nat.mod_eq_of_lt (by omega)
  · omega
  · intro i; have hi := h.reads i; fin_cases i <;> exact hi.trans B.isLt.le
  · rw [hb]; omega
  · intro i; left
    rw [hb]
    have hi := h.reads i
    fin_cases i <;> exact hi.trans (by omega)

private theorem adj_space {input : Fin 4 → Word w} {B : Word w} {m n : ℕ}
    (h : Space input B m n) : AdjRegions (adj B m n) := by
  obtain ⟨n',m',a,b,c,d,e⟩ := adj_vals h
  have hf := h.fits
  dsimp [capacity] at hf
  constructor <;> simp only [oldBank,newBank,AdjBank.stop,n',m',a,b,c,d,e,Nat.mul_comm n m] <;> omega

end CompressorRecords.IndexedStarts

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceProgress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local progress of the transposed AB scans

A bundle can be visited at a fixed count, interval or incidence ordinal
after any number of calls on other bundles. Its input fields and its own bank
suffice to continue the three stages from their verified prefixes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.IndexedStarts

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SliceRAM SliceSchedule
open _root_.OAI.Computability.VPVNP.CompressorRecords.IndexedStarts (adj_vals)
open _root_.OAI.Computability.VPVNP.CompressorRecords.IndexedStarts (adj_space)
open _root_.OAI.Computability.VPVNP.CompressorRecords.IndexedStarts (pair_space)

variable {w : ℕ}

theorem Cleared.keep {B : Word w} {m n k : ℕ} {mem out : Memory w} (hk : k ≤ m+n)
    (h : Cleared B k mem) (eqn : ∀ x, BankAt B m n x → out x = mem x) : Cleared B k out := by
  intro i hi
  rw [eqn _ (by dsimp [BankAt,capacity]; omega)]
  exact h i hi

theorem Frames.keep {B : Word w} {old new : List ℕ} {k : ℕ} {mem out : Memory w}
    (hk : k ≤ old.length*new.length) (h : Frames B old new k mem)
    (eqn : ∀ x, BankAt B old.length new.length x → out x = mem x) : Frames B old new k out := by
  constructor
  · intro j hj; rw [eqn _ (by dsimp [BankAt,capacity]; omega)]; exact h.lengths j hj
  · intro j hj hl
    rw [eqn _ (by dsimp [BankAt,capacity]; omega),eqn _ (by dsimp [BankAt,capacity]; omega)]
    exact h.offsets j hj hl

variable {B : Word w} {old new : List ℕ} {input : Fin 4 → Word w}
variable (space : Space input B old.length new.length)
local notation "m₀" => old.length
local notation "n₀" => new.length

include space

theorem Dirs.keep {k : ℕ} {mem out : Memory w} (hk : k ≤ m₀*n₀) (h : Dirs B old new k mem)
    (eqn : ∀ x, BankAt B m₀ n₀ x → out x = mem x) : Dirs B old new k out := by
  obtain ⟨hn,hm,_,hc,hr,hc',hr'⟩ := adj_vals space
  let q := adj B m₀ n₀
  have fit := space.fits
  dsimp [capacity] at fit
  have ho : (oldBank q).Fits := by
    constructor <;> simp only [oldBank,q,AdjBank.stop,hn,hm,hc,hr] <;> omega
  have hh : (newBank q).Fits := by
    constructor <;> simp only [newBank,q,AdjBank.stop,hn,hm,hc',hr',Nat.mul_comm n₀ m₀] <;> omega
  constructor
  · apply AdjBank.represents_congr ho h.oldRows
    · intro v _
      change _ ≤ (adj B m₀ n₀ 0).val; rw [hn]; exact adjPrefix_old_le _ hk
    · intro x hx; simp only [q,oldBank,AdjBank.Inside,AdjBank.stop,hn,hm,hc,hr] at hx
      exact eqn _ (by dsimp [BankAt,capacity]; omega)
  · apply AdjBank.represents_congr hh h.newRows
    · intro v _
      change _ ≤ (adj B m₀ n₀ 1).val; rw [hm]; exact adjPrefix_new_le _ hk
    · intro x hx; simp only [q,newBank,AdjBank.Inside,AdjBank.stop,hn,hm,hc',hr',Nat.mul_comm n₀ m₀] at hx
      exact eqn _ (by dsimp [BankAt,capacity]; omega)

theorem Dirs.zero {mem : Memory w} (h : Cleared B (m₀+n₀) mem) : Dirs B old new 0 mem := by
  obtain ⟨hn,hm,_,hc,_,hc',_⟩ := adj_vals space
  have hf := space.fits
  dsimp [capacity] at hf
  constructor
  · intro v hv
    change v.val < (adj B m₀ n₀ 1).val at hv
    rw [hm] at hv
    have addr : ((oldBank (adj B m₀ n₀)).count v).val = B.val+v.val := by
      change (B.val+v.val) % (2^w) = _
      exact Nat.mod_eq_of_lt (by omega)
    simp [rowRepresents,adjPrefix,addr]; exact ⟨h v.val (by omega), fun i => Fin.elim0 i⟩
  · intro v hv
    change v.val < (adj B m₀ n₀ 0).val at hv
    rw [hn] at hv
    have addr : ((newBank (adj B m₀ n₀)).count v).val = B.val+(m₀+v.val) := by
      rw [newBank,AdjBank.count,Fin.val_add,hc',Nat.mod_eq_of_lt (by omega),Nat.add_assoc]
    simp [rowRepresents,adjPrefix,addr]; exact ⟨h (m₀+v.val) (by omega), fun i => Fin.elim0 i⟩

omit space

private theorem single_exec {C : Type*} {P : BurstRAM.Program w C} {f : ℕ} {s : Word w}
    {mem : Memory w} {r : Report w}
    (h : runSegment P f (some s) mem (List.replicate 1 []) = some [r]) :
    execute P f (P.start s) mem [] = some r := by
  cases he : execute P f (P.start s) mem [] <;> simp [runSegment,he] at h
  exact congrArg some h

private theorem single (rs : List (Report w)) (h : rs.length = 1) : ∃ r, rs = [r] := by
  cases rs with
  | nil => simp at h
  | cons r rs => exact ⟨r,by simp [List.eq_nil_iff_length_eq_zero.mpr (by simpa using h)]⟩

include space

theorem clear_one (k : Fin (m₀+n₀)) (mem : Memory w) (h : Cleared B k.val mem) :
    let idx := Fin.ofNat (2^w) k.val
    let M := (template clearOps 0).instantiate w (fun _ => B)
    ∃ r, execute M.program 8 (M.program.start idx) mem [] = some r ∧ r.result = some (idx+1) ∧
      Cleared B (k.val+1) (after mem r.events) ∧
      ∀ x, ¬ BankAt B m₀ n₀ x → after mem r.events x = mem x := by
  intro idx M
  have hf := space.fits
  dsimp [capacity] at hf
  have hi := k.isLt
  have hv : idx.val = k.val := Nat.mod_eq_of_lt (by omega)
  have ha : (B+idx).val = B.val+k.val := by rw [Fin.val_add,hv,Nat.mod_eq_of_lt (by omega)]
  refine ⟨clearReport B idx,clearVisit_native _ _ _,rfl,?_,?_⟩
  · intro j hj
    change writeMemory mem (B+idx) 0 (B.val+j) = 0
    by_cases he : j = k.val
    · simp [writeMemory,ha,he]
    · simpa [writeMemory,ha,he] using h j (by omega)
  · intro x hx
    change writeMemory mem (B+idx) 0 x = mem x
    exact ite_eq_right (fun e => hx (by rw [e,ha]; dsimp [BankAt,capacity]; omega))

theorem frame_one (k : Fin (m₀*n₀)) (mem : Memory w) (hs : old.sum < 2^w) (ht : new.sum < 2^w)
    (reads : Inputs (pair input B m₀ n₀) old new mem) (clear : Cleared B (m₀+n₀) mem)
    (h : Frames B old new k.val mem) :
    let idx := Fin.ofNat (2^w) k.val
    let M := IndexedPair.table.instantiate w (pair input B m₀ n₀)
    ∃ r, execute M.program 38 (M.program.start idx) mem [] = some r ∧ r.result = some (Fin.ofNat _ (k.val+1)) ∧
      (Cleared B (m₀+n₀) (after mem r.events) ∧ Frames B old new (k.val+1) (after mem r.events)) ∧
      ∀ x, ¬ BankAt B m₀ n₀ x → after mem r.events x = mem x := by
  intro idx M
  let p := pair input B m₀ n₀
  have hf := space.fits
  dsimp [capacity] at hf
  have hp : (p 5).val = B.val+m₀+n₀ := Nat.mod_eq_of_lt (by omega)
  have ready : FramesAt p old new mem mem k.val := by
    exact ⟨reads,fun j hj => hp ▸ h.lengths j hj,fun j hj hl => hp ▸ h.offsets j hj hl,fun _ _ => rfl⟩
  obtain ⟨rs,run,post,ret,len,_,_⟩ := frameSegment_run (pair_space space) hs ht ready 1 k.isLt
  obtain ⟨r,rfl⟩ := single rs len
  simp only [eventLog,List.flatMap_singleton] at post
  change FramesAt p old new mem (after mem r.events) (k.val+1) at post
  refine ⟨r,single_exec run,ret,⟨?_,?_⟩,?_⟩
  · intro j hj; rw [post.outside _ (Or.inl (by rw [hp]; omega))]; exact clear j hj
  · exact ⟨fun j hj => hp ▸ post.lengths j hj,fun j hj hl => hp ▸ post.offsets j hj hl⟩
  · intro x hx
    apply post.outside
    dsimp [BankAt,capacity] at hx
    rw [hp]; have := k.isLt; omega

theorem refs_one (k : Fin (m₀*n₀)) (mem : Memory w) (frames : Frames B old new (m₀*n₀) mem)
    (dirs : Dirs B old new k.val mem) :
    let idx := Fin.ofNat (2^w) k.val
    let M := adjTemplate.instantiate w (adj B m₀ n₀)
    ∃ r, execute M.program 36 (M.program.start idx) mem [] = some r ∧ r.result = some (Fin.ofNat _ (k.val+1)) ∧
      (Frames B old new (m₀*n₀) (after mem r.events) ∧ Dirs B old new (k.val+1) (after mem r.events)) ∧
      ∀ x, ¬ BankAt B m₀ n₀ x → after mem r.events x = mem x := by
  intro idx M
  let q := adj B m₀ n₀
  let len := fun j => (sliceAt old new j).length
  obtain ⟨hn,hm,hf,hc,hr,hc',hr'⟩ := adj_vals space
  have sq : AdjRegions q := adj_space space
  have ready : AdjAt q len mem mem k.val := by
    refine ⟨?_,?_,fun _ _ _ => rfl⟩
    · simpa only [q,hn] using dirs.oldRows
    · simpa only [q,hn] using dirs.newRows
  have lengths (j : ℕ) (hj : j < (q 1).val*(q 0).val) : (mem ((q 2).val+3*j+2)).val = len j := by
    simpa only [q,hf] using frames.lengths j (by simpa only [q,hm,hn] using hj)
  obtain ⟨rs,run,post,ret,size,_,_⟩ := adjSegment_run sq lengths ready 1 (by simpa only [q,hm,hn] using Nat.succ_le_of_lt k.isLt)
  obtain ⟨r,rfl⟩ := single rs size
  simp only [eventLog,List.flatMap_singleton] at post
  change AdjAt q len mem (after mem r.events) (k.val+1) at post
  have same (x : ℕ) (lo : B.val+m₀+n₀ ≤ x) (up : x < B.val+m₀+n₀+3*(m₀*n₀)) :
      after mem r.events x = mem x := post.frame_eq sq (by simpa only [q,hf] using lo)
        (by simpa only [q,hm,hn,hf] using up)
  refine ⟨r,single_exec run,ret,⟨?_,?_⟩,?_⟩
  · constructor
    · intro j hj; rw [same _ (by omega) (by omega)]; exact frames.lengths j hj
    · intro j hj hl; rw [same _ (by omega) (by omega),same _ (by omega) (by omega)]; exact frames.offsets j hj hl
  · exact ⟨by simpa only [q,hn] using post.oldRows,by simpa only [q,hn] using post.newRows⟩
  · intro x hx
    dsimp [BankAt,capacity] at hx
    apply post.outside <;>
      simp only [oldBank,newBank,q,AdjBank.Inside,AdjBank.stop,hn,hm,hc,hr,hc',hr',Nat.mul_comm n₀ m₀] <;> omega

end CompressorRecords.IndexedStarts

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Whole-level calendar visits for the shrinking AB slice bank

Each fixed field count or rank pair contributes one catalog visit. The global
cursor ranges over assigned bundles. Register operands are computed from
that ordinal and the level's four sorted width/offset heads.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM PhaseRecipe BlockPlanner
open IndexedStarts ShrinkABSliceTable SliceRAM
open scoped Fin.CommRing

variable {w : ℕ}

variable (I : Inputs) (pub : Fin 5 → Word w) (s : Word w) (mem : Memory w)


private theorem affine {k : ℕ} (par : Fin k → Affine) (j : Fin k) (id : ℕ) (row : Word w) (m : Memory w) :
    FlatRows.value (fun _ => false) (evaluated pub s mem par id) row m j.castSucc =
      (par j).1.eval pub s mem+row*(par j).2.eval pub s mem := by
  simp [FlatRows.value,FlatRows.addr,evaluated,arguments,FlatRows.field,Expr.eval]

private theorem local_val {k : ℕ} (par : Fin k → Affine) (id : ℕ) (row : Word w) (m : Memory w) :
    FlatRows.value (fun _ => false) (evaluated pub s mem par id) row m (Fin.last k) = (id : Word w) := by
  simp [FlatRows.value,FlatRows.addr,evaluated,arguments,FlatRows.field,Expr.eval,constant]

private theorem bank_add (B i cap offset : ℕ) :
    (B : Word w)+(offset : Word w)+(i : Word w)*(cap : Word w) = Fin.ofNat _ (B+i*cap+offset) := by
  change _ = ((B+i*cap+offset : ℕ) : Word w)
  push_cast <;> ring

variable {t p : Fin 5 → Word w} {rows first : ℕ}
variable (D : Describes I pub s mem t p rows first)
include D

theorem clear_operands (m n id row : ℕ) (m' : Memory w) :
    (fun j : Fin 1 => FlatRows.value (fun _ => false) (evaluated pub s mem (clearParams I m n) id)
      (row : Word w) m' j.castSucc) = (fun _ => bank first m n row) := by
  funext j
  rw [affine]
  change I.firstBank.eval pub s mem+0+(row : Word w)*((capacity m n : ℕ) : Word w) = _
  rw [D.start,add_zero]
  change _ = ((first+row*capacity m n : ℕ) : Word w)
  push_cast; rfl

theorem pair_operands {m n : ℕ} (L : Layout t p rows m n first) (id : ℕ) (i : Fin rows) (m' : Memory w) :
    (fun j : Fin 6 => FlatRows.value (fun _ => false) (evaluated pub s mem (pairParams I m n) id)
      (i.val : Word w) m' j.castSucc) = IndexedStarts.pair (columns t p i.val) (bank first m n i.val) m n := by
  funext j
  rw [affine]
  have hb := bank_val L i
  fin_cases j
  · simp [pairParams,constant,IndexedStarts.pair,Expr.eval]
  · change I.oldStarts.eval pub s mem+_ * I.oldStride.eval pub s mem = Fin.ofNat _ ((t 3).val+i.val*(t 1).val)
    rw [D.oldStarts,D.oldStride]; change _ = (((t 3).val+i.val*(t 1).val : ℕ) : Word w); push_cast; rfl
  · change I.oldWidths.eval pub s mem+_ * I.oldStride.eval pub s mem = Fin.ofNat _ ((t 2).val+i.val*(t 1).val)
    rw [D.oldWidths,D.oldStride]; change _ = (((t 2).val+i.val*(t 1).val : ℕ) : Word w); push_cast; rfl
  · change I.newStarts.eval pub s mem+_ * I.newStride.eval pub s mem = Fin.ofNat _ ((p 4).val+i.val*(p 1).val)
    rw [D.newStarts,D.newStride]; change _ = (((p 4).val+i.val*(p 1).val : ℕ) : Word w); push_cast; rfl
  · change I.newWidths.eval pub s mem+_ * I.newStride.eval pub s mem = Fin.ofNat _ ((p 3).val+i.val*(p 1).val)
    rw [D.newWidths,D.newStride]; change _ = (((p 3).val+i.val*(p 1).val : ℕ) : Word w); push_cast; rfl
  · change I.firstBank.eval pub s mem+((m+n : ℕ) : Word w)+(i.val : Word w)*((capacity m n : ℕ) : Word w) =
      Fin.ofNat _ ((bank (w := w) first m n i.val).val+m+n)
    rw [D.start,hb,bank_add]; congr 1; omega

theorem refs_operands {m n : ℕ} (L : Layout t p rows m n first) (id : ℕ) (i : Fin rows) (m' : Memory w) :
    (fun j : Fin 7 => FlatRows.value (fun _ => false) (evaluated pub s mem (refParams I m n) id)
      (i.val : Word w) m' j.castSucc) = IndexedStarts.adj (bank first m n i.val) m n := by
  funext j
  rw [affine]
  have hb := bank_val L i
  have fieldVal (o : ℕ) : (bankField I m n o).1.eval pub s mem+(i.val : Word w)*(bankField I m n o).2.eval pub s mem =
      Fin.ofNat (2^w) ((bank (w := w) first m n i.val).val+o) := by
    change I.firstBank.eval pub s mem+(o : Word w)+(i.val : Word w)*(capacity m n : Word w) = _
    rw [D.start,bank_add,hb]
  fin_cases j
  · change (n : Word w)+(i.val : Word w)*0 = Fin.ofNat _ n; simp
  · change (m : Word w)+(i.val : Word w)*0 = Fin.ofNat _ m; simp
  · apply (fieldVal (m+n)).trans; congr 1; omega
  · apply (fieldVal 0).trans; exact Fin.ext (Nat.mod_eq_of_lt (bank (w := w) first m n i.val).isLt)
  · apply (fieldVal (m+n+3*(m*n))).trans; congr 1; omega
  · exact fieldVal m
  · apply (fieldVal (m+n+4*(m*n))).trans; congr 1; omega

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceVisits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native whole-bundle segments of the AB calendar -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM BlockPlanner
open ShrinkABSliceTable IndexedStarts SliceRAM

variable {w m n rows first : ℕ}

private theorem stage_flat (I : Inputs) (j : Stage m n) :
    stage I j = flat j.pass.table I (j.affineParams I) j.localIdx := by cases j <;> rfl

variable (I : Inputs) (pub : Fin 5 → Word w) (state : Word w) (ref : Memory w)
variable {t p : Fin 5 → Word w} (L : Layout t p rows m n first) (D : Describes I pub state ref t p rows first)

open scoped Fin.CommRing

include L D

private theorem local_data (j : Stage m n) (i : Fin rows) (mem : Memory w) :
    (fun x : Fin j.pass.params =>
      FlatRows.value (fun _ => false) (evaluated pub state ref (j.affineParams I) j.localIdx)
        (i.val : Word w) mem x.castSucc) = j.data t p i first := by
  cases j with
  | clear v => exact clear_operands I pub state ref D _ _ _ _ _
  | pair v => exact pair_operands I pub state ref D L _ _ _
  | refs v => exact refs_operands I pub state ref D L _ _ _

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe (local_val)

/-- Lifting one local instruction-table execution to the calendar's global
bundle cursor preserves its entire memory effect. -/
theorem one (j : Stage m n) (i : Fin rows) (mem : Memory w) (cap : ℕ) (hcap : 95 ≤ cap) (r : Report w)
    (run : let M := j.pass.table.instantiate w (j.data t p i first)
      execute M.program j.fuel (M.program.start (j.localIdx : Word w)) mem [] = some r)
    (ret : r.result.isSome) :
    let v := stage I j
    let P := (v.worker.table.instantiate w (fun a => (v.params a).eval pub state ref)).program
    ∃ s, execute P cap (P.start (i.val : Word w)) mem [] = some s ∧
      s.result = some (Fin.ofNat _ (i.val+1)) ∧ after mem s.events = after mem r.events := by
  rw [stage_flat]
  let a := evaluated pub state ref (j.affineParams I) j.localIdx
  let row : Word w := i.val
  let t' := FlatRows.events (fun _ => false) a row mem
  let flatProg := ((FlatRows.compile j.pass.table (fun _ => false)).instantiate w a).program
  let s' : Report w := ⟨t'++r.events, some (row+1)⟩
  change ∃ s, execute flatProg cap (flatProg.start row) mem [] = some s ∧ _ ∧ _
  have ld := local_data I pub state ref L D j i mem
  have result := FlatRows.execute_flat j.pass.table (fun _ => false) a row mem [] j.fuel
  dsimp only at result
  rw [ld,local_val pub state ref (j.affineParams I) j.localIdx row mem,run,Option.map_some] at result
  have hs : r.result.map (fun _ => row+1) = some (row+1) := by
    cases hr : r.result <;> simp [hr] at ret ⊢
  rw [hs] at result
  have hlim : j.fuel+(3+7*(j.pass.params+1)) ≤ cap := by
    cases j <;> dsimp [Stage.fuel,Stage.pass] <;> omega
  have hdone := execute_extend result (cap-(j.fuel+(3+7*(j.pass.params+1))))
  rw [Nat.add_sub_of_le hlim] at hdone
  refine ⟨s',hdone,?_,?_⟩
  · apply congrArg some
    change (i.val : Word w)+1 = ((i.val+1 : ℕ) : Word w)
    push_cast; rfl
  · have hm := (FlatRows.events_cost (fun _ => false) a row mem).2.2.1
    change List.foldl update mem (t'++r.events) = _
    rw [List.foldl_append,show List.foldl update mem t' = mem from hm]; rfl

omit D

/-- Distinct bundle ordinals have disjoint output banks, including when the
fixed shape has zero occupied fields. -/
theorem banks_disjoint {i j : Fin rows} (h : i ≠ j) (x : ℕ)
    (hx : BankAt (bank (w := w) first m n i.val) m n x) :
    ¬ BankAt (bank (w := w) first m n j.val) m n x := by
  intro hy
  have hn : i.val ≠ j.val := fun eqn => h (Fin.ext eqn)
  simp only [BankAt,bank_val L i,bank_val L j] at hx hy
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · have h := Nat.mul_le_mul_right (capacity m n) hlt
    rw [Nat.succ_mul] at h; omega
  · have h := Nat.mul_le_mul_right (capacity m n) hlt
    rw [Nat.succ_mul] at h; omega

include D

/-- Every whole-level visit threads actual native reports through the banks
and preserves the shared inputs. -/
theorem phase_run (j : Stage m n) (cap : ℕ) (hcap : 95 ≤ cap)
    (shared : Memory w → Prop) (before done : Fin rows → Memory w → Prop)
    (keepShared : ∀ i : Fin rows, ∀ mem out, shared mem →
      (∀ x, ¬ BankAt (bank (w := w) first m n i.val) m n x → out x = mem x) → shared out)
    (keepB : ∀ i mem out, before i mem →
      (∀ x, BankAt (bank (w := w) first m n i.val) m n x → out x = mem x) → before i out)
    (keepD : ∀ i mem out, done i mem →
      (∀ x, BankAt (bank (w := w) first m n i.val) m n x → out x = mem x) → done i out)
    (localStep : ∀ i : Fin rows, ∀ mem, shared mem → before i mem →
      let M := j.pass.table.instantiate w (j.data t p i first)
      ∃ r, execute M.program j.fuel (M.program.start (j.localIdx : Word w)) mem [] = some r ∧
        r.result.isSome ∧ done i (after mem r.events) ∧
        ∀ x, ¬ BankAt (bank (w := w) first m n i.val) m n x → after mem r.events x = mem x)
    (mem : Memory w) (hs : shared mem) (hb : ∀ i, before i mem) :
    ∃ rs, Source I pub state ref rows cap j mem rs ∧ shared (after mem (eventLog rs)) ∧
      ∀ i, done i (after mem (eventLog rs)) := by
  let v := stage I j
  let P := (v.worker.table.instantiate w (fun a => (v.params a).eval pub state ref)).program
  have worker (i : Fin rows) (st : Memory w) (h₁ : shared st) (h₂ : before i st) :
      ∃ r, execute P cap (P.start (Fin.ofNat _ i.val)) st [] = some r ∧
        r.result = some (Fin.ofNat _ (i.val+1)) ∧ shared (after st r.events) ∧ done i (after st r.events) ∧
        ∀ x, ¬ BankAt (bank (w := w) first m n i.val) m n x → after st r.events x = st x := by
    obtain ⟨r,run,ret,hd,frame⟩ := localStep i st h₁ h₂
    obtain ⟨s,hr,hc,hm⟩ := one I pub state ref L D j i st cap hcap r run ret
    exact ⟨s,hr,hc,hm ▸ keepShared i st _ h₁ frame,hm ▸ hd,hm ▸ frame⟩
  obtain ⟨rs,run,_,_,hs',hd,_⟩ := FlatRows.scan P cap rows shared (fun i => BankAt (bank first m n i.val) m n)
    (banks_disjoint L) before done keepB keepD worker mem hs hb
  exact ⟨rs,run,hs',hd⟩

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceCalendar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological realization of the fixed AB slice calendar

Every visit scans all bundles. The old and new ranks are fixed by the visit,
so each call computes its addresses from the current bundle ordinal. After
the count, interval and incidence visits, each bundle has its exact interval
frames and both compact endpoint lists in the common memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM Compression Compression.PackingData PrimedStackRAM ShrinkSliceArrays
open ShrinkABSliceTable IndexedStarts

variable {w m n rows first : ℕ}

private theorem fin_walk {J : Type*} {source : J → Memory w → List (Report w) → Prop} {k : ℕ}
    (label : Fin k → J) (inv : ℕ → Memory w → Prop) (mem : Memory w) (start : inv 0 mem)
    (step : ∀ j : Fin k, ∀ mem, inv j.val mem →
      ∃ rs, source (label j) mem rs ∧ inv (j.val+1) (after mem (eventLog rs))) :
    ∃ rs, SourceWalk source ((List.finRange k).map label) mem rs ∧ inv k (after mem (eventLog rs)) := by
  let js := (List.finRange k).map label
  have len : js.length = k := by simp [js]
  have hstep (i : Fin js.length) (st : Memory w) (h : inv (0+i.val) st) :
      ∃ rs, source js[i.val] st rs ∧ inv (0+i.val+1) (after st (eventLog rs)) := by
    let j := i.cast len
    have he : js[i.val] = label j := by simp [js,j]; rfl
    rw [he,Nat.zero_add]
    exact step j st (by change inv i.val st; simpa only [Nat.zero_add] using h)
  simpa only [len,Nat.zero_add] using FlatRows.walk js inv 0 mem start hstep

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceTable (before)

variable (I : Inputs) (pub : Fin 5 → Word w) (state : Word w) (ref : Memory w)
variable {t p : Fin 5 → Word w} (L : Layout t p rows m n first) (D : Describes I pub state ref t p rows first)

include L D

/-- Exact worker runs for all field ordinals in the fixed catalog. The bank
and frame addresses are the same as the native row-major descriptor builder. -/
theorem run (old new : Fin rows → List ℕ) (om : ∀ i, (old i).length = m) (nm : ∀ i, (new i).length = n)
    (hs : ∀ i, (old i).sum < 2^w) (ht : ∀ i, (new i).sum < 2^w)
    (start : Memory w)
    (reads : ∀ i : Fin rows, SliceSchedule.Inputs (IndexedStarts.pair (columns t p i.val) (bank first m n i.val) m n)
      (old i) (new i) start)
    (cap : ℕ) (hcap : 95 ≤ cap) :
    ∃ rs, SourceWalk (Source I pub state ref rows cap) (phases m n) start rs ∧
      (∀ i : Fin rows, IndexedStarts.Stored (bank first m n i.val) (old i) (new i) (after start (eventLog rs))) ∧
      ∀ x, x < first ∨ first+rows*capacity m n ≤ x → after start (eventLog rs) x = start x := by
  let B (i : Fin rows) := bank (w := w) first m n i.val
  let src := Source (m := m) (n := n) I pub state ref rows cap
  let Shared (mem : Memory w) := ∀ x, x < first ∨ first+rows*capacity m n ≤ x → mem x = start x
  have shared : Shared start := fun _ _ => rfl
  have sp (i : Fin rows) : Space (columns t p i.val) (B i) (old i).length (new i).length :=
    by simpa only [om i,nm i] using ShrinkABSliceTable.space L i
  have retain (i : Fin rows) (mem out : Memory w) (h : Shared mem)
      (outside : ∀ x, ¬ BankAt (B i) m n x → out x = mem x) : Shared out := by
    intro x hx
    have hv := bank_val L i
    change (B i).val = _ at hv
    have hi := Nat.mul_le_mul_right (capacity m n) i.isLt
    rw [Nat.succ_mul] at hi
    exact (outside x (by dsimp only [BankAt]; omega)).trans (h x hx)
  have inp (i : Fin rows) (mem : Memory w) (h : Shared mem) :
      SliceSchedule.Inputs (IndexedStarts.pair (columns t p i.val) (B i) (old i).length (new i).length)
        (old i) (new i) mem := by
    rw [om i,nm i]
    have eqn (c : Fin 4) (j : ℕ) (hj : j < (if c.val < 2 then m else n)) :
        mem (((columns t p i.val) c).val+j) = start (((columns t p i.val) c).val+j) :=
      h _ (Or.inl (by have := before L i c; omega))
    constructor <;> intro j hj
    · exact (congrArg Fin.val (eqn 0 j (om i ▸ hj))).trans ((reads i).oldStart _ hj)
    · exact (congrArg Fin.val (eqn 1 j (om i ▸ hj))).trans ((reads i).oldWidth _ hj)
    · exact (congrArg Fin.val (eqn 2 j (nm i ▸ hj))).trans ((reads i).newStart _ hj)
    · exact (congrArg Fin.val (eqn 3 j (nm i ▸ hj))).trans ((reads i).newWidth _ hj)
  let C (k : ℕ) (i : Fin rows) (mem : Memory w) := Cleared (B i) k mem
  let F (k : ℕ) (i : Fin rows) (mem : Memory w) := Frames (B i) (old i) (new i) k mem
  let R (k : ℕ) (i : Fin rows) (mem : Memory w) := Dirs (B i) (old i) (new i) k mem
  let State (pred : Fin rows → Memory w → Prop) (mem : Memory w) := Shared mem ∧ ∀ i, pred i mem
  have ck {k} (hk : k ≤ m+n) (i : Fin rows) (mem out : Memory w) (h : C k i mem)
      (eqn : ∀ x, BankAt (B i) m n x → out x = mem x) : C k i out := h.keep hk eqn
  have fk {k} (hk : k ≤ m*n) (i : Fin rows) (mem out : Memory w) (h : F k i mem)
      (eqn : ∀ x, BankAt (B i) m n x → out x = mem x) : F k i out :=
    h.keep (om i ▸ nm i ▸ hk) (om i ▸ nm i ▸ eqn)
  have rk {k} (hk : k ≤ m*n) (i : Fin rows) (mem out : Memory w) (h : R k i mem)
      (eqn : ∀ x, BankAt (B i) m n x → out x = mem x) : R k i out :=
    h.keep (sp i) (om i ▸ nm i ▸ hk) (om i ▸ nm i ▸ eqn)
  have clearStep (j : Fin (m+n)) (mem : Memory w) (cur : State (C j.val) mem) :
      ∃ rs, src (.clear j) mem rs ∧ State (C (j.val+1)) (after mem (eventLog rs)) := by
    apply phase_run I pub state ref L D (.clear j) cap hcap Shared (C j.val) (C (j.val+1)) retain
      (ck j.isLt.le) (ck j.isLt) _ mem cur.1 cur.2
    intro i st _ prev
    let k : Fin ((old i).length+(new i).length) := ⟨j.val,by rw [om i,nm i]; exact j.isLt⟩
    obtain ⟨r,hr,he,hd,hframe⟩ := clear_one (sp i) k st prev
    exact ⟨r,hr,he ▸ rfl,hd,by simpa only [om i,nm i] using hframe⟩
  obtain ⟨clears,cr,cleared⟩ := fin_walk (Stage.clear (m := m) (n := n)) (fun k => State (C k)) start
    ⟨shared,fun _ _ hj => by omega⟩ clearStep
  let firstMem := after start (eventLog clears)
  let CF (k : ℕ) (i : Fin rows) (mem : Memory w) := C (m+n) i mem ∧ F k i mem
  have keepCF {k} (hk : k ≤ m*n) (i : Fin rows) (mem out : Memory w) (h : CF k i mem)
      (eqn : ∀ x, BankAt (B i) m n x → out x = mem x) : CF k i out :=
    ⟨ck le_rfl i _ _ h.1 eqn,fk hk i _ _ h.2 eqn⟩
  have pairStep (j : Fin (m*n)) (mem : Memory w) (cur : State (CF j.val) mem) :
      ∃ rs, src (.pair j) mem rs ∧ State (CF (j.val+1)) (after mem (eventLog rs)) := by
    apply phase_run I pub state ref L D (.pair j) cap hcap Shared (CF j.val) (CF (j.val+1)) retain
      (keepCF j.isLt.le) (keepCF j.isLt) _ mem cur.1 cur.2
    intro i st sh prev
    let k : Fin ((old i).length*(new i).length) := ⟨j.val,by rw [om i,nm i]; exact j.isLt⟩
    obtain ⟨r,hr,he,hd,hframe⟩ := frame_one (sp i) k st (hs i) (ht i) (inp i st sh)
      (om i ▸ nm i ▸ prev.1) prev.2
    dsimp only [k] at hr hd he
    rw [om i,nm i] at hr hframe
    exact ⟨r,hr,he ▸ rfl,⟨by simpa only [om i,nm i] using hd.1,hd.2⟩,hframe⟩
  obtain ⟨pairs,pr,framed⟩ := fin_walk (Stage.pair (m := m) (n := n)) (fun k => State (CF k)) firstMem
    ⟨cleared.1,fun i => ⟨cleared.2 i,fun _ hj => by omega,fun _ hj _ => by omega⟩⟩ pairStep
  let secondMem := after firstMem (eventLog pairs)
  let FR (k : ℕ) (i : Fin rows) (mem : Memory w) := F (m*n) i mem ∧ R k i mem
  have keepFR {k} (hk : k ≤ m*n) (i : Fin rows) (mem out : Memory w) (h : FR k i mem)
      (eqn : ∀ x, BankAt (B i) m n x → out x = mem x) : FR k i out :=
    ⟨fk le_rfl i _ _ h.1 eqn,rk hk i _ _ h.2 eqn⟩
  have refStep (j : Fin (m*n)) (mem : Memory w) (cur : State (FR j.val) mem) :
      ∃ rs, src (.refs j) mem rs ∧ State (FR (j.val+1)) (after mem (eventLog rs)) := by
    apply phase_run I pub state ref L D (.refs j) cap hcap Shared (FR j.val) (FR (j.val+1)) retain
      (keepFR j.isLt.le) (keepFR j.isLt) _ mem cur.1 cur.2
    intro i st _ prev
    let k : Fin ((old i).length*(new i).length) := ⟨j.val,by rw [om i,nm i]; exact j.isLt⟩
    obtain ⟨r,hr,he,hd,hframe⟩ := refs_one (sp i) k st (om i ▸ nm i ▸ prev.1) prev.2
    dsimp only [k] at hr hd he
    rw [om i,nm i] at hr hframe
    exact ⟨r,hr,he ▸ rfl,⟨by simpa only [om i,nm i] using hd.1,hd.2⟩,hframe⟩
  obtain ⟨refs,rr,final⟩ := fin_walk (Stage.refs (m := m) (n := n)) (fun k => State (FR k)) secondMem
    ⟨framed.1,fun i => ⟨(framed.2 i).2,Dirs.zero (sp i) (om i ▸ nm i ▸ (framed.2 i).1)⟩⟩ refStep
  have firstTwo := cr.append pr
  have second : after start (eventLog (clears++pairs)) = secondMem := SourceWalk.after_append ..
  have all := firstTwo.append (second ▸ rr)
  have replay : after start (eventLog ((clears++pairs)++refs)) = after secondMem (eventLog refs) := by
    rw [SourceWalk.after_append,second]
  refine ⟨(clears++pairs)++refs,all,?_,replay ▸ final.1⟩
  rw [replay]
  intro i
  obtain ⟨frames,dirs⟩ := final.2 i
  rw [← om i,← nm i] at frames dirs
  exact ⟨frames.lengths,frames.offsets,dirs.oldRows,dirs.newRows⟩

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceTransport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transporting native source runs across scheduler writes

The online calendar changes its control cells between calls. If the
original reports read only data cells, the same worker produces exactly
the same reports in any memory agreeing on those cells. Every prefix of
the run preserves the data agreement. A separate write condition preserves
the scheduler's control cells throughout the source scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceTransport

open BurstRAM
variable {w : ℕ}

theorem Agree.update {data : ℕ → Prop} {m m' : Memory w} (h : Agree data m m') (e : Event w) :
    Agree data (update m e) (update m' e) := by
  intro i hi
  cases e <;> simp only [BurstRAM.update,writeMemory]
  all_goals first | exact h i hi | split <;> first | rfl | exact h i hi

theorem Agree.after {data : ℕ → Prop} {m m' : Memory w} (h : Agree data m m') (es : List (Event w)) :
    Agree data (after m es) (after m' es) := by
  induction es generalizing m m' with
  | nil => exact h
  | cons e es ih => exact ih (h.update e)

theorem Reads.tail {data : ℕ → Prop} {e : Event w} {es : List (Event w)} (h : Reads data (e::es)) :
    Reads data es := fun a v hv ↦ h a v (List.mem_cons_of_mem e hv)

theorem correct {data : ℕ → Prop} {m m' : Memory w} {es : List (Event w)}
    (agree : Agree data m m') (reads : Reads data es) (ok : Correct m es) : Correct m' es := by
  induction es generalizing m m' with
  | nil => trivial
  | cons e es ih =>
    have tail := reads.tail
    cases e with
    | read a v => exact ⟨ok.1.trans (agree _ (reads a v (List.mem_cons_self))), ih agree tail ok.2⟩
    | tick => exact ih (agree.update .tick) tail ok
    | choice b => exact ih (agree.update (.choice b)) tail ok
    | write a v => exact ih (agree.update (.write a v)) tail ok

/-- The sequence of native calls is identical under any changes to addresses
outside its read region. Private state resets and branch choices are included. -/
theorem segment {C : Type*} {P : Program w C} {fuel s m m' bs rs} {data : ℕ → Prop}
    (run : runSegment P fuel s m bs = some rs) (agree : Agree data m m') (reads : Reads data (eventLog rs)) :
    runSegment P fuel s m' bs = some rs ∧ Agree data (after m (eventLog rs)) (after m' (eventLog rs)) := by
  obtain ⟨calls,ok,choices⟩ := (runSegment_iff ..).mp run
  exact ⟨(runSegment_iff ..).mpr ⟨calls,correct agree reads ok,choices⟩,agree.after _⟩

end CompressorRecords.SourceTransport

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceReads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External reads of a whole-level AB slice visit

Clear reads no cell. Pair tests read the two width and two start columns.
Incidence reads the frame length and at most two counts in the current
bundle's bank. These bounds hold even for arbitrary contents of those
cells. The global-row prologue consists entirely of private operations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport IndexedStarts ShrinkABSliceTable SliceRAM
open scoped Fin.CommRing

variable {w m n rows first : ℕ} {data : ℕ → Prop}

open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (execute_reads)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (execute_stores)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (reads)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (wordStores)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM (appendEvents)
open _root_.OAI.Computability.VPVNP.CompressorRecords.IndexedStarts (adj_vals)
open _root_.OAI.Computability.VPVNP.CompressorRecords.IndexedStarts (adj_space)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceSchedule (indices_lt)

private theorem pair_log (p : Fin 6 → Word w) (id : Word w) (mem : Memory w)
    (ok : data (p 1+IndexedPair.oldIndex p id).val ∧ data (p 2+IndexedPair.oldIndex p id).val ∧
      data (p 3+IndexedPair.newIndex p id).val ∧ data (p 4+IndexedPair.newIndex p id).val) :
    let M := IndexedPair.table.instantiate w p
    ∃ r, execute M.program 38 (M.program.start id) mem [] = some r ∧ r.result.isSome ∧ Reads data r.events := by
  intro M
  change ∃ r, execute (IndexedPair.table.instantiate w p).program 38 _ _ _ = some r ∧ _
  rw [execute_reads p id mem 14,execute_stores p id mem _ rfl rfl]
  refine ⟨_,rfl,rfl,?_⟩
  intro a v h
  change Event.read a v ∈ reads p id mem ++ wordStores _ _ _ _ _ at h
  rcases List.mem_append.mp h with rd|wr
  · simp [reads] at rd
    rcases rd with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    exacts [ok.1,ok.2.1,ok.2.2.1,ok.2.2.2]
  · have noRead (b s t lo hi : Word w) : Event.read a v ∉ wordStores b s t lo hi := by
      by_cases e : lo < hi <;> simp [wordStores,e]
    exact (noRead _ _ _ _ _ wr).elim

private theorem ref_log (q : Fin 7 → Word w) (id : Word w) (mem : Memory w)
    (ok : data (adjFrameLength q id).val ∧ data (adjOldCount q (id/q 0)).val ∧
      data (adjNewCount q (id%q 0)).val) : Reads data (adjEvents q mem id) := by
  intro a v h
  by_cases hz : mem (adjFrameLength q id).val = 0 <;> simp [adjEvents,hz,appendEvents] at h
  · exact h.1.symm ▸ ok.1
  · rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    exacts [ok.1,ok.2.1,ok.2.2]

private theorem core_log (input : Fin 4 → Word w) (B : Word w) (s : Space input B m n)
    (src : ∀ (c : Fin 4) j, j < (if c.val < 2 then m else n) → data ((input c).val+j))
    (bankOk : ∀ x, B.val ≤ x → x < B.val+capacity m n → data x) (j : Stage m n) (mem : Memory w) :
    let par : Fin j.pass.params → Word w := match j with
      | .clear _ => fun _ => B | .pair _ => IndexedStarts.pair input B m n | .refs _ => adj B m n
    let M := j.pass.table.instantiate w par
    ∃ r, execute M.program j.fuel (M.program.start (j.localIdx : Word w)) mem [] = some r ∧
      r.result.isSome ∧ Reads data r.events := by
  cases j with
  | clear k =>
    exact ⟨_,clearVisit_native B _ _,rfl,fun a v h => by simp [clearReport] at h⟩
  | pair k =>
    let p := IndexedStarts.pair input B m n
    let id : Word w := (k.val : Word w)
    have room := s.fits
    unfold capacity at room
    have hk : id.val = k.val := Nat.mod_eq_of_lt (by have := k.isLt; omega)
    have hn : (p 0).val = n := Nat.mod_eq_of_lt (by omega)
    obtain ⟨old,new⟩ := indices_lt k.isLt
    have lo := (IndexedPair.oldIndex_val p id).trans (by rw [hk,hn])
    have hi := (IndexedPair.newIndex_val p id).trans (by rw [hk,hn])
    have cell (c : Fin 4) (e : Word w) (h : e.val < (if c.val < 2 then m else n)) : data (input c+e).val := by
      have fits := s.reads c
      rw [Fin.val_add,Nat.mod_eq_of_lt (by have := B.isLt; omega)]
      exact src c e.val h
    exact pair_log p id mem ⟨cell 0 _ (lo ▸ old),cell 1 _ (lo ▸ old),cell 2 _ (hi ▸ new),cell 3 _ (hi ▸ new)⟩
  | refs k =>
    let q := adj B m n
    let id : Word w := (k.val : Word w)
    obtain ⟨hn,hm,hf,_,_,hcn,_⟩ := adj_vals s
    have room := s.fits
    unfold capacity at room
    have hk : id.val = k.val := Nat.mod_eq_of_lt (by have := k.isLt; omega)
    have bounded : id.val < (q 1).val*(q 0).val := by rw [hk,hm,hn]; exact k.isLt
    have hf' := adjFrameLength_val (adj_space s) bounded
    obtain ⟨old,new⟩ := indices_lt k.isLt
    have co : (adjOldCount q (id/q 0)).val = B.val+k.val/n := by
      change (B.val+id.val/(q 0).val)%(2^w) = _
      rw [hk,hn,Nat.mod_eq_of_lt (by omega)]
    have cn : (adjNewCount q (id%q 0)).val = B.val+m+k.val%n := by
      change ((q 5).val+id.val%(q 0).val)%(2^w) = _
      rw [hcn,hk,hn,Nat.mod_eq_of_lt (by omega)]
    have klt := k.isLt
    refine ⟨_,adjVisit_native q mem id,rfl,ref_log q id mem ⟨?_,?_,?_⟩⟩
    · rw [hf',hf,hk]; exact bankOk (B.val+m+n+3*k.val+2) (by omega) (by unfold capacity; omega)
    · rw [co]; exact bankOk (B.val+k.val/n) (Nat.le_add_right ..) (by unfold capacity; omega)
    · rw [cn]; exact bankOk (B.val+m+k.val%n) (by omega) (by unfold capacity; omega)

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe (stage_flat)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe (local_data)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe (local_val)

variable (I : Inputs) (pub : Fin 5 → Word w) (state : Word w) (ref : Memory w)
variable {t p : Fin 5 → Word w} (L : Layout t p rows m n first) (D : Describes I pub state ref t p rows first)

private theorem noRead {k : ℕ} (a : FlatRows.Public k w) (s : Word w) (mem : Memory w) :
    Reads data (FlatRows.events (fun _ => false) a s mem) := by
  intro x v h
  simp [FlatRows.events,List.mem_flatMap,FlatRows.operandEvents] at h

include L D

private theorem row_log (region : ReadRegion t p rows m n first data)
    (j : Stage m n) (i : Fin rows) (mem : Memory w) (cap : ℕ) (hcap : 95 ≤ cap) :
    let v := stage I j
    let P := (v.worker.table.instantiate w (fun k => (v.params k).eval pub state ref)).program
    ∃ r, execute P cap (P.start (Fin.ofNat _ i.val)) mem [] = some r ∧
      r.result = some (Fin.ofNat _ (i.val+1)) ∧ Reads data r.events := by
  let B := bank (w := w) first m n i.val
  have bounds (x) (lo : B.val ≤ x) (hi : x < B.val+capacity m n) : data x := by
    have hv : B.val = first+i.val*capacity m n := bank_val L i
    have hn := Nat.mul_le_mul_right (capacity m n) i.isLt
    rw [Nat.succ_mul] at hn
    exact region.bank x (by omega) (by omega)
  have source :
      let M := j.pass.table.instantiate w (j.data t p i first)
      ∃ r, execute M.program j.fuel (M.program.start (j.localIdx : Word w)) mem [] = some r ∧
        r.result.isSome ∧ Reads data r.events := by
    cases j <;> apply core_log (columns t p i.val) B (space L i) (region.columns i) bounds _ mem
  obtain ⟨r,run,ret,rd⟩ := source
  rw [stage_flat]
  let args := evaluated pub state ref (j.affineParams I) j.localIdx
  let s : Word w := i.val
  let P := ((FlatRows.compile j.pass.table (fun _ => false)).instantiate w args).program
  have exe := FlatRows.execute_flat j.pass.table (fun _ => false) args s mem [] j.fuel
  dsimp only at exe
  rw [local_data I pub state ref L D j i mem,local_val pub state ref (j.affineParams I) j.localIdx s mem,
    run,Option.map_some] at exe
  have lim : j.fuel+(3+7*(j.pass.params+1)) ≤ cap := by cases j <;> dsimp [Stage.fuel,Stage.pass] <;> omega
  have ok := execute_extend exe (cap-(j.fuel+(3+7*(j.pass.params+1))))
  rw [Nat.add_sub_of_le lim] at ok
  refine ⟨_,ok,?_,?_⟩
  · have hx : r.result.map (fun _ => s+1) = some (s+1) := by
      cases h : r.result <;> simp [h] at ret ⊢
    apply hx.trans
    change some ((i.val : Word w)+1) = some ((i.val+1 : ℕ) : Word w)
    push_cast; rfl
  · intro x v h
    rcases List.mem_append.mp h with h|h
    · exact noRead args s mem x v h
    · exact rd x v h

/-- The real global-bundle cursor advances from zero to the planned stop.
Its emitted events read only the actual columns and bank rectangles. -/
theorem source_progress_reads (region : ReadRegion t p rows m n first data) (limit : rows < 2^w)
    (j : Stage m n) (cap : ℕ) (hcap : 95 ≤ cap) (mem : Memory w) (rs : List (Report w))
    (src : Source I pub state ref rows cap j mem rs) :
    SourceOnline.Progress (Fin.ofNat _ rows) 0 rs ∧ Reads data (eventLog rs) := by
  let v := stage I j
  let P := (v.worker.table.instantiate w (fun k => (v.params k).eval pub state ref)).program
  have loop (k len : ℕ) (span : k+len = rows) (s : Memory w) (xs : List (Report w))
      (h : runSegment P cap (some (Fin.ofNat _ k)) s (List.replicate len []) = some xs) :
      SourceOnline.Progress (Fin.ofNat _ rows) (Fin.ofNat _ k) xs ∧ Reads data (eventLog xs) := by
    induction len generalizing k s xs with
    | zero =>
      obtain rfl := (Option.some.inj h).symm
      exact ⟨.done (by simp_all),fun _ _ h => by simp [eventLog] at h⟩
    | succ len ih =>
      let i : Fin rows := ⟨k,by omega⟩
      obtain ⟨r,exec,ret,rd⟩ := row_log I pub state ref L D region j i s cap hcap
      change execute P cap (P.start (Fin.ofNat _ k)) s [] = some r at exec
      simp only [List.replicate_succ,runSegment,exec,ret] at h
      obtain ⟨more,tail,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨progress,reads⟩ := ih (k+1) (by omega) _ _ tail
      have live : Fin.ofNat (2^w) k < Fin.ofNat _ rows := by
        change k%(2^w) < rows%(2^w)
        rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt limit]; omega
      refine ⟨.next live ret progress,fun x v h => ?_⟩
      rcases List.mem_append.mp h with hr|ht
      · exact rd x v hr
      · exact reads x v ht
  exact loop 0 rows (Nat.zero_add _) mem rs src

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceObservableFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recovering a write footprint from native replay and an external frame

Once a native schedule reads only its data region, the same reports execute
on every memory agreeing there. A write to an outside cell would force its
final value independently of its initial value. Thus a frame theorem valid
for all such initial memories excludes even temporary writes to the cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceTransport

open BurstRAM

variable {w : ℕ} {J : Type*} {src : J → Memory w → List (Report w) → Prop}
variable {data : ℕ → Prop}

private theorem write_forces {a v : Word w} (es : List (Event w)) (hit : Event.write a v ∈ es)
    (m m' : Memory w) : after m es a.val = after m' es a.val := by
  have point {q q' : Memory w} (h : q a.val = q' a.val) (tail : List (Event w)) :
      after q tail a.val = after q' tail a.val := by
    induction tail generalizing q q' with
    | nil => exact h
    | cons e es ih =>
      apply ih
      cases e <;> simp only [update,writeMemory]
      all_goals first | exact h | split <;> first | rfl | exact h
  induction es generalizing m m' with
  | nil => simp at hit
  | cons e es ih =>
    rcases List.mem_cons.mp hit with he|rest
    · subst e
      exact point (q := update m (.write a v)) (q' := update m' (.write a v)) (by simp [update,writeMemory]) es
    · exact ih rest (update m e) (update m' e)

/-- If the same log preserves every value in the complement, a native
instruction cannot have written there at any point of that log. -/
theorem writes_of_replay [Nontrivial (Word w)] (m : Memory w) (es : List (Event w))
    (frame : ∀ m' : Memory w, Agree data m m' → ∀ x, ¬ data x → after m' es x = m' x) :
    Writes data es := by
  intro a v hit
  by_contra ha
  obtain ⟨u,hu⟩ := exists_ne (m a.val)
  let m' := writeMemory m a u
  have agree : Agree data m m' := fun x hx => by
    change m x = if x = a.val then u else m x
    have hn : x ≠ a.val := fun he => ha (he ▸ hx)
    simp [hn]
  have orig := frame m (fun _ _ => rfl) a.val ha
  have alt := frame m' agree a.val ha
  have forced := write_forces es hit m' m
  rw [alt,orig] at forced
  exact hu (by simpa [m',writeMemory] using forced)

theorem walk_deterministic (det : ∀ j m a b, src j m a → src j m b → a = b)
    {js : List J} {m : Memory w} {as bs : List (Report w)}
    (h : SourceWalk src js m as) (g : SourceWalk src js m bs) : as = bs := by
  induction h generalizing bs with
  | done => cases g; rfl
  | @next j js m a b ha hb ih =>
    cases g with
    | @next _ _ _ a' b' ha' hb' =>
      obtain rfl := det j m a a' ha ha'
      exact congrArg (a++·) (ih hb')

/-- A heterogeneous list of actual source calls replays under agreement on
all the addresses read by its complete event log. -/
theorem replay_walk
    (transport : ∀ j m m' rs, Agree data m m' → Reads data (eventLog rs) → src j m rs → src j m' rs)
    {js : List J} {m m' : Memory w} {rs : List (Report w)}
    (h : SourceWalk src js m rs) (agree : Agree data m m') (rd : Reads data (eventLog rs)) :
    SourceWalk src js m' rs := by
  induction h generalizing m' with
  | done => exact .done _
  | @next j js m a b ha hb ih =>
    simp only [eventLog,List.flatMap_append] at rd
    exact .next (transport j m m' a agree (fun x v hx => rd x v (List.mem_append_left _ hx)) ha)
      (ih (agree.after _) (fun x v hx => rd x v (List.mem_append_right _ hx)))

end CompressorRecords.SourceTransport

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Progress and footprints of the executed AB calendar

Each reset sequence advances the global bundle cursor and reads inside the
four input columns and the allocated bundle banks. These inputs suffice to
replay the full calendar. Applying the frame theorem to every compatible
initial memory shows that all emitted writes stay in the data region.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM SourceTransport ShrinkABSliceTable IndexedStarts

variable {w m n rows first : ℕ} {data : ℕ → Prop}
variable (I : Inputs) (pub : Fin 5 → Word w) (state : Word w) (ref : Memory w)
variable {t p : Fin 5 → Word w} (L : Layout t p rows m n first) (D : Describes I pub state ref t p rows first)

include L D

private theorem all_reads (R : ReadRegion t p rows m n first data) (limit : rows < 2^w) {cap : ℕ}
    (hcap : 95 ≤ cap) {js : List (Stage m n)} {mem : Memory w} {rs : List (Report w)}
    (walk : SourceWalk (Source I pub state ref rows cap) js mem rs) : Reads data (eventLog rs) := by
  induction walk with
  | done => simp [Reads,eventLog]
  | next head _ ih =>
    have one := (source_progress_reads I pub state ref L D R limit _ cap hcap _ _ head).2
    intro a v h
    rcases List.mem_append.mp (show Event.read a v ∈ _ ++ _ from by simpa only [eventLog,List.flatMap_append] using h) with h|h
    · exact one a v h
    · exact ih a v h

private theorem guarded_of_writes (R : ReadRegion t p rows m n first data) (limit : rows < 2^w) {cap : ℕ}
    (hcap : 95 ≤ cap) {js : List (Stage m n)} {mem : Memory w} {rs : List (Report w)}
    (walk : SourceWalk (Source I pub state ref rows cap) js mem rs) (wr : Writes data (eventLog rs)) :
    SourceWalk (Guarded (m := m) (n := n) I pub state ref rows cap data) js mem rs := by
  induction walk with
  | done => exact .done _
  | next head _ ih =>
    simp only [eventLog,List.flatMap_append] at wr
    have ⟨prog,rd⟩ := source_progress_reads I pub state ref L D R limit _ cap hcap _ _ head
    exact .next ⟨head,prog,rd,fun a v hv => wr a v (List.mem_append_left _ hv)⟩
      (ih (fun a v hv => wr a v (List.mem_append_right _ hv)))

/-- The same fixed stage list as the graph builder, with the scheduler's
per-packet progress, read and write predicates proved for its actual reports. -/
theorem guarded_walk_oai [Nontrivial (Word w)] (R : ReadRegion t p rows m n first data) (limit : rows < 2^w)
    (old new : Fin rows → List ℕ) (om : ∀ i, (old i).length = m) (nm : ∀ i, (new i).length = n)
    (hs : ∀ i, (old i).sum < 2^w) (ht : ∀ i, (new i).sum < 2^w) (start : Memory w)
    (reads : ∀ i : Fin rows, SliceSchedule.Inputs (IndexedStarts.pair (columns t p i.val) (bank first m n i.val) m n)
      (old i) (new i) start)
    (cap : ℕ) (hcap : 95 ≤ cap) {rs : List (Report w)}
    (walk : SourceWalk (Source I pub state ref rows cap) (phases m n) start rs) :
    SourceWalk (Guarded I pub state ref rows cap data) (phases m n) start rs := by
  apply guarded_of_writes I pub state ref L D R limit hcap walk
  apply writes_of_replay
  intro mem agree x hx
  have read := all_reads I pub state ref L D R limit hcap walk
  have replay : SourceWalk (Source I pub state ref rows cap) (phases m n) mem rs :=
    replay_walk (src := Source I pub state ref rows cap) (fun _ _ _ _ ag rd h => (segment h ag rd).1) walk agree read
  have cells (i : Fin rows) (c : Fin 4) (j : ℕ) (hj : j < (if c.val < 2 then m else n)) :
      start (((columns t p i.val) c).val+j) = mem (((columns t p i.val) c).val+j) :=
    agree _ (R.columns i c j hj)
  have inputs (i : Fin rows) : SliceSchedule.Inputs
      (IndexedStarts.pair (columns t p i.val) (bank first m n i.val) m n) (old i) (new i) mem := by
    constructor <;> intro j hj
    · exact (cells i 0 j (om i ▸ hj)) ▸ (reads i).oldStart j hj
    · exact (cells i 1 j (om i ▸ hj)) ▸ (reads i).oldWidth j hj
    · exact (cells i 2 j (nm i ▸ hj)) ▸ (reads i).newStart j hj
    · exact (cells i 3 j (nm i ▸ hj)) ▸ (reads i).newWidth j hj
  obtain ⟨other,hw,_,out⟩ := run I pub state ref L D old new om nm hs ht mem inputs cap hcap
  have unique : other = rs := walk_deterministic (fun _ _ _ _ a b => Option.some.inj (a.symm.trans b)) hw replay
  subst other
  exact out x (by by_contra h; exact hx (R.bank x (by omega) (by omega)))

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe.guarded_walk_oai := @OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe.guarded_walk_oai
