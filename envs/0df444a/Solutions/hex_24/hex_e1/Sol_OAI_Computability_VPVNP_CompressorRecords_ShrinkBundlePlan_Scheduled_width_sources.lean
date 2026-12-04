-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePlan.Scheduled.width_sources
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:28:56.667161+00:00
-- url     : https://prove2.me/submissions/c6f71661-e31d-4fd9-945c-c0549cee52d0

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

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsABWidths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native equal-piece widths and prefix offsets for all AB bundles

The source index enumerates the piece ranks of each bundle consecutively.
One probe retrieves its total thick width. Two writes give the width and
prefix offset of this particular piece. Division by zero at a zero remainder
implements the zero indicator in the machine's prescribed word arithmetic.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ABWidths

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression
open ShrinkRAM (div mod select)
open scoped Fin.CommRing

variable {w : ℕ}

theorem native (p : Fin 5 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 30 (M.program.start i) m [] = some ⟨events p m i, some (i+1)⟩ := by
  change execute ((template visit 0).instantiate w p).program (1+visit.length)
    ⟨_,i,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
  rw [execute_template, run_eq_trace]
  rfl

end CompressorRecords.ABWidths

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleWidthScatter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sorting the old widths by absolute bundle and rank

One burst call per old outgoing port reads its bucket, its rank, and its width.
It copies the width directly into that rank of the corresponding bundle row.
Each row is visited in old-port scan order but is stored in sorted key order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleWidthScatter

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData BundleLists

variable {w : ℕ}

theorem native (p : Fin 5 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 19 (M.program.start i) m [] = some ⟨events p m i,some (i+1)⟩ := by
  change execute ((template visit 0).instantiate w p).program (1+visit.length)
    ⟨_,i,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
  rw [execute_template, run_eq_trace]
  rfl

variable {V H Tag L : Type} {d c n A : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (cd : P.BundleNumbering) (dd : P.ThickNumbering)

private theorem arc_eq_of_rank {a a' : Arc V H Tag L d c}
    (h : bucketOf P a = bucketOf P a') (r : rankOf P cd dd a = rankOf P cd dd a') : a = a' := by
  rw [rank_at P cd dd h, rank_at P cd dd (a := a') rfl] at r
  exact congrArg Subtype.val ((fiberNumber P cd dd _).injective (Fin.ext r))

variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)

private theorem slot_lt {p : Fin 5 → Word w} (layout : Layout p A n d c)
    (a : Arc V H Tag L d c) : rankOf P cd dd a < (p 3).val := by
  apply (fiberNumber P cd dd _ ⟨a,rfl⟩).isLt.trans_le
  apply le_trans _ layout.slots
  cases bucketOf P a with
  | inl b => change 2^c*d/4 ≤ 3*(2^c*d)/4; omega
  | inr b => rfl

private theorem offset_lt {p : Fin 5 → Word w} (layout : Layout p A n d c)
    (a : Arc V H Tag L d c) : offset P cd dd site (p 3).val a < (n*d+n*d)*(p 3).val := by
  have hb := Nat.mul_le_mul_right (p 3).val (bucketIndex site (bucketOf P a)).isLt
  rw [Nat.succ_mul] at hb
  have hs := slot_lt P cd dd layout a
  dsimp [offset]
  omega

theorem output_eq {p : Fin 5 → Word w} {initial : Memory w} {old : Arc V H Tag L d c → ℕ}
    (layout : Layout p A n d c) (h : RankedInput P cd dd arcs site p initial old)
    (a : Arc V H Tag L d c) : (outAddress p initial (arcWord arcs a)).val =
      (p 4).val + offset P cd dd site (p 3).val a := by
  rw [outAddress,h.owners,h.ranks]
  have hs := slot_lt P cd dd layout a
  have fit := layout.rectangle
  have bound := offset_lt P cd dd site layout a
  dsimp [offset] at bound ⊢
  rw [Fin.val_add, Fin.val_add, Fin.val_mul, Fin.val_natCast, Fin.val_natCast,
    Nat.mod_eq_of_lt ((bucketIndex site _).isLt.trans_le layout.bucketsFit),
    Nat.mod_eq_of_lt (hs.trans (p 3).isLt), Nat.mod_add_mod, Nat.mod_eq_of_lt (show (bucketIndex site (bucketOf P a)).val * (p 3).val < 2^w by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem offset_inj {p : Fin 5 → Word w} (layout : Layout p A n d c) :
    Function.Injective (offset P cd dd site (p 3).val) := by
  intro a a' he
  have h := slot_lt P cd dd layout a
  have h' := slot_lt P cd dd layout a'
  unfold offset at he
  have hr := congrArg (· % (p 3).val) he
  rw [Nat.mul_add_mod_of_lt h,Nat.mul_add_mod_of_lt h'] at hr
  rw [hr, Nat.add_right_cancel_iff] at he
  have hq := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt h) he
  exact arc_eq_of_rank P cd dd ((bucketIndex site).injective (Fin.ext hq)) hr

theorem regions_of_layout {p : Fin 5 → Word w} {initial : Memory w} {old : Arc V H Tag L d c → ℕ}
    (layout : Layout p A n d c) (h : RankedInput P cd dd arcs site p initial old) : Regions p initial A := by
  have eqv (j : ℕ) (hj : j < A) :
      (outAddress p initial (word j)).val = (p 4).val + offset P cd dd site (p 3).val (arcs.symm ⟨j,hj⟩) := by
    simpa [arcWord] using output_eq P cd dd arcs site layout h (arcs.symm ⟨j,hj⟩)
  constructor
  · intro t j hj l hl
    have ht := layout.sourceFits t
    have hr := offset_lt P cd dd site layout (arcs.symm ⟨l,hl⟩)
    rw [eqv l hl, source, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
    rcases layout.apart t with hs | hs <;> omega
  · intro j hj l hl e
    have he := congrArg Fin.val e
    rw [eqv j hj, eqv l hl, Nat.add_left_cancel_iff] at he
    have ha := offset_inj P cd dd site layout he
    exact congrArg Fin.val (arcs.symm.injective ha)

end CompressorRecords.BundleWidthScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundlePrefixRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native prefix sums of sorted thick-wire widths

A persistent cursor visits each live width in row order. On the first visit
to a bundle the running total is reset, regardless of the previous memory
contents. The start of each wire and the final total of each bundle are
written to separate descriptor tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundlePrefixRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

theorem native (p : Fin 5 → Word w) (mem : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 25 (M.program.start i) mem [] = some ⟨events p mem i, some (i + 1)⟩ := by
  let M := (template visit 0).instantiate w p
  change execute M.program (1 + visit.length) ⟨M.entry, i, fun _ => 0, fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace]
  rfl

end CompressorRecords.BundlePrefixRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundlePrefixGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Field starts and totals in the two sorted rows of a packed bundle

Each prefix scan reads a fixed-size live row within a rectangle. The thick row
uses the old concatenation order, and the motif row uses the CD piece numbers.
Their two full scans run consecutively on the external width arrays produced by
scattering the original ports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundlePrefixGraph

open BurstRAM Compression Compression.PackingData BundleLists BundlePrefixRAM

variable {w : ℕ}

variable {V H Tag L : Type} {d c n A : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (site : Site V Tag L ≃ Fin n)
variable (old : Arc V H Tag L d c → ℕ)

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L] [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

variable (dd : P.ThickNumbering) (cd : P.BundleNumbering)

/-- A single capacity bound certifies the layout of both prefix scans. -/
theorem RowLayout.packed (s : Fin 5 → Word w) (A n d c base : ℕ) (hc : 2 ≤ c) (hd : 0 < d)
    (space : BundleWidthScatter.Layout s A n d c)
    (afterWidths : (s 4).val+2*((n*d)*(s 3).val) ≤ base)
    (fit : base+2*((n*d)*(s 3).val)+2*(n*d) < 2^w) :
    RowLayout s (prefixPublic s (n*d) d c base false) (prefixPublic s (n*d) d c base true) A n d c := by
  let B := n*d
  let block := B*(s 3).val
  let t := prefixPublic s B d c base false
  let u := prefixPublic s B d c base true
  change (s 4).val+2*block ≤ base at afterWidths
  change base+2*block+2*B < 2^w at fit
  have small : 2^c*d/4 ≤ pieceCount d c := by unfold pieceCount; omega
  have positive : 0 < 2^c*d/4 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hc
    rw [pow_add, show 2^2 = 4 by decide, Nat.mul_assoc]
    have := Nat.mul_pos (Nat.two_pow_pos k) hd
    omega
  have live := space.slots
  have modulus := (s 3).isLt
  have ht₀ : (t 0).val = 2^c*d/4 := Nat.mod_eq_of_lt (show 2^c*d/4 < 2^w by omega)
  have hu₀ : (u 0).val = pieceCount d c := Nat.mod_eq_of_lt (show pieceCount d c < 2^w by omega)
  have ht₁ : t 1 = s 3 := rfl
  have hu₁ : u 1 = s 3 := rfl
  have ht₂ : t 2 = s 4 := Fin.ext (Nat.mod_eq_of_lt (s 4).isLt)
  have hu₂ : (u 2).val = (s 4).val+block := Nat.mod_eq_of_lt (show (s 4).val+block < 2^w by omega)
  have ht₃ : (t 3).val = base := Nat.mod_eq_of_lt (show base < 2^w by omega)
  have hu₃ : (u 3).val = base+block := Nat.mod_eq_of_lt (show base+block < 2^w by omega)
  have ht₄ : (t 4).val = base+2*block := Nat.mod_eq_of_lt (show base+2*block < 2^w by omega)
  have hu₄ : (u 4).val = base+2*block+B := Nat.mod_eq_of_lt (show base+2*block+B < 2^w by omega)
  change RowLayout s t u A n d c
  refine ⟨space, ?_, ?_, ht₀, hu₀, ht₁, hu₁, ht₂, hu₂, ?_, ?_, ?_, ?_⟩
  all_goals constructor
  all_goals simp only [BundleGather.separated, ht₀, hu₀, ht₁, hu₁, ht₂, hu₂, ht₃, hu₃, ht₄, hu₄]
  all_goals dsimp only [block,B] at *
  all_goals omega

end CompressorRecords.BundlePrefixGraph

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandWidths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simultaneous demand and thick-wire width columns

After the sorted-width scatter and the two old-field prefix scans, one native
balanced-piece scan materializes all AB widths. It preserves the sorted CD
widths, the original thick-wire widths, and the starts of both old field
families. Thus the AB and CD words for a single term share a bundle and rank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandWidths

open Compression Compression.PackingData BurstRAM PrimedStackRAM BundleLists
open BundlePrefixGraph (Widths Starts thickWidth motifWidth)

variable {w B : ℕ}

theorem packedLayout (total : Word w) (B k start : ℕ) (hk : 0<k) (kw : k<2^w)
    (afterTotals : total.val+B ≤ start) (fit : start+2*(B*k) < 2^w) :
    ABWidths.Layout (packedPublic total B k start) B := by
  let p := packedPublic total B k start
  have h₀ : (p 0).val = k := Nat.mod_eq_of_lt kw
  have h₁ : (p 1).val = k := Nat.mod_eq_of_lt kw
  have h₂ : p 2 = total := rfl
  have h₃ : (p 3).val = start := Nat.mod_eq_of_lt (by omega)
  have h₄ : (p 4).val = start+B*k := Nat.mod_eq_of_lt (by omega)
  change ABWidths.Layout p B
  refine ⟨h₀ ▸ hk,by rw [h₀,h₁],by rw [h₂]; omega,?_,?_,?_⟩
  · intro t; fin_cases t <;> first
      | change (p 3).val+B*(p 1).val ≤ _; rw [h₃,h₁]; omega
      | change (p 4).val+B*(p 1).val ≤ _; rw [h₄,h₁]; omega
  · intro t; left
    fin_cases t <;> first
      | change total.val+B ≤ (p 3).val; rw [h₃]; exact afterTotals
      | change total.val+B ≤ (p 4).val; rw [h₄]; omega
  · left; rw [h₁,h₃,h₄]

theorem packedOutside (total : Word w) {B k start base length : ℕ}
    (before : base+length ≤ start) (fit : start+2*(B*k) < 2^w) :
    Outside (packedPublic total B k start) B base length := by
  let p := packedPublic total B k start
  have h₃ : (p 3).val = start := Nat.mod_eq_of_lt (by omega)
  have h₄ : (p 4).val = start+B*k := Nat.mod_eq_of_lt (by omega)
  intro t; left
  fin_cases t <;> first
    | change base+length ≤ (p 3).val; rw [h₃]; exact before
    | change base+length ≤ (p 4).val; rw [h₄]; omega

variable {V H T L : Type} {d c n : ℕ} [AddCommGroup H] [AddCommGroup T] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype T] [Fintype L]
variable [DecidableEq V] [DecidableEq T] [DecidableEq L]
variable (P : PackingData V H T L d c) (site : Site V T L ≃ Fin n) (old : Arc V H T L d c → ℕ)
variable (dd : P.ThickNumbering) (cd : P.BundleNumbering)

/-- Following the old sorted-width rectangle, reserve the two old-start
rectangles, the two old-total columns, and finally the AB width and start
rectangles. One last-address bound suffices for all three subsequent scans. -/
theorem allocation {A n d c : ℕ} (s : Fin 5 → Word w) (start : ℕ) (hc : 2 ≤ c) (hd : 0 < d)
    (scatter : BundleWidthScatter.Layout s A n d c)
    (afterWidths : (s 4).val + 2*((n*d)*(s 3).val) ≤ start)
    (room : start+2*((n*d)*(s 3).val)+2*(n*d)+2*((n*d)*pieceCount d c) < 2^w) :
    let B := n*d
    let Q := pieceCount d c
    let t := BundlePrefixGraph.prefixPublic s B d c start false
    let u := BundlePrefixGraph.prefixPublic s B d c start true
    let base := start+2*(B*(s 3).val)+2*B
    let p := packedPublic (t 4) B Q base
    BundlePrefixGraph.RowLayout s t u A n d c ∧ ABWidths.Layout p B ∧ (p 0).val = Q ∧ p 2 = t 4 ∧
      ∀ z ∈ [t,u], ∀ i ∈ ([2,3] : List (Fin 5)), Outside p B (z i).val (B*(z 1).val) := by
  intro B Q t u base p
  let size := B*(s 3).val
  change start+2*size+2*B+2*(B*Q) < 2^w at room
  change (s 4).val+2*size ≤ start at afterWidths
  have fit : start+2*size+2*B < 2^w := by omega
  have tables := BundlePrefixGraph.RowLayout.packed s A n d c start hc hd scatter afterWidths fit
  have hw : Q < 2^w := scatter.slots.trans_lt (s 3).isLt
  have hpos : 0 < Q := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hc
    change 0 < 3*(2^(2+j)*d)/4
    rw [pow_add, show 2^2 = 4 by decide]
    have := Nat.mul_pos (Nat.two_pow_pos j) hd
    rw [Nat.mul_assoc 4]
    omega
  have tStart : (t 3).val = start := by
    change start % (2^w) = start; exact Nat.mod_eq_of_lt (by omega)
  have uStart : (u 3).val = start+size := by
    change (start+size) % (2^w) = _; exact Nat.mod_eq_of_lt (by omega)
  have tTotal : (t 4).val = start+2*size := by
    change (start+2*size) % (2^w) = _; exact Nat.mod_eq_of_lt (by omega)
  have tWidth : (t 2).val = (s 4).val := congrArg Fin.val tables.thickBase
  have uWidth : (u 2).val = (s 4).val+size := tables.motifBase
  have tStride : (t 1).val = (s 3).val := rfl
  have uStride : (u 1).val = (s 3).val := rfl
  have htotal : (t 4).val+B ≤ base := by change _ ≤ start+2*size+2*B; omega
  refine ⟨tables, packedLayout _ _ _ _ hpos hw htotal room,Nat.mod_eq_of_lt hw,rfl,?_⟩
  intro z hz i hi
  apply packedOutside _ _ room
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hi
  rcases hz with rfl|rfl <;> rcases hi with rfl|rfl
  all_goals
    first | rw [tStride] | rw [uStride]
    first | rw [tWidth] | rw [uWidth] | rw [tStart] | rw [uStart]
    change _ + size ≤ start+2*size+2*B
    omega

end CompressorRecords.DemandWidths

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkWidthArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Widths and field starts in the shrinking arena

Scatter the widths of the ranked old ports, scan the two sorted row families,
and split the thick totals into balanced AB pieces. All four workers run in
sequence on a fresh arena after the rank and incidence directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkWidthArena

open BurstRAM PrimedStackRAM Compression Compression.PackingData BundleKeys
open scoped Classical

variable {w a g : ℕ} (X : State a (packingLaneBits a g))
local notation "N" => Fintype.card X.Base
local notation "A" => N * 2^(packingLaneBits a g) * 2^a
local notation "D" => (2:ℕ)^a
local notation "C" => Shrink.colors a
local notation "n" => N*(2^(Shrink.J a)*2^g)
local notation "B" => numBundles N a g
local notation "Q" => pieceCount D C

variable (T : IncidenceDirectory w) (q : Fin 6 → Word w) (dest : Word w) (start : ℕ)

local notation "s" => scatterBank T q dest start

/-- The owner, rank and old width columns can be anywhere before the fresh arena. -/
theorem scatterLayout (stride : Q ≤ (q 4).val) (ownerBefore : (q 1).val+A ≤ start)
    (rankBefore : dest.val+A ≤ start) (widthBefore : T.width.val+A ≤ start)
    (room : stop X q start < 2^w) : BundleWidthScatter.Layout s A n D C := by
  change start + 2*(B*(q 4).val) + 2*(B*(q 4).val) + 2*B + 2*(B*Q) < 2^w at room
  have base : (s 4).val = start := Nat.mod_eq_of_lt (by omega)
  have before (i : Fin 3) : (s (i.castAdd 2)).val+A ≤ start := by
    fin_cases i
    · exact ownerBefore
    · exact rankBefore
    · exact widthBefore
  refine ⟨stride, ?_, fun i ↦ (before i).trans (by omega), ?_, fun i ↦ .inl ((before i).trans base.ge)⟩
  · change B+B ≤ _; omega
  · change (s 4).val + (B+B)*(q 4).val ≤ _
    rw [base,Nat.add_mul]; omega

end CompressorRecords.ShrinkWidthArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkMotifAbsolute
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute role-table identifiers in dense CD piece order

A source port gives its residual lane by division by the old degree and
reduction modulo the lane radix. Append this lane to its normalized CD key
and scatter the resulting word by classified owner and sorted rank. The
preceding rectangle receives the thick wires' auxiliary words. The CD
rectangle has one entry for every motif and no holes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.MotifAbsolute

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData
open BundleLists BundleKeys BundleWidthScatter

variable {w : ℕ}

theorem native (p : Fin 7 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 25 (M.program.start i) m [] = some ⟨events p m i,some (i+1)⟩ := by
  change execute ((template visit 0).instantiate w p).program (1+visit.length)
    ⟨_,i,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
  rw [execute_template, run_eq_trace]
  rfl

end CompressorRecords.MotifAbsolute

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense shrinking visits between greedy preparation and term selection

The preliminary placement uses layout zero. Classification, append, gather
and rank work in the dyadic rank arena. After ranking, its gathered-key
rectangle becomes the absolute motif ID rectangle. Sorted widths, the two
prefixes and AB pieces occupy the consecutive width arena. The resulting
heads are the inputs to the motif demand and term planners.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData PhaseRecipe BlockPlanner
open scoped Fin.CommRing

variable (step a : ℕ) (origin : Expr)

variable (shape : DescriptorSpace.Shape)


section Readback

variable {step a shape origin} {g w : ℕ} (X : State a (packingLaneBits a g))
variable {pub : Fin 5 → Word w} {state : Word w} {m : Memory w} {T : IncidenceDirectory w} {start : ℕ}

local notation "N" => Fintype.card X.Base
local notation "Z" => ShrinkInput.plan X start

variable (h : Reads X shape step origin pub state m start T)

/-- The old gather rectangle ends at the rank column. The other two inputs
(owner and key) end before that rectangle. This establishes the scatter's
frame without allocating another pair of rectangles. -/
theorem absolute_layout (fit : (Z).stop < 2^w) :
    BundleWidthScatter.Layout (MotifAbsolute.columns (absoluteBank Z w)) (Z).A
      (N*(2^(Shrink.J a)*2^g)) (2^a) (Shrink.colors a) := by
  have scalar := (Z).scalarFits Fintype.card_pos fit
  have stride : (MotifAbsolute.columns (absoluteBank Z w) 3).val = (Z).Q := Nat.mod_eq_of_lt scalar.2.2.1
  have bound : (Z).ranks+(Z).A < 2^w := fit
  have rect : (Z).gathered+((Z).B+(Z).B)*(Z).Q = (Z).ranks := by
    change (Z).gathered+((Z).B+(Z).B)*(Z).Q = (Z).gathered+(2*(Z).B)*(Z).Q
    rw [two_mul]
  have ho : (Z).owner+(Z).A ≤ (Z).gathered := by
    simp only [ShrinkRankSpace.Shape.owner,ShrinkRankSpace.Shape.gathered,ShrinkRankSpace.Shape.ids,
      ShrinkRankSpace.Shape.counts]
    omega
  have hk : (Z).key+(Z).A ≤ (Z).gathered := by
    simp only [ShrinkRankSpace.Shape.key,ShrinkRankSpace.Shape.gathered,ShrinkRankSpace.Shape.ids,
      ShrinkRankSpace.Shape.counts]
    omega
  have buckets := scalar.2.1
  have out : (MotifAbsolute.columns (absoluteBank Z w) 4).val = (Z).gathered := Nat.mod_eq_of_lt (by omega)
  have ownVal : (Fin.ofNat (2^w) (Z).owner).val = (Z).owner := Nat.mod_eq_of_lt (by omega)
  have keyVal : (Fin.ofNat (2^w) (Z).key).val = (Z).key := Nat.mod_eq_of_lt (by omega)
  have rankVal : (Fin.ofNat (2^w) (Z).ranks).val = (Z).ranks := Nat.mod_eq_of_lt (by omega)
  refine ⟨stride.ge,?_,?_,?_,?_⟩
  · change (Z).B+(Z).B ≤ 2^w; omega
  · intro i; fin_cases i
    · change (Fin.ofNat (2^w) (Z).owner).val+(Z).A ≤ _; rw [ownVal]; omega
    · change (Fin.ofNat (2^w) (Z).ranks).val+(Z).A ≤ _; rw [rankVal]; omega
    · change (Fin.ofNat (2^w) (Z).key).val+(Z).A ≤ _; rw [keyVal]; omega
  · rw [stride,out]; change (Z).gathered+((Z).B+(Z).B)*(Z).Q ≤ _; omega
  · intro i; rw [stride,out]; fin_cases i
    · left; change (Fin.ofNat (2^w) (Z).owner).val+_ ≤ _; rwa [ownVal]
    · right
      change (Z).gathered+((Z).B+(Z).B)*(Z).Q ≤ (Fin.ofNat (2^w) (Z).ranks).val
      rw [rankVal,rect]
    · left; change (Fin.ofNat (2^w) (Z).key).val+_ ≤ _; rwa [keyVal]

end Readback

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleAbsolute
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing absolute motif identifiers after the width and AB scans

The old gathered-key rectangle is available after ranking. The final scan
reads the retained classifier keys, owners and ranks, and replaces the two
halves of this rectangle with the thick auxiliary words and dense CD arc IDs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan

open BurstRAM PrimedStackRAM Compression Compression.PackingData BundleKeys BundleWidthScatter
open scoped Classical Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.BundleWidthScatter (offset_lt)

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : ShrinkInput.Run X T start m)

local notation "Z" => ShrinkInput.plan X start
local notation "A" => ShrinkRankSpace.Shape.A (ShrinkInput.plan X start)
local notation "p" => absoluteBank Z w
local notation "cols" => MotifAbsolute.columns (absoluteBank Z w)
local notation "arcOrder" => BundleKeys.oldArcOrder (a := a) (g := g) X.baseIndex

/-- The old classifier and rank cells still contain the data for each original
outgoing port. The width and AB stages all ran above these addresses. -/
theorem absolute_inputs (fit : (Z).stop < 2^w) :
    MotifAbsolute.Inputs X.slots X.baseIndex p r.post X.shrinkNumber X.shrinkOrder := by
  have val := (Z).values T (ShrinkInput.placementBank X T start) Fintype.card_pos fit
  have space := absolute_layout X (start := start) fit
  have endBefore (t : Fin 3) : (cols (t.castAdd 2)).val+A ≤ ShrinkInput.widthBase X start := by
    change _ ≤ (Z).ranks+A
    fin_cases t
    · change (Fin.ofNat (2^w) (Z).owner).val+A ≤ _
      rw [show (Fin.ofNat (2^w) (Z).owner).val = _ from val.owner]
      apply Nat.add_le_add_right
      unfold ShrinkRankSpace.Shape.owner ShrinkRankSpace.Shape.ranks ShrinkRankSpace.Shape.gathered
        ShrinkRankSpace.Shape.ids ShrinkRankSpace.Shape.counts
      omega
    · change (Fin.ofNat (2^w) (Z).ranks).val+A ≤ _
      rw [val.ranks]
    · change (Fin.ofNat (2^w) (Z).key).val+A ≤ _
      rw [show (Fin.ofNat (2^w) (Z).key).val = _ from val.key]
      apply Nat.add_le_add_right
      unfold ShrinkRankSpace.Shape.key ShrinkRankSpace.Shape.ranks ShrinkRankSpace.Shape.gathered
        ShrinkRankSpace.Shape.ids ShrinkRankSpace.Shape.counts
      omega
  have read (t : Fin 3) (e : OldArc X.Base a g) :
      r.post (source cols t (arcWord arcOrder e)).val =
        r.rankPost ((cols (t.castAdd 2)).val + (arcOrder e).val) := by
    have hi : (arcOrder e).val < A := (arcOrder e).isLt
    have hb := endBefore t
    have hr := space.sourceFits t
    rw [source,arcWord,Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
    exact r.afterRank _ (by omega)
  constructor
  · intro e; rw [read]
    exact r.ranking.owners e
  · intro e; rw [read]
    by_cases h : X.packingData.thick (sourcePosition e) ∧ X.packingData.thick (sourcePosition (X.packingData.actual e))
    · let x : X.packingData.ThickFiber e.1 := ⟨⟨e,h⟩,rfl⟩
      rw [show rankOf X.packingData X.shrinkNumber X.shrinkOrder e = (X.shrinkOrder e.1 x).val from
        rank_thick X.packingData X.shrinkNumber X.shrinkOrder x]
      exact r.ranking.thick _ x
    · let y : X.packingData.Motif := ⟨e,h⟩
      let x : X.packingData.MotifFiber (X.packingData.bundle y) := ⟨y,rfl⟩
      rw [show rankOf X.packingData X.shrinkNumber X.shrinkOrder e = (X.shrinkNumber _ x).val from
        rank_motif X.packingData X.shrinkNumber X.shrinkOrder x]
      exact r.ranking.motifs _ x
  · intro e; rw [read]
    have hk := r.ranking.ranked.keys e.val
    rw [show BundleRAM.bothThick X.slots X.baseIndex e.val = false from decide_eq_false e.property] at hk
    exact hk

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkWidthFootprints
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probes of dense shrinking width, prefix, AB and absolute-ID workers

All bounds concern the chronological source events. For both scattered
payloads the rank and owner cells keep their original values throughout
the scan, so indirect writes stay in the two reserved rectangles.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkWidthFootprints

open BurstRAM PrimedStackRAM SourceTransport
open SlotFillFootprint (InColumn)
open scoped Fin.CommRing

variable {w : ℕ}

private theorem add_in (base off : Word w) {n : ℕ} (fit : base.val+n ≤ 2^w) (within : off.val < n) :
    InColumn base.val n (base+off).val := by
  rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left within _⟩

/-- The same quotient and remainder index the sorted prefixes and AB pieces. -/
private theorem coordinates (p : Fin 5 → Word w) {B : ℕ} (positive : 0 < (p 0).val)
    (stride : (p 0).val ≤ (p 1).val) {i : Word w} (hi : i.val < B*(p 0).val) :
    (BundlePrefixRAM.row p i).val < B ∧ (BundlePrefixRAM.index p i).val < B*(p 1).val := by
  have hr : (BundlePrefixRAM.row p i).val = i.val/(p 0).val :=
    Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt i.isLt)
  have hp : (BundlePrefixRAM.pos p i).val = i.val%(p 0).val :=
    Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt i.isLt)
  have row := (Nat.div_lt_iff_lt_mul positive).mpr hi
  have col := (Nat.mod_lt i.val positive).trans_le stride
  have cap := Nat.mul_le_mul_right (p 1).val row
  rw [Nat.succ_mul] at cap
  refine ⟨hr ▸ row,?_⟩
  rw [BundlePrefixRAM.index,Fin.val_add,Fin.val_mul,hr,hp,Nat.mod_add_mod]
  exact (Nat.mod_le ..).trans_lt (by omega)

theorem prefix_scan (p : Fin 5 → Word w) (B : ℕ) (layout : BundlePrefixRAM.Layout p B)
    (m : Memory w) (rs : List (Report w))
    (run : runSegment ((template BundlePrefixRAM.visit 0).instantiate w p).program 25
      (some 0) m (List.replicate (B*(p 0).val) []) = some rs) :
    Checked (B*(p 0).val) (prefixReads p B) (prefixWrites p B) rs := by
  have step (j : ℕ) (hj : j < B*(p 0).val) (mem : Memory w) :
      Reads (prefixReads p B) (BundlePrefixRAM.events p mem (j : Word w)) ∧
      Writes (prefixWrites p B) (BundlePrefixRAM.events p mem (j : Word w)) := by
    obtain ⟨hr,hi⟩ := coordinates p (B := B) (i := (j : Word w)) layout.positive layout.size_le_stride ((Nat.mod_le j (2^w)).trans_lt hj)
    have width := add_in _ _ layout.widthsFit hi
    have offset := add_in _ _ layout.startsFit hi
    have total := add_in _ _ layout.totalsFit hr
    constructor <;> intro addr val he <;> simp [BundlePrefixRAM.events] at he
    · rcases he with ⟨rfl,_⟩ | ⟨rfl,_⟩; exact .inl width; exact .inr total
    · rcases he with ⟨rfl,_⟩ | ⟨rfl,_⟩; exact .inl offset; exact .inr total
  obtain ⟨shape,_,rd,wr⟩ := StageFrame.scan _ 25 0 (B*(p 0).val) (fun _ _ ↦ True)
    (BundlePrefixRAM.events p) (prefixReads p B) (prefixWrites p B)
    (fun j _ _ mem ↦ BundlePrefixRAM.native p mem j) (fun j _ hj mem _ ↦ ⟨trivial,step j hj mem⟩)
    (Nat.zero_le _) m rs trivial run
  exact ⟨shape,rd,wr⟩

theorem ab_scan (p : Fin 5 → Word w) (B : ℕ) (layout : ABWidths.Layout p B)
    (m : Memory w) (rs : List (Report w))
    (run : runSegment ((template ABWidths.visit 0).instantiate w p).program 30 (some 0) m
      (List.replicate (B*(p 0).val) []) = some rs) : Checked (B*(p 0).val) (abReads p B) (abWrites p B) rs := by
  have step (j : ℕ) (hj : j < B*(p 0).val) (mem : Memory w) :
      Reads (abReads p B) (ABWidths.events p mem (j : Word w)) ∧
      Writes (abWrites p B) (ABWidths.events p mem (j : Word w)) := by
    obtain ⟨hr,hi⟩ := coordinates p (B := B) (i := (j : Word w)) layout.positive layout.stride ((Nat.mod_le j (2^w)).trans_lt hj)
    have total := add_in _ _ layout.totalFit hr
    have out (t : Fin 2) := add_in _ _ (layout.outFit t) hi
    constructor <;> intro addr val he <;> simp [ABWidths.events] at he
    · obtain ⟨rfl,_⟩ := he; exact total
    · rcases he with ⟨rfl,_⟩ | ⟨rfl,_⟩; exact ⟨0,out 0⟩; exact ⟨1,out 1⟩
  obtain ⟨shape,_,rd,wr⟩ := StageFrame.scan _ 30 0 (B*(p 0).val) (fun _ _ ↦ True)
    (ABWidths.events p) (abReads p B) (abWrites p B) (fun j _ _ mem ↦ ABWidths.native p mem j)
    (fun j _ hj mem _ ↦ ⟨trivial,step j hj mem⟩) (Nat.zero_le _) m rs trivial run
  exact ⟨shape,rd,wr⟩

open BundleWidthScatter

private theorem scatter_scan {C : Type*} (P : BurstRAM.Program w C) (fuel : ℕ) (p : Fin 5 → Word w)
    (A B : ℕ) (m : Memory w) (rs : List (Report w)) (log : Memory w → Word w → List (Event w))
    (native : ∀ mem i, execute P fuel (P.start i) mem [] = some ⟨log mem i,some (i+1)⟩)
    (probes : ∀ mem i, Reads (fun x ↦ ∃ t : Fin 3, x = (source p t i).val) (log mem i) ∧
      Writes (fun x ↦ x = (outAddress p mem i).val) (log mem i))
    (fit : ∀ t : Fin 3, (p (t.castAdd 2)).val+A ≤ 2^w)
    (write : ∀ j < A, scatterWrites p B (outAddress p m (j : Word w)).val)
    (reg : Regions p m A)
    (run : runSegment P fuel (some 0) m (List.replicate A []) = some rs) :
    Checked A (scatterReads p A) (scatterWrites p B) rs := by
  let I (_ : ℕ) (mem : Memory w) := ∀ t : Fin 3, ∀ j < A,
    mem (source p t (j : Word w)).val = m (source p t (j : Word w)).val
  have step (j : ℕ) (hj : j<A) (mem : Memory w) (h : I j mem) :
      I (j+1) (after mem (log mem (j : Word w))) ∧ Reads (scatterReads p A) (log mem (j : Word w)) ∧
      Writes (scatterWrites p B) (log mem (j : Word w)) := by
    have dst : outAddress p mem (j : Word w) = outAddress p m (j : Word w) := by
      rw [outAddress,h 0 j hj,h 1 j hj]; rfl
    obtain ⟨rd,wr⟩ := probes mem (j : Word w)
    refine ⟨?_,?_,?_⟩
    · intro t k hk
      apply (after_outside mem wr ?_).trans (h t k hk)
      rw [dst]
      exact fun eqn ↦ reg.apart t k hk j hj eqn
    · intro addr val he
      obtain ⟨t,e⟩ := rd addr val he
      rw [e]; exact ⟨t,add_in _ _ (fit t) ((Nat.mod_le ..).trans_lt hj)⟩
    · intro addr val he
      rw [wr addr val he,dst]; exact write j hj
  obtain ⟨shape,_,rd,wr⟩ := StageFrame.scan P fuel 0 A I log (scatterReads p A) (scatterWrites p B)
    (fun j _ _ mem ↦ native mem j) (fun j _ hj mem inv ↦ step j hj mem inv) (Nat.zero_le _) m rs
    (fun _ _ _ ↦ rfl) run
  exact ⟨shape,rd,wr⟩

theorem width_scan (p : Fin 5 → Word w) (A B : ℕ) (m : Memory w) (rs : List (Report w))
    (fit : ∀ t : Fin 3, (p (t.castAdd 2)).val+A ≤ 2^w)
    (write : ∀ j < A, scatterWrites p B (outAddress p m (j : Word w)).val)
    (reg : Regions p m A)
    (run : runSegment ((template BundleWidthScatter.visit 0).instantiate w p).program 19 (some 0) m
      (List.replicate A []) = some rs) : Checked A (scatterReads p A) (scatterWrites p B) rs := by
  apply scatter_scan _ 19 p A B m rs (BundleWidthScatter.events p) (BundleWidthScatter.native p) _ fit write reg run
  intro mem i
  constructor <;> intro addr val he <;> simp [BundleWidthScatter.events] at he
  · rcases he with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩
  · exact congrArg Fin.val he.1

theorem absolute_scan (p : Fin 7 → Word w) (A B : ℕ) (m : Memory w) (rs : List (Report w))
    (fit : ∀ t : Fin 3, ((MotifAbsolute.columns p) (t.castAdd 2)).val+A ≤ 2^w)
    (write : ∀ j < A, scatterWrites (MotifAbsolute.columns p) B (outAddress (MotifAbsolute.columns p) m (j : Word w)).val)
    (reg : Regions (MotifAbsolute.columns p) m A)
    (run : runSegment ((template MotifAbsolute.visit 0).instantiate w p).program 25 (some 0) m
      (List.replicate A []) = some rs) :
    Checked A (scatterReads (MotifAbsolute.columns p) A) (scatterWrites (MotifAbsolute.columns p) B) rs := by
  apply scatter_scan _ 25 _ A B m rs (MotifAbsolute.events p) (MotifAbsolute.native p) _ fit write reg run
  intro mem i
  constructor <;> intro addr val he <;> simp [MotifAbsolute.events] at he
  · rcases he with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩
  · exact congrArg Fin.val he.1

end CompressorRecords.ShrinkWidthFootprints

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External accesses of the last five dense shrinking visits

The width scatter, both prefixes, the AB pass and the absolute-ID scatter
have increasing ordinal cursors. Their concrete read and write intervals
are derived from the shrinking run's allocated physical columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan.Scheduled

open BurstRAM Compression Compression.PackingData BundleWidthScatter ShrinkWidthFootprints
open SlotFillFootprint (InColumn)
open scoped Fin.CommRing Classical
open _root_.OAI.Computability.VPVNP.CompressorRecords.BundleWidthScatter (offset_lt)

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : ShrinkInput.Run X T start m)

local notation "Z" => ShrinkInput.plan X start
local notation "A" => ShrinkRankSpace.Shape.A (ShrinkInput.plan X start)
local notation "B" => ShrinkRankSpace.Shape.B (ShrinkInput.plan X start)
local notation "Q" => ShrinkRankSpace.Shape.Q (ShrinkInput.plan X start)
local notation "q" => ShrinkRankSpace.Shape.collectBank (ShrinkInput.plan X start) w
local notation "rankWord" => Fin.ofNat (2^w) (ShrinkRankSpace.Shape.ranks (ShrinkInput.plan X start))
local notation "W" => ShrinkInput.widthBase X start
local notation "s" => ShrinkWidthArena.scatterBank T q rankWord W
local notation "t" => ShrinkWidthArena.prefixBank X T q rankWord W false
local notation "u" => ShrinkWidthArena.prefixBank X T q rankWord W true
local notation "ab" => ShrinkWidthArena.abBank X T q rankWord W
local notation "ap" => absoluteBank Z w
local notation "acols" => MotifAbsolute.columns (absoluteBank Z w)
local notation "arcOrder" => BundleKeys.oldArcOrder (a := a) (g := g) X.baseIndex
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "nSites" => (Fintype.card X.Base*(2^(Shrink.J a)*2^g) : ℕ)

private theorem write_bound {p : Fin 5 → Word w} {mem : Memory w} {old : BundleKeys.OldArc X.Base a g → ℕ}
    (layout : Layout p A nSites (2^a) (Shrink.colors a))
    (ranked : RankedInput X.packingData X.shrinkNumber X.shrinkOrder arcOrder sites p mem old)
    (j : ℕ) (hj : j<A) : scatterWrites p B (outAddress p mem (j : Word w)).val := by
  let e := (arcOrder).symm ⟨j,hj⟩
  have he : (arcOrder e).val = j := congrArg Fin.val ((arcOrder).apply_symm_apply _)
  have out := output_eq X.packingData X.shrinkNumber X.shrinkOrder arcOrder sites layout ranked e
  have hb := offset_lt X.packingData X.shrinkNumber X.shrinkOrder sites layout e
  unfold arcWord at out
  rw [he] at out
  change _ < (B+B)*(p 3).val at hb
  rw [scatterWrites,InColumn,show (outAddress p mem (j : Word w)).val = _ from out]
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left hb _⟩

/-- The guard shape and exact intervals for all five reports lists, starting
at their actual post-memories in the eleven-visit walk. -/
theorem width_sources_oai {abs : List (Report w)} (last : AbsoluteRun r abs) (room : ShrinkInput.stop X start < 2^w) :
    Checked A (scatterReads s A) (scatterWrites s B) r.scatter ∧
    Checked (B*thickCount a) (prefixReads t B) (prefixWrites t B) r.thickPrefixes ∧
    Checked (B*Q) (prefixReads u B) (prefixWrites u B) r.cdPrefixes ∧
    Checked (B*Q) (abReads ab B) (abWrites ab B) r.abPieces ∧
    Checked A (scatterReads acols A) (scatterWrites acols B) abs := by
  have ranges := ShrinkInput.range_bounds X start
  have fit : (Z).stop < 2^w := ranges.2.2.2.trans_lt room
  have v := (Z).values T (ShrinkInput.placementBank X T start) Fintype.card_pos fit
  have old := r.greedy.old 5
  change T.width.val+A ≤ start at old
  have hw : T.width.val+A ≤ W := old.trans (ranges.1.trans (ranges.2.1.trans ranges.2.2.1))
  have own : (q 1).val+A ≤ W := by
    rw [show (q 1).val = (Z).owner from v.owner]
    change (Z).owner+A ≤ (Z).ranks+A
    apply Nat.add_le_add_right
    unfold ShrinkRankSpace.Shape.owner ShrinkRankSpace.Shape.ranks ShrinkRankSpace.Shape.gathered
      ShrinkRankSpace.Shape.ids ShrinkRankSpace.Shape.counts
    omega
  have hr : (rankWord).val+A ≤ W := by rw [v.ranks]; rfl
  have endWidth : ShrinkWidthArena.stop X q W < 2^w := by
    change W+2*(B*(q 4).val)+2*(B*(q 4).val)+2*B+2*(B*Q) < 2^w
    rw [v.stride]; change W+6*(B*Q)+2*B < _ at room; omega
  have layout := ShrinkWidthArena.scatterLayout X T q rankWord W v.stride.ge own hr hw endWidth
  have ai := absolute_inputs r fit
  have keep (k : Fin 2) (e : BundleKeys.OldArc X.Base a g) :
      r.post (source s (k.castAdd 1) (arcWord arcOrder e)).val =
        r.rankPost (source s (k.castAdd 1) (arcWord arcOrder e)).val := by
    apply r.afterRank
    have before : (s ((k.castAdd 1).castAdd 2)).val+A ≤ W := by fin_cases k <;> first | exact own | exact hr
    have he : (arcOrder e).val < A := (arcOrder e).isLt
    change ((s ((k.castAdd 1).castAdd 2)).val+((arcOrder e).val % (2^w))) % (2^w) < _
    exact (Nat.mod_le ..).trans_lt ((Nat.add_lt_add_left ((Nat.mod_le ..).trans_lt he) _).trans_le before)
  let oldWidth := fun e ↦ (width s r.rankPost (arcWord arcOrder e)).val
  have ranked : RankedInput X.packingData X.shrinkNumber X.shrinkOrder arcOrder sites s r.rankPost oldWidth :=
    ⟨fun e ↦ (keep 0 e).symm.trans (ai.owners e),fun e ↦ (keep 1 e).symm.trans (ai.ranks e),fun _ ↦ rfl⟩
  have wscan := width_scan s A B r.rankPost r.scatter layout.sourceFits (write_bound layout ranked)
    (regions_of_layout X.packingData X.shrinkNumber X.shrinkOrder arcOrder sites layout ranked) r.widths.scatter
  have aLayout := absolute_layout X (start := start) fit
  let oldKey := fun e ↦ (width acols r.post (arcWord arcOrder e)).val
  have aRanked : RankedInput X.packingData X.shrinkNumber X.shrinkOrder arcOrder sites acols r.post oldKey :=
    ⟨ai.owners,ai.ranks,fun _ ↦ rfl⟩
  have ascan := absolute_scan ap A B r.post abs aLayout.sourceFits (write_bound aLayout aRanked)
    (regions_of_layout X.packingData X.shrinkNumber X.shrinkOrder arcOrder sites aLayout aRanked) last.native
  have color : 2 ≤ Shrink.colors a := State.two_le_packingColors a
  have starts : (s 4).val+2*(B*(s 3).val) ≤ ShrinkWidthArena.prefixBase X q W := by
    rw [show (s 4).val = W from Nat.mod_eq_of_lt fit]; rfl
  obtain ⟨prefixes,abLayout,abSize,_,_⟩ := DemandWidths.allocation s (ShrinkWidthArena.prefixBase X q W)
    color (Nat.two_pow_pos a) layout starts endWidth
  have th := prefix_scan t B prefixes.thick _ r.thickPrefixes r.widths.prefixes.thick.executed
  have cd := prefix_scan u B prefixes.motif _ r.cdPrefixes r.widths.prefixes.motif.executed
  have abCount : (ab 0).val = Q := abSize
  have abScan := ab_scan ab B abLayout (ShrinkWidthArena.prefixedMemory r.rankPost r.scatter r.thickPrefixes r.cdPrefixes)
    r.abPieces (by rw [abCount]; exact r.widths.ab)
  have thCount : (t 0).val = thickCount a := prefixes.thickSize
  have cdCount : (u 0).val = Q := prefixes.motifSize
  rw [thCount] at th; rw [cdCount] at cd; rw [abCount] at abScan
  exact ⟨wscan,th,cd,abScan,ascan⟩

end CompressorRecords.ShrinkBundlePlan.Scheduled

end VPVNP
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePlan.Scheduled.width_sources_oai := @OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePlan.Scheduled.width_sources_oai
