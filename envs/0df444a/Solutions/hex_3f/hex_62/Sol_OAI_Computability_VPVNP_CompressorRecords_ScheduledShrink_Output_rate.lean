-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.Output.rate
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:47:52.426388+00:00
-- url     : https://prove2.me/submissions/6d123bce-3aae-4d8a-ad1e-361b52938094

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
import Mathlib.Data.List.Count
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
import Mathlib.Data.Nat.ModEq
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
import Definitions.hex_a1.hex_c9.Def_OAIQ684E016
import Definitions.hex_4a.hex_0e.Def_OAIQ684E036

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwners
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing endpoint owners in absolute field order

A genuine candidate has an edge type, an original base arc, a subdivision index,
an absolute source lane, and an endpoint side. The scan reads one selected role
from the layout table and follows it to the packed site in the original arc
record. Each missing candidate receives its own auxiliary owner. A separate
scan handles the contiguous dummy fields and uses the cyclic next-site table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem genuine_work (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    (genuineEvents p m i).length = 48 ∧ countProbes (genuineEvents p m i) = 5 := ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem genuine_trace (p : Fin 8 → Word w) (m : Memory w) (i : Word w) (rs : Regs w 16) :
    ∃ rs', trace p i genuine rs m = some (genuineEvents p m i, rs', after m (genuineEvents p m i)) ∧
      rs' 0 = i+1 := by
  simp (config := {decide := true}) [genuine, trace, Op.effect, Function.update, BinaryOp.eval,
    genuineEvents, genuineOwner, roleAddress, oldAddress, subdivAddress, digits, below, select,
    divWord, modWord]
  repeat' apply And.intro
  all_goals rfl

/-- Four table reads and one write compute the next genuine field. -/
theorem genuine_native (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    let M := (template genuine 0).instantiate w p
    execute M.program 49 (M.program.start i) m [] = some ⟨genuineEvents p m i, some (i+1)⟩ := by
  obtain ⟨rs, ht, hr⟩ := genuine_trace p m i (fun _ => 0)
  let M := (template genuine 0).instantiate w p
  change execute M.program (1 + genuine.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]; simp [hr]

theorem dummy_work (p : Fin 3 → Word w) (m : Memory w) (i : Word w) :
    (dummyEvents p m i).length = 19 ∧ countProbes (dummyEvents p m i) = 2 := ⟨rfl,rfl⟩

/-- One next-site read and one write compute the dummy field. -/
theorem dummy_native (p : Fin 3 → Word w) (m : Memory w) (i : Word w) :
    let M := (template dummy 0).instantiate w p
    execute M.program 20 (M.program.start i) m [] = some ⟨dummyEvents p m i, some (i+1)⟩ := by
  let M := (template dummy 0).instantiate w p
  change execute M.program (1 + dummy.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace]
  rfl

end CompressorRecords.SlotOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMFinite
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite path counts for burst RAMs

The fuel bound makes the event history of an individual call finite. The
charge for starting a call also bounds the number of calls in an accepting
execution. These two bounds suffice even when the set of private machine
configurations is infinite. Fixing all shared bits leaves an independent
choice of a valid report list at each site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

/-- Every locally replayed call obeys its own instruction bound. -/
theorem localSegment_event_bound {P : Program w C} {fuel s rs}
    (h : LocalSegment P fuel s rs) : ∀ r ∈ rs, r.events.length < fuel := by
  induction rs generalizing s with
  | nil => simp
  | cons a rs ih =>
    cases s with
    | none => contradiction
    | some s =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact h.1.length_lt
      · exact ih h.2 _ hmem

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning the placement array into local preimage lists

In the third scan of Appendix E, the selected layout has assigned each old site to one
new owner. Visit the old sites in index order. One fixed RAM call reads the selected
owner, appends the old site's index to that owner's bounded list, and returns the next
old index in the persistent state. The call rejects a malformed owner or an exhausted
row. The local traversal of §13 then has all immediate preimages in directly addressed
order, even when the same old vertex supplied several distinct motif roles.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem collectPreimage_trace (pub : Fin 6 → Word w) (i : Word w) (regs : Regs w 7)
    (mem : Memory w) (hi : i < pub 0) (ho : ownerAt pub mem i < pub 2)
    (hcap : mem (countAt pub (ownerAt pub mem i)).val < pub 4) :
    ∃ rs, trace pub i collectPreimage regs mem =
      some (collectEvents pub mem i, rs, collectUpdate pub mem i) ∧ rs 3 = i + 1 := by
  unfold ownerAt countAt at *
  simp (config := { decide := true }) [collectPreimage, prepareRow, appendRecord, trace,
    Op.effect, BinaryOp.eval, Function.update, hi, ho, hcap, collectEvents, collectUpdate,
    ownerAt, countAt, rowAt]
  exact ⟨⟨rfl, rfl⟩, rfl⟩

theorem collectPreimage_invalid (pub : Fin 6 → Word w) (i : Word w) (regs : Regs w 7)
    (mem : Memory w) (h : ¬(i < pub 0 ∧ ownerAt pub mem i < pub 2 ∧
      mem (countAt pub (ownerAt pub mem i)).val < pub 4)) :
    trace pub i collectPreimage regs mem = none := by
  unfold ownerAt countAt at h
  by_cases hi : i < pub 0 <;>
    by_cases ho : mem (pub 1 + i).val < pub 2 <;>
    simp (config := { decide := true }) [collectPreimage, prepareRow, appendRecord, trace,
      Op.effect, BinaryOp.eval, Function.update, hi, ho] at h ⊢
  simp [not_lt_of_ge h]

theorem collectEvents_work (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w) :
    (collectEvents pub mem i).length = 22 ∧ countProbes (collectEvents pub mem i) = 4 := by
  exact ⟨rfl, rfl⟩

/-- A scan visit through the fixed native table, starting with zeroed private state. -/
theorem collectPreimage_native (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w)
    (hi : i < pub 0) (ho : ownerAt pub mem i < pub 2)
    (hcap : mem (countAt pub (ownerAt pub mem i)).val < pub 4) :
    let M := (template collectPreimage 3).instantiate w pub
    execute M.program 23 (M.program.start i) mem [] =
      some ⟨collectEvents pub mem i, some (i + 1)⟩ := by
  obtain ⟨rs, ht, hrs⟩ := collectPreimage_trace pub i (fun _ => 0) mem hi ho hcap
  let M := (template collectPreimage 3).instantiate w pub
  change execute M.program (1 + collectPreimage.length) ⟨M.entry, i, fun _ => 0, fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace, ht]
  simp [hrs]

end CompressorRecords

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
-- module Solutions.OAIQ684.VPVNP_CompressorSlicePairVisit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
-- module Solutions.OAIQ684.VPVNP_CompressorSlotScatter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverting a rectangular endpoint table in external RAM

The input is indexed by ordered incidence and gives the absolute endpoint field of
that incidence. One burst call reads this field and stores the incidence index at
that field in the inverse table. An injective input can leave holes in the inverse
table. The pass preserves every hole as well as all memory outside the table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotScatter

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w n capacity : ℕ}

theorem visit_native (pub : Fin 2 → Word w) (mem : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w pub
    execute M.program 10 (M.program.start i) mem [] =
      some ⟨events pub i (mem (pub 0 + i).val), some (i + 1)⟩ := by
  change execute ((template visit 0).instantiate w pub).program (1 + visit.length)
    ⟨_, i, fun _ => 0, fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace]
  rfl

end CompressorRecords.SlotScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBaseScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scan of packed base arcs

Each call starts at one packed base and outgoing slot. Two reads follow the
lane-zero source row to its adjacent incoming field in the inverse table.
The worker strips the incoming side and lane digits, writes the base target
and lane displacement to separate arrays, and advances its persistent cursor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotBaseScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem events_work (p : Fin 6 → Word w) (m : Memory w) (i : Word w) :
    countProbes (events p m i) = 4 ∧ (events p m i).length = 32 := ⟨rfl, rfl⟩

set_option maxRecDepth 8192 in
/-- The two lookups precede both writes, so the words in the trace are computed
from the memory at the start of the call, even if some addresses coincide. -/
theorem native (p : Fin 6 → Word w) (m : Memory w) (i : Word w) :
    let M := (template code 0).instantiate w p
    execute M.program 33 (M.program.start i) m [] = some ⟨events p m i, some (i+1)⟩ := by
  change execute ((template code 0).instantiate w p).program (1+code.length)
    ⟨_, i, fun _ => 0, fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace]
  rfl

end CompressorRecords.SlotBaseScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerAux
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native initialization of the auxiliary endpoint owner tables

One eight-cell scan writes the selected layout's A, B, and D column offsets.
Another scan rotates the tag digit of each site, keeping its vertex and lane.
Both tables are produced by fixed straight-line programs, using one write per
cell and no external reads.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners.Aux

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open Compression Compression.SurvivingSlots Slots SlotSchedule

variable {w : ℕ}

theorem role_native (p : Fin 2 → Word w) (m : Memory w) (i : Word w) :
    let M := (template roleCode 0).instantiate w p
    execute M.program 26 (M.program.start i) m [] = some
      ⟨oneWrite 23 (p 1+i) (roleValue (p 0) i), some (i+1)⟩ := by
  let M := (template roleCode 0).instantiate w p
  change execute M.program (1+roleCode.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace]; rfl

theorem next_native (p : Fin 3 → Word w) (m : Memory w) (i : Word w) :
    let M := (template nextCode 0).instantiate w p
    execute M.program 19 (M.program.start i) m [] = some
      ⟨oneWrite 16 (p 2+i) (nextValue p i), some (i+1)⟩ := by
  let M := (template nextCode 0).instantiate w p
  change execute M.program (1+nextCode.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace]; rfl

end CompressorRecords.SlotOwners.Aux

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotPhaseCosts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Costs of the physical slot and slice passes of Appendix E

A pass is charged for every worker call and external probe, including visits to
empty records. The site count multiplies constants determined by the degree and
the subdivision template. Field widths affect the values stored in words, while
the directory allocations count fields and candidate intersections.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseCosts

open BurstRAM Compression

variable {w : ℕ}

/-- The native schedule consumes one branch record per executed worker. -/
theorem run_length {C : Type*} {P : BurstRAM.Program w C} {fuel st mem bs rs}
    (hr : runSegment P fuel st mem bs = some rs) : rs.length = bs.length := by
  have h := ((runSegment_iff ..).mp hr).2.2
  simpa [branchPaths] using congrArg List.length h

/-- Each report in a successful native segment obeys the segment worker cap. -/
theorem run_cap {C : Type*} {P : BurstRAM.Program w C} {fuel st mem bs rs}
    (hr : runSegment P fuel st mem bs = some rs) : ∀ r ∈ rs, r.events.length + 1 ≤ fuel :=
  fun r h ↦ localSegment_event_bound ((runSegment_iff ..).mp hr).1 r h

/-- Accumulate the event counts of each successful call, including guarded workers
which reject invalid addresses. -/
private theorem checked_scan {C : Type*} {P : BurstRAM.Program w C} {fuel steps probes ticks : ℕ}
    (one : ∀ m i r, execute P fuel (P.start i) m [] = some r →
      r.events.length = ticks ∧ r.probes = probes)
    {s : Option (Word w)} {m : Memory w} {rs : List (Report w)}
    (hr : runSegment P fuel s m (List.replicate steps []) = some rs) :
    rs.length = steps ∧ RAMBuckets.cost Report.probes rs = (1+probes)*steps ∧
      (rs.map fun r ↦ r.events.length+1).sum = (ticks+1)*steps ∧
      ∀ r ∈ rs, r.events.length = ticks := by
  induction steps generalizing s m rs with
  | zero =>
    have h : rs = [] := by simpa [runSegment] using hr.symm
    simp [h]
  | succ n ih =>
    cases s with
    | none => simp [List.replicate_succ, runSegment] at hr
    | some s =>
      rw [List.replicate_succ, runSegment] at hr
      cases h : execute P fuel (P.start s) m [] with
      | none => rw [h] at hr; contradiction
      | some r =>
        rw [h] at hr
        obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp hr
        obtain ⟨hl, hc, hi, hh⟩ := ih htail
        obtain ⟨ht, hp⟩ := one _ _ _ h
        refine ⟨by simp [hl], ?_, ?_, fun rep h ↦ ?_⟩
        · rw [RAMBuckets.cost, hp, hc, Nat.mul_succ]; omega
        · rw [List.map_cons, List.sum_cons, ht, hi, Nat.mul_succ]; omega
        · rcases List.mem_cons.mp h with rfl | h
          · exact ht
          · exact hh _ h

/-- Raw report statistics of a deterministic worker with fixed per-call counts. -/
theorem fixedScanCounts {C : Type*} {P : BurstRAM.Program w C} {fuel steps probes ticks : ℕ}
    (ev : Memory w → Word w → List (Event w))
    (hn : ∀ m i, execute P fuel (P.start i) m [] = some ⟨ev m i, some (i + 1)⟩)
    (he : ∀ m i, (ev m i).length = ticks ∧ countProbes (ev m i) = probes)
    {s : Word w} {m : Memory w} {rs : List (Report w)}
    (hr : runSegment P fuel (some s) m (List.replicate steps []) = some rs) :
    rs.length = steps ∧ RAMBuckets.cost Report.probes rs = (1+probes)*steps ∧
      (rs.map fun r ↦ r.events.length+1).sum = (ticks+1)*steps ∧
      ∀ r ∈ rs, r.events.length = ticks := by
  apply checked_scan _ hr
  intro mem i r h
  rw [hn mem i] at h
  cases h
  exact he mem i

open PrimedStackRAM in
private theorem preimage_scan_cost {p : Fin 6 → Word w} {m : Memory w} {steps : ℕ}
    {rs : List (Report w)}
    (hr : runSegment ((template collectPreimage 3).instantiate w p).program 23
      (some 0) m (List.replicate steps []) = some rs) :
    RAMBuckets.cost Report.probes rs = 5*steps := by
  refine (checked_scan (probes := 4) (ticks := 22) ?_ hr).2.1
  intro mem i rep he
  by_cases h : i < p 0 ∧ ownerAt p mem i < p 2 ∧ mem (countAt p (ownerAt p mem i)).val < p 4
  · rw [collectPreimage_native p mem i h.1 h.2.1 h.2.2] at he
    cases he
    exact collectEvents_work p mem i
  · change execute ((template collectPreimage 3).instantiate w p).program (1+collectPreimage.length)
      ⟨_, i, fun _ ↦ 0, fun _ ↦ 0⟩ mem [] = _ at he
    rw [execute_template, run_eq_trace, collectPreimage_invalid p i _ mem h] at he
    cases he

/-- Exact charged work of all five endpoint passes from the native segment executions
alone. A successful guarded append checks its owner and capacity before its two writes. -/
theorem slotLevelExactCost {s : SlotLevel.Shape} {h : SlotLevel.Heads} {m : Memory w}
    {r : SlotLevel.Reports w} (native : r.Native s h m) :
    RAMBuckets.cost Report.probes r.all =
      6*SlotLevel.genuineCount s + 3*SlotLevel.dummyCount s + 5*SlotLevel.fields s +
        3*(SlotLevel.owners s*s.newDegree) + 5*SlotLevel.baseArcs s := by
  obtain ⟨rg, rd, rf, ri, rb⟩ := native
  have g := fixedScanCounts _ (SlotOwners.genuine_native _) (SlotOwners.genuine_work _) rg
  have d := fixedScanCounts _ (SlotOwners.dummy_native _) (SlotOwners.dummy_work _) rd
  have f := preimage_scan_cost rf
  let ip := SlotLevel.bank s h w .invertFields
  have i := fixedScanCounts (probes := 2) (ticks := 9)
    (fun mem x ↦ SlotScatter.events ip x (mem (ip 0+x).val)) (SlotScatter.visit_native ip)
    (fun _ _ ↦ ⟨rfl,rfl⟩) ri
  have b := fixedScanCounts _ (SlotBaseScan.native _)
    (fun mem x ↦ (SlotBaseScan.events_work _ mem x).symm) rb
  simp only [SlotLevel.Reports.all, RAMBuckets.cost_append, g.2.1, d.2.1, f, i.2.1, b.2.1]

/-- The five selected slot passes from `SlotLevel.run_selected`, including the lane-zero
base matching writeback. All counts and the highest allocated address are linear in the
number of packed sites, independently of the wire widths. -/
theorem slotLevelBounds (s : SlotLevel.Shape) (h : SlotLevel.Heads) (m : Memory w)
    (r : SlotLevel.Reports w) (hnative : r.Native s h m) (hlanes : 1 ≤ s.lanes)
    (hwork : RAMBuckets.cost Report.probes r.all =
      6 * SlotLevel.genuineCount s + 3 * SlotLevel.dummyCount s + 5 * SlotLevel.fields s +
      3 * (SlotLevel.owners s * s.newDegree) + 5 * SlotLevel.baseArcs s) :
    let P := SlotLevel.sites s
    let pad := SlotLevel.pad s
    let U := 4*s.oldDegree*(2^s.colors*s.oldDegree)*(∑ t, s.subdivisions t)
    r.all.length ≤ P*(4*(U+pad) + 3*s.newDegree) ∧
      RAMBuckets.cost Report.probes r.all ≤ P*(22*U+16*pad+11*s.newDegree) ∧
      (∀ rep ∈ r.all, rep.events.length+1 ≤ 49) ∧
      SlotLevel.stopAddress s h ≤ h.scratch +
        P*(6*(U+pad) + 2 + (4+2*(U+pad))*s.newDegree) := by
  intro P pad U
  have hn : s.bases*s.tags ≤ P := by
    change _ ≤ s.bases*(s.tags*s.lanes)
    rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ hlanes
  have hg : SlotLevel.genuineCount s = P*(2*U) := by
    dsimp [SlotLevel.genuineCount, P, SlotLevel.sites, U, Slots.keyCount] <;> ring
  have hd : SlotLevel.dummyCount s = P*(2*pad) := by
    dsimp [SlotLevel.dummyCount, P, pad] <;> ring
  have hf : SlotLevel.fields s = P*(2*(U+pad)) := by
    rw [← SlotLevel.counts_add, hg, hd]; ring
  have ho : SlotLevel.owners s = 2*P := Nat.mul_comm ..
  have hb : SlotLevel.baseArcs s ≤ P*s.newDegree := Nat.mul_le_mul_right _ hn
  obtain ⟨rg,rd,rf,ri,rb⟩ := hnative
  have lens := fun {C : Type} {p : BurstRAM.Program w C} {fuel st mem n} {rs : List (Report w)}
    (hr : runSegment p fuel st mem (List.replicate n []) = some rs) ↦
    (run_length hr).trans (List.length_replicate ..)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [SlotLevel.Reports.all, List.length_append, lens rg, lens rd, lens rf, lens ri,
      lens rb,
      hg, hd, hf, ho]
    linarith only [hb]
  · rw [hwork,hg,hd,hf,ho]
    linarith only [hb]
  · intro rep hr
    simp only [SlotLevel.Reports.all,List.mem_append] at hr
    rcases hr with (((hh|hh)|hh)|hh)|hh
    · exact run_cap rg _ hh
    · exact (run_cap rd _ hh).trans (by decide)
    · exact (run_cap rf _ hh).trans (by decide)
    · exact (run_cap ri _ hh).trans (by decide)
    · exact (run_cap rb _ hh).trans (by decide)
  · dsimp only [SlotLevel.stopAddress, SlotLevel.shiftsHead, SlotLevel.targetsHead,
      SlotLevel.inverseHead, SlotLevel.rowsHead]
    rw [hf, ho]; linarith only [hb]

end CompressorRecords.PhaseCosts

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCatalogRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native worker traffic at an actual compressor state

The greedy color and tag readers are charged per original base. Dense bundle
arrays are charged by the actual old-port count, and the refresh tie and supply
arrays by the counts of blocks, ports and expander arcs. The per-call caps
depend on the fixed degrees and tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CatalogRates

open BurstRAM Compression PhaseCosts
variable {w : ℕ}

theorem shrinkShape_positions {a g : ℕ} (X : State a (packingLaneBits a g))
    (subdiv : Fin 4 → ℕ) (degree : ℕ) :
    let s := shrinkShape X subdiv degree
    SlotLevel.sites s*(2^s.colors*s.oldDegree) = X.positions := by
  simp only [shrinkShape, SlotLevel.sites, State.positions, Fintype.card_prod,
    Fintype.card_congr (bitWordFinEquiv (packingLaneBits a g)), Fintype.card_fin,
      packingLaneBits, pow_add,
    Shrink.colors, Shrink.J]
  ring

open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseCosts (checked_scan)

open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseCosts (preimage_scan_cost)

end CompressorRecords.CatalogRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBlockPlanner
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem publish_native {w : ℕ} (dest value : Expr) (pub : Fin 2 → Word w) (s : Word w)
    (m : Memory w) :
    let M := ((publish dest value).worker.table.instantiate w pub).program
    let es := [.tick,.tick,.tick,.write (pub 0) (pub 1),.tick,.tick]
    execute M 7 (M.start s) m [] = some ⟨es,some (s+1)⟩ ∧
      after m es = writeMemory m (pub 0) (pub 1) ∧ countProbes es = 1 ∧ choiceBits es = [] := by
  refine ⟨?_,rfl,rfl,rfl⟩
  change execute ((PrimedStackRAM.template put 0).instantiate w pub).program (1+put.length)
    ⟨((PrimedStackRAM.template put 0).instantiate w pub).entry,s,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
  rw [execute_template,run_eq_trace]
  rfl

end CompressorRecords.BlockPlanner

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlatRowOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCopyIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Copying the six incidence columns into the next level

The worker copies one external word per call. Each column starts at cursor zero
and stops after its populated rows. The three base columns therefore copy only
base ports, even when the actual columns have many more lane positions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CopyIncidence

open BurstRAM BurstRAM.PrivateRAM Compression PrimedStackRAM PhaseRecipe
open scoped Fin.CommRing

variable {w a l : ℕ}

variable (X : State a l) (T U : IncidenceDirectory w)

theorem reports_work (cs : List (Fin 6)) (m : Memory w) :
    let rs := reports X T U cs m
    rs.length = (cs.map (rows X)).sum ∧ RAMBuckets.cost Report.probes rs = 3*(cs.map (rows X)).sum ∧
    ∀ r ∈ rs, r.events.length = 11 ∧ r.probes = 2 ∧ choiceBits r.events = [] := by
  induction cs generalizing m with
  | nil => exact ⟨rfl,rfl,by simp [reports]⟩
  | cons c cs ih =>
    let rs := columnScan X T U c m
    obtain ⟨_,_,hl,hw,hcost⟩ := scan_native (T.column c) (U.column c) 0 (rows X c) m
    obtain ⟨ht,hct,hwt⟩ := ih (after m (eventLog rs))
    dsimp only
    simp only [reports,List.map_cons,List.sum_cons,List.length_append,RAMBuckets.cost_append,List.mem_append]
    exact ⟨congrArg₂ (·+·) hl ht, (congrArg₂ (·+·) hcost hct).trans (Nat.mul_add ..).symm,
      fun r h ↦ h.elim (hw r) (hwt r)⟩

private theorem full_count : (allColumns.map (rows X)).sum =
    3*(Fintype.card X.Base * 2^a) + 3*(X.positions * 2^a) := by
  change _ + (_ + (_ + (_ + (_ + (_ + 0))))) = _
  dsimp [allColumns,rows]
  omega

end CompressorRecords.CopyIncidence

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
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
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

theorem visits_length (I : Inputs) (m n : ℕ) : (visits I m n).length = m+n+2*(m*n) := by
  simp [visits,phases]; omega

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledSliceRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Traffic of the flattened slice workers

All AB operands are affine functions of the global bundle ordinal. The
flattening prologue uses registers for these operands. Each surviving-role
worker reads the selected term and writes the thirteen cells of a piece.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledRates

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM ShrinkABSliceRecipe SliceRAM
open PhaseCosts ShrinkSliceSweep

variable {w : ℕ}

private theorem affineProbes {k : ℕ} (pub : FlatRows.Public k w) (s : Word w) (m : Memory w) :
    countProbes (FlatRows.events (fun _ => false) pub s m) = 0 := by
  have h (is : List (Fin (k+1))) :
      countProbes (is.flatMap (FlatRows.operandEvents (fun _ => false) pub s m)) = 0 := by
    induction is with
    | nil => rfl
    | cons i is ih => rw [List.flatMap_cons,Greedy.probes_append,ih,Nat.add_zero]; rfl
  rw [FlatRows.events,Greedy.probes_append,Greedy.probes_append,h]; rfl

open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (execute_reads)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (execute_stores)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (wordStores)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (reads)

/-- A pair visit charges four input probes and at most three writes, including
successful executions at the machine's arithmetic boundary. -/
private theorem pairProbes (p : Fin 6 → Word w) (s : Word w) (m : Memory w) (r : Report w)
    (hr : execute (IndexedPair.table.instantiate w p).program 38
      ((IndexedPair.table.instantiate w p).program.start s)
      m [] = some r) : r.probes ≤ 7 := by
  rw [execute_reads p s m 14,execute_stores p s m _ rfl rfl] at hr
  obtain rfl := Option.some.inj hr
  change countProbes (reads p s m ++ wordStores _ _ _ _ _) ≤ 7
  rw [Greedy.probes_append,show countProbes (reads p s m) = 4 from rfl]
  have bound (a s t lo hi : Word w) : countProbes (wordStores a s t lo hi) ≤ 3 := by
    unfold wordStores; split <;> first | exact (le_refl 3) | exact (by decide : 1 ≤ 3)
  exact Nat.add_le_add_left (bound ..) 4

/-- Probe count is unchanged when direct affine operands prepare the flattened
call. Its instruction overhead is already included in the execution budget. -/
private theorem flatProbes {r p k : ℕ} (core : Template p r k) (fuel limit : ℕ)
    (one : ∀ (u : Fin k → Word w) x mem rep, execute (core.instantiate w u).program fuel
      ((core.instantiate w u).program.start x) mem [] = some rep → rep.probes ≤ limit)
    (bank : FlatRows.Public k w) (m : Memory w) (st : Word w) (rep : Report w) :
    let P := ((FlatRows.compile core (fun _ => false)).instantiate w bank).program
    execute P (fuel+(3+7*(k+1))) (P.start st) m [] = some rep → rep.probes ≤ limit := by
  intro P run
  rw [FlatRows.execute_flat] at run
  obtain ⟨localReport,hl,rfl⟩ := Option.map_eq_some_iff.mp run
  change countProbes (_++localReport.events) ≤ limit
  rw [Greedy.probes_append,affineProbes,Nat.zero_add]; exact one _ _ _ _ hl

private theorem abOne {m n : ℕ} (I : Inputs) (j : Stage m n)
    (bank : Fin (stage I j).worker.params → Word w) (mem : Memory w) (st : Word w)
      (rep : Report w) :
    let P := ((stage I j).worker.table.instantiate w bank).program
    execute P (abFuel j) (P.start st) mem [] = some rep → rep.probes ≤ abProbeCap j := by
  cases j with
  | clear i =>
    apply flatProbes (template clearOps 0) 8 1 _ bank mem st rep
    intro u x m r hr
    have he := clearVisit_native (u 0) x m
    have single : (fun _ : Fin 1 => u 0) = u := funext (fun i => by fin_cases i; rfl)
    rw [single] at he
    rw [he] at hr; cases hr; exact le_rfl
  | pair i => exact flatProbes IndexedPair.table 38 7 pairProbes bank mem st rep
  | refs i =>
    apply flatProbes adjTemplate 36 7 _ bank mem st rep
    intro u x m r hr
    rw [adjVisit_native u m x] at hr
    cases hr
    change countProbes _ ≤ 7
    rw [(adjEvents_work u m x).1]; split <;> decide

private theorem boundedScan {C : Type*} {P : BurstRAM.Program w C} {fuel limit calls : ℕ}
    (s : Option (Word w))
    (one : ∀ mem st rep, execute P fuel (P.start st) mem [] = some rep → rep.probes ≤ limit)
    (mem : Memory w) (rs : List (Report w)) (run : runSegment P fuel s mem
      (List.replicate calls []) = some rs) :
    RAMBuckets.cost Report.probes rs ≤ (1+limit)*calls := by
  induction calls generalizing s mem rs with
  | zero => have h : rs = [] := (Option.some.inj run).symm; simp [h]
  | succ n ih =>
    cases s with
    | none => simp [List.replicate_succ,runSegment] at run
    | some st =>
      rw [List.replicate_succ,runSegment] at run
      cases he : execute P fuel (P.start st) mem [] with
      | none => simp [he] at run
      | some r =>
        rw [he] at run
        obtain ⟨more,hm,rfl⟩ := Option.map_eq_some_iff.mp run
        have hp := one mem st r he
        have ht := ih _ _ more hm
        rw [RAMBuckets.cost,Nat.mul_succ]; omega

private theorem abWalk {m n rows : ℕ} (I : Inputs) {js : List (Stage m n)} {mem : Memory w}
    {rs : List (Report w)}
    (h : SourceWalk (ABSource I rows) js mem rs) :
    rs.length = rows*js.length ∧
      RAMBuckets.cost Report.probes rs ≤ rows*(js.map (fun j ↦ 1+abProbeCap j)).sum ∧
      ∀ r ∈ rs, r.events.length+1 ≤ 95 := by
  induction h with
  | done => simp
  | @next j js mem rs more src _ ih =>
    obtain ⟨bank,run⟩ := src
    have n := (run_length run).trans (List.length_replicate ..)
    have c := boundedScan _ (abOne I j bank) _ _ run
    refine ⟨?_,?_,?_⟩
    · rw [List.length_append,n,ih.1,List.length_cons,Nat.mul_succ,Nat.add_comm]
    · rw [RAMBuckets.cost_append,List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (c.trans_eq (Nat.mul_comm ..)) ih.2.1
    · intro rep hr
      rcases List.mem_append.mp hr with ha|hb
      · exact (run_cap run rep ha).trans (by cases j <;> simp only [abFuel] <;> decide)
      · exact ih.2.2 _ hb

/-- Whole-level AB table, with a fixed number of scheduler visits independent of the
number of bundles and of their selected widths. -/
theorem flatABCounts {m n rows : ℕ} (I : Inputs) {mem : Memory w} {rs : List (Report w)}
    (h : SourceWalk (ABSource I rows) (phases m n) mem rs) :
    rs.length = rows*(m+n+2*(m*n)) ∧
      RAMBuckets.cost Report.probes rs ≤ rows*(2*(m+n)+16*(m*n)) ∧
      ∀ r ∈ rs, r.events.length+1 ≤ 95 := by
  obtain ⟨len,work,cap⟩ := abWalk I h
  have hl := visits_length I m n
  rw [visits,List.length_map] at hl
  rw [hl] at len
  have weight : ((phases m n).map (fun j => 1+abProbeCap j)).sum = 2*(m+n)+16*(m*n) := by
    simp only [phases,List.map_append,List.sum_append,List.map_map]
    change ((List.finRange (m+n)).map (fun _ => 2)).sum +
      ((List.finRange (m*n)).map (fun _ => 8)).sum +
      ((List.finRange (m*n)).map (fun _ => 8)).sum = _
    simp [List.map_const'] <;> ring
  rw [weight] at work
  exact ⟨len,work,cap⟩

private theorem flatTotal {r p k : ℕ} (core : Template p r k) (fuel : ℕ)
    (one : ∀ (u : Fin k → Word w) st mem, ∃ rep, execute (core.instantiate w u).program fuel
      ((core.instantiate w u).program.start st) mem [] = some rep)
    (bank : FlatRows.Public k w) (mem : Memory w) (st : Word w) :
    let P := ((FlatRows.compile core (fun _ => false)).instantiate w bank).program
    ∃ rep, execute P (fuel+(3+7*(k+1))) (P.start st) mem [] = some rep := by
  intro P
  let v := FlatRows.value (fun _ => false) bank st mem
  obtain ⟨r,h⟩ := one (fun j => v j.castSucc) (v (Fin.last k)) mem
  rw [FlatRows.execute_flat,h]; exact ⟨_,rfl⟩

private theorem abTotal {m n : ℕ} (I : Inputs) (j : Stage m n)
    (bank : Fin (stage I j).worker.params → Word w)
    (mem : Memory w) (st : Word w) :
    let P := ((stage I j).worker.table.instantiate w bank).program
    ∃ rep, execute P (abFuel j) (P.start st) mem [] = some rep := by
  cases j with
  | clear i =>
    apply flatTotal (template clearOps 0) 8 _ bank mem st
    intro u x m
    have h := clearVisit_native (u 0) x m
    rw [show (fun _ : Fin 1 => u 0) = u from funext fun j => by fin_cases j; rfl] at h
    exact ⟨_,h⟩
  | pair i =>
    apply flatTotal IndexedPair.table 38 _ bank mem st
    intro u x m
    rw [execute_reads u x m 14,execute_stores u x m _ rfl rfl]; exact ⟨_,rfl⟩
  | refs i =>
    apply flatTotal adjTemplate 36 _ bank mem st
    intro u x m; exact ⟨_,adjVisit_native u m x⟩

private theorem useFixedFuel {C : Type*} (P : BurstRAM.Program w C) {fixed cap n : ℕ}
    (total : ∀ m s, ∃ r, execute P fixed (P.start s) m [] = some r)
    {s : Option (Word w)} {m : Memory w} {rs : List (Report w)}
    (run : runSegment P cap s m (List.replicate n []) = some rs) :
    runSegment P fixed s m (List.replicate n []) = some rs := by
  induction n generalizing s m rs with
  | zero => exact run
  | succ n ih =>
    cases s with
    | none => simp [List.replicate_succ,runSegment] at run
    | some st =>
      rw [List.replicate_succ,runSegment] at run ⊢
      cases hc : execute P cap (P.start st) m [] with
      | none => simp [hc] at run
      | some r =>
        rw [hc] at run
        obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp run
        obtain ⟨s,hs⟩ := total m st
        have eqn : s = r := (execute_prefix_unique hs (suffix := []) hc).2
        rw [hs,eqn]
        change (runSegment P fixed r.result (after m r.events) (List.replicate n [])).map
          (r :: ·) = _
        rw [ih ht]; rfl

/-- Each successful planner row can be replayed at its fixed worker-specific fuel,
including when the external scheduler supplied a larger uniform allowance. -/
theorem abSourceOfScheduled {m n rows cap : ℕ} (I : Inputs) (pub : Fin 5 → Word w) (state : Word w)
    (ref : Memory w) {j : Stage m n} {mem : Memory w} {rs : List (Report w)}
    (source : ShrinkABSliceRecipe.Source I pub state ref rows cap j mem rs) : ABSource I rows j
      mem rs :=
  ⟨fun i => ((stage I j).params i).eval pub state ref,useFixedFuel _ (abTotal I j _) source⟩

/-- Resource count on the exact full AB calendar walk generated by its planner. -/
theorem scheduledABCounts {m n rows cap : ℕ} (I : Inputs) (pub : Fin 5 → Word w) (state : Word w)
    (ref : Memory w) {mem : Memory w} {rs : List (Report w)}
    (h : SourceWalk (ShrinkABSliceRecipe.Source I pub state ref rows cap) (phases m n) mem rs) :
    rs.length = rows*(m+n+2*(m*n)) ∧ RAMBuckets.cost Report.probes rs ≤ rows*(2*(m+n)+16*(m*n)) ∧
      ∀ r ∈ rs, r.events.length+1 ≤ 95 := by
  apply flatABCounts (mem := mem) I
  generalize phases m n = js at h ⊢
  induction h with
  | done => exact .done _
  | next head _ tail => exact .next (abSourceOfScheduled I pub state ref head) tail

end CompressorRecords.ScheduledRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidthScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Materializing widths in canonical outgoing-port order

Look up an outgoing slot's absolute field in the sorted incidence row. Its
numeric arc identifier identifies the old arc, role edge and subdivision.
Read the corresponding split-width cell. A dummy uses a masked zero offset
and writes zero independently of the value read there.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotWidthScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem events_after (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    after m (events p m i) = writeMemory m (p 7+i) (width p m i) := rfl

theorem events_work (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    (events p m i).length = 42 ∧ countProbes (events p m i) = 3 := ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem visit_trace (p : Fin 8 → Word w) (m : Memory w) (i : Word w) (regs : Regs w 12) :
    ∃ rs, trace p i visit regs m = some (events p m i, rs, after m (events p m i)) ∧ rs 0=i+1 := by
  rw [events_after]
  simp (config := {decide := true}) [visit,trace,Op.effect,Function.update,events,splitAddr,width,
    offset,keep,arc,row,divW,modW,BinaryOp.eval]
  repeat' apply And.intro
  all_goals rfl

theorem native (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 43 (M.program.start i) m [] = some ⟨events p m i, some (i+1)⟩ := by
  obtain ⟨rs, ht, hv⟩ := visit_trace p m i (fun _ => 0)
  let M := (template visit 0).instantiate w p
  change execute M.program (1+visit.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template,run_eq_trace,ht]; simp [hv]

end CompressorRecords.SlotWidthScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBuildInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the input tables for the selected slot directory

Four independent one-call phases publish the subdivision lengths. The following
scans write the selected roles, compute the cyclic site successor and clear every
append counter. The old arc and split-width rows precede the newly allocated
tables and survive all seven phases.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Preparation

open Compression Compression.PackingData SlotOwners SlotLevel Slots
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- The four one-call phases restart their local cursor and publish one value each. -/
theorem publish_run (base : ℕ) (values : Fin 4 → ℕ) (mem : Memory w) (i : Fin 4) :
    let P := ((BlockPlanner.publish (.lit (base+i.val)) (.lit (values i))).worker.table.instantiate
      w (publishBank base values w i)).program
    runSegment P 7 (some 0) mem [[]] = some [published base values w i] := by
  intro P
  have he := (BlockPlanner.publish_native (.lit (base+i.val)) (.lit (values i))
    (publishBank base values w i) 0 mem).1
  change execute P 7 (P.start 0) mem [] = some ⟨_,some (0+1)⟩ at he
  simp only [runSegment,he,Option.map_some,List.cons.injEq,Option.some.injEq,and_true]
  simp only [zero_add]
  rfl

/-- Calls, calls plus external probes, total dispatched instructions, and the
per-call instruction bound for the entire seven-phase preparation program. -/
theorem Reports.Native.resources {r : Reports w} {s : Shape} {h : Heads} {layout : Bool}
    {mem : Memory w} (native : r.Native s h layout mem) :
    let n := owners s+fields s
    r.all.length = 12+sites s+n ∧
      RAMBuckets.cost Report.probes r.all = 24+2*sites s+2*n ∧
      (r.all.map (fun rep ↦ rep.events.length+1)).sum = 236+19*sites s+8*n ∧
      ∀ rep ∈ r.all, rep.events.length+1 ≤ 26 := by
  intro n
  obtain ⟨hpub,hr,hn,hc⟩ := native
  have same : r.publish = published h.subdivisions s.subdivisions w := by
    funext i
    have h := (hpub i).symm.trans (publish_run h.subdivisions s.subdivisions
      (after mem (eventLog ((List.ofFn r.publish).take i.val))) i)
    exact List.cons.inj (Option.some.inj h) |>.1
  have role := PhaseCosts.fixedScanCounts (probes := 1) (ticks := 25) _
    (Aux.role_native (roleBank h layout w)) (fun _ _ ↦ ⟨rfl,rfl⟩) hr
  have cyclic := PhaseCosts.fixedScanCounts (probes := 1) (ticks := 18) _
    (Aux.next_native (cyclicBank s h w)) (fun _ _ ↦ ⟨rfl,rfl⟩) hn
  have clear := PhaseCosts.fixedScanCounts (probes := 1) (ticks := 7) _
    (fun m i ↦ SliceRAM.clearVisit_native (word (h.scratch+fields s)) i m) (fun _ _ ↦ ⟨rfl,rfl⟩) hc
  let ps := List.ofFn (published h.subdivisions s.subdivisions w)
  have pl : ps.length = 4 := rfl
  change r.all.length = _ ∧ _ ∧ _ ∧ _
  rw [Reports.all,same]
  change (ps++r.roles++r.cyclic++r.clear).length = _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · simp only [List.length_append,pl,role.1,cyclic.1,clear.1]; rfl
  · simp only [RAMBuckets.cost_append,role.2.1,cyclic.2.1,clear.2.1]; rfl
  · simp only [List.map_append,List.sum_append,role.2.2.1,cyclic.2.2.1,clear.2.2.1]; rfl
  · intro rep hx
    simp only [List.mem_append] at hx
    rcases hx with ((hp|hr)|hn)|hc
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      exact (by decide : 6+1 ≤ 26)
    · rw [role.2.2.2 rep hr]
    · rw [cyclic.2.2.2 rep hn]; decide
    · rw [clear.2.2.2 rep hc]; decide

end CompressorRecords.ShrinkSlots.Preparation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expanding base incidence into the actual slot columns

The forward scan reads the base mate and the source arc's displacement. The
reverse scan first recovers the source from the inverse base permutation and
then reads that source's displacement. In both directions the lane changes by
one native XOR, since binary-vector translations are their own inverses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotIncidencePass

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression IncidenceDirectory SourceTransport

variable {w a l : ℕ}

variable (p : Fin 5 → Word w)

theorem events_work (rev : Bool) (m : Memory w) (i : Word w) :
    (events p rev m i).length = 27 ∧ countProbes (events p rev m i) = 3 := ⟨rfl,rfl⟩

private theorem events_after (rev : Bool) (m : Memory w) (i : Word w) :
    after m (events p rev m i) = writeMemory m (p 4+i) (dest p rev m i) := rfl

set_option maxRecDepth 4096 in
private theorem visit_trace (rev : Bool) (m : Memory w) (i : Word w) (rs : Regs w 9) :
    ∃ out, trace p i (visit rev) rs m =
        some (events p rev m i, out, after m (events p rev m i)) ∧ out 0 = i+1 := by
  rw [events_after]
  cases rev <;> simp (config := {decide := true}) [visit, events, dest, shiftAddr, mate, base, lane,
    trace, Op.effect, BinaryOp.eval, divW, modW, Function.update] <;> rfl

theorem native (rev : Bool) (m : Memory w) (i : Word w) :
    let M := (template (visit rev) 0).instantiate w p
    execute M.program 28 (M.program.start i) m [] = some ⟨events p rev m i, some (i+1)⟩ := by
  obtain ⟨rs, ht, hv⟩ := visit_trace p rev m i (fun _ => 0)
  let M := (template (visit rev) 0).instantiate w p
  change execute M.program (1+(visit rev).length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]
  simp [hv]

end CompressorRecords.SlotIncidencePass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledSlotRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Charged work of the complete shrinking slot program

The seven preparation segments, nine slot and incidence segments, and six
canonical copy segments form the 22 visits of the fixed slot plan.
The copy also applies to the output of a port refresh.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledRates

open Compression BurstRAM PhaseCosts SlotLevel ShrinkSlots

variable {w : ℕ}

open _root_.OAI.Computability.VPVNP.CompressorRecords.CopyIncidence (full_count)

/-- Six canonical transfer passes for any selected output state. The first three
columns have one cell per base port and the remaining three one per actual port. -/
theorem copyColumns {a l : ℕ} (X : State a l) (T U : IncidenceDirectory w) (m : Memory w) :
    let rs := CopyIncidence.reports X T U CopyIncidence.allColumns m
    CopyIncidence.Runs X T U CopyIncidence.allColumns m rs ∧
      rs.length = 3*(Fintype.card X.Base*2^a)+3*(X.positions*2^a) ∧
      RAMBuckets.cost Report.probes rs = 9*(Fintype.card X.Base*2^a)+9*(X.positions*2^a) ∧
      RAMBuckets.cost Report.probes rs ≤ X.positions*(18*2^a) ∧
      ∀ r ∈ rs, r.events.length+1 = 12 := by
  intro rs
  obtain ⟨n,c,h⟩ := CopyIncidence.reports_work X T U CopyIncidence.allColumns m
  have eqn : (CopyIncidence.allColumns.map (CopyIncidence.rows X)).sum =
      3*(Fintype.card X.Base*2^a)+3*(X.positions*2^a) := full_count X
  have b : Fintype.card X.Base*2^a ≤ X.positions*2^a := CopyIncidence.rows_le_slots X 0
  rw [eqn] at n c
  refine ⟨CopyIncidence.reports_run ..,n,c.trans (by ring),?_,fun r hr ↦ congrArg (·+1) (h r hr).1⟩
  exact c.le.trans (by linarith only [b])

private theorem outputResources {s : Shape} {h : Heads} {m : Memory w} {split : ℕ}
    {r : Build.Passes w}
    (native : r.Native s h split m) :
    RAMBuckets.cost Report.probes (r.mates.all++r.widths) = 3*baseArcs s+12*actualCount s ∧
    ∀ rep ∈ r.mates.all++r.widths, rep.events.length+1 ≤ 43 := by
  obtain ⟨_,⟨inv,out,inc⟩,widths⟩ := native
  let ip := inverseBank s h w
  have ib := fixedScanCounts (probes := 2) (ticks := 9)
    (fun mem x ↦ SlotScatter.events ip x (mem (ip 0+x).val)) (SlotScatter.visit_native ip)
    (fun _ _ ↦ ⟨rfl,rfl⟩) inv
  have ob := fixedScanCounts _ (SlotIncidencePass.native _ false)
    (fun mem x ↦ SlotIncidencePass.events_work _ false mem x) out
  have rb := fixedScanCounts _ (SlotIncidencePass.native _ true)
    (fun mem x ↦ SlotIncidencePass.events_work _ true mem x) inc
  have wb := fixedScanCounts _ (SlotWidthScan.native _)
    (fun mem x ↦ SlotWidthScan.events_work _ mem x) widths
  refine ⟨?_,?_⟩
  · simp only [MateReports.all,RAMBuckets.cost_append,ib.2.1,ob.2.1,rb.2.1,wb.2.1] <;> ring
  · intro rep hr
    simp only [MateReports.all,List.mem_append] at hr
    rcases hr with ((hx|hx)|hx)|hx
    · exact (run_cap inv _ hx).trans (by decide)
    · exact (run_cap out _ hx).trans (by decide)
    · exact (run_cap inc _ hx).trans (by decide)
    · exact run_cap widths _ hx

/-- The 22 physical passes with their native reports. The two count equalities
are supplied by `ShrinkSlots.next_counts` for the actual selected output. -/
theorem slotProgram {a l : ℕ} (Y : State a l) (s : Shape) (h : Heads) (split : ℕ)
    (U : IncidenceDirectory w) (layout : Bool) (m : Memory w) (r : Build.Construction w)
    (native : r.Native s h split layout m) (lanes : 1 ≤ s.lanes) (positive : 0 < sites s)
    (base : Fintype.card Y.Base * 2 ^ a = baseArcs s)
      (actual : Y.positions * 2 ^ a = actualCount s) :
    let cp := CopyIncidence.reports Y (directory s h w) U CopyIncidence.allColumns (r.final m)
    let all := r.all++cp
    CopyIncidence.Runs Y (directory s h w) U CopyIncidence.allColumns (r.final m) cp ∧
      RAMBuckets.cost Report.probes all =
        24+2*sites s+2*(owners s+fields s)+6*genuineCount s+3*dummyCount s+5*fields s+
          3*(owners s*s.newDegree)+17*baseArcs s+21*actualCount s ∧
      RAMBuckets.cost Report.probes all ≤ sites s*slotRate s ∧
      ∀ rep ∈ all, rep.events.length+1 ≤ 49 := by
  intro cp all
  obtain ⟨prep,pass⟩ := native
  obtain ⟨_,wp,_,capP⟩ := ShrinkSlots.Preparation.Reports.Native.resources prep
  have ws := slotLevelExactCost pass.1
  obtain ⟨_,bs,capS,_⟩ := slotLevelBounds s h _ r.passes.slots pass.1 lanes ws
  obtain ⟨wo,capO⟩ := outputResources pass
  obtain ⟨copy,_,wc,_,capC⟩ := copyColumns Y (directory s h w) U (r.final m)
  rw [base,actual] at wc
  have wt : RAMBuckets.cost Report.probes all =
      RAMBuckets.cost Report.probes r.prepare.all + RAMBuckets.cost Report.probes
        r.passes.slots.all +
      RAMBuckets.cost Report.probes (r.passes.mates.all++r.passes.widths) +
        RAMBuckets.cost Report.probes cp := by
    simp only [all,Build.Construction.all,Build.Passes.all,RAMBuckets.cost_append] <;> ring
  have base_le : baseArcs s ≤ actualCount s := by
    change s.bases*s.tags*s.newDegree ≤ s.bases*(s.tags*s.lanes)*s.newDegree
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ lanes)
  let K := 4*s.oldDegree*(2^s.colors*s.oldDegree)*(∑ t,s.subdivisions t)
  have hg : genuineCount s = sites s*(2*K) := by dsimp [genuineCount,sites,Slots.keyCount,K] <;> ring
  have hd : dummyCount s = sites s*(2*pad s) := by dsimp [dummyCount,sites] <;> ring
  have hf : fields s = sites s*(2*(K+pad s)) := by rw [← counts_add,hg,hd]; ring
  have ho : owners s = 2*sites s := Nat.mul_comm ..
  refine ⟨copy,?_,?_,?_⟩
  · rw [wt,wp,ws,wo,wc]; ring
  · rw [wt,wp,wo,wc,ho,hf]
    change _ ≤ sites s*(30+26*K+20*pad s+44*s.newDegree)
    change _ ≤ sites s*s.newDegree at base_le
    change _ ≤ sites s*(22*K+16*pad s+11*s.newDegree) at bs
    change _ + (3*baseArcs s+12*(sites s*s.newDegree)) + (9*baseArcs s+9*(sites s*s.newDegree)) ≤ _
    linarith only [bs,base_le,positive]
  · intro rep hr
    simp only [all,Build.Construction.all,Build.Passes.all,List.mem_append] at hr
    rcases hr with (hp|((hs|hm)|hw))|hc
    · exact (capP _ hp).trans (by decide)
    · exact capS _ hs
    · exact (capO _ (List.mem_append_left _ hm)).trans (by decide)
    · exact (capO _ (List.mem_append_right _ hw)).trans (by decide)
    · rw [capC _ hc]; decide

open Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion

/-- The 22 visits on the selected dyadic branch, including the transfer of its actual
width column into the next level. The incoming position count pays for the whole run. -/
theorem selectedSlotProgram {a b g : ℕ} {δ factor : ℝ} {k : Type*} [_root_.Field k]
    (X : State a (packingLaneBits a g))
    (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass)
      (realWidths supplyMass) (31 / 16) factor)
    (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ) (sel : X.ShrinkSelection B)
    (h : Heads) (split : ℕ) (U : IncidenceDirectory w) (m : Memory w) (r : Build.Construction w) :
    let s := levelShape (b := b) X
    let Y := X.shrinkNext B ready sel
    let cp := CopyIncidence.reports Y (directory s h w) U CopyIncidence.allColumns (r.final m)
    let all := r.all++cp
    r.Native s h split (selectedLayout X B sel) m →
      CopyIncidence.Runs Y (directory s h w) U CopyIncidence.allColumns (r.final m) cp ∧
        RAMBuckets.cost Report.probes all ≤ X.positions*slotRate s ∧
        ∀ rep ∈ all, rep.events.length+1 ≤ 49 := by
  intro s Y cp all native
  obtain ⟨hb,ha⟩ := ShrinkSlots.next_counts X B ready sel
  have ha' : Y.positions*2^b = actualCount s := by
    simpa only [State.positions,Fintype.card_prod,Fintype.card_congr (bitWordFinEquiv g),
      Fintype.card_fin]
      using ha
  have hl : 1 ≤ s.lanes := Nat.two_pow_pos g
  have hp : 0 < sites s := Nat.mul_pos Fintype.card_pos (Nat.mul_pos (Nat.two_pow_pos _)
    (Nat.two_pow_pos _))
  have eqn := CatalogRates.shrinkShape_positions X s.subdivisions (2^b)
  change sites s*(2^s.colors*s.oldDegree) = X.positions at eqn
  have le : sites s ≤ X.positions := (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))).trans_eq eqn
  obtain ⟨rc,_,c,hc⟩ := slotProgram Y s h split U _ m r native hl hp hb ha'
  exact ⟨rc,c.trans (Nat.mul_le_mul_right _ le),hc⟩

end CompressorRecords.ScheduledRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selected layout, placement, role and child-directory visits

The two scores and chosen layout bit follow the strided term array.
Four placement columns and the absolute arc role rows follow. The
preimage collector appends old sites in their numeric order after clearing
a counter for each new site. The one-shot score stages return cursor one
after writing their result to its designated cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedPlan

open BurstRAM BurstRAM.PrivateRAM Compression BlockPlanner PhaseRecipe PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

variable (I : Inputs)

theorem visits_length (a : ℕ) : (visits I a).length = 14 := by simp [visits]

end CompressorRecords.SelectedPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBlockInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Connecting the shrinking passes to the fixed block

A single persistent arena starts with the two greedy directories. The
ranked AB and CD inputs determine the fused motif worker's term addresses.
The stored terms determine the score, selected placement, arc roles and
child directory. All later slot visitors read the same common layout bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkBlockInputs

open BurstRAM PhaseRecipe BlockPlanner Compression Compression.ShrinkMotif

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  (F : DescriptorSpace.Shape) (i : Fin S.steps)

theorem beforeSlices_length (origin : Expr) : (beforeSlices B F i origin).length = 36 := by
  simp only [beforeSlices, List.length_append, BlockHeaderPlan.substep_length,
    GreedyLevelPlan.visits_length,
    ShrinkBundlePlan.visits_length,termVisits_length,SelectedPlan.visits_length]

end CompressorRecords.ShrinkBlockInputs

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentCosts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear cost of the shrinking resident-directory phases -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkResidentLayout

open Compression Compression.PackingData PairSimulation.LocalHistory

namespace Layout

theorem end_eq (L : Layout) : L.endAddr = L.first+20*L.motifs+2*L.sites := by
  dsimp [endAddr,rows,counts,owner,size,radix]
  omega

end Layout

variable {a g : ℕ} (X : State a (packingLaneBits a g))

theorem motif_le_slots :
    (shrinkMotifOrder X).length ≤ ShrinkPreimages.oldCount X * 2^a := by
  let d := 2^a
  let c := Shrink.colors a
  have hQ : pieceCount d c ≤ ShrinkPreimages.capacity a := by
    change 3*(2^c*d)/4 ≤ 2^c*d
    omega
  have count := Fintype.card_congr (ShrinkMotifOrder.stateNumber X)
  rw [Fintype.card_fin] at count
  change Fintype.card X.packingData.Motif ≤ _
  rw [count,ShrinkPreimages.oldCount_eq]
  exact (Nat.mul_le_mul_left (ShrinkPreimages.newCount X*d) hQ).trans_eq (by dsimp only [d]; ac_rfl)

/-- Source charge, total report count, arena size, and dispatcher surcharge
are bounded by the selected level's preexisting size unit. Every resident
worker has at most six public words, so eight extra probes per data report
cover the active dispatch-frame reads. -/
theorem cost_units (first : ℕ) :
    let L := layout X first
    let units := ShrinkPreimages.oldCount X * (2^a+1)
    L.charge ≤ 102*units ∧ L.calls ≤ 26*units ∧
      L.endAddr ≤ first + 20*units ∧ L.charge + 8*L.calls ≤ 310*units := by
  intro L units
  have oldPos : 0 < ShrinkPreimages.oldCount X := Nat.mul_pos Fintype.card_pos (Nat.two_pow_pos _)
  have newBound : L.sites ≤ ShrinkPreimages.oldCount X := by
    rw [ShrinkPreimages.oldCount_eq X]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have motif : L.motifs ≤ ShrinkPreimages.oldCount X*2^a := motif_le_slots X
  have hunit : units = ShrinkPreimages.oldCount X*2^a + ShrinkPreimages.oldCount X := by
    dsimp [units]; rw [Nat.mul_add,Nat.mul_one]
  have hfirst : L.first = first := rfl
  rw [L.end_eq,hfirst]
  dsimp only [Layout.charge,Layout.calls]
  omega

end CompressorRecords.ShrinkResidentLayout

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotScheduledRuns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Source runs of the shrinking slot program

The slot builder's reports follow the same sequence of workers as the
descriptor planner. The first sixteen phases prepare and fill the physical
directory. The last six copy it into the next level's canonical arrays.
Each worker starts at zero in the actual memory left by the preceding phase.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPlan.Scheduled

open BurstRAM PhaseRecipe BlockPlanner ShrinkSlots SlotLevel
open scoped Fin.CommRing

variable {w : ℕ}

variable (P : Plan) (s : Shape) (h : Heads) (chosen : Bool) (splitHead : ℕ) (dest : IncidenceDirectory w)
local notation "src" => Source P s h chosen splitHead dest

private theorem preparation_sources (r : Preparation.Reports w) (m : Memory w)
    (hr : r.Native s h chosen m) : SourceWalk src preparationOrder m r.all := by
  obtain ⟨hp,hr,hn,hc⟩ := hr
  have put (i : Fin 4) : src (.subdivision i) (after m (eventLog ((List.ofFn r.publish).take i.val))) [r.publish i] :=
    hp i
  have p₀ : SourceWalk src [.subdivision 0] m [r.publish 0] := .singleton (put 0)
  have pubs : SourceWalk src (List.ofFn Stage.subdivision) m (List.ofFn r.publish) :=
    ((p₀.append (.singleton (put 1))).append (.singleton (put 2))).append (.singleton (put 3))
  let mp := after m (eventLog (List.ofFn r.publish))
  have rest : SourceWalk src [.roles,.cyclic,.clear] mp (r.roles++(r.cyclic++r.clear)) :=
    .next hr (.next hn (.singleton hc))
  simpa only [preparationOrder,Preparation.Reports.all,List.append_assoc] using pubs.append rest

private theorem directory_sources (r : Build.Passes w) (m : Memory w) (hr : r.Native s h splitHead m) :
    SourceWalk src directoryOrder m r.all := by
  obtain ⟨⟨hg,hd,ha,hi,hb⟩,⟨hbi,ho,hinc⟩,hw⟩ := hr
  simp only [Build.Passes.all,SlotLevel.Reports.all,MateReports.all,List.append_assoc]
  exact .next hg (.next hd (.next ha (.next hi (.next hb (.next hbi (.next ho (.next hinc (.singleton hw))))))))

/-- Extraction of the original reports of all sixteen construction phases,
with the physical banks and fresh cursors of their compiled workers. -/
theorem construction_sources (r : Build.Construction w) (m : Memory w) (hr : r.Native s h splitHead chosen m) :
    SourceWalk src constructionOrder m r.all :=
  (preparation_sources P s h chosen splitHead dest r.prepare m hr.1).append
    (directory_sources P s h chosen splitHead dest r.passes (r.prepare.final m) hr.2)

end CompressorRecords.ShrinkSlotPlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkGeometryCharge
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calls and probes of installed selected shrinking geometry -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BlockPlanner BurstRAM Schedule

theorem groupCost_le {w : ℕ} (A : Script) (ps : List (SourceOnline.Packet A w)) (units dataRate rowRate : ℕ)
    (data : RAMBuckets.cost Report.probes (ps.flatMap SourceWalk.Packet.reports) ≤ units*dataRate)
    (rows : ps.length ≤ units*rowRate) : groupCost A ps ≤ units*groupRate A dataRate rowRate := by
  rw [groupRate,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ data) (Nat.mul_le_mul_right _ rows)

end CompressorRecords.ScheduledTrace

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (positions_eq)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (packed_le)

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scans of surviving wire subdivisions

Each role has a rectangular pass indexed by the dense motif and the subdivision.
A call writes the cells of one subdivision, including shared fields of its row.
Shared cells receive the same value on every write. The terminal memory therefore
contains every slice of every motif, even for widths smaller than the number of
subdivisions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingPass

open BurstRAM Allocation

variable {w : ℕ} {C : Type*}

variable {n A : ℕ}

variable {E : Fin 4 → Type*}

variable {T : Allocation w n A} {width : Id n → ℕ} {P : ∀ t, Program w (E t)}
variable {fuel : Fin 4 → ℕ} {site : Fin 4 → Report w → Prop} {ts : List (Fin 4)}
variable {m out : Memory w} {batches : List (List (Report w))}

theorem Roles.lengths (h : Roles T width P fuel site ts m out batches) :
    batches.map List.length = ts.map (fun t => n*T.subdiv t) := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp only [List.map_cons,head.length,ih]

theorem Roles.sites (h : Roles T width P fuel site ts m out batches) {r : Report w}
    (hr : r ∈ batches.flatten) : ∃ t ∈ ts, site t r := by
  induction h with
  | nil => simp at hr
  | @cons t ts m out rs tail head _ ih =>
    rcases List.mem_append.mp (show r ∈ rs ++ tail.flatten from hr) with hh | ht
    · exact ⟨t,List.mem_cons_self,head.sites r hh⟩
    · obtain ⟨v,hv,hsite⟩ := ih ht
      exact ⟨v,List.mem_cons_of_mem t hv,hsite⟩

theorem Roles.calls (h : Roles T width P fuel site (List.finRange 4) m out batches) :
    batches.flatten.length = n*T.stride := by
  rw [List.length_flatten,h.lengths,← List.ofFn_eq_map,List.sum_ofFn,Allocation.stride,Finset.mul_sum]

end CompressorRecords.ShrinkSliceSweep.SurvivingPass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledCharges
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tapes and traffic of the three shrinking output windows

The native AB, surviving-width, ordered-slot and canonical-copy reports all
consume empty tapes. We count the calls of each scan and include the actual
copy reports in the bound per incoming wire position. The same statements
hold for the packet choices whenever the packets replay these reports.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledCharges

open BurstRAM Compression ShrinkBlockInputs ShrinkOutput ShrinkSliceSweep
open SlotLevel ShrinkSlots ShrinkSlotPlan.Scheduled
open scoped Classical Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (motif_le)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (packed_le)

private theorem walk_tapes {J : Type*} {w : ℕ} {run : J → Memory w → List (Report w) → Prop}
    {js : List J} {mem : Memory w} {rs : List (Report w)} (count : J → ℕ)
    (walk : SourceWalk run js mem rs)
    (one : ∀ j m log, run j m log → branchPaths log = List.replicate (count j) []) :
    branchPaths rs = List.replicate ((js.map count).sum) [] := by
  induction walk with
  | done => rfl
  | @next j js m head tail h _ ih =>
    rw [branchPaths,List.map_append,← branchPaths,← branchPaths,one j m head h,ih,
      List.map_cons,List.sum_cons,List.replicate_add]

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} {δ : ℝ} (X : State (a i) (packingLaneBits (a i) g))
variable (ready : ShrinkMotif.Ready (2^(a i)) (Shrink.colors (a i)) (2^(b i)) δ) (sel : SelectedScore.Selection B X)
variable (term stride abs : Word w) (start : ℕ) {I : ShrinkABSliceRecipe.Inputs}
variable {pub : Fin 5 → Word w} {st : Word w} {ref m : Memory w} {first cap : ℕ} (width slotStart : ℕ)
variable (dst : IncidenceDirectory w) (r : TablesRun w)

local notation "sh" => levelShape (b := b i) X
local notation "role" => SelectedArena.roleBase X term stride
local notation "bank" => splitBank (b := b i) X B.shrink sel term (Fin.val stride) role width
local notation "slotHead" => heads sh role slotStart
local notation "Y" => X.shrinkNext B.shrink ready sel
local notation "src" => directory sh slotHead w
local notation "native" => r.remainder.slots
local notation "raw" => r.remainder.postWidths
local notation "copies" => CopyIncidence.reports Y src dst CopyIncidence.allColumns (after raw (eventLog (Build.Construction.all native)))
local notation "bs" => ShrinkRankSpace.Shape.B (ShrinkInput.plan X start)
local notation "ns" => ShrinkBundlePlan.thickCount (a i)
local notation "nt" => ShrinkBundlePlan.cap (a i)
local notation "nAB" => bs*(ns+nt+2*(ns*nt))
local notation "nWidth" => motifCount X*Allocation.stride bank
local notation "nSlot" => List.sum (List.map (Stage.limit sh) constructionOrder)
local notation "nCopy" => 3*(Fintype.card (State.Base Y)*2^(b i))+3*(State.positions Y*2^(b i))

set_option maxHeartbeats 1400000 in
/-- Account for the reports of a completed three-table run and the six copies
which follow it in the ordered-slot window. -/
theorem accounted (run : CompleteTables B i X ready sel term stride abs start I pub st ref first width slotStart cap m r) :
    Accounted B i X ready sel term stride start width slotStart dst r := by
  have ab := ScheduledRates.scheduledABCounts I pub st ref run.abRun
  have abTapes := walk_tapes (fun _ ↦ bs) run.abRun (fun _ _ _ h ↦ ((runSegment_iff ..).mp h).2.2)
  have abNumber : ((ShrinkABSliceRecipe.phases ns nt).map (fun _ ↦ bs)).sum = nAB := by
    have eq := congrArg List.length abTapes
    simpa only [branchPaths,List.length_map,List.length_replicate,ab.1] using eq.symm
  rw [abNumber] at abTapes
  have wc := run.remainder.sweep.calls
  have widthBits : branchPaths r.remainder.widthRows.flatten = List.replicate nWidth [] := by
    rw [← wc]
    apply List.eq_replicate_iff.mpr
    refine ⟨List.length_map _,?_⟩
    intro tape ht
    obtain ⟨rep,hr,rfl⟩ := List.mem_map.mp ht
    obtain ⟨_,_,site⟩ := run.remainder.sweep.sites hr
    exact site.bits
  have slot := run.remainder.construction
  have phases := construction_sources (ShrinkSlotCalendar.plan B i) sh slotHead (selectedLayout X B.shrink sel)
    (bank).widthBase dst native raw slot.slots
  have slotTapes := walk_tapes (Stage.limit sh) phases (fun _ _ _ h ↦ ((runSegment_iff ..).mp h).2.2)
  have slotCount : (native).all.length = nSlot := by
    simpa only [branchPaths,List.length_map,List.length_replicate] using congrArg List.length slotTapes
  have cp := ScheduledRates.copyColumns Y src dst (after raw (eventLog (Build.Construction.all native)))
  have copyBits : branchPaths copies = List.replicate nCopy [] := by
    apply List.eq_replicate_iff.mpr
    refine ⟨(List.length_map _).trans cp.2.1,?_⟩
    intro tape ht
    obtain ⟨rep,hr,rfl⟩ := List.mem_map.mp ht
    exact (CopyIncidence.reports_work Y src dst CopyIncidence.allColumns _).2.2 rep hr |>.2.2
  have widthCost : RAMBuckets.cost Report.probes r.remainder.widthRows.flatten = 18*nWidth := by
    have c := run.remainder.probes
    rw [Passes.reports,RAMBuckets.cost_append,← slot.probes] at c
    exact Nat.add_right_cancel c
  refine ⟨ab.1,wc,slotCount,cp.2.1,abTapes,widthBits,slotTapes,copyBits,ab.2.1,widthCost,
    slot.probes,cp.2.2.1,?_⟩
  have slotTotal := (ScheduledRates.selectedSlotProgram X B.shrink ready sel slotHead (bank).widthBase
    dst raw native slot.slots).2.1
  rw [Build.Construction.final_eq] at slotTotal
  let d := 2^(a i)
  let u := ShrinkLevelSpace.subdivisionSum (a i) (b i)
  let abWeight := 2*(ns+nt)+16*(ns*nt)
  have bFit : bs ≤ X.positions*d := Nat.mul_le_mul_right d (packed_le X)
  have mFit : motifCount X ≤ X.positions*(d*nt) := motif_le X
  have cAB := ab.2.1.trans (Nat.mul_le_mul_right abWeight bFit)
  have cWidth : RAMBuckets.cost Report.probes r.remainder.widthRows.flatten ≤ 18*((X.positions*(d*nt))*u) :=
    widthCost.le.trans (Nat.mul_le_mul_left 18 (Nat.mul_le_mul_right u mFit))
  change RAMBuckets.cost Report.probes ((r.intersections++(r.remainder.widthRows.flatten++(native).all))++copies) ≤
    X.positions*(d*abWeight+18*(d*nt)*u+ScheduledRates.slotRate sh)
  rw [List.append_assoc,List.append_assoc,RAMBuckets.cost_append,RAMBuckets.cost_append]
  calc
    _ ≤ (X.positions*d)*abWeight+(18*((X.positions*(d*nt))*u)+X.positions*ScheduledRates.slotRate sh) :=
      Nat.add_le_add cAB (Nat.add_le_add cWidth slotTotal)
    _ = _ := by ring

end CompressorRecords.ShrinkScheduledCharges

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputCharges
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source traffic of the four post-selection shrinking windows

The directory, AB, surviving-role and ordered-slot packets all use empty
choice tapes. Their combined call count depends only on the incoming shape
and fixed degrees. The cost includes copying the six actual incidence columns
into the next level.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScheduledShrink

open BurstRAM Compression ShrinkBlockInputs BlockPlanner DescriptorSpace SourceOnline
open SlotLevel ShrinkSlots ShrinkSlotPlan.Scheduled ShrinkOutput ShrinkScheduledCharges
open scoped Classical Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (positions_eq)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates} {i : Fin S.steps}
variable {g w : ℕ} {X : State (a i) (packingLaneBits (a i) g)}
local notation "sh" => levelShape (b := b i) X

variable {sel : SelectedScore.Selection B X} {base : Word w} {positions blocks round cap : ℕ}
variable {input : Memory w}
local notation "A" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "old" => Script.levelsPerBlock A * round + i.val
local notation "tab" => (fun j : Fin 6 => tableBase L old j)
local notation "term" => ShrinkInput.termHead (w := w) X (tab (0 : Fin 6))
local notation "ids" => ShrinkResidentPackets.absoluteWord (w := w) X (tab (0 : Fin 6))
local notation "dst" => packedIncidence L w (old+1) (actualCount sh)
local notation "Y" => X.shrinkNext B.shrink (S.shrink i) sel
local notation "src" => directory sh (heads sh (SelectedArena.roleBase X term (10 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (tab (3 : Fin 6))) w
variable {ps₅ ps₆ ps₇ ps₈ : List (SourceOnline.Packet (BlockProgram.script B) w)} {r : TablesRun w}
local notation "allPackets" => (((ps₅++ps₆)++ps₇)++ps₈)
local notation "cp" => CopyIncidence.reports Y src dst CopyIncidence.allColumns
  (after r.remainder.postWidths (eventLog r.remainder.slots.all))

private theorem Output.account (out : Output (S := S) (w := w) (g := g) B i X sel base positions blocks round cap input ps₅ ps₆ ps₇ ps₈ r) :
    Accounted B i X (S.shrink i) sel term 10 (tab 0) (tab 2) (tab 3) dst r :=
  accounted B i X (S.shrink i) sel term 10 ids (tab 0) (tab 2) (tab 3) dst r out.tables

private theorem Output.reports (out : Output (S := S) (w := w) (g := g) B i X sel base positions blocks round cap input ps₅ ps₆ ps₇ ps₈ r) :
    (allPackets).flatMap SourceWalk.Packet.reports = ps₅.flatMap SourceWalk.Packet.reports ++ (r.reports ++ cp) := by
  simp only [List.flatMap_append,out.abReports,out.widthReports,out.slotReports,TablesRun.reports,
    Passes.reports,List.append_assoc]

/-- Calls plus probes of the original reports, with both resident and slot
publications charged to the current position count. -/
theorem Output.charge (out : Output (S := S) (w := w) (g := g) B i X sel base positions blocks round cap input ps₅ ps₆ ps₇ ps₈ r) :
    RAMBuckets.cost Report.probes ((allPackets).flatMap SourceWalk.Packet.reports) ≤
      X.positions*outputRate (a i) (b i) := by
  have h := (ShrinkResidentLayout.cost_units X (tab (5 : Fin 6))).1
  change _ ≤ 102*(ShrinkPreimages.oldCount X*(2^(a i)+1)) at h
  rw [show ShrinkPreimages.oldCount X = X.positions from positions_eq X] at h
  rw [out.reports,RAMBuckets.cost_append,out.residents.cost]
  calc
    _ ≤ 102*(X.positions*(2^(a i)+1))+X.positions*ShrinkScheduledCharges.rate (a i) (b i) :=
      Nat.add_le_add h out.account.linear
    _ = _ := by unfold outputRate; ring

end CompressorRecords.ScheduledShrink

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledFinish
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The output graph and final history records of a scheduled shrinking step

The selected geometry feeds the resident-directory builders, interval scans and
canonical slot copies. The three final publications then run in the memory
produced by those copies. Their endpoint is the exact last visit of the
shrinking substep, including all static rectangle subdivisions.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledFinish

open BurstRAM Compression BlockPlanner DescriptorSpace SourceOnline
open ShrinkBlockInputs ShrinkOutput
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (base : Word w) (positions blocks round cap : ℕ)
local notation "prog" => BlockProgram.script B
local notation "P₀" => SourceOnline.Packet prog w

/-- The four output windows occupy precisely the interval between the end
of selected geometry and the first metadata publication. -/
theorem output_length {m : Memory w} {a₅ a₆ a₇ a₈ : List P₀} {r : TablesRun w}
    (out : ScheduledShrink.Output B i X sel base positions blocks round cap m a₅ a₆ a₇ a₈ r) :
    36 + (((a₅++a₆)++a₇)++a₈).length = ShrinkForward.visitsBefore B i 9 := by
  let parts := BlockGroups.parts B i
  have sizes := congrArg List.length out.indices
  simp only [List.length_map,List.length_append] at sizes
  have first : ShrinkForward.visitsBefore B i 5 = 36 := by
    change ((BlockGroups.parts B i).take 5).flatten.length = 36
    rw [show ((BlockGroups.parts B i).take 5).flatten = ShrinkBlockInputs.beforeSlices B
      (BlockProgram.geometry B) i (BlockProgram.arena B i.val 0) by
        simp only [BlockGroups.parts,ShrinkBlockInputs.beforeSlices,List.take_succ_cons,
          List.take_zero,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]]
    exact ShrinkBlockInputs.beforeSlices_length ..
  have offset (j : ℕ) (live : j < 12) :
      ShrinkForward.visitsBefore B i (j+1) = ShrinkForward.visitsBefore B i j +
        (parts[j]'(by change j < 12; exact live)).length := by
    simp only [ShrinkForward.visitsBefore,List.take_succ_eq_append_getElem
      (show j < (BlockGroups.parts B i).length by change j<12; exact live),List.flatten_append,
      List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append,parts]
  have h₅ : (ShrinkResidentPackets.window B i).indices.length = (parts[5]'(by change 5<12; decide)).length := List.length_ofFn
  have h₆ : (BlockSlices.abWindow B i).indices.length = (parts[6]'(by change 6<12; decide)).length := List.length_ofFn
  have h₇ : (SurvivingPackets.window B i).indices.length = (parts[7]'(by change 7<12; decide)).length := List.length_ofFn
  have h₈ : (BlockGroups.shrink B i 8).indices.length = (parts[8]'(by change 8<12; decide)).length := List.length_ofFn
  rw [h₅,h₆,h₇,h₈] at sizes
  have e₅ := offset 5 (by decide)
  have e₆ := offset 6 (by decide)
  have e₇ := offset 7 (by decide)
  have e₈ := offset 8 (by decide)
  norm_num1 at e₅ e₆ e₇ e₈
  simp only [List.length_append]
  omega

end CompressorRecords.ShrinkScheduledFinish

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputRate
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scheduled traffic of the shrinking output and DFS publications

The four output windows pay for the resident scans, rectangle intersections,
width rows, ordered-slot construction and the six incidence transfers.
The remaining twenty-one rows have fixed total traffic.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScheduledShrink

open BurstRAM Compression ShrinkBlockInputs DescriptorSpace SourceOnline BlockPlanner ShrinkOutput
open SlotLevel ShrinkSlots ShrinkSliceSweep ScheduledTrace
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (base : Word w) (positions blocks round cap : ℕ)
local notation "prog" => BlockProgram.script B
local notation "Pkt" => SourceOnline.Packet prog w

/-- The retained report lists of a completed output run determine its
entire scheduled charge, with a coefficient fixed before the input. -/
theorem Output.rate_oai {m : Memory w} {ps₅ ps₆ ps₇ ps₈ : List Pkt} {r : TablesRun w}
    (out : Output B i X sel base positions blocks round cap m ps₅ ps₆ ps₇ ps₈ r) :
    let all := ((ps₅++ps₆)++ps₇)++ps₈
    groupCost prog all ≤ X.positions * outputGroupRate B i := by
  intro all
  apply groupCost_le _ _ _ _ _ out.charge
  have n := ShrinkScheduledFinish.output_length B i X sel base positions blocks round cap out
  change 36+all.length = ShrinkForward.visitsBefore B i 9 at n
  exact (show all.length ≤ ShrinkForward.visitsBefore B i 9 by omega).trans
    (Nat.le_mul_of_pos_left _ X.positions_pos)

end CompressorRecords.ScheduledShrink

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.Output.rate_oai.{u_1} := @OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.Output.rate_oai.{u_1}
