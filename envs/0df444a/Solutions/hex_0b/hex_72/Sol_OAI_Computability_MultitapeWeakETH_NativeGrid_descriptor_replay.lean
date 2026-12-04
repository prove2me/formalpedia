-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.NativeGrid.descriptor_replay
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:03:16.958321+00:00
-- url     : https://prove2.me/submissions/0ef7fcb8-7915-4c55-acab-1b882ac357e1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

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
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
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
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Nat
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
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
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
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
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
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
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
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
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
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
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
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_4c.hex_98.Def_OAIQ684E020
import Definitions.hex_bd.hex_93.Def_OAIQ684E021
import Theorems.hex_b0.hex_65.Thm_OAI_Computability_VPVNP_CompressorRecords_BlockProgram_directory_rows
import Theorems.hex_11.hex_13.Thm_OAI_Computability_VPVNP_CompressorRecords_ScheduledTrace_eventually_locatedRuns_at

section
-- module Solutions.OAIQ684.VPVNP_BitSlotXor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.assigned_atBundle _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary tag arithmetic on the private RAM

Appendix C's greedy tag assignment uses the additive group of binary vectors.
With the slot numbering of `BitSlotIndex`, vector addition is one native XOR
instruction, including when the tag occupies only the low bits of a RAM word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem xor_head_tail {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (i j : ℕ) :
    (a + 2 ^ n * i) ^^^ (b + 2 ^ n * j) = (a ^^^ b) + 2 ^ n * (i ^^^ j) := by
  rw [← Nat.mod_add_div ((a + 2 ^ n * i) ^^^ (b + 2 ^ n * j)) (2 ^ n)]
  simp only [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, zero_add]

private theorem binary_digit_add (a b : ZMod 2) : (a + b).val = a.val ^^^ b.val := by
  decide +revert

/-- The binary numbering takes coordinatewise addition to XOR of the numbers. -/
theorem bitWordFinEquiv_add_val {j : ℕ} (x y : BitWord j) :
    (bitWordFinEquiv j (x + y)).val = (bitWordFinEquiv j x).val ^^^ (bitWordFinEquiv j y).val := by
  induction j with
  | zero =>
    change 0 = (0 : ℕ) ^^^ 0
    simp
  | succ j ih =>
    rw [bitWordFinEquiv_val, bitWordFinEquiv_val j x, bitWordFinEquiv_val j y,
      xor_head_tail (bitWordFinEquiv j (Fin.tail x)).isLt (bitWordFinEquiv j (Fin.tail y)).isLt]
    change (bitWordFinEquiv j (Fin.tail x + Fin.tail y)).val + 2 ^ j * (x 0 + y 0).val = _
    rw [ih, binary_digit_add]

variable {j w : ℕ}

@[simp] theorem tagWord_zero (hw : j ≤ w) : tagWord hw 0 = 0 := by
  apply Fin.ext
  simpa using bitWordFinEquiv_add_val (0 : BitWord j) 0

/-- Evaluating the native bitwise instruction computes tag addition exactly. -/
@[simp] theorem tagWord_xor (hw : j ≤ w) (x y : BitWord j) :
    BinaryOp.bitXor.eval (tagWord hw x) (tagWord hw y) = tagWord hw (x + y) := by
  apply Fin.ext
  simp only [BinaryOp.eval, Fin.val_ofNat, tagWord_val, bitWordFinEquiv_add_val]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (tagWord hw x).isLt (tagWord hw y).isLt)

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMFinite
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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
-- module Solutions.OAIQ684.VPVNP_CompressionParameters
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rounded compression and bucket exponents

Section 9.1 of *VP and VNP differ over every field* chooses the number of
compressor blocks and the sizes of the live and virtual transcript buckets
by rounding multiples of the binary logarithm of the input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

private theorem two_rpow_mul_logb (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (2 : ℝ) ^ (x * Real.logb 2 y) = y ^ x := by
  rw [mul_comm, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    Real.rpow_logb (by norm_num) (by norm_num) hy]

/-- Rounding a nonnegative bucket exponent upwards costs at most a factor of two. -/
theorem bucketExponent_bounds {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : 1 ≤ n) :
    (n : ℝ) ^ x ≤ (2 : ℝ) ^ bucketExponent x n ∧
      (2 : ℝ) ^ bucketExponent x n ≤ 2 * (n : ℝ) ^ x := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hnonneg := mul_nonneg hx (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn')
  rw [← two_rpow_mul_logb x hnpos, bucketExponent, ← Real.rpow_natCast]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  · calc
      _ ≤ (2 : ℝ) ^ (x * Real.logb 2 n + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hnonneg).le
      _ = _ := by rw [Real.rpow_add_one (by norm_num), mul_comm]

theorem virtualBucket_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 4 : ℝ) ≤ (virtualBucket n : ℝ) ∧
      (virtualBucket n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  simpa [virtualBucket] using bucketExponent_bounds (by norm_num : 0 ≤ (1 / 4 : ℝ)) hn

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMClock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The word-step exponent for parsimonious RAM transcripts

The site loop can charge a linear scan of the private-write log at each
instruction. The sorting term pays for every offset at every comparator
layer. Since the word width and the stage counts are polylogarithmic, their
constants and powers fit the slack in the exponent of Lemma 10.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open Filter

/-- A fixed polynomial in the logarithm fits within the input length,
with a threshold independent of every private computation or message. -/
theorem eventually_polylog_le (A k : ℕ) : ∀ᶠ n : ℕ in atTop, A * (n.log2 + 1)^k ≤ n := by
  have hk := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (r := 2) (by norm_num)).def (c := ((A+1 : ℕ) : ℝ)⁻¹ / 2^k) (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hk
  filter_upwards [eventually_ge_atTop (2^(max L 1))] with n hn
  have hn0 : 0 < n := (Nat.two_pow_pos _).trans_le hn
  have hlarge : max L 1 ≤ n.log2 := (Nat.le_log2 hn0.ne').mpr hn
  have hpos : 1 ≤ n.log2 := (le_max_right _ _).trans hlarge
  have hh := hL n.log2 ((le_max_left ..).trans hlarge)
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (show 0 ≤ (n.log2 : ℝ) by positivity), abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hh
  have hreal : ((A+1 : ℕ) : ℝ) * 2^k * (n.log2 : ℝ)^k ≤ (2:ℝ)^n.log2 := by
    have hp : 0 < ((A+1 : ℕ) : ℝ) := by positivity
    have htwo : 0 < (2:ℝ)^k := by positivity
    calc
      _ ≤ ((A+1 : ℕ) : ℝ) * 2^k * (((A+1 : ℕ) : ℝ)⁻¹ / 2^k * (2:ℝ)^n.log2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (2:ℝ)^n.log2 := by field_simp
  have hnat : (A+1) * 2^k * n.log2^k ≤ 2^n.log2 := by exact_mod_cast hreal
  calc
    A * (n.log2 + 1)^k ≤ (A+1) * (2*n.log2)^k := by gcongr <;> omega
    _ = (A+1) * 2^k * n.log2^k := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ 2^n.log2 := hnat
    _ ≤ n := (Nat.le_log2 hn0.ne').mp le_rfl

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionBudget
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Communication budgets for a compressed pair of groups

Sections 12 and 13 of *VP and VNP differ over every field* compare the
compressed bit count and the number of external accesses with the budget
of a live group. All bounds below are uniform in the choice of compression
terms, with thresholds depending only on the fixed constants.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open Filter Asymptotics

/-- Every fixed power of the binary logarithm is eventually absorbed by any
positive gap between two real power exponents, with any prescribed coefficient. -/
theorem eventually_absorb_polylog (A : ℝ) (k : ℕ) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k ≤ ε * (n : ℝ) ^ b := by
  let D := ⌈(b - a)⁻¹⌉₊ + 1
  let M := ⌈A / ε⌉₊
  have hD : 0 < (D : ℝ) := by dsimp [D] <;> positivity
  have hgap : (D : ℝ)⁻¹ ≤ b - a := by
    have hceil := Nat.le_ceil ((b - a)⁻¹)
    have hle : (b - a)⁻¹ ≤ (D : ℝ) := by dsimp [D]; push_cast <;> linarith
    simpa only [inv_inv] using (inv_le_inv₀ hD (inv_pos.mpr (sub_pos.mpr hab))).mpr hle
  filter_upwards [BurstRAM.eventually_polylog_le (M ^ D) (k * D), eventually_ge_atTop 1] with n hn hn1
  have hbase : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : 0 < (n : ℝ) := by linarith
  have hpoly : ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) ^ D ≤ n := by
    rw [mul_pow, ← pow_mul]
    exact_mod_cast hn
  have hsmall : (M : ℝ) * (n.log2 + 1 : ℝ) ^ k ≤ (n : ℝ) ^ (b - a) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hbase hgap)
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) hnpos.le hD).mpr
    simpa only [Real.rpow_natCast] using hpoly
  have hA : A ≤ ε * M := by
    have hm := Nat.le_ceil (A / ε)
    rwa [div_le_iff₀ hε, mul_comm] at hm
  calc
    _ ≤ (ε * M) * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k := by gcongr
    _ = ε * (n : ℝ) ^ a * ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) := by ring
    _ ≤ ε * (n : ℝ) ^ a * (n : ℝ) ^ (b - a) := by gcongr
    _ = ε * (n : ℝ) ^ b := by rw [mul_assoc, ← Real.rpow_add hnpos]; ring_nf

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMParameters
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer computations of the transcript parameters

The prescribed rational multiples of the binary logarithm can be rounded
using only integer powers and integer logarithms. In particular a processor
need not compute any real-valued function to determine its field widths.
The virtual site count is the least power of two satisfying the budget
inequality of Section 11.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

private theorem scaled_log (p q n : ℕ) :
    Real.logb ((2^q : ℕ) : ℝ) ((n^p : ℕ) : ℝ) = ((p:ℝ)/q) * Real.logb 2 n := by
  push_cast
  simp only [Real.logb, Real.log_pow, div_eq_mul_inv, mul_inv_rev]
  ring

theorem roundedUp_eq (p q n : ℕ) :
    roundedUp p q n = Compression.bucketExponent ((p:ℝ)/q) n := by
  rw [roundedUp, Compression.bucketExponent, ← Real.natCeil_logb_natCast, scaled_log]

theorem clog_le_log2_succ (n : ℕ) : Nat.clog 2 n ≤ n.log2 + 1 := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  cases n with
  | zero => simp
  | succ n => exact ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)).le

/-- The chosen number of virtual sites is exactly the least permitted power of
two, including cases in which a single bucket covers the entire budget. -/
theorem virtualSiteExponent_le_iff (r n d : ℕ) :
    virtualSiteExponent r n ≤ d ↔ 2^r * n * Nat.clog 2 n ≤ 2^d * 2^(roundedUp 1 4 n) := by
  rw [virtualSiteExponent, Nat.sub_le_iff_le_add, Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_add]

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CursorBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size of the routed network before compression

In §§11–12 of *VP and VNP differ over every field*, the virtual group uses the least
power-of-two site count that accommodates the pair parser's budget. One circuit of
cursor positions routes each message, with separate fields for each mask. These exact
choices give the position and maximum-width bounds needed in equation (12.1).
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CursorBounds

open VPVNP.Compression

theorem virtualBits_le_iff (B n d : ℕ) : virtualBits B n ≤ d ↔
    processorCount B n * n * Nat.clog 2 n ≤ 2 ^ d * virtualBucket n := by
  simpa only [virtualBits, processorCount, virtualBucket, BurstRAM.roundedUp_eq, Nat.cast_one,
    Nat.cast_ofNat] using BurstRAM.virtualSiteExponent_le_iff (addressBits B n) n d

/-- At large lengths the virtual group retains at least the live number of address
bits. Thus reserving a fixed number of fresh lane bits per compressor block is possible. -/
theorem addressBits_le_virtualBits (B n : ℕ) (hn : 3 ≤ n) :
    addressBits B n ≤ virtualBits B n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hcap := (virtualBits_le_iff B n (virtualBits B n)).mp le_rfl
  have hc : 2 ≤ Nat.clog 2 n :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (show 2 ^ 1 < n by omega)
  have hpow : (n : ℝ) ^ (1 / 4 : ℝ) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hK : virtualBucket n ≤ 2 * n := by
    exact_mod_cast (virtualBucket_bounds (by omega : 1 ≤ n)).2.trans
      (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2))
  have hKN : virtualBucket n ≤ n * Nat.clog 2 n := by
    calc
      _ ≤ 2 * n := hK
      _ = n * 2 := Nat.mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  have hsize : processorCount B n * virtualBucket n ≤ 2 ^ virtualBits B n * virtualBucket n :=
    (Nat.mul_le_mul_left (processorCount B n) hKN).trans (by simpa [mul_assoc] using hcap)
  apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
  exact Nat.le_of_mul_le_mul_right hsize (Nat.two_pow_pos _)

end CursorBounds

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCursorCoordinates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numerical coordinates for the initial compressor graph

The RAM visits outgoing slots in cursor, base-address, lane and slot order.
Physical address bits have increasing significance, whereas the compressor
numbers each binary block with its first coordinate most significant. Reversing
the coordinates within each designated block identifies the cursor's one-bit
flip with the corresponding power of two in its RAM word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CursorNetwork

open Compression (BitWord bitWordFinEquiv bitWordFinEquiv_val bitWordFinEquiv_add_val)

variable {b l a p : ℕ} {S : Type} [Fintype S]

private theorem bitWord_zero (n : ℕ) : (bitWordFinEquiv n 0).val = 0 := by
  simpa using bitWordFinEquiv_add_val (0 : BitWord n) 0

private theorem bitWord_single {n : ℕ} (j : Fin n) :
    (bitWordFinEquiv n (fun k ↦ if k = j.rev then 1 else 0)).val = 2 ^ j.val := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    induction j using Fin.lastCases with
    | last =>
      have ht : Fin.tail (fun k : Fin (n + 1) ↦ if k = (Fin.last n).rev then
          (1 : ZMod 2) else 0) = 0 := by
        funext k
        simp [Fin.tail]
      rw [bitWordFinEquiv_val, ht, bitWord_zero]
      simp
      decide
    | cast j =>
      have ht : Fin.tail (fun k : Fin (n + 1) ↦ if k = j.castSucc.rev then
          (1 : ZMod 2) else 0) = (fun k ↦ if k = j.rev then 1 else 0) := by
        funext k
        simp [Fin.tail, Fin.rev_castSucc]
      rw [bitWordFinEquiv_val, ht, ih]
      simp [Fin.rev_castSucc, (Fin.succ_ne_zero _).symm]

end CursorNetwork

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PolynomialBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closure properties of nonuniform polynomial bounds

The index of a p-projection may revisit small lengths infinitely often. A global
bound by a power of `n + 1` handles those lengths when composing two indices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

/-- Absorb the finite initial segment of a bounded function into its leading constant. -/
theorem exists_global_bound (hf : PolynomiallyBounded f) :
    ∃ A d : ℕ, ∀ n, f n ≤ A * (n + 1) ^ d := by
  obtain ⟨A, d, N, hA⟩ := hf
  let B := ∑ i ∈ Finset.range N, f i
  refine ⟨A + B, d, fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hA n hn).trans (Nat.mul_le_mul (Nat.le_add_right ..)
      (Nat.pow_le_pow_left (Nat.le_succ _) d))
  · have hB : f n ≤ B := Finset.single_le_sum (fun i _ => Nat.zero_le (f i))
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
    exact hB.trans ((Nat.le_add_left B A).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))))

end PolynomiallyBounded

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_InitialIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Six numeric incidence columns of the packed formula network -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence

open VPVNP Compression CompressorRecords PackedSwitches
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork (stages)
open _root_.OAI.Computability.VPVNP.CursorNetwork (bitWord_zero)
open _root_.OAI.Computability.VPVNP.CursorNetwork (bitWord_single)
open scoped Classical
noncomputable section

private theorem stages_axis {d : ℕ} (hd : 1 ≤ d) (i : Fin (2*d-2+2)) :
    (stages d hd i).2 = axis d i.val := by
  simp only [stages,NearSquareRoot.Benes.executionOrder,List.getElem_append,List.length_map,List.length_range,axis]
  split
  · simp
  · simp
    omega

private theorem shift_number (g j p : ℕ) :
    (bitWordFinEquiv g (shift g j (decide (p=1)))).val = mask g j p := by
  by_cases h : p=1 ∧ j<g
  · let t : Fin g := ⟨j,h.2⟩
    have eq : shift g j (decide (p=1)) = (fun i : Fin g => if i=t.rev.rev then 1 else 0) := by
      funext i
      simp only [shift,h.1,decide_true,true_and,Fin.rev_rev]
      simp only [Fin.ext_iff,t,eq_comm]
    rw [eq,bitWord_single]
    simp [mask,h,t,Fin.val_rev]
    omega
  · have eq : shift g j (decide (p=1)) = 0 := by
      funext i
      change (if decide (p=1) = true ∧ j=i.val then (1 : ZMod 2) else 0) = 0
      apply ite_eq_right
      rintro ⟨hp,rfl⟩
      exact h ⟨of_decide_eq_true hp,i.isLt⟩
    rw [eq,bitWord_zero,mask,ite_eq_right h]

private theorem stage_next {d : ℕ} (hd : 1 ≤ d) (i : Fin (2*d-2+2)) :
    (finRotate _ i).val = nextStage d i.val := by
  rw [coe_finRotate,nextStage]
  have eq : i = Fin.last _ ↔ i.val+1 = 2*d := by rw [Fin.ext_iff,Fin.val_last]; omega
  simp only [eq]

private theorem stage_prev {d : ℕ} (hd : 1 ≤ d) (i : Fin (2*d-2+2)) :
    ((finRotate _).symm i).val = prevStage d i.val := by
  by_cases h : i=0
  · subst i
    rw [show (finRotate (2*d-2+2)).symm 0 = Fin.last _ from
      (finRotate _).symm_apply_eq.mpr finRotate_last.symm]
    simp [prevStage]
    omega
  · rw [coe_finRotate_symm_of_ne_zero h,prevStage,ite_eq_right (by exact fun e => h (Fin.ext e))]

private theorem sub_eq_add {g} (x y : BitWord g) : x-y=x+y := by
  funext i
  change x i-y i=x i+y i
  generalize x i=z
  generalize y i=q
  decide +revert

variable {a g r w : ℕ}
local notation "X" => inputState a g r
local notation "D₀" => g+(r+2)

private theorem idx_div (i : ℕ) {p n : ℕ} (h : p<n) : (i*n+p)/n=i := by
  rw [Nat.mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt h,Nat.add_zero]

theorem base_columns (i : Fin (2*D₀-2+2)) (p : Fin (2^a)) :
    let row := i.val*2^a+p.val
    column a g r 0 row = ((finRotate _ i).val*2^a+p.val) ∧
    column a g r 1 row = (((finRotate _).symm i).val*2^a+p.val) ∧
    column a g r 2 row = (bitWordFinEquiv g ((X).slots.displacement (i,p))).val := by
  intro row
  have h : row/2^a=i.val ∧ row%2^a=p.val := by
    dsimp [row]; simp [idx_div _ p.isLt,Nat.mod_eq_of_lt p.isLt]
  change _ ∧ _ ∧ _ = (bitWordFinEquiv g (shift g (stages D₀ (by omega) i).2 (decide (p.val=1)))).val
  simp only [column,h.1,h.2,stage_next (d:=D₀) (by omega),stage_prev (d:=D₀) (by omega),stages_axis,shift_number]
  exact ⟨rfl,rfl,rfl⟩

theorem actual_columns (i : Fin (2*D₀-2+2)) (x : BitWord g) (p : Fin (2^a)) :
    let row := (i.val*2^g+(bitWordFinEquiv g x).val)*2^a+p.val
    let out := (X).slots.actualGraph.target ((i,x),p)
    let inn := (X).slots.actualGraph.target.symm ((i,x),p)
    column a g r 3 row = (out.1.1.val*2^g+(bitWordFinEquiv g out.1.2).val)*2^a+out.2.val ∧
    column a g r 4 row = (inn.1.1.val*2^g+(bitWordFinEquiv g inn.1.2).val)*2^a+inn.2.val ∧
    column a g r 5 row = (X).width ((i,p),x) := by
  intro row out inn
  let z := (bitWordFinEquiv g x).val
  have div : row/2^a=i.val*2^g+z := by
    simp [row,z,idx_div _ p.isLt]
  have lane : (i.val*2^g+z)/2^g=i.val ∧ (i.val*2^g+z)%2^g=z := by
    simp [z,idx_div _ (bitWordFinEquiv g x).isLt,
      Nat.mod_eq_of_lt (bitWordFinEquiv g x).isLt]
  have port : row%2^a=p.val := by simp [row,Nat.mod_eq_of_lt p.isLt]
  let step := stages D₀ (by omega)
  change _ = ((finRotate _ i).val*2^g+(bitWordFinEquiv g (x+shift g (step i).2 (decide (p.val=1)))).val)*2^a+p.val ∧
    _ = (((finRotate _).symm i).val*2^g+
      (bitWordFinEquiv g (x-shift g (step ((finRotate _).symm i)).2 (decide (p.val=1)))).val)*2^a+p.val ∧
    _ = if p.val < 2 then 2^(r+2) else 0
  simp only [column,div,port,lane.1,lane.2,sub_eq_add,bitWordFinEquiv_add_val,step,stages_axis,shift_number,
    stage_next (d:=D₀) (by omega),stage_prev (d:=D₀) (by omega)]
  exact ⟨rfl,rfl,rfl⟩

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading a descriptor frame into native registers

The compressor's component templates have finite parameter banks. At call
entry a fixed prelude_ reads the bank from consecutive external words. The
relocated body executes each original public-word instruction as a register
copy, so repeated accesses to a parameter inside a long private computation
require no additional probes. The bank is a snapshot taken before the body.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Frame

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {p r k w : ℕ}

variable (T : Template p r k)

theorem data_at (base : Word w) (m : Memory w) (fit : base.val + k ≤ 2 ^ w) (j : Fin k) :
    data base m j = m (base.val+j.val) := by
  have hj := (Nat.add_lt_add_left j.isLt base.val).trans_le fit
  have hv : ((j.val : Word w) : ℕ) = j.val := Nat.mod_eq_of_lt (by omega)
  have hsum : base.val + (j.val : Word w).val < 2^w := by simpa only [hv] using hj
  rw [data, Fin.val_add_eq_of_add_lt hsum, hv]

end CompressorRecords.Frame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDescriptorSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descriptor addresses across compressor levels

Appendix E uses a fixed number of words per slot and position. We allocate
the controller header, its active frame and its directory first. Each level
then has a persistent header, six packed incidence columns, and rectangular
tables of fixed-width slot records. The old levels remain addressable
after the next level has been written. The initial column addresses agree
with the native cursor scan. Both exclusive cursors and addresses fit a
machine word throughout the logarithmic block schedule.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DescriptorSpace

open BurstRAM CursorBounds Filter
open scoped Fin.CommRing

variable (L : Layout)

theorem endAddress_eq :
    endAddress L = L.base + L.shape.fixedWords +
      L.levels * (L.shape.levelFixed + L.positions * L.shape.siteWords) := by
  simp only [endAddress, levelStart, levelsBase, directoryBase, plannerTag, frameBase, directoryRows,
    passesPerLevel, levelWords, levelHeaderWords, slotCapacity, tableWords,
    Shape.fixedWords, Shape.levelFixed, Shape.siteWords]
  ring

end CompressorRecords.DescriptorSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IncidenceMemory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Initial packed incidence memory for a formula graph -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence

open VPVNP Compression CompressorRecords DescriptorSpace BurstRAM CursorRAM
open scoped Classical
noncomputable section

theorem slot_count (a g r : ℕ) : IncidenceDirectory.slotCount (inputState a g r) = rows a g r := by
  change Fintype.card (Fin _) * 2^g * 2^a = _
  rw [Fintype.card_fin]
  rfl

theorem install_outside {w : ℕ} (a g r start : ℕ) (m : Memory w) (x : ℕ)
    (outside : x < start ∨ start+6*rows a g r ≤ x) : install a g r start m x = m x := by
  simp only [install,ite_eq_right_iff]
  omega

private theorem cell {a g r start w : ℕ} (m : Memory w) (room : start+6*rows a g r ≤ 2^w)
    (c : Fin 6) {i : ℕ} (hi : i < rows a g r) :
    install a g r start m ((CursorRAM.encode w (start+c.val*rows a g r)+CursorRAM.encode w i).val) =
      CursorRAM.encode w (column a g r c i) := by
  let N := rows a g r
  have high : start+c.val*N+i < start+6*N := Nat.add_assoc .. ▸ Nat.add_lt_add_left (packed_lt c.isLt hi) start
  change start+6*N ≤ 2^w at room
  have addr : (CursorRAM.encode w (start+c.val*N)+CursorRAM.encode w i).val=start+c.val*N+i := by
    rw [Fin.val_add,Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : start+c.val*N < 2^w),
      Nat.mod_eq_of_lt (by omega : i < 2^w),Nat.mod_eq_of_lt (high.trans_le room)]
  change install a g r start m ((CursorRAM.encode w (start+c.val*N)+CursorRAM.encode w i).val) = _
  rw [addr]
  unfold install
  change (if start ≤ start+c.val*N+i ∧ start+c.val*N+i < start+6*N then _ else _) = _
  rw [ite_eq_left ⟨by omega,high⟩]
  change CursorRAM.encode w (column a g r (Fin.ofNat 6 ((start+c.val*N+i-start)/N)) ((start+c.val*N+i-start)%N)) = _
  rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.mul_add_mod_of_lt hi,Nat.mul_comm c.val N,
    Nat.mul_add_div (by omega),Nat.div_eq_of_lt hi,Nat.add_zero]
  rw [show Fin.ofNat 6 c.val=c from Fin.ext (Nat.mod_eq_of_lt c.isLt)]

/-- All six physical columns represent the actual slot bijection, its
inverse, the displacement, and the payload width at every port. -/
theorem represents {a g r w : ℕ} (L : Layout) (level : ℕ) (m : Memory w)
    (room : incidenceStart L level+6*rows a g r ≤ 2^w) :
    (packedIncidence L w level (IncidenceDirectory.slotCount (inputState a g r))).Represents
      (inputState a g r) (install a g r (incidenceStart L level) m) := by
  rw [slot_count]
  let d := 2*(g+(r+2))-2+2
  have hb (i : Fin d) (p : Fin (2^a)) : i.val*2^a+p.val < rows a g r :=
    (packed_lt i.isLt p.isLt).trans_le (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right d (Nat.two_pow_pos g)))
  have ha (i : Fin d) (x : BitWord g) (p : Fin (2^a)) :
      (i.val*2^g+(bitWordFinEquiv g x).val)*2^a+p.val < rows a g r :=
    packed_lt (packed_lt i.isLt (bitWordFinEquiv g x).isLt) p.isLt
  constructor
  · rintro ⟨i,p⟩
    exact (cell m room 0 (hb i p)).trans (congrArg (CursorRAM.encode w) (base_columns (g:=g) (r:=r) i p).1)
  · rintro ⟨i,p⟩
    exact (cell m room 1 (hb i p)).trans (congrArg (CursorRAM.encode w) (base_columns (g:=g) (r:=r) i p).2.1)
  · rintro ⟨i,p⟩
    exact (cell m room 2 (hb i p)).trans (congrArg (CursorRAM.encode w) (base_columns (g:=g) (r:=r) i p).2.2)
  · rintro ⟨⟨i,x⟩,p⟩
    exact (cell m room 3 (ha i x p)).trans (congrArg (CursorRAM.encode w) (actual_columns (r:=r) i x p).1)
  · rintro ⟨⟨i,x⟩,p⟩
    exact (cell m room 4 (ha i x p)).trans (congrArg (CursorRAM.encode w) (actual_columns (r:=r) i x p).2.1)
  · rintro ⟨⟨i,x⟩,p⟩
    exact (cell m room 5 (ha i x p)).trans (congrArg (CursorRAM.encode w) (actual_columns (r:=r) i x p).2.2)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence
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

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

theorem tight_end (L : DescriptorSpace.Layout) (rows : ℕ) (h : rows ≤ (directoryRows L)) :
    (endAddress (tightDirectory L rows)) ≤ (endAddress L) := by
  change (directoryBase L) + (directoryRows (tightDirectory L rows))*(L.shape.arity+3)
    + L.levels*(levelWords L) ≤
    (directoryBase L) + (directoryRows L)*(L.shape.arity+3) + L.levels*(levelWords L)
  rw [tight_rows]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) _

theorem calendar_capacity (L : DescriptorSpace.Layout) (initial phases blocks : ℕ)
    (hi : initial ≤ L.shape.initialRows) (hb : blocks ≤ L.levels)
    (hp : phases ≤ (passesPerLevel L)) : initial+blocks*phases ≤ (directoryRows L) :=
  Nat.add_le_add hi (Nat.mul_le_mul hb hp)

end CompressorRecords.LevelFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native online descriptor program

Stage zero launches the freshly constructed row. The data workers come
next, followed by the calendar and the row recipes. A data worker's
closing call returns to the calendar. A recipe's accepting call returns
to stage zero, which snapshots its actual output row. The calendar is the
only accepting terminal stage of the scheduled path.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {d initial phases w : ℕ} {C : Catalog d}

variable (plan : Config C initial phases)

local notation "q₀" => initial+phases

theorem terminal_effect (ports : Ports w) (m : Memory w) :
    let out := linked ports (calendarIndex d q₀) (LevelCalendar.closedReport ports.data m)
    out.result = none ∧ after m out.events = m ∧ out.probes = 3 ∧ choiceBits out.events = [] := by
  have hn : handoff d q₀ (calendarIndex d q₀) = none := by simp [handoff,calendarIndex]
  dsimp only
  refine ⟨?_,?_,?_,LiveStageLink.linkedReport_choiceBits ..⟩
  · simp [linked,LiveStageLink.linkedReport, LiveStageLink.prependLog, LiveStageLink.exitReport, hn]
    rfl
  · rw [linked,LiveStageLink.linkedReport_after,hn]; rfl
  · rw [linked,LiveStageLink.linkedReport_probes,hn]; rfl

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBlockPlanner
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

end Script

end CompressorRecords.BlockPlanner

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalRoles
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing local vertex visits by their actual compressor pass

A cursor input is visited as a leaf. Each later descriptor belongs to the
output of a particular selected shrinking or refresh pass. Its tag comes from
that pass's origin before the state and its term are erased to a history.
The resulting tagged layers retain the same order and placement fibers as the
selected local parsers used by the native depth-first traversal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRoles

open CompressorRecords Compression LocalHistory TraversalRows BurstRAM
open scoped Fin.CommRing

theorem layerBase_zero (cap base : ℕ) (ls : List TaggedLayer) : layerBase cap base ls 0 = base := by
  simp [layerBase, words]

end PairSimulation.TraversalRoles

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_InitialHeader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing the level-zero header of the formula graph -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence

open VPVNP Compression CompressorRecords DescriptorSpace BurstRAM BlockHeaderRun
open scoped Classical Fin.CommRing
noncomputable section

theorem card_base (a g r : ℕ) : Fintype.card (inputState a g r).Base = vertices g r :=
  Fintype.card_fin _

theorem below {w : ℕ} (L : Layout) (a g r n : ℕ) (m : Memory w)
    {x : ℕ} (h : x < levelStart L 0) : levelMemory L a g r n m x = m x := by
  have upper : x < incidenceStart L 0 := by unfold incidenceStart; omega
  unfold levelMemory
  rw [install_outside _ _ _ _ _ _ (.inl upper),ite_eq_right (by omega)]

private theorem field {w : ℕ} (L : Layout) (a g r n : ℕ) (m : Memory w)
    {j : ℕ} (hj : j < levelHeaderWords L) :
    levelMemory L a g r n m (levelStart L 0+j) = CursorRAM.encode w (headerValue L a g r n j) := by
  have high : levelStart L 0+j < incidenceStart L 0 := Nat.add_lt_add_left hj _
  unfold levelMemory
  rw [install_outside _ _ _ _ _ _ (.inl high),ite_eq_left ⟨Nat.le_add_right ..,high⟩,Nat.add_sub_cancel_left]

private theorem scalar {w : ℕ} (L : Layout) (a g r n : ℕ) (m : Memory w)
    (fields : 30 ≤ L.shape.scalarFields) (j : Fin 6) :
    levelMemory L a g r n m (levelStart L 0+j.val) =
      CursorRAM.encode w (Scalars.values (.terminal a) (vertices g r) g j) := by
  have hj := j.isLt
  rw [field _ _ _ _ _ _ (by unfold levelHeaderWords; omega),headerValue,ite_eq_left hj,
    show Fin.ofNat 6 j.val = j from Fin.ext (Nat.mod_eq_of_lt hj)]

private theorem wordAddr {w : ℕ} (L : Layout) (j : ℕ) (h : levelStart L 0+j < 2^w) :
    (header w L 0+(j : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val = levelStart L 0+j := by
  unfold header
  rw [← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt h]

theorem role {w : ℕ} (L : Layout) (a g r n : ℕ) (m : Memory w)
    (fields : 30 ≤ L.shape.scalarFields) :
    levelMemory L a g r n m (levelStart L 0+27) = 0 := by
  rw [field _ _ _ _ _ _ (by unfold levelHeaderWords; omega)]
  simp [headerValue,show 27 < L.shape.scalarFields by omega]

/-- The same memory that supplies the array contents also supplies every
scalar and pointer read by a native shrinking or refresh pass. -/
theorem current {w : ℕ} (L : Layout) (a g r n : ℕ) (m : Memory w)
    (fields : 30 ≤ L.shape.scalarFields) (levels : 0 < L.levels)
    (fit : endAddress L < 2^w) (lengthFit : n < 2^w) (levelsFit : L.levels < 2^w)
    (scalarFit : Scalars.Fits (.terminal a) (vertices g r) g w)
    (pos : vertices g r * 2^g = L.positions) (slots : rows a g r ≤ slotCapacity L) :
    CurrentGraph.Current L 0 (inputState a g r) n (levelMemory L a g r n m) := by
  let head := levelStart L 0
  let mem := levelMemory L a g r n m
  have room := packed_incidence_room L fit ⟨0,levels⟩ slots
  have headRoom : head+levelHeaderWords L < 2^w := (Nat.le_add_right ..).trans_lt room
  have scalarAt := scalar L a g r n m fields
  have read (j : Fin 6) : mem (header w L 0+(j.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val =
      CursorRAM.encode w (Scalars.values (.terminal a) (vertices g r) g j) := by
    have hj := j.isLt
    rw [wordAddr L _ (by change head+j.val < _; refine lt_trans ?_ headRoom; unfold levelHeaderWords; omega)]
    exact scalarAt j
  refine ⟨?_,?_,?_,?_⟩
  · rw [card_base]
    intro j
    change (mem (header w L 0+(j.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val).val = _
    rw [read,Fin.val_ofNat,Nat.mod_eq_of_lt (scalarFit j)]
  · rw [slot_count]
    constructor
    · intro c
      have hc := c.isLt
      rw [incidenceHead,Nat.add_assoc,field _ _ _ _ _ _ (by unfold levelHeaderWords; omega)]
      simp only [headerValue,ite_eq_right (by omega : ¬L.shape.scalarFields+c.val < 6),
        ite_eq_right (by omega : L.shape.scalarFields+c.val ≠ 14),
        ite_eq_right (by omega : L.shape.scalarFields+c.val ≠ 28),
        ite_eq_right (by omega : L.shape.scalarFields+c.val ≠ 29),
        ite_eq_right (by omega : ¬L.shape.scalarFields+c.val < L.shape.scalarFields),
        ite_eq_left (by omega : L.shape.scalarFields+c.val < L.shape.scalarFields+6),Nat.add_sub_cancel_left]
      rfl
    · intro c
      have hc := c.isLt
      change levelMemory L a g r n m (levelStart L 0+L.shape.scalarFields+6+c.val) = _
      rw [show levelStart L 0+L.shape.scalarFields+6+c.val = levelStart L 0+(L.shape.scalarFields+6+c.val) by omega,
        field _ _ _ _ _ _ (by unfold levelHeaderWords; omega)]
      simp only [headerValue,ite_eq_right (by omega : ¬L.shape.scalarFields+6+c.val < 6),
        ite_eq_right (by omega : L.shape.scalarFields+6+c.val ≠ 14),
        ite_eq_right (by omega : L.shape.scalarFields+6+c.val ≠ 28),
        ite_eq_right (by omega : L.shape.scalarFields+6+c.val ≠ 29),
        ite_eq_right (by omega : ¬L.shape.scalarFields+6+c.val < L.shape.scalarFields),
        ite_eq_right (by omega : ¬L.shape.scalarFields+6+c.val < L.shape.scalarFields+6),Nat.add_sub_cancel_left]
      rfl
  · exact represents L 0 _ room.le
  · constructor
    · refine ⟨vertices g r,2^a,2^g,⟨?_,?_,?_⟩,pos⟩
      · have h := read 0
        change mem (header w L 0+0).val = (vertices g r : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) at h
        simpa only [add_zero] using h
      · exact read 1
      · exact read 2
    · rw [field _ _ _ _ _ _ (by unfold levelHeaderWords; omega)]
      simp [headerValue,Nat.mod_eq_of_lt fit]
    · rw [field _ _ _ _ _ _ (by unfold levelHeaderWords; omega)]
      simp [headerValue,Nat.mod_eq_of_lt levelsFit]
    · rw [field _ _ _ _ _ _ (by unfold levelHeaderWords; omega)]
      simp [headerValue,Nat.mod_eq_of_lt lengthFit]

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The online descriptor program for a fixed compression template

The initial four visits publish the cursor counts, construct its incidence
table and mark its role. One block contains the prescribed shrinking
substeps in increasing order and one degree refresh. Every phase computes
its operands from the live RAM. The script depends on the fixed compressor
template. The input size, iteration count and choices enter through RAM
and the branch tapes.

Table zero holds the greedy, rank, term and selected placement data of a
shrink, or the packed allocation of a refresh. Tables one through five
hold the AB intersections, surviving width and interval rows, sorted-slot
workspace, refresh preimages, and shrink resident tables, respectively.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockProgram

open BurstRAM PhaseRecipe BlockPlanner Compression DescriptorSpace
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

theorem initial_length : (script B).initial.length = 4 := rfl

theorem allocation_end (base positions blocks : ℕ) :
    endAddress (layout B base positions blocks) ≤
      endAddress ⟨allocationShape B,base,positions,1+(S.steps+1)*blocks⟩ := by
  apply LevelFields.tight_end
  apply LevelFields.calendar_capacity
  · exact le_rfl
  · change blocks ≤ 1+(S.steps+1)*blocks
    exact (Nat.le_mul_of_pos_left blocks (show 0 < S.steps+1 by omega)).trans (Nat.le_add_left ..)
  · simp [passesPerLevel,allocationShape,geometry]

end CompressorRecords.BlockProgram

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPassTimeline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.PassTimeline.oneBlock_length _root_.OAI.Computability.VPVNP.CompressorRecords.PassTimeline.timeline_length _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical pass intervals in the repeated block calendar

Each shrinking substep and degree refresh occupies its own window in the
fixed block script. Their absolute row intervals concatenate from the end
of the initial cursor setup through the exclusive calendar bound.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.PassTimeline

open Compression BlockPlanner

theorem oneBlock_phases (steps t : ℕ) : (oneBlock steps t).map Located.phase = ExecutionCalendar.oneBlock steps := by
  have h : (List.finRange steps).map Fin.val = List.range steps := by
    apply List.ext_getElem <;> simp
  unfold oneBlock ExecutionCalendar.oneBlock
  rw [List.map_append,← h,List.map_map,List.map_map]
  rfl

theorem timeline_phases (steps T : ℕ) : (timeline steps T).map Located.phase = ExecutionCalendar.blocks steps T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    simp only [timeline,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.map_append] at ih ⊢
    rw [ih,oneBlock_phases]
    unfold ExecutionCalendar.blocks
    rw [List.replicate_add,List.flatten_append]
    simp

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k}

theorem Consecutive.append {B : S.Templates} {start middle stop : ℕ} {xs ys : List (Located S.steps)}
    (h : Consecutive B start xs middle) (h' : Consecutive B middle ys stop) :
    Consecutive B start (xs++ys) stop := by
  induction xs generalizing start with
  | nil => change start = middle at h; subst start; exact h'
  | cons z zs ih => exact ⟨h.1,ih h.2⟩

set_option maxHeartbeats 800000 in
private theorem shrink_consecutive (B : S.Templates) (t j : ℕ) (hj : j ≤ S.steps) :
    Consecutive B (blockStart B t) (((List.finRange S.steps).take j).map (fun i => ⟨t,.shrink i⟩))
      (blockStart B t + (shrinkPrefix B j).length) := by
  induction j with
  | zero => simp only [List.take_zero,List.map_nil,shrinkPrefix,List.flatMap_nil,List.length_nil,Nat.add_zero,Consecutive]
  | succ j ih =>
    let i : Fin S.steps := ⟨j,hj⟩
    have htake : (List.finRange S.steps).take (j+1) = (List.finRange S.steps).take j ++ [i] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hj)]
      simp [i]
    have hend : (shrinkPrefix B (j+1)).length = (shrinkPrefix B j).length + (BlockProgram.shrink B i).length := by
      simp only [shrinkPrefix,htake,List.flatMap_append,List.flatMap_singleton,List.length_append]
    rw [htake,List.map_append,hend,← Nat.add_assoc]
    apply Consecutive.append (ih (Nat.le_of_succ_le hj))
    exact ⟨rfl,rfl⟩

theorem oneBlock_consecutive (B : S.Templates) (t : ℕ) :
    Consecutive B (blockStart B t) (oneBlock S.steps t) (blockStart B (t+1)) := by
  have h := shrink_consecutive B t S.steps le_rfl
  have htake : (List.finRange S.steps).take S.steps = List.finRange S.steps := by simp
  simp only [htake,shrinkPrefix] at h
  apply Consecutive.append h
  refine ⟨rfl,?_⟩
  change blockStart B t + ((List.finRange S.steps).flatMap (BlockProgram.shrink B)).length +
    (BlockProgram.refresh B).length = blockStart B (t+1)
  simp [blockStart,BlockProgram.script,BlockProgram.block,Nat.add_mul,Nat.add_assoc]

/-- The fold of successive half-open pass intervals, with the actual
calendar bound even when the block is never entered. -/
theorem timeline_consecutive (B : S.Templates) (T : ℕ) :
    Consecutive B (BlockProgram.script B).initial.length (timeline S.steps T)
      ((Schedule.Online.calendar (BlockProgram.script B).plan).total T) := by
  rw [(BlockProgram.script B).calendar_total]
  change Consecutive B (BlockProgram.script B).initial.length (timeline S.steps T) (blockStart B T)
  induction T with
  | zero => simp [timeline,Consecutive,blockStart]
  | succ t ih =>
    simp only [timeline,List.range_succ,List.flatMap_append,List.flatMap_singleton] at ih ⊢
    exact ih.append (oneBlock_consecutive B t)

/-- The state-dependent mathematical execution follows this same list of
located visits on every sequence of terms. -/
theorem execute_follows_timeline (B : S.Templates) {R : Type*} [CommRing R] (f : B.Entry → R)
    (hf : B.IsSolution f) (T : ℕ) {n : ℕ} (h : T*S.laneBits ≤ n) (X : State (S.degreeExponent 0) n) :
    ExecutionCalendar.Follows (B.execute f hf T h X) (executeOrigins B f hf T h X)
      ((timeline S.steps T).map Located.phase) := by
  rw [timeline_phases]
  exact ExecutionCalendar.execute_follows T h X

end CompressorRecords.PassTimeline

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWorkspaceIntervals
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framed descriptor intervals and the terminal calendar call -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Schedule BranchSegments BlockPlanner DescriptorSpace
open scoped Fin.CommRing

variable {w cap : ℕ}

namespace OnlineWorkspace

variable (A : Script) (pub : Fin 11 → Word w)
local notation "pt" => Workspace.ports (arity A.catalog) (pub 2)
variable {m : Memory w} (bounds : Online.Run.ControlBounds A.plan cap (w := w))
variable (htag : m (Workspace.ports (arity A.catalog) (pub 2)).tag.val =
    LiveStageLink.tagWord w (Online.calendarIndex A.size A.size)) (steps : List (Online.Run.Step A.size A.size w))
variable (valid : Online.Run.Interval A.plan (Workspace.ports (arity A.catalog) (pub 2)) cap m steps)
variable (stable : SourceBankFrame.Stable ((pub 2).val+6) m (Online.Run.intervalLog A.plan (Workspace.ports (arity A.catalog) (pub 2)) m steps))
variable (bank : Workspace.Installed (arity A.catalog) (pub 2) m)

@[simp] theorem terminalSegment_state (stop : m (pt).rows.val ≤ m (pt).ordinal.val) :
    (terminalSegment A pub bounds htag bank stop).state = none :=
  (Online.terminal_effect (d := A.size) (initial := A.initial.length) (phases := A.block.length) pt m).1

@[simp] theorem terminalSegment_memory (stop : m (pt).rows.val ≤ m (pt).ordinal.val) :
    (terminalSegment A pub bounds htag bank stop).memory = m := by
  simp only [Segment.memory,terminalSegment,eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [(Workspace.report_effect _ _ _).2.2.2.1]
  exact (Online.terminal_effect (d := A.size) (initial := A.initial.length) (phases := A.block.length) pt m).2.1

theorem terminalSegment_stable (stop : m (pt).rows.val ≤ m (pt).ordinal.val) (lo : ℕ) :
    SourceBankFrame.Stable lo m (terminalSegment A pub bounds htag bank stop).logs := by
  let r := Online.linked pt (Online.calendarIndex A.size A.size) (LevelCalendar.closedReport (pt).data m)
  change (∀ x < lo, after m (Workspace.report (pub 2) m r).events x = m x) ∧ True
  rw [(Workspace.report_effect _ _ _).2.2.2.1]
  have hm := (Online.terminal_effect (d := A.size) (initial := A.initial.length) (phases := A.block.length) pt m).2.1
  exact ⟨fun x _ => congrFun hm x,trivial⟩

end OnlineWorkspace
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWorkspaceCore
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source reports of actual framed descriptor intervals

The six pointer reads are charged once per source call. The core clock can
be smaller than the clock of the framed table. Along concatenation the second
interval sees exactly the memory and cursor returned by the first. This
retains the actual core runs for charging work across repeated block visits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.OnlineWorkspace
open BurstRAM BlockPlanner Schedule BranchSegments

variable {w clock cap : ℕ} {A : Script} {pub : Fin 11 → Word w}
local notation "pt" => ports (C := A.catalog) pub

namespace Core

variable {st : Option (Word w)} {m : Memory w} {s : Segment (program A.plan pub) clock st m} (source : Core A pub s cap)

/-- The chosen core clock bounds every actual source report, even when the
enclosing table gives the worker a larger clock. -/
theorem ticks (r : Report w) (hr : r ∈ source.logs) : r.events.length < cap :=
  localSegment_event_bound ((runSegment_iff ..).mp source.run).1 r hr

end Core

variable {m : Memory w}

theorem terminal_cost {small : ℕ} (bounds : Online.Run.ControlBounds A.plan cap (w := w))
    (smallBounds : Online.Run.ControlBounds A.plan small (w := w))
    (htag : m (pt).tag.val = LiveStageLink.tagWord w (Online.calendarIndex A.size A.size))
    (bank : Workspace.Installed (arity A.catalog) (pub 2) m) (stop : m (pt).rows.val ≤ m (pt).ordinal.val) :
    RAMBuckets.cost Report.probes (terminalCore (A := A) (pub := pub) bounds smallBounds htag bank stop).logs = 4 := by
  have hp := (Online.terminal_effect (d := A.size) (initial := A.initial.length) (phases := A.block.length) pt m).2.2.1
  change 1+_+0=4
  rw [hp]

end CompressorRecords.OnlineWorkspace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedDirectoryHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placement directories in the final memory of a selected branch

A pass publishes its preimage arrays and input-header fields in its own
level and advances the successor's DFS base and role. Replaying subsequent
passes preserves the completed levels, including the occurrence-specific
directory of each selected term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedDirectoryHistory

open BurstRAM Compression DescriptorSpace PairSimulation.LocalHistory
open PairSimulation.TraversalRows PairSimulation.TraversalRoles
open scoped Fin.CommRing

variable {w : ℕ} {k A : Type*} [_root_.Field k] [CommRing A] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → A) (hf : B.IsSolution f)

variable {B f hf} {L : Layout} {base : ℕ} {raw raw' : Memory w}

variable {initial : TaggedLayer} {past : List (SelectedLevel B f hf)} {v : SelectedLevel B f hf}

/-- Initialize the DFS history from the published base and cursor role. -/
theorem Prefix.empty {a g : ℕ} {Y : State a g}
    (baseCell : raw (levelStart L 0+14) = (base : Word w))
    (roleCell : raw (levelStart L 0+27) = 0) :
    Prefix B f hf ⟨leafLayer (siteOrder Y),.cursor⟩ L base [] Y raw := by
  refine ⟨⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_,?_,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩,?_⟩
  · intro j hj
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simpa only [layerBase_zero] using baseCell
  · intro j
    change Fin 1 at j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact roleCell
  · change (siteOrder Y).length = Fintype.card Y.network.Site
    simpa only [Fintype.card_fin] using Fintype.card_congr (siteOrder Y).entries

open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

end CompressorRecords.SelectedDirectoryHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCurrentResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The graph and selected directory history at a calendar boundary

At each selected pass, the resident memory contains both the earlier
placement directories and the six incidence columns of the current graph.
Publishing the pass adds its occurrence to the history and installs the next
graph. Agreement on the data region carries both records to the memory of
the scheduled online worker.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CurrentResident

open BurstRAM Compression DescriptorSpace PairSimulation.LocalHistory PairSimulation.TraversalRows
open PairSimulation.TraversalRoles BlockHeaderRun
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) {w : ℕ}

variable {B f hf} {initial : TaggedLayer} {L : Layout} {base n a g : ℕ}
variable {initialFrame : Fin 8 → Word w} {past : List (SelectedLevel B f hf)}
variable {X : State a g} {m out : Memory w}

/-- Level zero starts at the cursor layer and at the published DFS base. -/
theorem empty (cur : CurrentGraph.Current L 0 X n m) (role : m (levelStart L 0 + 27) = 0)
    (frame : Frame.data (header w L 0 + 6) m = initialFrame) :
    resident B f hf ⟨leafLayer (siteOrder X), .cursor⟩ L (endAddress L) n initialFrame [] X m := by
  have word : m (levelStart L 0 + 14) = (endAddress L : Word w) := by
    apply Fin.ext
    rw [Fin.val_natCast, ← cur.startup.arena, Nat.mod_eq_of_lt (m _).isLt]
  exact ⟨SelectedDirectoryHistory.Prefix.empty word role, cur, frame⟩

end CompressorRecords.CurrentResident

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedPayloadHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retaining the data of each selected pass for native site reads

The completed pass owns all the tables of its input level. Its selected
output graph lives in the successor incidence bank. Later passes can
replace the successor scalars and scratch tables while preserving that
bank. Each stored occurrence keeps the memory image in which its physical
parser data was produced and an agreement on both regions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedPayloadHistory

open BurstRAM Compression DescriptorSpace SourceTransport
variable {w : ℕ} {k A : Type*} [_root_.Field k] [CommRing A] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → A) (hf : B.IsSolution f)

variable {B f hf} {L : Layout} {data : Data (w := w) B f hf} {past : List (SelectedLevel B f hf)}
variable {m m' : Memory w} {v : SelectedLevel B f hf}

theorem Past.empty : Past B f hf L data [] m := fun i => Fin.elim0 i

end CompressorRecords.SelectedPayloadHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceScanned
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Using ordinal scan certificates in online source packets

An ordinal trace gives the scheduler's strict cursor test until the exclusive
stop and its closed test at the stop. Each source scan's access intervals are
included in the persistent level region. A single instruction cap can account
for every finite recipe and the frame overhead of every worker in the script.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM SourceTransport BlockPlanner DescriptorSpace Schedule
open scoped Fin.CommRing

namespace SourceOnline

variable {w : ℕ} {A : Script} {L : Layout} {cap first N : ℕ}
variable {p : SourceWalk.Packet (SourceOnline.Visit A w) w}

/-- Uniform overhead for a fixed compiled script. -/
theorem scanCap_le (A : Script) (maxFuel : ℕ) : scanCap A maxFuel ≤ maxFuel+scanCap A 0 := by
  unfold scanCap
  omega

end SourceOnline
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CursorDescriptorWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descriptor arithmetic in the live cursor word format

The chosen field length envelope controls the input to every motif scan.
The two layout scores fit after multiplying the old slot count by the
squared supply width and the fixed denominator-cleared weights. The word
width also gives a uniform polylogarithmic budget for one motif visit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open Compression CursorNetwork CursorBounds Filter PairSimulation.LocalHistory
open scoped Classical

/-- Binary instruction budget per motif visit, including the full payload word scan. -/
theorem word_plus_clog_le (b n M : ℕ) (hM : M ≤ n) :
    wordBits b n + Nat.clog 2 (M+1) + 1 ≤ ((b+10)^4+2)*(n.log2+1)^4 := by
  let L := n.log2+1
  have hb : wordBits b n ≤ ((b+10)*L)^4 := by
    unfold wordBits addressBits BurstRAM.addressWidth
    apply Nat.pow_le_pow_left
    have h := Nat.mul_le_mul_left b (BurstRAM.clog_le_log2_succ n)
    dsimp [L]; nlinarith only [h,Nat.zero_le n.log2]
  have hlog : Nat.clog 2 (M+1) ≤ L := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
    ((Nat.succ_le_succ hM).trans Nat.lt_log2_self)
  have hl : 1 ≤ L := Nat.succ_pos _
  have hl4 : L ≤ L^4 := by simpa using (Nat.pow_le_pow_right hl (by decide : 1 ≤ 4))
  have h := Nat.add_le_add (Nat.add_le_add hb (hlog.trans hl4)) (hl.trans hl4)
  apply h.trans_eq
  dsimp only [L] <;> ring

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_InitialBoundary
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The scheduler's entry memory for a packed formula graph -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords DescriptorSpace BurstRAM
open PairSimulation.LocalHistory PairSimulation.TraversalRoles PairSimulation.TraversalRows
open CNFNetwork.InitialIncidence
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script (field_addresses)
open scoped Classical Fin.CommRing
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
local notation "A" => BlockProgram.script B
local notation "degree" => S.degreeExponent 0
local notation "X" => CNFNetwork.inputState degree

attribute [local irreducible] BlockProgram.script BlockProgram.layout

theorem entry_boundary {g r n blocks w : ℕ} (f : B.Entry → R) (hf : B.IsSolution f) :
    let L := BlockProgram.layout B 0 (X g r).positions blocks
    let m := entryMemory B g r n blocks w
    let initial : TaggedLayer := ⟨leafLayer (siteOrder (X g r)),.cursor⟩
    let frame := Frame.data (k:=8) (BlockHeaderRun.header w L 0+6) m
    endAddress L < 2^w → n < 2^w →
    ScheduledTrace.Boundary (CompiledResident.resident B f hf 0 (X g r).positions blocks n initial frame)
      (fun _ => 0) (levelWords L) (directoryRows L) (A).initial.length [] (X g r) m := by
  intro L m initial frame fit hn
  let ar := Schedule.arity (A).catalog
  let tag := LiveStageLink.tagWord w (Schedule.Online.calendarIndex (A).size (A).size)
  let old := schedulerMemory ar (directoryRows L) (levelWords L) tag
  have fields : L.shape.scalarFields = 54 := by unfold L BlockProgram.layout; rfl
  have levels : 0 < L.levels := by change 0 < (BlockProgram.layout B 0 _ blocks).levels; unfold BlockProgram.layout; change 0 < 1+_; omega
  have base : L.base=0 := by unfold L BlockProgram.layout; rfl
  have arity : L.shape.arity=ar := BlockProgram.layout_arity ..
  have headRoom : levelStart L 0 < 2^w := ((levelStart_mono L (Nat.zero_le L.levels)).trans_lt fit)
  have gap : 11+ar ≤ levelStart L 0 := by
    simp only [levelStart,levelsBase,directoryBase,plannerTag,frameBase,base,arity,Nat.zero_mul,Nat.add_zero]
    omega
  have work (x : ℕ) (h : x < 11+ar) : m x=old x := below L degree g r n old (h.trans_le gap)
  have cap : 11+ar < 2^w := gap.trans_lt headRoom
  let ports := Workspace.ports ar (0 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  obtain ⟨ht,ho,hr,hd,_⟩ := field_addresses ar (0 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (by simpa using cap)
  change ports.tag.val=6 at ht
  change ports.ordinal.val=7 at ho
  change ports.rows.val=8 at hr
  simp only [Fin.val_zero,Nat.zero_add] at hd
  change ports.directory.val=11+ar at hd
  have stride : (ports.directory-1).val=10+ar := by
    rw [Fin.val_sub_one_of_ne_zero]; omega
    intro e
    have := congrArg Fin.val e
    change ports.directory.val=0 at this
    omega
  have rowRoom : directoryRows L < 2^w := by
    refine lt_of_le_of_lt ?_ headRoom
    have bound := Nat.le_mul_of_pos_right (directoryRows L) (by omega : 0 < L.shape.arity+3)
    unfold levelStart levelsBase
    omega
  have slotDeg : 2^degree ≤ slotDegree S :=
    (Finset.le_sup (f := fun j : Fin (S.steps+1) => 2^S.degreeExponent j) (Finset.mem_univ 0)).trans (le_max_right ..)
  have position : vertices g r*2^g = (X g r).positions := by
    rw [State.positions,Fintype.card_prod,card_base,(Fintype.card_congr (bitWordFinEquiv g)).trans (Fintype.card_fin _)]
  have slots : rows degree g r ≤ slotCapacity L := by
    change vertices g r*2^g*2^degree ≤ _
    rw [position]
    unfold slotCapacity L BlockProgram.layout
    exact Nat.mul_le_mul_left _ slotDeg
  have levelRoom : L.levels < 2^w := by
    have h : 0 < levelWords L := by unfold levelWords levelHeaderWords; omega
    exact (Nat.le_mul_of_pos_right L.levels h).trans_lt (by unfold endAddress levelStart at fit; omega)
  have rowBound : rows degree g r < 2^w := by
    have h := packed_incidence_room L fit ⟨0,levels⟩ slots
    omega
  have scalarFit : Scalars.Fits (.terminal degree) (vertices g r) g w := by
    have v : 0 < vertices g r := by unfold vertices; omega
    have dpos := Nat.two_pow_pos degree
    have lpos := Nat.two_pow_pos g
    change vertices g r*2^g*2^degree < 2^w at rowBound
    have vbound := Nat.le_mul_of_pos_right (vertices g r) lpos
    have lbound := Nat.le_mul_of_pos_left (2^g) v
    have pbound := Nat.le_mul_of_pos_right (vertices g r*2^g) dpos
    have dbound := Nat.le_mul_of_pos_left (2^degree) (Nat.mul_pos v lpos)
    intro j
    fin_cases j <;> simp [Scalars.values,Scalars.Pass.spent,Scalars.Pass.expanderDegree] <;> omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · funext j
    change Frame.data (0 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) m j = Workspace.bank ar 0 j
    rw [Frame.data_at _ _ (by simpa using (show 6 ≤ 2^w by omega)),Fin.val_zero,Nat.zero_add,work _ (by have := j.isLt; omega)]
    simp [old,schedulerMemory,j.isLt]
  · change m ports.tag.val=tag
    rw [ht,work _ (by omega)]
    simp [old,schedulerMemory]
  · change (m ports.ordinal.val).val=_
    rw [ho,work _ (by omega),BlockProgram.initial_length]
    change (4 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w).val=4
    exact Nat.mod_eq_of_lt (show 4 < 2^w by omega)
  · change (m ports.rows.val).val=_
    rw [hr,work _ (by omega)]
    exact Nat.mod_eq_of_lt rowRoom
  · change m (ports.directory-1).val=_
    rw [stride,work _ (by omega)]
    simp [old,schedulerMemory,show ¬10+ar<6 by omega,show 10+ar≠6 by omega,show 10+ar≠7 by omega,show 10+ar≠8 by omega]
  · refine ⟨CurrentResident.empty ?_ (role L degree g r n old (by omega)) rfl,SelectedPayloadHistory.Past.empty⟩
    exact current L degree g r n old (by omega) levels fit hn levelRoom scalarFit (by
      unfold L BlockProgram.layout; exact position) slots

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_VolumeGrid
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Turning the grid-index saving into a fixed power saving in the volume -/

namespace OAI.Computability.MultitapeWeakETH.DyadicBudget

open VPVNP Compression Filter

/-- Any polynomial in the grid index times 2^((b-1)s) is eventually
absorbed by the same explicit power of the input volume. -/
theorem eventually_grid_saving {b : ℕ} (hb : 1 < b) (A : ℝ) (hA : 0 ≤ A) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      A*((index b N:ℝ)+1)^d*(2:ℝ)^((b-1)*index b N) ≤ (N:ℝ)^(1-1/(2*b:ℝ)) := by
  let e := 1-1/(b:ℝ)
  let c := (2:ℝ)^b
  have bpos : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have he : 0 ≤ e := by dsimp [e]; apply sub_nonneg.mpr; exact (div_le_one bpos).mpr hb'.le
  have ec : e < 1-1/(2*b:ℝ) := by dsimp [e]; apply sub_lt_sub_left; gcongr; linarith
  have bound := eventually_absorb_polylog (A*2^d*c^e) d ec zero_lt_one
  filter_upwards [bound,eventually_ge_atTop 2] with N bound hN
  let s := index b N
  have hbase : 2 ≤ 2^b := base_gt_one (by omega)
  have hs : s ≤ N.log2+1 :=
    (Nat.clog_anti_left (by decide : 1<2) hbase).trans (BurstRAM.clog_le_log2_succ N)
  have hl : (s:ℝ)+1 ≤ 2*((N.log2:ℝ)+1) := by
    have hc : (s:ℝ) ≤ (N.log2:ℝ)+1 := by exact_mod_cast hs
    linarith [Nat.cast_nonneg (α:=ℝ) N.log2]
  have volume : (2:ℝ)^(b*s) ≤ c*N := by dsimp only [s,c]; exact_mod_cast (grid_cover (b:=b) (by omega) (N:=N) hN).2
  have expo : ((b*s:ℕ):ℝ)*e = ((b-1)*s:ℕ) := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
    dsimp [e]; field_simp
  have powers : (2:ℝ)^((b-1)*s) = ((2:ℝ)^(b*s))^e := by
    rw [← Real.rpow_natCast (2:ℝ) (b*s),← Real.rpow_mul (by norm_num),expo,Real.rpow_natCast]
  change A*((s:ℝ)+1)^d*(2:ℝ)^((b-1)*s) ≤ _
  rw [powers]
  calc
    _ ≤ A*(2*((N.log2:ℝ)+1))^d*(c*N)^e := by gcongr
    _ = (A*2^d*c^e)*(N:ℝ)^e*((N.log2:ℝ)+1)^d := by
      rw [mul_pow,Real.mul_rpow (by dsimp [c] <;> positivity) (by positivity)]; ring
    _ ≤ _ := by simpa only [one_mul] using bound

end OAI.Computability.MultitapeWeakETH.DyadicBudget
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_NativeScale
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical descriptor passes for the formula graph at the sparse volume scale -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords CursorBounds DyadicBudget Filter
open scoped Classical
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

theorem cursor_positions {s : ℕ} (hs : 1 ≤ s) :
    (source B s).positions ≤ initialPositions 1 (scale B s) := by
  let n := scale B s
  have hn : 3 ≤ n := by
    have h : 1 ≤ stepSize B*s := Nat.mul_pos (step_pos B) hs
    exact (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have dim : Nat.clog 2 n ≤ virtualBits 1 n := by
    simpa [addressBits,BurstRAM.addressWidth] using addressBits_le_virtualBits 1 n hn
  have vpos : 0 < virtualBits 1 n := lt_of_lt_of_le (Nat.clog_pos (by decide) (by omega)) dim
  exact (source_positions B hs).trans (((Nat.le_pow_clog (by decide : 1<2) n).trans
    (Nat.pow_le_pow_right (by decide) dim)).trans (Nat.le_mul_of_pos_right _ vpos))

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockClock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A common clock for the fixed online descriptor program

A finite maximum covers the deterministic workers at every scheduled degree.
The motif workers add their bounds at the actual input length. A larger
outer machine clock gives the same controller, launcher, and source budgets.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockClock

open BurstRAM Compression CursorBounds Schedule SourceOnline Filter
open ShrinkSliceSweep

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

local notation "A" => BlockProgram.script B
local notation "D" => Online.N (BlockPlanner.Script.size (BlockProgram.script B))
  (BlockPlanner.Script.size (BlockProgram.script B))

theorem controls {b n cap : ℕ} (tags : (D) ≤ 2 ^ wordBits b n) (h : small B b n ≤ cap) :
    Online.Run.ControlBounds (A).plan cap (w := wordBits b n) := by
  have c : fixedClock B ≤ cap := (Nat.le_add_right _ _).trans h
  unfold fixedClock at c
  refine ⟨tags, ?_, ?_⟩
  · change 30 + 2 * (A).size + 2 * (D) + 5 ≤ cap
    omega
  · change 20 + 6 * (arity (A).catalog + 1) + 2 * (D) + 5 ≤ cap
    omega

/-- The length dependence is at most quartic in the binary logarithm. -/
theorem rate (b : ℕ) : ∃ K : ℕ, ∀ n, small B b n ≤ K * (n.log2 + 1) ^ 4 := by
  let G := (SelectedTerms.shrinkGrid B).stepConstant
  let H := G * ((b + 10) ^ 4 + 2) + 7 + ShrinkDemandGather.cost + 1
  let J := SelectedTerms.stepConstant B + 7
  let F := fixedClock B + fixedFuel B + scanCap (A) 0
  let C := (b + 10) ^ 4 + 2
  refine ⟨F + H + J * (2 * C + 1), fun n ↦ ?_⟩
  let L := (n.log2 + 1) ^ 4
  have hl : 0 < L := Nat.pow_pos (Nat.succ_pos _)
  have grow (x : ℕ) := Nat.le_mul_of_pos_right x hl
  have word : wordBits b n ≤ C * L := (Nat.le_add_right ..).trans
    (show wordBits b n + Nat.clog 2 (0 + 1) + 1 ≤ C * L from word_plus_clog_le b n 0 (by omega))
  have term : SelectedTermWorker.clock B (wordBits b n) ≤ J * (2 * C + 1) * L := by
    change J * (2 * wordBits b n + 1) ≤ _
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith only [word, hl]
  have cap := SourceOnline.scanCap_le (A) (workerFuel B b n)
  change fixedClock B + scanCap (A) (workerFuel B b n) ≤ (F + H + J * (2 * C + 1)) * L
  apply (Nat.add_le_add_left cap _).trans
  change fixedClock B + (fixedFuel B + H * L + SelectedTermWorker.clock B (wordBits b n)
    + scanCap (A) 0) ≤ _
  have stable := grow F
  unfold F at *
  simp only [Nat.add_mul] at stable ⊢
  omega

/-- A single threshold covers the tag word, the smaller clock, and any fixed
number of further link instructions. -/
theorem eventually_room (b : ℕ) (hb : 1 ≤ b) (link : ℕ) : ∀ᶠ n : ℕ in atTop,
    small B b n + link ≤ n ∧
    ∀ cap, small B b n ≤ cap → Online.Run.ControlBounds (A).plan cap (w := wordBits b n) := by
  obtain ⟨K, bound⟩ := rate B b
  filter_upwards [eventually_polylog_le (K + link) 4,
    CursorRAM.eventual_word_room b hb (PolynomiallyBounded.const (D))] with n hn tags
  refine ⟨?_, fun cap enough ↦ controls B tags.le enough⟩
  have pad := Nat.le_mul_of_pos_right link (Nat.pow_pos (n := 4) (Nat.succ_pos n.log2))
  rw [Nat.add_mul] at hn
  exact (Nat.add_le_add (bound n) pad).trans hn

end CompressorRecords.BlockClock

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledTrace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native execution in chronological block order -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.ScheduledTrace
open BurstRAM Compression BranchSegments PassTimeline PairSimulation.LocalHistory
open scoped Fin.CommRing
attribute [local irreducible] BlockProgram.script
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}
variable {w cap small rate total : ℕ} {pub : Fin 11 → Word w} {pitch : Word w}

local notation "script" => BlockProgram.script B
local notation "pt" => Workspace.ports (Schedule.arity (BlockPlanner.Script.catalog (BlockProgram.script B))) (pub 2)
local notation "outer" => OnlineWorkspace.program (BlockPlanner.Script.plan (BlockProgram.script B)) pub
local notation "lo" => Fin.val (pub 2)+6

variable {resident : Resident B f hf w} {a g b n : ℕ} {X : State a g}

theorem iterate
    (bounds : Schedule.Online.Run.ControlBounds (BlockPlanner.Script.plan script) cap (w := w))
    (smallBounds : Schedule.Online.Run.ControlBounds (BlockPlanner.Script.plan script) small (w := w))
    (E : StateExecution R b n X) (o : PassOrigins B f hf E) (W : E.MapWitnesses f) (r : ExecutionReaders E W)
    (past : List (SelectedLevel B f hf)) (ord : ℕ) (st : Option (Word w)) (m : Memory w) (hs : st = some 0)
    (xs : List (Located S.steps)) (order : ExecutionCalendar.Follows E o (xs.map Located.phase))
    (calendar : Consecutive B ord xs total) (pass : RunTree resident pub pitch total cap small rate E o W r xs past)
    (ready : Boundary resident pub pitch total ord past X m) :
    Nonempty (Result resident pub pitch total cap small (xs.length*rate+4) E o W r past st m) := by
  induction E generalizing past ord xs st m with
  | done X =>
    cases xs with
    | cons x xs => contradiction
    | nil =>
      subst st
      change ord = total at calendar
      subst ord
      have stop : m (pt).rows.val ≤ m (pt).ordinal.val := Fin.le_def.mpr (ready.totalValue.trans ready.ordinalValue.symm).le
      let seg := OnlineWorkspace.terminalSegment script pub bounds ready.tag ready.bank stop
      have halt : seg.state = none := OnlineWorkspace.terminalSegment_state ..
      let t : ExecutionTrace outer (cap+24) (.done X : StateExecution R _ _ X) (some 0) m := .done seg 1 rfl halt
      let core := OnlineWorkspace.terminalCore (A := script) (pub := pub) bounds smallBounds ready.tag ready.bank stop
      refine ⟨⟨t,?_,fun _ => core,fun _ => ?_,fun _ => ?_⟩⟩
      · exact OnlineWorkspace.terminalSegment_stable script pub bounds ready.tag ready.bank stop lo
      · simpa only [core,List.length_nil,Nat.zero_mul,Nat.zero_add] using
          (OnlineWorkspace.terminal_cost bounds smallBounds ready.tag ready.bank stop).le
      · change Boundary resident pub pitch total total (past++[]) X seg.memory
        rw [List.append_nil,OnlineWorkspace.terminalSegment_memory]; exact ready
  | more p tail ih =>
    cases xs with
    | nil => exact order.elim
    | cons loc rest =>
      subst st
      obtain ⟨hphase,phases⟩ := order
      obtain ⟨first,remaining⟩ := calendar
      let encode := r.1.select.encode
      let here := (pass.1 hphase m (first ▸ ready)).some
      let child (i : p.step.Choice) :=
        (ih i (o := o.2 i) (W := W.2 i) (r := r.2 i) (past := past++[level o.1 encode i])
          (ord := loc.finish B) (st := (here.cut.part i).state) (m := (here.cut.part i).memory)
          (hs := here.state i) (xs := rest) (order := phases i) (calendar := remaining) (pass := pass.2 i) (ready := here.next i)).some
      let t : ExecutionTrace outer (cap+24) (.more p tail) (some 0) m := .more here.cut fun i => (child i).trace
      refine ⟨⟨t,⟨here.frame,fun i => (child i).frame⟩,
        fun z => (here.source z.1).append ((child z.1).source z.2),?_,?_⟩⟩
      · intro z
        obtain ⟨i,u⟩ := z
        rw [OnlineWorkspace.Core.cost_append]
        have step := here.cost i
        have later := (child i).cost u
        simp only [List.length_cons,Nat.succ_mul]
        omega
      · intro z
        obtain ⟨i,u⟩ := z
        change Boundary resident pub pitch total total (past++level o.1 encode i :: collectLevels B f hf (tail i) _ _ _ u)
          _ (((here.cut.part i).append ((child i).trace.cut.part u)).memory)
        rw [Segment.append_memory]
        simpa only [List.append_assoc,List.singleton_append,StateExecution.finalState] using (child i).final u

end CompressorRecords.ScheduledTrace

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTimelineDepth
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The stored level number of each chronological block visit

A pass advances the stored history by one level, while its calendar ordinal
advances by its number of physical rows. The current history length agrees
with the block number and shrinking or refresh index at every pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PassTimeline

variable {steps : ℕ}

theorem Numbered.head {s : Located steps} {ss : List (Located steps)} {first : ℕ}
    (h : Numbered first (s::ss)) : s.depth = first := by simpa using h 0

theorem Numbered.tail {s : Located steps} {ss : List (Located steps)} {first : ℕ}
    (h : Numbered first (s::ss)) : Numbered (first+1) ss := by
  intro i
  have eq := h i.succ
  simp only [Fin.val_succ,List.getElem_cons_succ] at eq
  rw [eq]
  omega

theorem Numbered.append {xs ys : List (Located steps)} {first : ℕ}
    (hx : Numbered first xs) (hy : Numbered (first+xs.length) ys) : Numbered first (xs++ys) := by
  intro i
  by_cases lt : i.val < xs.length
  · rw [List.getElem_append_left lt]
    exact hx ⟨i.val,lt⟩
  · have hi : i.val-xs.length < ys.length := by have := i.isLt; simp only [List.length_append] at this; omega
    rw [List.getElem_append_right (Nat.le_of_not_lt lt),hy ⟨_,hi⟩]
    change first+xs.length+(i.val-xs.length) = first+i.val
    omega

theorem oneBlock_numbered (steps t : ℕ) : Numbered (t*(steps+1)) (oneBlock steps t) := by
  intro i
  have hi : i.val < steps+1 := i.isLt.trans_le (oneBlock_length steps t).le
  by_cases lt : i.val < steps
  · have hl : i.val < ((List.finRange steps).map (fun j => Located.mk t (Pass.shrink j))).length := by simpa using lt
    simp only [oneBlock,List.getElem_append_left hl,List.getElem_map,List.getElem_finRange,Located.depth,Fin.val_cast]
  · have eq : i.val = steps := by omega
    simp [oneBlock,eq,List.getElem_append_right,Located.depth]

theorem timeline_numbered (steps T : ℕ) : Numbered 0 (timeline steps T) := by
  induction T with
  | zero => intro i; exact i.elim0
  | succ t ih =>
    simp only [timeline,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    apply ih.append
    simpa only [Nat.zero_add,timeline_length] using oneBlock_numbered steps t

theorem block_lt_of_mem {T : ℕ} {loc : Located steps} (h : loc ∈ timeline steps T) : loc.block < T := by
  obtain ⟨t,ht,hl⟩ := List.mem_flatMap.mp h
  have eq : loc.block = t := by
    rcases List.mem_append.mp hl with left|right
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp left
      rfl
    · exact congrArg Located.block (List.mem_singleton.mp right)
  exact eq ▸ List.mem_range.mp ht

end CompressorRecords.PassTimeline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledExecution
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying the descriptor induction to the paper's iterated compressor

The actual compression tree and its native table share their chronological
block and pass indices. Partial branches use the proved size bounds on
their current graph, and the completed path gives the native source log
and the retained mathematical levels at the same terminal memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.ScheduledTrace

open BurstRAM Compression BranchSegments PassTimeline PairSimulation.LocalHistory
attribute [local irreducible] BlockProgram.script

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}
variable {w cap small rate total T P M : ℕ} {pub : Fin 11 → Word w} {pitch : Word w}
variable {resident : Resident B f hf w}
local notation "A" => BlockProgram.script B

private theorem runTree_of_located {a g b n : ℕ} {X : State a g}
    (build : LocatedRuns resident pub pitch total cap small rate T P M)
    (E : StateExecution R b n X) (o : PassOrigins B f hf E) (W : E.MapWitnesses f) (r : ExecutionReaders E W)
    (xs : List (Located S.steps)) (past : List (SelectedLevel B f hf))
    (depth : Numbered past.length xs) (inside : ∀ loc ∈ xs, loc.block < T)
    (order : ExecutionCalendar.Follows E o (xs.map Located.phase)) (size : PrefixLevelScale.Within P M E) :
    RunTree resident pub pitch total cap small rate E o W r xs past := by
  induction E generalizing xs past with
  | done => trivial
  | more p tail ih =>
    cases xs with
    | nil => exact order.elim
    | cons loc rest =>
      refine ⟨fun phase m ready => build o.1 r.1.select.encode loc past m phase (inside loc List.mem_cons_self)
        depth.head.symm size.1 size.2.1 (fun i => (size.2.2 i).current) ready,?_⟩
      intro i
      apply ih i (o := o.2 i) (W := W.2 i) (r := r.2 i) (xs := rest)
      · simpa only [List.length_append,List.length_singleton] using depth.tail
      · exact fun loc hl => inside loc (List.mem_cons_of_mem _ hl)
      · exact order.2 i
      · exact size.2.2 i

variable {lanes : ℕ} (h : T*S.laneBits ≤ lanes) (X : State (S.degreeExponent 0) lanes)

local notation "sel" => B.execute f hf T h X
local notation "origins" => executeOrigins B f hf T h X
local notation "stages" => timeline S.steps T
local notation "lastRow" => Schedule.LevelCalendar.Calendar.total (Schedule.Online.calendar (BlockPlanner.Script.plan A)) T

/-- Recursion on the actual chosen compression execution, beginning just
after its four deterministic cursor initialization rows. -/
theorem execute (m : Memory w)
    (bounds : Schedule.Online.Run.ControlBounds (BlockPlanner.Script.plan A) cap (w := w))
    (smallBounds : Schedule.Online.Run.ControlBounds (BlockPlanner.Script.plan A) small (w := w))
    (passes : RunTree resident pub pitch lastRow cap small rate sel origins _
      (nativeReaders (B := B) (f := f) (hf := hf) h X) stages [])
    (ready : Boundary resident pub pitch lastRow (BlockPlanner.Script.initial A).length [] X m) :
    Nonempty (Result resident pub pitch lastRow cap small (T*(S.steps+1)*rate+4)
      sel origins _ (nativeReaders (B := B) (f := f) (hf := hf) h X) [] (some 0) m) := by
  rw [← timeline_length S.steps T]
  exact iterate bounds smallBounds sel origins _ _ [] _ _ m rfl stages (execute_follows_timeline B f hf T h X)
    (timeline_consecutive B T) passes ready

theorem execute_of_local (m : Memory w)
    (bounds : Schedule.Online.Run.ControlBounds (BlockPlanner.Script.plan A) cap (w := w))
    (smallBounds : Schedule.Online.Run.ControlBounds (BlockPlanner.Script.plan A) small (w := w))
    (build : LocatedRuns resident pub pitch lastRow cap small rate T P M)
    (size : PrefixLevelScale.Within P M sel)
    (ready : Boundary resident pub pitch lastRow (BlockPlanner.Script.initial A).length [] X m) :
    Nonempty (Result resident pub pitch lastRow cap small (T*(S.steps+1)*rate+4)
      sel origins _ (nativeReaders (B := B) (f := f) (hf := hf) h X) [] (some 0) m) := by
  apply execute h X m bounds smallBounds _ ready
  exact runTree_of_located build sel origins _ _ stages [] (timeline_numbered S.steps T)
    (fun _ hl => block_lt_of_mem hl) (execute_follows_timeline B f hf T h X) size

end CompressorRecords.ScheduledTrace

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_NativeGrid
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical descriptor passes for the formula graph at the sparse volume scale -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords CursorBounds DyadicBudget Filter
open scoped Classical Fin.CommRing
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

open ScheduledTrace DescriptorSpace PairSimulation.TraversalRows PairSimulation.LocalHistory PairSimulation.TraversalRoles
attribute [local irreducible] BlockProgram.script BlockProgram.layout BlockClock.small

/-- Above a single threshold the physical calendar executes all descriptor
passes of the formula graph from its initialized memory. Each complete
choice leads to its prescribed terminal state and stored parser records. -/
theorem descriptor_passes : ∀ᶠ s : ℕ in atTop,
    let n := scale B s
    let w := wordBits 1 n
    let X := source B s
    let P := X.positions
    let small := BlockClock.small B 1 n
    ∀ (f : B.Entry → R) (hf : B.IsSolution f),
      let u := stepSize B*s
      let pub : Fin 11 → BurstRAM.Word w := fun _ => 0
      let L := BlockProgram.layout B 0 P s
      let m := entryMemory B (3*u) u n s w
      let initial : TaggedLayer := ⟨leafLayer (siteOrder X),.cursor⟩
      let frame := Frame.data (k:=8) (BlockHeaderRun.header w L 0+6) m
      let resident := CompiledResident.resident B f hf 0 P s n initial frame
      let E := B.execute f hf s (lanes_fit B s) X
      let rate := nativePassRate (BlockProgram.script B) (descriptorRate B)*P
      Nonempty (Result resident pub (levelWords L) (directoryRows L) n small (s*(S.steps+1)*rate+4)
        E (executeOrigins B f hf s (lanes_fit B s) X) _
        (nativeReaders (B:=B) (f:=f) (hf:=hf) (lanes_fit B s) X) [] (some 0) m) := by
  let A := BlockProgram.allocationShape B
  let budget (n : ℕ) := n+A.fixedWords+(1+(S.steps+1)*n)*(A.levelFixed+n*A.siteWords)
  have cost : PolynomiallyBounded budget :=
    (PolynomiallyBounded.id.add (.const _)).add (((PolynomiallyBounded.const 1).add
      ((PolynomiallyBounded.const _).mul .id)).mul ((PolynomiallyBounded.const _).add
      (PolynomiallyBounded.id.mul (.const _))))
  have ev := (eventually_locatedRuns_at.{0,0} B 1 le_rfl).and
    ((BlockClock.eventually_room B 1 le_rfl 0).and (CursorRAM.eventual_word_room 1 le_rfl cost))
  obtain ⟨start,above⟩ := eventually_atTop.mp ev
  filter_upwards [eventually_ge_atTop (max 1 start)] with s late
  intro n w X P small f hf u pub L m initial frame resident E rate
  have hs : 1 ≤ s := (le_max_left ..).trans late
  obtain ⟨native,clocks,space⟩ := above n ((le_max_right ..).trans (late.trans (scale_ge B s)))
  have sized := source_positions B hs
  have room : endAddress L < 2^w := by
    apply (BlockProgram.allocation_end B _ _ _).trans_lt
    apply lt_of_le_of_lt _ space
    rw [endAddress_eq]
    change 0+A.fixedWords+(1+(S.steps+1)*s)*(A.levelFixed+P*A.siteWords) ≤ budget n
    dsimp only [budget]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.zero_le n) _) (Nat.mul_le_mul
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (scale_ge B s)) _)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ sized) _))
  have clk : small ≤ n := by simpa using clocks.1
  have hn : n < 2^w := lt_of_le_of_lt ((Nat.le_add_right n A.fixedWords).trans (Nat.le_add_right ..)) space
  have ready := entry_boundary B (g:=3*u) (r:=u) (n:=n) (blocks:=s) (w:=w) f hf room hn
  change Boundary resident pub (levelWords L) (directoryRows L) (BlockProgram.script B).initial.length [] X m at ready
  have run : LocatedRuns resident pub (levelWords L) (directoryRows L) n small rate s P n :=
    native P (cursor_positions B hs) f hf pub s n initial frame room clk (clocks.2 _ le_rfl)
  have rows := BlockProgram.directory_rows B 0 P s
  change directoryRows L = _ at rows
  rw [rows] at ready ⊢
  rw [rows] at run
  exact execute_of_local (lanes_fit B s) X m (clocks.2 _ clk) (clocks.2 _ le_rfl) run (within B f hf hs) ready


end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PhysicalPaths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Length of a complete descriptor history on a binary input tape -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords BurstRAM DyadicBudget Filter Algorithms.SubexponentialSAT
open scoped Classical
noncomputable section

private theorem choices_length {w : ℕ} (es : List (Event w)) : (choiceBits es).length ≤ es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [choiceBits] <;> omega

private theorem paths_length {w small : ℕ} (logs : List (Report w))
    (clock : ∀ r ∈ logs, r.events.length < small) :
    (pathCode (branchPaths logs)).length ≤ (2*small+2)*RAMBuckets.cost Report.probes logs+1 := by
  induction logs with
  | nil => simp [pathCode,branchPaths,RAMBuckets.cost]
  | cons r rs ih =>
    have tail := ih fun q h => clock q (List.mem_cons_of_mem _ h)
    have len := (choices_length r.events).trans (clock r List.mem_cons_self).le
    change (Encoding.encodeList id (choiceBits r.events :: branchPaths rs)).length ≤ _
    rw [Encoding.length_encodeList_cons,RAMBuckets.cost,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    change 2*(choiceBits r.events).length+2+(pathCode (branchPaths rs)).length ≤ _
    omega

/-- Source-level clock and total charged probes control the entire binary
input needed to replay the native history, independently of word addresses. -/
theorem core_path_length {w cap small : ℕ} {A : BlockPlanner.Script} {pub : Fin 11 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w}
    {st : Option (_root_.OAI.Computability.VPVNP.BurstRAM.Word w)} {m : Memory w}
    {s : BranchSegments.Segment (OnlineWorkspace.program A.plan pub) cap st m}
    (source : OnlineWorkspace.Core A pub s small) :
    (pathCode s.bits).length ≤ (2*small+2)*RAMBuckets.cost Report.probes source.logs+1 := by
  rw [← ((runSegment_iff ..).mp source.run).2.2]
  exact paths_length source.logs source.ticks

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (source_shape)

/-- Framing the native calls preserves the power saving of the sparse
grid. The constant per position is fixed before the volume is chosen. -/
theorem path_budget (rate : ℕ) :
    let b := 4*stepSize B
    ∀ᶠ N : ℕ in atTop,
      let s := index b N
      (2*BlockClock.small B 1 (scale B s)+2)*
        (s*(S.steps+1)*(rate*(source B s).positions)+4)+1 ≤ ⌊(N:ℝ)^(1-1/(2*b:ℝ))⌋₊ := by
  intro b
  let K := stepSize B
  have kp : 0 < K := step_pos B
  obtain ⟨C,clock⟩ := BlockClock.rate B 1
  let overhead (s : ℕ) := (2*(C*(16*(K*s)+1)^4)+2)*(s*(S.steps+1)*(rate*(8*(K*s)+4))+4)+1
  have u : PolynomiallyBounded (fun s => K*s) := (PolynomiallyBounded.const K).mul .id
  have left := (PolynomiallyBounded.const 2).mul ((PolynomiallyBounded.const C).mul
    ((((PolynomiallyBounded.const 16).mul u).add (.const 1)).pow 4))
  have right := (PolynomiallyBounded.id.mul (.const (S.steps+1))).mul
    ((PolynomiallyBounded.const rate).mul (((PolynomiallyBounded.const 8).mul u).add (.const 4)))
  have poly : PolynomiallyBounded overhead := (((left.add (.const 2)).mul (right.add (.const 4))).add (.const 1))
  obtain ⟨c,d,bound⟩ := poly.exists_global_bound
  filter_upwards [eventually_grid_saving (b:=b) (by dsimp [b]; have := step_pos B; omega) (c:ℝ)
    (by positivity) d] with N save
  let s := index b N
  let p := 2^(3*(K*s))
  have hp : 1 ≤ p := Nat.two_pow_pos _
  have cp := clock (scale B s)
  rw [scale,Nat.log2_two_pow] at cp
  have sized := (source_shape B s).1
  change (source B s).positions=(8*(K*s)+4)*p at sized
  have expo : p ≤ 2^((b-1)*s) := by
    apply Nat.pow_le_pow_right (by decide)
    rw [show 3*(K*s)=3*K*s by ring]
    exact Nat.mul_le_mul_right _ (by change 3*K ≤ 4*K-1; omega)
  apply Nat.le_floor
  refine le_trans ?_ save
  exact_mod_cast (calc
    (2*BlockClock.small B 1 (scale B s)+2)*(s*(S.steps+1)*(rate*(source B s).positions)+4)+1
      ≤ (2*(C*(16*(K*s)+1)^4)+2)*(s*(S.steps+1)*(rate*((8*(K*s)+4)*p))+4)+1 := by rw [sized]; gcongr; exact cp
    _ ≤ overhead s*p := by dsimp [overhead] <;> nlinarith [Nat.mul_le_mul_left (4*(2*(C*(16*(K*s)+1)^4)+2)+1) hp]
    _ ≤ (c*(s+1)^d)*2^((b-1)*s) := Nat.mul_le_mul (bound s) expo)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ReaderEnumeration
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Deterministic enumeration of the compressor's self-delimiting choices

Parse each fixed-length candidate once and accept only zero padding. This
gives a streaming sum even when valid codes have different lengths. The
canonical-padding check prevents repeated contributions to an exact count.
-/

namespace OAI.Computability.MultitapeWeakETH.ReaderEnumeration

open VPVNP.CompressorRecords Finset
variable {J R : Type} (parser : ChoiceReader J)

theorem decode_iff {bits : List Bool} {j : J} :
    decode parser bits = some j ↔ (parser.encode j).length ≤ bits.length ∧
      bits = padded parser bits.length j := by
  unfold decode
  cases h : parser.read bits with
  | none =>
    simp only [Option.bind_none,reduceCtorEq,false_iff,not_and]
    intro _ eq
    have parse := (parser.read_iff bits j _).mpr eq
    rw [h] at parse
    contradiction
  | some pair =>
    obtain ⟨i,tail⟩ := pair
    have eq := (parser.read_iff _ _ _).mp h
    have len := congrArg List.length eq
    rw [List.length_append] at len
    constructor
    · intro ok
      simp only [Option.bind_some] at ok
      split at ok
      · rename_i zeros
        obtain rfl := Option.some.inj ok
        refine ⟨by omega,?_⟩
        unfold padded
        rw [show bits.length-(parser.encode i).length = tail.length by omega]
        exact eq.trans (congrArg (parser.encode i ++ ·) zeros)
      · contradiction
    · rintro ⟨_,matchBits⟩
      have read := (parser.read_iff bits j _).mpr matchBits
      rw [h] at read
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
      simp

theorem treeSum_eq [AddCommMonoid R] (term : List Bool → R) (k : ℕ) (acc : List Bool) :
    treeSum term k acc = ∑ word : Fin k → Bool, term ((List.ofFn word) ++ acc) := by
  induction k generalizing acc with
  | zero => simp [treeSum]
  | succ k ih =>
    rw [treeSum,ih,ih]
    let e := Fin.snocEquiv (fun _ : Fin (k+1) => Bool)
    symm
    rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,add_comm]
    have snoc (x : Fin k → Bool) (b : Bool) : List.ofFn (e (b,x)) = List.ofFn x ++ [b] := by
      change List.ofFn (Fin.snoc x b) = _
      rw [List.ofFn_succ',List.concat_eq_append]
      simp
    simp only [snoc,List.append_assoc,List.cons_append,List.nil_append]

open scoped Classical in
theorem sum_decode [Fintype J] [AddCommMonoid R] (L : ℕ) (bound : ∀ j, (parser.encode j).length ≤ L)
    (term : J → R) :
    treeSum (fun bits => (decode parser bits).elim 0 term) L [] = ∑ j, term j := by
  let key (j : J) : Fin L → Bool := fun i =>
    (padded parser L j)[i.val]'(by simp [padded,bound j])
  have repr (j : J) : List.ofFn (key j) = padded parser L j := by
    apply List.ext_getElem <;> simp [key,padded,bound j]
  have exactly (w : Fin L → Bool) (j : J) : decode parser (List.ofFn w) = some j ↔ w = key j := by
    rw [decode_iff,List.length_ofFn, and_iff_right (bound j),← repr j]
    exact List.ofFn_injective.eq_iff
  rw [treeSum_eq]; simp only [List.append_nil]
  calc
    _ = ∑ w : Fin L → Bool, ∑ j, if w = key j then term j else 0 := by
      apply sum_congr rfl
      intro w _
      simp_rw [← exactly]
      cases h : decode parser (List.ofFn w) with
      | none => simp
      | some j =>
        simp only [Option.some.injEq,Option.elim_some]
        rw [sum_eq_single j]
        · simp
        · intro i _ ne; simp [Ne.symm ne]
        · simp
    _ = _ := by rw [sum_comm]; simp

end OAI.Computability.MultitapeWeakETH.ReaderEnumeration
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Replay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Deterministic replay of the outer sum from binary branch tapes -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords BurstRAM BranchSegments Algorithms.SubexponentialSAT
open scoped Classical
noncomputable section

variable {w : ℕ}
  {Q : Type}
  (P : BurstRAM.Program w Q)
  (fuel : ℕ)
  (st : Option (_root_.OAI.Computability.VPVNP.BurstRAM.Word w))
  (m : Memory w)

private theorem replay_eq (bits : List Bool) :
    replay P fuel st m bits = (ReaderEnumeration.decode (reader P fuel st m) bits).map (pathLogs P fuel st m) := by
  unfold replay ReaderEnumeration.decode reader
  cases rb : ProgramEncoding.readRecords bits with
  | none => simp [rb]
  | some pair =>
    obtain ⟨bs,rest⟩ := pair
    simp only [Option.bind_eq_bind, rb, Option.bind_some, Option.pure_def]
    cases run : runSegment P fuel st m bs with
    | none => simp [admit,run]
    | some logs =>
      by_cases halt : endState st logs=none
      · let path : Paths P fuel st m := ⟨bs,logs,run,halt,trivial⟩
        have hl : pathLogs P fuel st m path = logs :=
          Option.some.inj ((Classical.choose_spec path.property).1.symm.trans run)
        have ad := (admit_iff P fuel st m bs path).mpr rfl
        by_cases pad : rest=List.replicate rest.length false
        · simp only [ad,Option.bind_some,halt,ite_eq_left pad,ite_eq_right (not_not_intro pad),Option.map_some,hl,reduceIte]
        · simp only [ad,Option.bind_some,ite_eq_right pad,ite_eq_left pad,Option.map_none]
      · simp [admit,run,halt]

variable {R V : Type} [CommSemiring R] [AddCommMonoid V] {a g b n : ℕ} {X : State a g} {E : StateExecution R b n X}

/-- A fixed-length binary search visits every complete sequence of native reports
with its branch multiplicity. The callback may use the entire write history. -/
theorem report_sum (trace : ExecutionTrace P fuel E st m) [Fintype E.Choices]
    (L : ℕ) (cost : ∀ z, (pathCode (trace.cut.part z).bits).length ≤ L) (value : List (Report w) → V) :
    ReaderEnumeration.treeSum (fun bits => (replay P fuel st m bits).elim 0 value) L [] = ∑ z, value (trace.cut.part z).logs := by
  let e := trace.allEquiv (fun _ => True) (fun _ => trivial)
  let _ := Fintype.ofEquiv E.Choices e
  let read := reader P fuel st m
  let v (p : Paths P fuel st m) := value (pathLogs P fuel st m p)
  have term (bits : List Bool) :
      ((replay P fuel st m bits).elim 0 value) =
        (ReaderEnumeration.decode read bits).elim 0 v := by
    rw [replay_eq]
    cases ReaderEnumeration.decode read bits <;> rfl
  simp_rw [term]
  rw [ReaderEnumeration.sum_decode _ _ (fun p => by obtain ⟨z,rfl⟩ := e.surjective p; exact cost z),
    ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  have eq := (Classical.choose_spec (e z).property).1
  change runSegment P fuel st m (trace.cut.part z).bits = some (pathLogs P fuel st m (e z)) at eq
  rw [(trace.cut.part z).run] at eq
  exact congrArg (value) (Option.some.inj eq).symm

/-- Replaying and summing the padded binary candidates visits every
mathematical branch once, even when different branches end in the same
memory. The callback sees only the native post-memory. -/
theorem replay_sum (trace : ExecutionTrace P fuel E st m) [Fintype E.Choices]
    (L : ℕ) (cost : ∀ z, (pathCode (trace.cut.part z).bits).length ≤ L) (value : Memory w → V) :
    ReaderEnumeration.treeSum (fun bits => (replay P fuel st m bits).elim 0 fun logs =>
      value (after m (eventLog logs))) L [] = ∑ z, value (trace.cut.part z).memory :=
  report_sum P fuel st m trace L cost (fun logs => value (after m (eventLog logs)))

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_DescriptorReplay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded binary enumeration of the compiled sparse graph histories -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords CursorBounds DyadicBudget Filter
open ScheduledTrace DescriptorSpace PairSimulation.LocalHistory PairSimulation.TraversalRoles PairSimulation.TraversalRows
open FactorizedCompression
open scoped Classical Fin.CommRing
noncomputable section

variable {k R V : Type} [Field k] [CommRing R] [AddCommMonoid V] {S : BlockSchedule k} (B : S.Templates)

private theorem index_tends {b : ℕ} (hb : 0 < b) : Tendsto (index b) atTop atTop := by
  apply tendsto_atTop.2
  intro q
  filter_upwards [eventually_ge_atTop ((2^b)^q+1)] with N h
  exact ((Nat.lt_clog_iff_pow_lt (Nat.one_lt_two_pow hb.ne')).mpr (by omega : (2^b)^q < N)).le

attribute [local irreducible] BlockProgram.script BlockProgram.layout BlockClock.small

/-- A fixed RAM table and its explicitly initialized memory suffice at
all sufficiently large sparse volumes. Replaying all words up to the
common outer width gives exactly the sum over complete native histories. -/
theorem descriptor_replay_oai :
    let b := 4*stepSize B
    ∀ᶠ N : ℕ in atTop,
      let s := index b N
      let L := ⌊(N:ℝ)^(1-1/(2*b:ℝ))⌋₊
      let u := stepSize B*s
      let n := scale B s
      let w := wordBits 1 n
      let X := source B s
      let small := BlockClock.small B 1 n
      let pub : Fin 11 → BurstRAM.Word w := fun _ => 0
      let layout := BlockProgram.layout B 0 X.positions s
      let m := entryMemory B (3*u) u n s w
      let P := OnlineWorkspace.program (BlockProgram.script B).plan pub
      let initial : TaggedLayer := ⟨leafLayer (siteOrder X),.cursor⟩
      let frame := Frame.data (k:=8) (BlockHeaderRun.header w layout 0+6) m
      let rate := nativePassRate (BlockProgram.script B) (descriptorRate B)
      ∀ (f : B.Entry → R) (hf : B.IsSolution f),
        let E := B.execute f hf s (lanes_fit B s) X
        let _ : Fintype E.Choices := choiceFintype E
        let resident := CompiledResident.resident B f hf 0 X.positions s n initial frame
        ∃ H : Result resident pub (levelWords layout) (directoryRows layout) n small
          (s*(S.steps+1)*(rate*X.positions)+4) E (executeOrigins B f hf s (lanes_fit B s) X) _
          (nativeReaders (B:=B) (f:=f) (hf:=hf) (lanes_fit B s) X) [] (some 0) m,
          (∀ z, (pathCode (H.trace.cut.part z).bits).length ≤ L) ∧
          ∀ value : BurstRAM.Memory w → V,
            ReaderEnumeration.treeSum (fun bits => (replay P (n+24) (some 0) m bits).elim 0
              (fun rs => value (BurstRAM.after m (BurstRAM.eventLog rs)))) L [] =
              ∑ z, value (H.trace.cut.part z).memory := by
  intro b
  let rate := nativePassRate (BlockProgram.script B) (descriptorRate B)
  have grows := index_tends (b:=b) (by dsimp [b]; have := step_pos B; omega)
  filter_upwards [grows.eventually (descriptor_passes (R:=R) B),path_budget B rate] with N pass lengths
  intro s L u n w X small pub layout m P initial frame rate' f hf E inst resident
  obtain ⟨H⟩ := pass f hf
  have bound (z : E.Choices) : (pathCode (H.trace.cut.part z).bits).length ≤ L :=
    (core_path_length (H.source z)).trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ (H.cost z)) _).trans lengths)
  exact ⟨H,bound,fun value => replay_sum P _ _ m H.trace L bound value⟩

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.NativeGrid.descriptor_replay_oai := @OAI.Computability.MultitapeWeakETH.NativeGrid.descriptor_replay_oai
