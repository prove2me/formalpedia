-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.build
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:19:15.975289+00:00
-- url     : https://prove2.me/submissions/3d6e4258-07a0-421f-ab1a-12e97646c3bd

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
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
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_b3.hex_e4.Def_OAIQ684E035
import Definitions.hex_a1.hex_c9.Def_OAIQ684E016
import Theorems.hex_14.hex_85.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkRAM_visit_native
import Theorems.hex_2a.hex_24.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkRankArena_build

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
-- module Solutions.OAIQ684.VPVNP_SlotGreedyScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_symm_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.tagTests_length _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The indexed greedy scans for Appendix C

An indexed base admits deterministic choices of all colors and offsets.
Each scan visits the base in increasing index order. It stores one label
per vertex and selects the first index outside the bounded list of
forbidden values at that vertex. The two scans provide the first local
record construction in Appendix E of *VP and VNP differ over every field*.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {V : Type*} {d : ℕ}

namespace SlotGraph

variable (G : SlotGraph V d) {N : ℕ}

private theorem firstMissing_earlier {I : Type*} [Fintype I] {J : ℕ}
    (f : I → Fin J) (hcard : Fintype.card I < J) (k : Fin J)
    (hk : k < (firstMissing f hcard).1) : ∃ i, f i = k := by
  by_contra! h
  have hm : k ∈ Finset.univ \ Finset.univ.image f := by simp [h]
  exact hk.not_ge (Finset.min'_le _ _ hm)

private theorem scan_eq_fold {A : Type*} [DecidableEq V] (order : V ≃ Fin N)
    (init : A) (select : V → (V → A) → A) :
    scan order init select = (List.finRange N).foldl (orderedUpdate order select) (fun _ ↦ init) := by
  have fold (ids : List (Fin N)) (labels : Vector A N) :
      lookup order (ids.foldl (visit order select) labels) =
        ids.foldl (orderedUpdate order select) (lookup order labels) := by
    induction ids generalizing labels with
    | nil => rfl
    | cons i ids ih => simp only [List.foldl_cons, ih, lookup_visit]
  rw [scan, fold]
  congr 1
  funext x
  simp [lookup]

theorem chooseColor_spec (x : V) (f : V → Fin (2 * d + 1)) :
    (∀ t, G.chooseColor x f ≠ G.colorForbidden x f t) ∧
    (∀ k < G.chooseColor x f, ∃ t, G.colorForbidden x f t = k) :=
  ⟨(firstMissing (G.colorForbidden x f) (by simp)).2,
    firstMissing_earlier (G.colorForbidden x f) (by simp)⟩

theorem orderedColor_fold [DecidableEq V] (order : V ≃ Fin N) :
    G.orderedColor order = (List.finRange N).foldl (orderedUpdate order G.chooseColor) (fun _ ↦ 0) :=
  scan_eq_fold order 0 G.chooseColor

variable {Tag : Type*} [AddCommGroup Tag] {J : ℕ}

theorem chooseTag_spec (index : Tag ≃ Fin J) (τ : V × Fin d → Tag)
    (hcard : 2 * d * ((d + 1) + (d + 1) ^ 2) < J) (x : V) (f : V → Tag) :
    (∀ t, index (G.chooseTag index τ hcard x f) ≠ index (G.tagForbidden τ x f t)) ∧
    (∀ k < index (G.chooseTag index τ hcard x f), ∃ t, index (G.tagForbidden τ x f t) = k) := by
  unfold chooseTag
  rw [Equiv.apply_symm_apply]
  exact ⟨(firstMissing (index ∘ G.tagForbidden τ x f)
    (by simpa [TagTests, pow_two] using hcard)).2,
    firstMissing_earlier (index ∘ G.tagForbidden τ x f) _⟩

theorem orderedTagOffsets_fold [DecidableEq V] (order : V ≃ Fin N) (index : Tag ≃ Fin J)
    (τ : V × Fin d → Tag) (hcard : 2 * d * ((d + 1) + (d + 1) ^ 2) < J) :
    G.orderedTagOffsets order index τ hcard =
      (List.finRange N).foldl (orderedUpdate order (G.chooseTag index τ hcard)) (fun _ ↦ 0) :=
  scan_eq_fold order 0 (G.chooseTag index τ hcard)

end SlotGraph

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrink
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_motif _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.Slots.incidentBaseEquiv_val _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numeric addresses in the shrinking placement pass

An old position is scanned in base, color-mask, slot-label, tag, residual-lane order.
The four directory reads are the base color, base offset, base slot mate, and its
displacement. The low tag and lane fields are kept together when the offset and the
base displacement are applied. This computes both possible layout owners even when
the two endpoints are thin.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Shrink

open Compression

private theorem join_div (g x : ℕ) {y : ℕ} (hy : y < 2 ^ g) : join g x y / 2 ^ g = x := by
  rw [join, Nat.mul_comm x, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hy, Nat.add_zero]

private theorem join_mod (g x : ℕ) {y : ℕ} (hy : y < 2 ^ g) : join g x y % 2 ^ g = y :=
  Nat.mul_add_mod_of_lt hy

private theorem join_lt {g j x y : ℕ} (hx : x < 2^j) (hy : y < 2^g) :
    join g x y < 2 ^ (j+g) := by
  rw [join, pow_add]
  calc
    x * 2^g + y < x * 2^g + 2^g := by omega
    _ = (x+1)*2^g := by ring
    _ ≤ 2^j*2^g := Nat.mul_le_mul_right _ hx

theorem join_xor (g x t : ℕ) {y l : ℕ} (hy : y < 2^g) (hl : l < 2^g) :
    join g x y ^^^ join g t l = join g (x ^^^ t) (y ^^^ l) := by
  rw [← Nat.mod_add_div (join g x y ^^^ join g t l) (2^g)]
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, join_mod g x hy, join_mod g t hl,
    join_div g x hy, join_div g t hl, join]
  ac_rfl

/-- The color bit selected by the indexed greedy coloring, in big-endian lane order. -/
theorem bitWord_test {c : ℕ} (u : BitWord c) (j : Fin c) :
    (bitWordFinEquiv c u).val.testBit (c-1-j.val) = decide (u j = 1) := by
  induction c with
  | zero => exact j.elim0
  | succ n ih =>
    rw [bitWordFinEquiv_val, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (bitWordFinEquiv n (Fin.tail u)).isLt]
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, lt_self_iff_false, ite_false, if_false, Nat.sub_self]
      generalize u 0 = b
      decide +revert
    | succ j =>
      have h : n - (j.val+1) < n := by have := j.isLt; omega
      rw [Fin.val_succ, Nat.add_sub_cancel, ite_eq_left h, show n-(j.val+1)=n-1-j.val by omega, ih]
      rfl

theorem decode_join (a c l b u h low : ℕ) (hu : u < 2^c) (hh : h < 2^a) (hl : low < 2^l) :
    decode a c l (join l (join a (join c b u) h) low) = ⟨b,u,h,low⟩ := by
  simp [decode, join_div _ _ hu, join_div _ _ hh, join_div _ _ hl,
    join_mod _ _ hu, join_mod _ _ hh, join_mod _ _ hl]

variable {V : Type} {n a g : ℕ}

theorem decode_oldNumber (order : V ≃ Fin n) (x : Old V a g) :
    decode a (colors a) (J a+g) (oldNumber order x) =
      ⟨(order x.1.1).val, (bitWordFinEquiv (colors a) x.2.1).val,
       (bitWordFinEquiv a x.2.2).val, lowNumber x.1.2⟩ :=
  decode_join _ _ _ _ _ _ _ (Fin.isLt _) (Fin.isLt _) (join_lt (Fin.isLt _) (Fin.isLt _))

private theorem lowNumber_add (u v : BitWord (J a) × BitWord g) :
    lowNumber (u+v) = lowNumber u ^^^ lowNumber v := by
  unfold lowNumber
  rw [join_xor _ _ _ (Fin.isLt _) (Fin.isLt _)]
  simp only [Prod.fst_add, Prod.snd_add, bitWordFinEquiv_add_val]

private theorem lowNumber_offset (u : BitWord (J a) × BitWord g) (s : BitWord (J a)) :
    lowNumber (u.1+s,u.2) = lowNumber u ^^^ ((bitWordFinEquiv (J a) s).val * 2^g) := by
  have hz : (bitWordFinEquiv g (0 : BitWord g)).val = 0 := by
    simpa using bitWordFinEquiv_add_val (0 : BitWord g) 0
  have h := lowNumber_add u (s,0)
  simpa [lowNumber, join, hz] using h

/-- Correctness for every old site, including the color and tie conventions of Appendix C. -/
theorem row_exact (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g)))
    (order : V ≃ Fin n) {color offset mate displacement : ℕ → ℕ}
    (d : Directory G order color offset mate displacement) (layout : Bool) (x : Old V a g) :
    let P := orderedDyadicPacking G order
    let e := P.assignedBundle x
    row a (colors a) (J a) g layout color offset mate displacement (oldNumber order x) =
      ⟨packedNumber order x.1, packedNumber order e.1, packedNumber order (P.siteGraph.target e).1,
       join a (packedNumber order e.1) e.2.val, decide (P.thick x), packedNumber order (P.placement layout x)⟩ := by
  let P := orderedDyadicPacking G order
  let h := bitWordFinEquiv a x.2.2
  let v := x.1.1
  let e := P.assignedBundle x
  have htag : lowNumber e.1.2 = lowNumber x.1.2 ^^^ (offset (order v).val * 2^g) := by
    rw [d.offset_at]
    exact lowNumber_offset x.1.2 (P.offset v)
  have hs := packingFields_number (G.displacement (v,h))
  have hsmod : displacement (join a (order v).val h.val) % 2^(J a+g) =
      lowNumber (P.siteShift (v,h)) := by
    have hlow : lowNumber ((packingFields a g) (G.displacement (v,h))).2.2 < 2^(J a+g) :=
      join_lt (Fin.isLt _) (Fin.isLt _)
    rw [d.shift_at, hs, join_mod _ _ hlow]
    rfl
  have hb : mate (join a (order v).val h.val) / 2^a = (order (G.base.target (v,h)).1).val := by
    rw [d.mate_at, join_div _ _ (Fin.isLt _)]
  have ht : (bitWordFinEquiv (colors a) x.2.1).val.testBit (colors a-1-color (order v).val) =
      decide (P.thick x) := by rw [d.color_at]; exact bitWord_test _ _
  have hA : packedNumber order e.1 = join (J a+g) (order v).val
      (lowNumber x.1.2 ^^^ (offset (order v).val * 2^g)) := by rw [← htag]; rfl
  have hB : packedNumber order (P.siteGraph.target e).1 =
      join (J a+g) (order (G.base.target (v,h)).1).val (lowNumber e.1.2 ^^^ lowNumber (P.siteShift (v,h))) := by
    rw [← lowNumber_add]
    rfl
  let sa := join (J a+g) (order v).val (lowNumber x.1.2 ^^^ (offset (order v).val * 2^g))
  let sb := join (J a+g) (mate (join a (order v).val h.val) / 2^a)
    ((lowNumber x.1.2 ^^^ (offset (order v).val * 2^g)) ^^^
      (displacement (join a (order v).val h.val) % 2^(J a+g)))
  have eqB : sb = packedNumber order (P.siteGraph.target e).1 := by
    dsimp only [sb]; rw [hb, hsmod, ← htag, ← hB]
  unfold row
  rw [decode_oldNumber]
  change Row.mk (packedNumber order x.1) sa sb (join a sa h.val) _
      (if _ then packedNumber order x.1 else if layout then sb else sa) =
    Row.mk _ (packedNumber order e.1) (packedNumber order (P.siteGraph.target e).1)
      (join a (packedNumber order e.1) h.val) (decide (P.thick x)) (packedNumber order (P.placement layout x))
  rw [ht, eqB, show sa = packedNumber order e.1 from hA.symm]
  by_cases hx : P.thick x <;> cases layout <;> simp [PackingData.placement, hx, e]


end CompressorRecords.Shrink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleKeyTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Materializing keys for every thick-wire and motif bundle

The preimage table has two consecutive sets of bundle rows. Each set has
a fixed number of live entries per row. The key table uses the same stride
as the ID table, so the rank scan reads its row and offset directly.
Successive runs of the three-probe worker share their external memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleKeys

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression

variable {w : ℕ}

/-- In each bundle, the thick-wire row and the motif row account for every
color-mask and slot-label combination exactly once. -/
theorem bundle_row_lengths_add {d c : ℕ} (hc : 2 ≤ c) :
    2 ^ c * d / 4 + PackingData.pieceCount d c = 2 ^ c * d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h : 2 ^ (2 + k) * d = 4 * (2 ^ k * d) := by rw [pow_add]; ring
  simp only [PackingData.pieceCount, h]
  omega

end CompressorRecords.BundleKeys

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native computation of shrinking placement rows

Scan old positions in their original order. Four reads recover the greedy color and
offset and the selected outgoing base slot's mate and shift. The resulting four
columns give the layout owner, the thickness bit, the assigned bundle's outgoing
index, and its target site. The bundle's source site is the quotient of its index by
the degree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem visit_work (p : Fin 14 → Word w) (m : Memory w) (i : Word w) :
    (events p m i).length = 64 ∧ countProbes (events p m i) = 8 := ⟨rfl,rfl⟩

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleRankLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Array layout for gathering keys and ranking every original arc

The rank pass shares the append pass's owner, stride, and count parameters.
It reads the classifier's key column and the new rectangular key rows. Static
interval bounds verify its memory frame even for probes in the padding at the
end of a short thick row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather

open BurstRAM Compression.PackingData PortRankRAM

variable {w A n d c : ℕ}

variable (p : Fin 6 → Word w) (keys out widths dest : Word w)

theorem separated.outside {a m b n i : ℕ} (h : separated a m b n) (hi : i < m) :
    a+i < b ∨ b+n ≤ a+i := by unfold separated at h; omega

end CompressorRecords.BundleGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleWidthScatter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

private theorem filled_step {p : Fin 5 → Word w} {initial m : Memory w} {k A : ℕ}
    {payload : Word w → Word w → Word w} (reg : Regions p initial A)
    (prior : Filled p initial m k payload) (hk : k < A) :
    Filled p initial (writeMemory m (outAddress p m (word k))
      (payload (word k) (width p m (word k)))) (k+1) payload := by
  have read (t : Fin 3) : m (source p t (word k)).val = initial (source p t (word k)).val :=
    prior.frame _ (fun j hj ↦ reg.apart t k hk j (hj.trans hk))
  have ha : outAddress p m (word k) = outAddress p initial (word k) := by simp only [outAddress, read]
  have hw : width p m (word k) = width p initial (word k) := read 2
  rw [ha,hw]
  constructor
  · intro j hj
    by_cases he : j = k
    · simp [he,writeMemory]
    · have hne : (outAddress p initial (word j)).val ≠ (outAddress p initial (word k)).val :=
        fun h ↦ he (reg.unique j (by omega) k hk (Fin.ext h))
      simpa only [writeMemory, ite_eq_right hne] using prior.readback j (by omega)
  · intro a outside
    rw [writeMemory, ite_eq_right (outside k (by omega))]
    exact prior.frame _ (fun j hj ↦ outside j (by omega))

/-- Scatter a word computed from the port index and the third input column.
All workers using this layout share the same address, frame and cost proof. -/
theorem scatter_values {C : Type*} (program : Program w C) (fuel ticks : ℕ)
    (p : Fin 5 → Word w) (initial : Memory w) (A : ℕ) (reg : Regions p initial A)
    (payload : Word w → Word w → Word w)
    (worker : ∀ (mem : Memory w) (i : Word w), ∃ es,
      execute program fuel (program.start i) mem [] = some ⟨es,some (i+1)⟩ ∧
      after mem es = writeMemory mem (outAddress p mem i) (payload i (width p mem i)) ∧
      es.length = ticks ∧ countProbes es = 4) :
    ∃ rs, runSegment program fuel (some 0) initial (List.replicate A []) = some rs ∧
      endState (some 0) rs = some (word A) ∧ Filled p initial (after initial (eventLog rs)) A payload ∧
      rs.length = A ∧ (∀ r ∈ rs, r.events.length = ticks ∧ r.probes = 4) ∧ RAMBuckets.cost Report.probes rs = 5*A := by
  have aux (n k : ℕ) (m : Memory w) (prior : Filled p initial m k payload) (hk : k+n ≤ A) :
      ∃ rs, runSegment program fuel (some (word k)) m (List.replicate n []) = some rs ∧
        endState (some (word k)) rs = some (word (k+n)) ∧ Filled p initial (after m (eventLog rs)) (k+n) payload ∧
        rs.length = n ∧ (∀ r ∈ rs, r.events.length = ticks ∧ r.probes = 4) ∧ RAMBuckets.cost Report.probes rs = 5*n := by
    induction n generalizing k m with
    | zero => exact ⟨[],rfl,rfl,prior,rfl,by simp,rfl⟩
    | succ n ih =>
      obtain ⟨es,he,hm,hl,hp⟩ := worker m (word k)
      let r : Report w := ⟨es,some (word k+1)⟩
      have hn : word (w := w) k+1 = word (k+1) := by
        apply Fin.ext
        simp [word, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
      have eqn : (k+1)+n = k+(n+1) := by omega
      have next : Filled p initial (after m es) (k+1) payload := hm ▸ filled_step reg prior (by omega)
      obtain ⟨rs,hr,hs,hf,hlen,hw,hc⟩ := ih (k+1) (after m es) next (by omega)
      refine ⟨r::rs, ?_, ?_, ?_, by simp [hlen], ?_, ?_⟩
      · rw [List.replicate_succ, runSegment, he, hn]
        simpa only [r, hn, Option.map_some] using congrArg (Option.map (r :: ·)) hr
      · change endState (some (word k+1)) rs = _
        rw [hn,hs,eqn]
      · change Filled p initial ((es ++ eventLog rs).foldl BurstRAM.update m) _ payload
        rw [List.foldl_append, ← eqn]; exact hf
      · intro s h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨hl,hp⟩
        · exact hw s h
      · rw [RAMBuckets.cost, show r.probes = 4 from hp, hc, Nat.mul_succ]; omega
  simpa only [word, Fin.ofNat_zero, Nat.zero_add] using aux A 0 initial ⟨by simp, fun _ _ ↦ rfl⟩ (by omega)

/-- Complete native scatter, with a frame also covering holes inside the rectangle. -/
theorem run (p : Fin 5 → Word w) (initial : Memory w) (A : ℕ) (reg : Regions p initial A) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 19 (some 0) initial (List.replicate A []) = some rs ∧
      endState (some 0) rs = some (word A) ∧ Filled p initial (after initial (eventLog rs)) A ∧
      rs.length = A ∧ (∀ r ∈ rs, r.events.length = 18 ∧ r.probes = 4) ∧ RAMBuckets.cost Report.probes rs = 5*A := by
  apply scatter_values _ _ _ p initial A reg (fun _ x ↦ x)
  exact fun m i ↦ ⟨events p m i,native p m i,rfl,rfl,rfl⟩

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

omit [AddCommGroup Tag] [AddCommGroup L] in
theorem rowBase_val {p : Fin 5 → Word w} (layout : Layout p A n d c)
    (b : Bucket V Tag L d) :
    (rowBase p site b).val = (p 4).val + (bucketIndex site b).val*(p 3).val := by
  have he := Nat.mul_le_mul_right (p 3).val (bucketIndex site b).isLt
  rw [Nat.succ_mul] at he
  have hf := layout.rectangle
  rw [rowBase, Fin.val_add, Fin.val_mul, Fin.val_ofNat, Nat.mod_eq_of_lt ((bucketIndex site b).isLt.trans_le
    layout.bucketsFit), Nat.add_mod_mod]
  apply Nat.mod_eq_of_lt
  by_cases hz : (p 3).val = 0
  · simp [hz]
  · omega

/-- Scattering directly from the absolute-port rank and width columns yields
the sorted concatenation at both bundle ends and the CD piece widths in their
own order. The scan consumes exactly five calls-plus-probes units per old port. -/
theorem graph_run (p : Fin 5 → Word w) (initial : Memory w) (old : Arc V H Tag L d c → ℕ)
    (layout : Layout p A n d c) (h : RankedInput P cd dd arcs site p initial old) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 19 (some 0) initial (List.replicate A []) = some rs ∧
      endState (some 0) rs = some (word A) ∧ Filled p initial (after initial (eventLog rs)) A ∧
      rs.length = A ∧ (∀ r ∈ rs, r.events.length = 18 ∧ r.probes = 4) ∧ RAMBuckets.cost Report.probes rs = 5*A ∧
      (∀ b i, (after initial (eventLog rs) ((rowBase p site (.inl b)).val+i.val)).val =
        old ((dd b).symm i).1.1) ∧
      (∀ b i, (after initial (eventLog rs) ((rowBase p site (.inr b)).val+i.val)).val =
        old ((cd b).symm i).1.1) := by
  obtain ⟨rs,hr,hc,hf,hl,hw,cost⟩ := run p initial A (regions_of_layout P cd dd arcs site layout h)
  have atArc (a : Arc V H Tag L d c) :
      (after initial (eventLog rs) ((rowBase p site (bucketOf P a)).val + rankOf P cd dd a)).val = old a := by
    have he := output_eq P cd dd arcs site layout h a
    rw [rowBase_val site layout]
    rw [show (p 4).val + (bucketIndex site (bucketOf P a)).val*(p 3).val + rankOf P cd dd a =
        (outAddress p initial (arcWord arcs a)).val by rw [he]; exact Nat.add_assoc ..]
    rw [hf.readback (arcs a).val (arcs a).isLt]
    exact h.widths a
  refine ⟨rs,hr,hc,hf,hl,hw,cost,?_,?_⟩
  · intro b i
    let x := (dd b).symm i
    have he := atArc x.1.1
    rw [bucketOf_thick P x.1, x.2, rank_thick P cd dd x] at he
    simpa only [x, Equiv.apply_symm_apply] using he
  · intro b i
    let x := (cd b).symm i
    have he := atArc x.1.1
    rw [bucketOf_motif P x.1, x.2, rank_motif P cd dd x] at he
    simpa only [x, Equiv.apply_symm_apply] using he

end CompressorRecords.BundleWidthScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

theorem climb_to_missing {xs : List ℕ} {target : ℕ} (absent : target ∉ xs)
    (earlier : ∀ i < target, i ∈ xs) (steps start : ℕ) (hs : start ≤ target)
    (enough : target ≤ start + steps) : climb xs steps start = target := by
  induction steps generalizing start with
  | zero => simp [climb]; omega
  | succ steps ih =>
    by_cases he : start = target
    · subst start; simp [climb, absent, ih target le_rfl (by omega)]
    · have hl : start < target := by omega
      simp [climb, earlier _ hl, ih (start + 1) (by omega) (by omega)]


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

/-- Native execution from freshly reset private memory and registers. The candidate
returned in the persistent state is the least omitted nonnegative index. -/
theorem choose_native (m : Memory w) (base : Word w) (arity n target : ℕ)
    (hfit : n < 2 ^ w) (absent : target ∉ (readRows m arity n base).map Fin.val)
    (earlier : ∀ i < target, i ∈ (readRows m arity n base).map Fin.val) :
    let code := chooseFromState arity n
    let M := (template code 2).instantiate w Fin.elim0
    ∃ es, execute M.program (1 + code.length) (M.program.start base) m [] =
        some ⟨es, some (Fin.ofNat _ target)⟩ ∧
      es.length = 3 + ((4 * arity + 4) * n + 4) * n ∧ countProbes es = 2 * arity * n * n := by
  dsimp only
  let rs : Regs w 8 := Function.update (fun _ => 0) 0 base
  have hbase : rs 0 = base := by simp [rs]
  have hn : target ≤ n := by
    have hsub : List.range target ⊆ (readRows m arity n base).map Fin.val := by
      intro i hi; exact earlier _ (List.mem_range.mp hi)
    simpa using List.nodup_range.length_le_of_subset hsub
  obtain ⟨es, out, he, hl, hp, hv⟩ := choose_trace base m arity n rs hfit
  rw [hbase, climb_to_missing absent earlier n 0 (Nat.zero_le _) (by omega)] at hv
  have result : out 2 = Fin.ofNat _ target :=
    Fin.ext (hv.trans (Nat.mod_eq_of_lt (hn.trans_lt hfit)).symm)
  have init : trace Fin.elim0 base [.stateWord 0] (fun _ : Fin 8 => 0) m =
      some ([.tick], rs, m) := rfl
  refine ⟨.tick :: es, ?_, by simp [hl]; omega, hp⟩
  let M := (template (chooseFromState arity n) 2).instantiate w Fin.elim0
  change execute M.program (1 + (chooseFromState arity n).length)
    ⟨M.entry, base, fun _ => 0, fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace, chooseFromState, trace_append, init]
  simp [he, result]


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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedySlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.assigned_atBundle _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descriptor rows for the greedy vertex scan

Each record lists addresses of the fields needed for its comparisons.
The pointer-row invariant is independent of the current partial assignment.
Reading through those pointers in the native template recovers the forbidden
indices of the mathematical scan, including at as-yet unassigned neighbors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.SlotGraph

variable {w : ℕ}

theorem stores_append (m : Memory w) (base : Word w) (xs ys : List (Word w)) :
    Stores m base (xs ++ ys) ↔ Stores m base xs ∧ Stores m (advance base xs.length) ys := by
  induction xs generalizing base with
  | nil => simp [Stores, advance]
  | cons x xs ih => simp [Stores, advance, ih, and_assoc]

theorem readExpression_stored {m : Memory w} {base : Word w} {xs : List (Word w)}
    (hs : Stores m base xs) (acc : Word w) :
    readExpression m xs.length base acc = (advance base xs.length, rowValue m xs acc) := by
  induction xs generalizing base acc with
  | nil => rfl
  | cons x xs ih => simp [readExpression, advance, rowValue, hs.1, ih hs.2]

theorem readRows_stored (m : Memory w) (arity : ℕ) (base : Word w)
    (rows : List (List (Word w))) (size : ∀ row ∈ rows, row.length = arity)
    (hs : Stores m base rows.flatten) :
    readRows m arity rows.length base = rows.map (fun row => rowValue m row 0) := by
  induction rows generalizing base with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨hrow, hrest⟩ := (stores_append m base row rows.flatten).mp hs
    have hlen := size row List.mem_cons_self
    simp only [List.length_cons, readRows, ← hlen, readExpression_stored hrow, List.map_cons]
    congr 1
    simpa only [← hlen] using ih _ (fun r hr => size r (List.mem_cons_of_mem _ hr)) hrest

private theorem indexed_returns {T : Type*} {J : ℕ} (tests : List T) (covers : ∀ t, t ∈ tests)
    (forbid : T → Fin J) (chosen : Fin J) (absent : ∀ t, chosen ≠ forbid t)
    (early : ∀ k < chosen, ∃ t, forbid t = k)
    (m : Memory w) (base : Word w) (arity : ℕ) (ptrs : T → List (Word w))
    (hlen : ∀ t, (ptrs t).length = arity) (hs : Stores m base (tests.map ptrs).flatten)
    (hvalue : ∀ t, (rowValue m (ptrs t) 0).val = (forbid t).val)
    (hfit : tests.length < 2 ^ w) :
    Returns m base arity tests.length chosen.val := by
  have hread := readRows_stored m arity base (tests.map ptrs)
    (by intro row hr; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr; exact hlen _) hs
  simp only [List.length_map] at hread
  have hm (i : ℕ) : i ∈ (readRows m arity tests.length base).map Fin.val ↔
      ∃ t, (forbid t).val = i := by
    rw [hread]
    simp only [List.map_map, List.mem_map, Function.comp_apply, hvalue, covers, true_and]
  apply choose_native m base arity tests.length chosen.val hfit
  · intro h
    obtain ⟨t, he⟩ := (hm _).mp h
    exact absent t (Fin.ext he.symm)
  · intro i hi
    obtain ⟨t, ht⟩ := early (⟨i, hi.trans chosen.isLt⟩ : Fin J) hi
    exact (hm _).mpr ⟨t, congrArg Fin.val ht⟩

variable {V : Type*} {d : ℕ}

theorem incidences_cover (t : Bool × Fin d) : t ∈ incidences d := by
  obtain ⟨b, i⟩ := t; cases b <;> simp [incidences]

theorem color_returns (G : SlotGraph V d) (x : V) (f : V → Fin (2 * d + 1))
    (m : Memory w) (base : Word w) (address : V → Word w)
    (labels : ∀ y, (m (address y).val).val = (f y).val)
    (stored : Stores m base (colorRows G x address).flatten) (hfit : 2 * d < 2 ^ w) :
    Returns m base 1 (2 * d) (G.chooseColor x f).val := by
  obtain ⟨habs, hearly⟩ := G.chooseColor_spec x f
  have hval (t : Bool × Fin d) :
      (rowValue m [address (neighbor G x t)] 0).val = (G.colorForbidden x f t).val := by
    have h (v : Word w) : BinaryOp.bitXor.eval 0 v = v := by
      apply Fin.ext
      simp [BinaryOp.eval]
    obtain ⟨b, i⟩ := t
    cases b <;> simp [rowValue, h, labels, neighbor, colorForbidden]
  simpa using indexed_returns (incidences d) incidences_cover (G.colorForbidden x f)
    (G.chooseColor x f) habs hearly m base 1 (fun t => [address (neighbor G x t)])
    (fun _ => rfl) stored hval (by simpa using hfit)

private theorem increments_cover (a : Option (Fin d)) : a ∈ increments d := by
  cases a <;> simp [increments]

theorem tagTests_cover (t : TagTests d) : t ∈ tagTests d := by
  obtain ⟨p, a | ⟨a, b⟩⟩ := t <;>
    simp [tagTests, List.mem_product, incidences_cover, increments_cover]


variable {j : ℕ}

theorem tagPointers_value (G : SlotGraph V d) (A : TagAddresses V d w)
    (hw : j ≤ w) (m : Memory w) (τ : V × Fin d → BitWord j) (f : V → BitWord j)
    (rep : A.Represents hw m τ f) (x : V) (t : TagTests d) :
    rowValue m (tagPointers G A x t) 0 = tagWord hw (G.tagForbidden τ x f t) := by
  have inc (y : V) (a : Option (Fin d)) :
      m (A.increment y a).val = tagWord hw (tagIncrement τ y a) := by
    cases a with
    | none => simpa [TagAddresses.increment, tagIncrement] using rep.zero
    | some i => exact rep.displacement (y, i)
  have zx (u : Word w) : BinaryOp.bitXor.eval 0 u = u := by apply Fin.ext; simp [BinaryOp.eval]
  have xz (u : Word w) : BinaryOp.bitXor.eval u 0 = u := by apply Fin.ext; simp [BinaryOp.eval]
  have neg (u : BitWord j) : -u = u := funext fun i => CharTwo.neg_eq (u i)
  obtain ⟨⟨b, i⟩, a | ⟨a, c⟩⟩ := t
  all_goals cases b
  all_goals simp only [rowValue, tagPointers, List.foldl_cons, List.foldl_nil, zx, tagForbidden,
    rep.displacement, inc, rep.zero, xz, rep.label, tagWord_xor, sub_eq_add_neg, neg]

/-- For a partially filled offset table the native output is exactly the
index used by the next visit in `orderedTagOffsets`. -/
theorem tag_returns (G : SlotGraph V d) (x : V) (τ : V × Fin d → BitWord j) (f : V → BitWord j)
    (hcard : 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ j) (hw : j ≤ w)
    (m : Memory w) (base : Word w) (A : TagAddresses V d w) (rep : A.Represents hw m τ f)
    (stored : Stores m base ((tagTests d).map (tagPointers G A x)).flatten) :
    Returns m base 4 (2 * d * ((d + 1) + (d + 1) ^ 2))
      (bitWordFinEquiv j (G.chooseTag (bitWordFinEquiv j) τ hcard x f)).val := by
  obtain ⟨habs, hearly⟩ := G.chooseTag_spec (bitWordFinEquiv j) τ hcard x f
  have size (t : TagTests d) : (tagPointers G A x t).length = 4 := by
    obtain ⟨⟨b, i⟩, a | ⟨a, c⟩⟩ := t <;> cases b <;> rfl
  simpa using indexed_returns (tagTests d) tagTests_cover
    (fun t => bitWordFinEquiv j (G.tagForbidden τ x f t))
    (bitWordFinEquiv j (G.chooseTag (bitWordFinEquiv j) τ hcard x f)) habs hearly m base 4
    (tagPointers G A x) size stored
    (fun t => congrArg Fin.val (tagPointers_value G A hw m τ f rep x t))
    (by simpa using hcard.trans_le (Nat.pow_le_pow_right (by decide) hw))


theorem Returns.visit {m : Memory w} {base : Word w} {arity n result : ℕ}
    (hr : Returns m (base + 1 + 1) arity n result) (hfit : n < 2 ^ w) :
    Visit m base arity n (Fin.ofNat _ result) := by
  let rows := base + 1 + 1
  obtain ⟨events, he, _, _⟩ := hr
  let M := (template (chooseFromState arity n) 2).instantiate w Fin.elim0
  change execute M.program (1 + (chooseFromState arity n).length)
    ⟨M.entry, rows, fun _ => 0, fun _ => 0⟩ m [] = _ at he
  let rs : Regs w 8 := Function.update (fun _ => 0) 0 rows
  obtain ⟨es, c, hc, _, _, hv⟩ := choose_trace rows m arity n rs hfit
  have hi : trace Fin.elim0 rows [.stateWord 0] (fun _ : Fin 8 => 0) m =
      some ([.tick], rs, m) := rfl
  rw [execute_template, run_eq_trace, chooseFromState, trace_append, hi] at he
  simp only [Option.bind_some, hc, Option.map_some, Option.some.injEq, Report.mk.injEq] at he
  apply visit_native _ _ _ _ _ hfit
  have hval := congrArg Fin.val he.2
  simpa [rs, rows] using hv.symm.trans hval

theorem color_visit (G : SlotGraph V d) (x : V) (f : V → Fin (2 * d + 1))
    (m : Memory w) (base : Word w) (address : V → Word w)
    (labels : ∀ y, (m (address y).val).val = (f y).val)
    (stored : Stores m (base + 1 + 1) (colorRows G x address).flatten) (hfit : 2 * d < 2 ^ w) :
    Visit m base 1 (2 * d) (Fin.ofNat _ (G.chooseColor x f).val) :=
  (color_returns G x f m _ address labels stored hfit).visit hfit

theorem tag_visit (G : SlotGraph V d) (x : V) (τ : V × Fin d → BitWord j) (f : V → BitWord j)
    (hcard : 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ j) (hw : j ≤ w)
    (m : Memory w) (base : Word w) (A : TagAddresses V d w) (rep : A.Represents hw m τ f)
    (stored : Stores m (base + 1 + 1) ((tagTests d).map (tagPointers G A x)).flatten) :
    Visit m base 4 (2 * d * ((d + 1) + (d + 1) ^ 2))
      (tagWord hw (G.chooseTag (bitWordFinEquiv j) τ hcard x f)) := by
  let t := G.chooseTag (bitWordFinEquiv j) τ hcard x f
  have h : Fin.ofNat (2 ^ w) (bitWordFinEquiv j t).val = tagWord hw t := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (tagWord hw t).isLt
  rw [← h]
  exact (tag_returns G x τ f hcard hw m _ A rep stored).visit
    (hcard.trans_le (Nat.pow_le_pow_right (by decide) hw))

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scan of the shrinking placement rows

The four input columns are looked up in the original greedy and incidence
directories. Their addresses can vary with the decoded base and arc. Every
visited old position receives four private-to-that-position output cells.
The only restriction on input placement is disjointness from the output
cells, so the scan can use directories produced by earlier passes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Four consecutive output regions of capacity `N`. The old directory may
be anywhere outside the reserved output interval, on either side of it. -/
theorem Regions.packed (p : Fin 14 → Word w) {base N : ℕ}
    (fit : base + 4*N ≤ 2 ^ w) (cols : ∀ t : Fin 4, (p (t.natAdd 10)).val = base+t.val*N)
    (old : ∀ (c : Fin 4) (i : Word w), i.val < N →
      readAddr p c i < base ∨ base+4*N ≤ readAddr p c i) : Regions p N := by
  have within (t : Fin 4) (i : Word w) (hi : i.val < N) : t.val*N + i.val < 4*N := by
    have h := Nat.mul_le_mul_right N t.isLt
    rw [Nat.succ_mul] at h
    omega
  have addr (t : Fin 4) (i : Word w) (hi : i.val < N) :
      outAddr p t i = base + (t.val*N+i.val) := by
    have h := within t i hi
    rw [outAddr, Fin.val_add, cols, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨by omega, ?_, ?_⟩
  · intro t u i j hi hj
    rw [addr t i hi, addr u j hj, Nat.add_left_cancel_iff]
    constructor
    · intro h
      have he : i = j := Fin.ext ((Nat.mul_add_mod_of_lt hi (a := t.val)).symm.trans
        ((congrArg (· % N) h).trans (Nat.mul_add_mod_of_lt hj)))
      subst j
      exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h)), rfl⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  · intro c t i j hi hj
    have hold := old c i hi
    have ht := within t j hj
    rw [addr t j hj]
    omega

private theorem store_other (p : Fin 14 → Word w) (m : Memory w) (i : Word w)
    (out : Outputs (Word w)) (addr : ℕ) (h : ∀ t : Fin 4, addr ≠ outAddr p t i) :
    store p m i out addr = m addr := by
  have h₀ : addr ≠ (p 10 + i).val := h 0
  have h₁ : addr ≠ (p 11 + i).val := h 1
  have h₂ : addr ≠ (p 12 + i).val := h 2
  have h₃ : addr ≠ (p 13 + i).val := h 3
  simp only [store, writeMemory, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃]

private theorem store_field {p : Fin 14 → Word w} {N : ℕ} (reg : Regions p N)
    (m : Memory w) (i : Word w) (hi : i.val < N) (out : Outputs (Word w)) (t : Fin 4) :
    store p m i out (outAddr p t i) = out.field t := by
  have eqv (u : Fin 4) : (outAddr p t i = outAddr p u i) ↔ t = u := by
    simp only [reg.unique t u i i hi hi, and_true]
  change (if outAddr p t i = outAddr p 3 i then out.target
    else if outAddr p t i = outAddr p 2 i then out.assigned
    else if outAddr p t i = outAddr p 1 i then out.thick
    else if outAddr p t i = outAddr p 0 i then out.owner else m (outAddr p t i)) = out.field t
  simp only [eqv]
  fin_cases t <;> rfl

private theorem events_same {p : Fin 14 → Word w} {m snapshot : Memory w} (i : Word w)
    (agree : ∀ c : Fin 4, m (readAddr p c i) = snapshot (readAddr p c i)) :
    events p m i = events p snapshot i := by
  let f := decode p i
  have hcols : readColumns p m f = readColumns p snapshot f :=
    Prod.ext (agree 0) (Prod.ext (agree 1) (Prod.ext (agree 2) (agree 3)))
  dsimp only [f] at hcols
  simp only [events, outputs, hcols]

private theorem after_snapshot (p : Fin 14 → Word w) (snapshot m : Memory w) (i : Word w) :
    after m (events p snapshot i) = store p m i (outputs p snapshot i) := rfl

private theorem after_succ (p : Fin 14 → Word w) (snapshot m : Memory w) (k n : ℕ) :
    after m (eventLog (scanReports p snapshot k (n+1))) =
      after (store p m (Fin.ofNat _ k) (outputs p snapshot (Fin.ofNat _ k)))
        (eventLog (scanReports p snapshot (k+1) n)) := by
  simp only [scanReports, eventLog, List.flatMap_cons, after, List.foldl_append]
  rfl

private theorem scan_native_aux {p : Fin 14 → Word w} {N : ℕ} (reg : Regions p N)
    (snapshot : Memory w) (k n : ℕ) (m : Memory w) (bound : k+n ≤ N)
    (agree : ∀ c i, i.val < N → m (readAddr p c i) = snapshot (readAddr p c i)) :
    let M := (template visit 0).instantiate w p
    runSegment M.program 65 (some (Fin.ofNat _ k)) m (List.replicate n []) =
      some (scanReports p snapshot k n) := by
  induction n generalizing k m with
  | zero => rfl
  | succ n ih =>
    let i := Fin.ofNat (2^w) k
    have hv : i.val = k := Nat.mod_eq_of_lt (by have := reg.fits; omega)
    have hi : i.val < N := by omega
    have hn : i+1 = Fin.ofNat (2^w) (k+1) := by
      apply Fin.ext
      simp [i, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
    have he := events_same i (fun c ↦ agree c i hi)
    have hnext := ih (k+1) (store p m i (outputs p snapshot i)) (by omega)
      (fun c j hj ↦ (store_other _ _ _ _ _ (fun t ↦ reg.inputs c t j i hj hi)).trans (agree c j hj))
    dsimp only
    rw [List.replicate_succ, runSegment, visit_native p m i, he, hn]
    simp only [after_snapshot, hnext, Option.map_some, scanReports, i]

/-- The complete native segment, with no change to the four input columns. -/
theorem scan_native (p : Fin 14 → Word w) (N k n : ℕ) (m : Memory w) (reg : Regions p N)
    (bound : k+n ≤ N) :
    let M := (template visit 0).instantiate w p
    runSegment M.program 65 (some (Fin.ofNat _ k)) m (List.replicate n []) =
      some (scanReports p m k n) :=
  scan_native_aux reg m k n m bound (fun _ _ _ ↦ rfl)

private theorem scan_preserve {p : Fin 14 → Word w} {N : ℕ} (reg : Regions p N)
    (snapshot m : Memory w) (k n addr : ℕ) (bound : k+n ≤ N)
    (outside : ∀ (t : Fin 4) (i : Word w), k ≤ i.val → i.val < k+n → addr ≠ outAddr p t i) :
    after m (eventLog (scanReports p snapshot k n)) addr = m addr := by
  induction n generalizing k m with
  | zero => rfl
  | succ n ih =>
    let i := Fin.ofNat (2^w) k
    have hv : i.val = k := Nat.mod_eq_of_lt (by have := reg.fits; omega)
    rw [after_succ, ih _ (k+1) (by omega) (fun t j hj hlt ↦ outside t j (by omega) (by omega))]
    exact store_other _ _ _ _ _ (fun t ↦ outside t i (by omega) (by omega))

private theorem scan_field {p : Fin 14 → Word w} {N : ℕ} (reg : Regions p N)
    (snapshot m : Memory w) (k n : ℕ) (bound : k+n ≤ N)
    (t : Fin 4) (i : Word w) (hi : k ≤ i.val) (hi' : i.val < k+n) :
    after m (eventLog (scanReports p snapshot k n)) (outAddr p t i) = (outputs p snapshot i).field t := by
  induction n generalizing k m with
  | zero => omega
  | succ n ih =>
    rw [after_succ]
    rcases eq_or_lt_of_le hi with he | he
    · have hv : Fin.ofNat (2^w) k = i := Fin.ext (by simp [he])
      rw [hv]
      rw [scan_preserve reg snapshot _ _ _ _ (by omega)]
      · exact store_field reg _ i (by omega) _ t
      · intro u j hj hlt h
        have hij := ((reg.unique t u i j (by omega) (by omega)).mp h).2
        subst j
        omega
    · exact ih _ _ (by omega) (by omega) (by omega)

private theorem scan_accounting (p : Fin 14 → Word w) (m : Memory w) (k n : ℕ) :
    let rs := scanReports p m k n
    endState (some (Fin.ofNat _ k)) rs = some (Fin.ofNat _ (k+n)) ∧ rs.length = n ∧
      (∀ r ∈ rs, r.events.length = 64 ∧ countProbes r.events = 8) ∧
      RAMBuckets.cost (fun r : Report w ↦ countProbes r.events) rs = 9*n := by
  induction n generalizing k with
  | zero => exact ⟨rfl, rfl, by simp [scanReports], rfl⟩
  | succ n ih =>
    obtain ⟨hend,hlen,hwork,hcost⟩ := ih (k+1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [scanReports, endState, hend]
      congr 2
      omega
    · simp only [scanReports, List.length_cons, hlen]
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | h
      · exact visit_work p m _
      · exact hwork r h
    · rw [scanReports, RAMBuckets.cost, (visit_work p m _).2, hcost, Nat.mul_succ]
      omega

/-- Execute the whole interval from its initial memory. Every one of the
four output columns agrees with the graph placement computed from the four
original input values. -/
theorem scan_run (p : Fin 14 → Word w) (N k n : ℕ) (m : Memory w) (regions : Regions p N)
    (bound : k+n ≤ N) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 65 (some (Fin.ofNat _ k)) m (List.replicate n []) = some rs ∧
      ScanResult p N k n m rs := by
  obtain ⟨he,hl,hw,hc⟩ := scan_accounting p m k n
  refine ⟨scanReports p m k n, scan_native p N k n m regions bound, he, hl, hw, hc,
    scan_field regions m m k n bound, fun addr ↦ scan_preserve regions m m k n addr bound, ?_⟩
  intro c i hi
  apply scan_preserve regions m m k n _ bound
  exact fun t j _ hlt ↦ regions.inputs c t i j hi (hlt.trans_le bound)

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word correctness of the shrinking owner computation

The native directory arithmetic is carried out modulo the machine word size. Only
the low-field XOR and the color-bit test need a nonwrapping intermediate. Addresses
of the four inputs are taken in the actual external memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM BurstRAM.PrivateRAM Compression

variable {w : ℕ}

private theorem word_val {n : ℕ} (h : n < 2^w) : (word w n).val = n := Nat.mod_eq_of_lt h

private theorem word_of_val (z : Word w) : word w z.val = z := Fin.ext (word_val z.isLt)

private theorem word_add (x y : ℕ) : word w x + word w y = word w (x+y) := by
  apply Fin.ext; exact (Nat.add_mod ..).symm

private theorem word_mul (x y : ℕ) : word w x * word w y = word w (x*y) := by
  apply Fin.ext; exact (Nat.mul_mod ..).symm

private theorem word_sub_val (x y : Word w) (h : y.val ≤ x.val) : (x-y).val = x.val-y.val := by
  rw [Fin.val_sub, show 2^w-y.val+x.val = x.val-y.val+2^w by have := y.isLt; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

private theorem bit_value (z k : ℕ) : z / 2^k % 2 = (z.testBit k).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (z / 2^k) with h | h <;> simp [h]

private theorem shiftBit_val (z last col : Word w) (hc : col.val ≤ last.val)
    (hw : last.val < w) (hw2 : 2 < 2^w) :
    (mod (BinaryOp.shiftRight.eval z (last-col)) 2).val =
      (z.val.testBit (last.val-col.val)).toNat := by
  have hk := word_sub_val last col hc
  have fit : (last-col).val < w := by omega
  have h2 : (2 : Word w).val = 2 := Nat.mod_eq_of_lt hw2
  have hz : z.val >>> (last.val-col.val) < 2^w := by
    rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_le_self ..).trans_lt z.isLt
  rw [mod_val, BinaryOp.eval, ite_eq_left fit, hk, Fin.val_ofNat, Nat.mod_eq_of_lt hz, h2,
    Nat.shiftRight_eq_div_pow, bit_value]

private theorem chunk_val {p : Fin 14 → Word w} {a c j g : ℕ} {layout : Bool}
    (h : Params p a c j g layout) : (p 1*p 0).val = 2^(j+g) := by
  rw [Fin.val_mul, h.tag, h.lane, ← pow_add, Nat.mod_eq_of_lt h.low_fit]

/-- Decode the fixed-width old position into its base, mask, slot and low lane. -/
theorem decode_exact {p : Fin 14 → Word w} {a c j g : ℕ} {layout : Bool}
    (h : Params p a c j g layout) (i : Word w) :
    let f := Shrink.decode a c (j+g) i.val
    decode p i = ⟨word w f.base,word w f.mask,word w f.slot,word w f.low⟩ := by
  unfold decode Shrink.decode
  simp only [div, mod, BinaryOp.eval, Fin.val_ofNat, h.degree, h.mask, chunk_val h]
  have h₁ := (Nat.div_le_self i.val (2^(j+g))).trans_lt i.isLt
  have h₂ := (Nat.div_le_self (i.val / 2^(j+g)) (2^a)).trans_lt h₁
  rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]

private theorem select_bit (z : Word w) (b : Bool) (hz : z.val = b.toNat) (x y : Word w) :
    select z x y = if b then y else x := by
  cases b with
  | false => have e : z = 0 := Fin.ext hz; simp [e]
  | true =>
    have e : z = 1 := by
      apply Fin.ext
      have h : 1 < 2^w := by have := z.isLt; simp at hz; omega
      exact hz.trans (Nat.mod_eq_of_lt h).symm
    simp [e]

set_option maxHeartbeats 850000 in
/-- Numeric correctness for one native position. Output addresses remain words, so
only values used inside bit-field operations require a fit bound. -/
theorem outputs_row {p : Fin 14 → Word w} {a c j g : ℕ} {layout : Bool}
    (hp : Params p a c j g layout) (m : Memory w) (i : Word w)
    (hc : column p m 6 (Shrink.decode a c (j+g) i.val).base ≤ c-1)
    (hj : column p m 7 (Shrink.decode a c (j+g) i.val).base < 2^j) :
    let r := Shrink.row a c j g layout (column p m 6) (column p m 7) (column p m 8) (column p m 9) i.val
    outputs p m i = ⟨word w r.owner, word w r.thick.toNat, word w r.assigned, word w r.target⟩ := by
  let f := Shrink.decode a c (j+g) i.val
  let e := f.base*2^a+f.slot
  let co := m (p 6 + word w f.base).val
  let off := m (p 7 + word w f.base).val
  let mate := m (p 8 + word w e).val
  let shift := m (p 9 + word w e).val
  let t := f.mask.testBit (c-1-co.val)
  let lo := f.low ^^^ (off.val*2^g)
  let chunk := p 1*p 0
  let A := Shrink.join (j+g) f.base lo
  let B := Shrink.join (j+g) (mate.val / 2^a) (lo ^^^ (shift.val % 2^(j+g)))
  let pack := Shrink.join (j+g) f.base f.low
  have hdeg : p 2 = word w (2^a) := by rw [← hp.degree, word_of_val]
  have hchunk : chunk = word w (2^(j+g)) := by rw [← chunk_val hp, word_of_val]
  have hr : p 0 = word w (2^g) := by rw [← hp.lane, word_of_val]
  have he : baseArc p ⟨word w f.base,word w f.mask,word w f.slot,word w f.low⟩ = word w e := by
    simp only [baseArc,hdeg,word_mul,word_add,e]
  have hm : f.mask < 2^w := by
    dsimp [f,Shrink.decode]
    exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans (hp.mask ▸ (p 3).isLt)
  have hl : f.low < 2^w := by
    exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans hp.low_fit
  have hoff : off.val * 2^g < 2^w := by
    exact (Nat.mul_lt_mul_of_pos_right hj (Nat.two_pow_pos _)).trans (by simpa [pow_add] using hp.low_fit)
  have hbit : (mod (BinaryOp.shiftRight.eval (word w f.mask) (p 4-co)) 2).val = t.toNat := by
    rw [shiftBit_val _ _ _ (hp.last ▸ hc) (hp.last ▸ hp.color_fit) hp.two_fit, word_val hm, hp.last]
  have hlow : xor (word w f.low) (off*p 0) = word w lo := by
    rw [← word_of_val off, hr, word_mul]
    change word w ((word w f.low).val ^^^ (word w (off.val*2^g)).val) = _
    rw [word_val hl, word_val hoff]
  have hlowfit : lo < 2^w := Nat.xor_lt_two_pow hl hoff
  have hB : div mate (p 2) * chunk + xor (word w lo) (mod shift chunk) = word w B := by
    have hdiv : div mate (p 2) = word w (mate.val/2^a) := by simp [div, BinaryOp.eval,hp.degree,word]
    have hx : xor (word w lo) (mod shift chunk) = word w (lo ^^^ (shift.val % 2^(j+g))) := by
      change word w ((word w lo).val ^^^ (mod shift chunk).val) = _
      rw [word_val hlowfit, mod_val, show chunk.val = _ from chunk_val hp]
    rw [hdiv, hx, hchunk, word_mul, word_add]; rfl
  have hA : word w f.base * chunk + word w lo = word w A := by rw [hchunk, word_mul, word_add]; rfl
  have hpack : word w f.base * chunk + word w f.low = word w pack := by rw [hchunk, word_mul, word_add]; rfl
  let fw : Fields w := ⟨word w f.base,word w f.mask,word w f.slot,word w f.low⟩
  have hdc : decode p i = fw := decode_exact hp i
  have hcs : readColumns p m fw = (co,off,mate,shift) := by
    dsimp only [readColumns,fw]
    rw [he]
  unfold outputs
  rw [hdc]
  dsimp only
  rw [hcs]
  change Outputs.mk (select _ (select _ (word w f.base*chunk+xor (word w f.low) (off*p 0))
    (div mate (p 2)*chunk+xor (xor (word w f.low) (off*p 0)) (mod shift chunk)))
    (word w f.base*chunk+word w f.low)) _ _ _ = _
  dsimp only [fw]
  rw [hlow, hA, hB, hpack, select_bit _ t hbit, hp.choose]
  rw [show word w A * p 2 + word w f.slot = word w (A*2^a+f.slot) by rw [hdeg, word_mul, word_add]]
  have ht : mod (BinaryOp.shiftRight.eval (word w f.mask) (p 4-co)) 2 = word w t.toNat := by
    rw [← hbit, word_of_val]
  rw [ht]
  change Outputs.mk (if t then word w pack else select (if layout then 1 else 0) (word w A) (word w B))
      (word w t.toNat) (word w (A*2^a+f.slot)) (word w B) =
    Outputs.mk (word w (if t then pack else if layout then B else A))
      (word w t.toNat) (word w (A*2^a+f.slot)) (word w B)
  cases layout <;> cases t <;> simp

/-- Word values written by the opcode table on a genuine old position, in the
numbering used by the next level's site and incidence directories. -/
theorem outputs_exact {V : Type} {a g n : ℕ} (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g)))
    (order : V ≃ Fin n) (p : Fin 14 → Word w) (m : Memory w) (layout : Bool)
    (hp : Params p a (Shrink.colors a) (Shrink.J a) g layout)
    (d : Shrink.Directory G order (column p m 6) (column p m 7) (column p m 8) (column p m 9))
    (hOld : n * 2^(packingLaneBits a g) ≤ 2^w)
    (hSlots : n * (2^(Shrink.J a) * 2^g) * 2^a ≤ 2^w) (x : Shrink.Old V a g) :
    let P := orderedDyadicPacking G order
    let i := word w (Shrink.oldNumber order x)
    let out := outputs p m i
    (out.owner.val, out.thick.val, out.assigned.val, out.target.val) =
      (Shrink.packedNumber order (P.placement layout x), (decide (P.thick x)).toNat,
       Shrink.join a (Shrink.packedNumber order (P.assignedBundle x).1) (P.assignedBundle x).2.val,
       Shrink.packedNumber order (P.siteGraph.target (P.assignedBundle x)).1) := by
  let P := orderedDyadicPacking G order
  let i := word w (Shrink.oldNumber order x)
  have hi : i.val = Shrink.oldNumber order x := by
    apply word_val
    rw [← Shrink.oldIndex_val]
    exact (Fin.isLt _).trans_le hOld
  have hd := Shrink.decode_oldNumber order x
  have hco : column p m 6 (Shrink.decode a (Shrink.colors a) (Shrink.J a+g) i.val).base ≤ Shrink.colors a-1 := by
    rw [hi, hd, d.color_at]
    exact Nat.le_sub_one_of_lt (P.color x.1.1).isLt
  have hj : column p m 7 (Shrink.decode a (Shrink.colors a) (Shrink.J a+g) i.val).base < 2^(Shrink.J a) := by
    rw [hi,hd,d.offset_at]; exact Fin.isLt _
  have he := outputs_row hp m i hco hj
  dsimp only at he ⊢
  rw [hi, Shrink.row_exact G order d] at he
  change ((outputs p m i).owner.val, (outputs p m i).thick.val, (outputs p m i).assigned.val,
    (outputs p m i).target.val) = _
  rw [he]
  have hsite (v : Shrink.Packed V a g) :
      Shrink.packedNumber order v < n * (2^(Shrink.J a) * 2^g) := by
    rw [← Shrink.packedIndex_val]; exact Fin.isLt _
  have hsiteWord (v : Shrink.Packed V a g) : Shrink.packedNumber order v < 2^w :=
    (hsite v).trans_le ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)).trans hSlots)
  have hefit : Shrink.join a (Shrink.packedNumber order (P.assignedBundle x).1) (P.assignedBundle x).2.val < 2^w := by
    unfold Shrink.join
    calc
      _ < Shrink.packedNumber order (P.assignedBundle x).1 * 2^a + 2^a := by
        exact Nat.add_lt_add_left (Fin.isLt _) _
      _ = (Shrink.packedNumber order (P.assignedBundle x).1+1)*2^a := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ (hsite (P.assignedBundle x).1)).trans hSlots
  have boundBit (b : Bool) : b.toNat < 2 := by cases b <;> decide
  have htfit := (boundBit (decide (P.thick x))).trans hp.two_fit
  change ((word w (Shrink.packedNumber order (P.placement layout x))).val,
    (word w (decide (P.thick x)).toNat).val,
    (word w (Shrink.join a (Shrink.packedNumber order (P.assignedBundle x).1) (P.assignedBundle x).2.val)).val,
    (word w (Shrink.packedNumber order (P.siteGraph.target (P.assignedBundle x)).1)).val) = _
  rw [word_val (hsiteWord _), word_val htfit, word_val hefit, word_val (hsiteWord _)]

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placement columns on the typed shrinking graph

The four output columns of the native old-position scan encode the owner, the
thickness bit, the assigned outgoing bundle and the bundle's target. The
indexed old positions include the tag, mask, slot label and residual lane.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM Compression PrimedStackRAM

variable {V : Type} {w a g n : ℕ}
variable (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))) (order : V ≃ Fin n)

theorem ScanResult.placementColumns (p : Fin 14 → Word w) (layout : Bool) (m : Memory w)
    (hp : Params p a (Shrink.colors a) (Shrink.J a) g layout)
    (d : Shrink.Directory G order (column p m 6) (column p m 7) (column p m 8) (column p m 9))
    (hOld : PositionCount n a g ≤ 2^w)
    (hSlots : n*(2^(Shrink.J a)*2^g)*2^a ≤ 2^w) {rs : List (Report w)}
    (h : ScanResult p (PositionCount n a g) 0 (PositionCount n a g) m rs) :
    PlacementColumns G order p layout (after m (eventLog rs)) := by
  constructor
  intro x P i
  have hx : Shrink.oldNumber order x < PositionCount n a g := by
    rw [← Shrink.oldIndex_val]; exact Fin.isLt _
  have hi : i.val < 0 + PositionCount n a g := by
    change (Shrink.oldNumber order x) % (2^w) < _
    rw [Nat.mod_eq_of_lt (hx.trans_le hOld), Nat.zero_add]
    exact hx
  rw [h.readback 0 i (Nat.zero_le _) hi, h.readback 1 i (Nat.zero_le _) hi,
    h.readback 2 i (Nat.zero_le _) hi, h.readback 3 i (Nat.zero_le _) hi]
  exact outputs_exact G order p m layout hp d hOld hSlots x

/-- The shrinking scan on the entire old graph fills the typed placement arrays. -/
theorem placement_run (p : Fin 14 → Word w) (layout : Bool) (m : Memory w)
    (hp : Params p a (Shrink.colors a) (Shrink.J a) g layout)
    (d : Shrink.Directory G order (column p m 6) (column p m 7) (column p m 8) (column p m 9))
    (regions : Regions p (PositionCount n a g))
    (hSlots : n*(2^(Shrink.J a)*2^g)*2^a ≤ 2^w) :
    let N := PositionCount n a g
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 65 (some (word w 0)) m (List.replicate N []) = some rs ∧
      ScanResult p N 0 N m rs ∧ PlacementColumns G order p layout (after m (eventLog rs)) := by
  intro N M
  obtain ⟨rs,he,h⟩ := scan_run p N 0 N m regions (by omega)
  exact ⟨rs,he,h,h.placementColumns G order p layout m hp d regions.fits hSlots⟩

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleRankedInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the ranked shrinking directory in the width scatter

The three arrays left by `ranked_directory` are the owner, rank and
width inputs of the native scatter. Every actual port address is shared
with the classification pass. Representability of the old widths gives
their exact natural values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleWidthScatter

open BurstRAM Compression BundleKeys BundleLists

variable {w a g : ℕ} (X : State a (packingLaneBits a g))
local notation "N" => Fintype.card X.Base
local notation "A" => N * 2^(packingLaneBits a g) * 2^a
local notation "P" => X.packingData
local notation "arcs" => oldArcOrder (a := a) (g := g) X.baseIndex
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex

/-- Assemble the typed scatter input from the final four-pass directory
readbacks. Each array uses the original absolute outgoing arc ID. -/
theorem ranked_input (T : IncidenceDirectory w) (q : Fin 6 → Word w) (dest sorted : Word w)
    (mem : Memory w)
    (space : Layout (scatterPublic q dest T.width sorted) A (N*(2^(Shrink.J a)*2^g)) (2^a) (Shrink.colors a))
    (fit : ∀ e : OldArc X.Base a g, X.packingWidth e < 2^w)
    (motifs : ∀ b (x : (P).MotifFiber b), mem (dest.val+(arcs x.val.val).val) = Fin.ofNat _ (X.shrinkNumber b x).val)
    (thick : ∀ b (x : (P).ThickFiber b), mem (dest.val+(arcs x.val.val).val) = Fin.ofNat _ (X.shrinkOrder b x).val)
    (widths : ∀ e : OldArc X.Base a g, mem (T.width.val+(arcs e).val) = Fin.ofNat _ (X.packingWidth e))
    (owners : ∀ e : OldArc X.Base a g, mem ((q 1).val+(arcs e).val) = Fin.ofNat _ (bucketIndex sites (bucketOf P e)).val) :
    RankedInput P X.shrinkNumber X.shrinkOrder arcs sites (scatterPublic q dest T.width sorted) mem X.packingWidth := by
  let s := scatterPublic q dest T.width sorted
  have addr (e : OldArc X.Base a g) (t : Fin 3) :
      (source s t (arcWord arcs e)).val = (s (t.castAdd 2)).val+(arcs e).val := by
    have h := space.sourceFits t
    change (s (t.castAdd 2)).val+A ≤ 2^w at h
    rw [source,Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,Nat.mod_eq_of_lt (by have := (arcs e).isLt; omega)]
  constructor
  · intro e
    rw [addr e 0]; exact owners e
  · intro e
    rw [addr e 1]
    by_cases h : (P).thick (sourcePosition e) ∧ (P).thick (sourcePosition ((P).actual e))
    · let x : (P).ThickFiber e.1 := ⟨⟨e,h⟩,rfl⟩
      rw [show rankOf P X.shrinkNumber X.shrinkOrder e = (X.shrinkOrder e.1 x).val from
        rank_thick P X.shrinkNumber X.shrinkOrder x]
      exact thick _ x
    · let m : (P).Motif := ⟨e,h⟩
      let x : (P).MotifFiber ((P).bundle m) := ⟨m,rfl⟩
      rw [show rankOf P X.shrinkNumber X.shrinkOrder e = (X.shrinkNumber _ x).val from
        rank_motif P X.shrinkNumber X.shrinkOrder x]
      exact motifs _ x
  · intro e
    rw [addr e 2]
    change (mem (T.width.val+(arcs e).val)).val = _
    rw [widths,Fin.val_ofNat,Nat.mod_eq_of_lt (fit e)]

end CompressorRecords.BundleWidthScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

private theorem Represents.write [DecidableEq V] {initial m : Memory w} {encode : A → Word w}
    {order : V ≃ Fin N} {f : V → A} (rep : L.Represents initial m encode order f)
    (x : V) (v : A) : L.Represents initial (writeMemory m (L.label (order x)) (encode v))
      encode order (Function.update f x v) := by
  constructor
  · intro y
    by_cases h : y = x
    · subst y; simp [writeMemory]
    · have hn : (order y).val ≠ (order x).val := fun e ↦ h (order.injective (Fin.ext e))
      simpa [writeMemory, hn, Function.update_of_ne h] using rep.labels y
  · intro z hz
    have hne : z ≠ (L.label (order x)).val := by rw [label_val]; have := (order x).isLt; omega
    simpa only [writeMemory, ite_eq_right hne] using rep.frame z hz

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

private theorem finRange_indices (N : ℕ) : (List.finRange N).map Fin.val = List.range' 0 N := by
  apply List.ext_getElem
  · simp
  · intro t ht ht'
    simp

theorem scan_pass [DecidableEq V] {encode : A → Word w} (init : A) (hinit : encode init = 0)
    (order : V ≃ Fin N) (select : V → (V → A) → A) (ptrs : Fin N → List (Word w))
    (size : ∀ i, (ptrs i).length = width) (outside : Memory w) (arity n : ℕ)
    (step : ∀ m f i, L.Represents (L.initialMemory ptrs outside) m encode order f →
      Stores m (L.base i.val + 1 + 1) (ptrs i) →
      Visit m (L.base i.val) arity n (encode (select (order.symm i) f))) :
    L.Pass (L.initialMemory ptrs outside) arity n encode order
      ((List.finRange N).foldl (orderedUpdate order select) (fun _ ↦ init)) := by
  let P := (visitMachine w arity n).program
  let fuel := 1 + (visitCode arity n).length
  let initial := L.initialMemory ptrs outside
  have walk (ids : List (Fin N)) (k : ℕ) (seq : ids.map Fin.val = List.range' k ids.length)
      (m : Memory w) (f : V → A) (rep : L.Represents initial m encode order f) :
      ∃ rs, runSegment P fuel (some (L.base k)) m (List.replicate ids.length []) = some rs ∧
        endState (some (L.base k)) rs = some (L.base (k + ids.length)) ∧
        L.Represents initial (after m (eventLog rs)) encode order (ids.foldl (orderedUpdate order select) f) ∧
        rs.length = ids.length ∧ ∀ r ∈ rs, r.events.length = 12 + ((4 * arity + 4) * n + 4) * n ∧
          countProbes r.events = 3 + 2 * arity * n * n := by
    induction ids generalizing k m f with
    | nil => exact ⟨[], rfl, rfl, rep, rfl, by simp⟩
    | cons i ids ih =>
      simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at seq
      obtain ⟨rfl, tail⟩ := seq
      obtain ⟨hout, hnext, rows⟩ := rep.record L size i
      obtain ⟨es, he, hm, hsteps, hprobes⟩ := step m f i rep rows
      rw [hout] at hm
      rw [hnext] at he
      let r : Report w := ⟨es, some (L.base (i.val + 1))⟩
      have rep' : L.Represents initial (after m es) encode order (orderedUpdate order select f i) := by
        rw [hm]
        simpa only [orderedUpdate, Equiv.apply_symm_apply] using rep.write L (order.symm i) (select (order.symm i) f)
      obtain ⟨rs, run, hend, hfinal, hlen, hcost⟩ := ih _ tail _ _ rep'
      refine ⟨r :: rs, ?_, ?_, ?_, by simp [hlen], ?_⟩
      · simp only [List.length_cons, List.replicate_succ, runSegment, P, fuel, he, run, Option.map_some, r]
      · simpa only [endState, r, List.length_cons, Nat.add_right_comm i.val 1, Nat.add_assoc] using hend
      · change L.Represents initial (List.foldl update m (es ++ eventLog rs)) _ _ _
        rw [List.foldl_append]
        exact hfinal
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | h
        · exact ⟨hsteps, hprobes⟩
        · exact hcost _ h
  have rep0 : L.Represents initial initial encode order (fun _ ↦ init) :=
    ⟨fun x ↦ (L.initialMemory_label ptrs outside (order x)).trans hinit.symm, fun _ _ ↦ rfl⟩
  simpa only [Pass, List.length_finRange, Nat.zero_add, P, fuel, initial] using
    walk (List.finRange N) 0 (by simpa only [List.length_finRange] using finRange_indices N) _ _ rep0

variable {d j : ℕ}

/-- Starting from zero assignments, the full native scan writes precisely the
ordered coloring. No condition on the memory surrounding its directory is needed. -/
theorem color_pass (L : WalkLayout w N (2 * d)) (G : SlotGraph V d) (order : V ≃ Fin N)
    (outside : Memory w) (hfit : 2 * d < 2 ^ w) :
    L.Pass (L.initialMemory (L.colorOperands G order) outside) 1 (2 * d)
      (fun v : Fin (2 * d + 1) ↦ Fin.ofNat _ v.val) order (G.orderedColor order) := by
  classical
  rw [orderedColor_fold]
  apply scan_pass L 0 (by simp) order G.chooseColor (L.colorOperands G order) _ outside
  · intro m f i rep rows
    apply color_visit G (order.symm i) f m _ (L.label ∘ order) _ rows hfit
    intro x
    have hx := congrArg Fin.val (rep.labels x)
    simpa only [Fin.val_ofNat, Function.comp_apply, Nat.mod_eq_of_lt
      (show (f x).val < 2 ^ w by have := (f x).isLt; omega)] using hx
  · intro i
    simp [colorOperands, colorRows, List.length_flatten, List.map_map, Function.comp_def]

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
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.color_limit _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.tag_limit _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

theorem prefixMemory_full (ptrs : Fin N → List (Word w)) (outside : Memory w) :
    L.prefixMemory ptrs outside N = L.initialMemory ptrs outside := by
  funext z
  unfold prefixMemory
  split
  · rfl
  · rename_i h
    by_cases hz : z < L.origin
    · simp [initialMemory, hz]
    · exact (L.initialMemory_after ptrs outside (by unfold limit; omega)).symm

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

/-- Lift native vertex writes along the successive prefix memories. -/
theorem prepare_segment (P : Program w C) (fuel probes steps : ℕ) (mem : ℕ → Memory w)
    (call : ∀ i : Fin N, ∃ es,
      execute P fuel (P.start (Fin.ofNat _ i.val)) (mem i.val) [] =
        some ⟨es, some (Fin.ofNat _ (i.val + 1))⟩ ∧
      after (mem i.val) es = mem (i.val + 1) ∧ es.length ≤ steps ∧ countProbes es = probes)
    (k remaining : ℕ) (bound : k + remaining ≤ N) :
    ∃ rs, runSegment P fuel (some (Fin.ofNat _ k)) (mem k) (List.replicate remaining []) = some rs ∧
      endState (some (Fin.ofNat _ k)) rs = some (Fin.ofNat _ (k + remaining)) ∧
      after (mem k) (eventLog rs) = mem (k + remaining) ∧ rs.length = remaining ∧
      RAMBuckets.cost (fun r : Report w ↦ countProbes r.events) rs = remaining * (1 + probes) ∧
      ∀ r ∈ rs, r.events.length ≤ steps ∧ countProbes r.events = probes := by
  induction remaining generalizing k with
  | zero => exact ⟨[], rfl, rfl, rfl, rfl, by simp [RAMBuckets.cost], by simp⟩
  | succ remaining ih =>
    obtain ⟨es, he, hm, hs, hp⟩ := call ⟨k, by omega⟩
    let r : Report w := ⟨es, some (Fin.ofNat _ (k + 1))⟩
    obtain ⟨rs, run, hend, hfinal, hlen, hcost, hwork⟩ := ih (k + 1) (by omega)
    refine ⟨r :: rs, ?_, ?_, ?_, by simp [hlen], ?_, ?_⟩
    · simp only [List.replicate_succ, runSegment, he, hm, run, Option.map_some, r]
    · simpa only [endState, r, Nat.add_right_comm k 1, Nat.add_assoc] using hend
    · change List.foldl update (mem k) (es ++ eventLog rs) = _
      rw [List.foldl_append]
      change after (after (mem k) es) (eventLog rs) = _
      rw [hm, hfinal]
      congr 1
      omega
    · simp only [RAMBuckets.cost, r, hp, hcost, Nat.succ_mul, Nat.add_comm]
    · intro s h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨hs, hp⟩
      · exact hwork _ h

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

/-- The completed native scan installs the directory from arbitrary initial
memory. All external probes go to the mate arrays, labels and records. -/
theorem prepare_directory (L : WalkLayout w N width) (T : PortTables w) (G : SlotGraph V d)
    (order : V ≃ Fin N) (rows : OperandRows d) (m : Memory w)
    (labels : T.labels = Fin.ofNat _ L.origin) (rep : T.Represents G order m)
    (space : L.limit < 2^w) (outside : GraphOutside (d := d) L T order)
    (size : ∀ i : Fin N, (rowWords T G order (order.symm i) rows).length = width) :
    let P := ((preparePass rows).table.instantiate w (publicWords d L T)).program
    let ptrs := fun i : Fin N ↦ rowWords T G order (order.symm i) rows
    ∃ rs, runSegment P (1+(prepareCode rows).length) (some 0) m (List.replicate N []) = some rs ∧
      endState (some 0) rs = some (Fin.ofNat _ N) ∧ after m (eventLog rs) = L.initialMemory ptrs m ∧
      rs.length = N ∧ RAMBuckets.cost Report.probes rs = N*(4+rows.length+width) ∧
      ∀ r ∈ rs, r.events.length ≤ 22+8*rows.length+6*width ∧ r.probes = 3+rows.length+width := by
  let ptrs := fun i : Fin N ↦ rowWords T G order (order.symm i) rows
  let P := ((preparePass rows).table.instantiate w (publicWords d L T)).program
  have call (i : Fin N) := prepare_one L T G order rows (L.prefixMemory ptrs m i.val) i labels
    (L.prefixMemory_tables ptrs m i.isLt.le rep outside) space outside (size i)
  have whole := WalkLayout.prepare_segment (N := N) P (1+(prepareCode rows).length)
    (3+rows.length+width) (22+8*rows.length+6*width) (L.prefixMemory ptrs m) (fun i ↦ by
      obtain ⟨es,he,hm,hs,hp⟩ := call i
      exact ⟨es,he,hm.trans (L.write_prefixMemory ptrs m size i),hs,hp⟩) 0 N (by omega)
  have zero : Fin.ofNat _ 0 = (0 : Word w) := Fin.ext (Nat.zero_mod _)
  have cost : 1+(3+rows.length+width) = 4+rows.length+width := by omega
  have charge : (fun r : Report w ↦ countProbes r.events) = Report.probes := rfl
  rw [charge] at whole
  simp only [WalkLayout.prefixMemory_zero,Nat.zero_add,WalkLayout.prefixMemory_full,zero,cost] at whole
  obtain ⟨rs,hr,hs,hm,hn,hp,hw⟩ := whole
  exact ⟨rs,hr,hs,hm,hn,hp,hw⟩

open scoped Fin.CommRing

end CompressorRecords.Greedy.Relocated

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.color_limit _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyArena.tag_limit _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- A field outside both mutable assignments and the directory has its supplied
value throughout the complete reader scan. -/
private theorem fixed_value {L : WalkLayout w N width} {A : Type*} {ptrs : Fin N → List (Word w)}
    {outside m : Memory w} {encode : A → Word w} {order : V ≃ Fin N} {f : V → A}
    (r : L.Represents (L.initialMemory ptrs outside) m encode order f) (a : Word w)
    (ha : a.val < L.origin ∨ L.limit ≤ a.val) : m a.val = outside a.val := by
  rcases ha with h | h
  · rw [r.frame _ (Or.inl h)]
    simp [initialMemory, h]
  · rw [r.frame _ (.inr (by unfold limit at h; omega))]
    exact initialMemory_after L _ _ h

theorem color_read_prepared (L : WalkLayout w N (2 * d)) (T : PortTables w)
    (G : SlotGraph V d) (order : V ≃ Fin N) (outside : Memory w)
    (labels : T.labels = Fin.ofNat _ L.origin) (hfit : 2 * d < 2 ^ w) :
    L.Pass (L.initialMemory (fun i => rowWords T G order (order.symm i) (colorOperandRows d)) outside)
      1 (2 * d) (fun v : Fin (2 * d + 1) => Fin.ofNat _ v.val) order (G.orderedColor order) := by
  have eqn : (fun i => rowWords T G order (order.symm i) (colorOperandRows d)) = L.colorOperands G order := by
    funext i
    rw [rowWords_color, assignment_addresses (d := d) L T order labels]
    rfl
  rw [eqn]
  exact color_pass L G order outside hfit

theorem tag_read_prepared (L : WalkLayout w N (4 * tagCount d)) (T : PortTables w)
    (G : SlotGraph V d) (order : V ≃ Fin N) (outside : Memory w)
    (labels : T.labels = Fin.ofNat _ L.origin) (τ : V × Fin d → BitWord j)
    (hw : j ≤ w) (hcard : tagCount d < 2 ^ j) (data : OffsetData L T order hw τ outside) :
    L.Pass (L.initialMemory (fun i => rowWords T G order (order.symm i) (tagOperandRows d)) outside)
      4 (tagCount d) (tagWord hw) order (G.orderedTagOffsets order (bitWordFinEquiv j) τ hcard) := by
  classical
  rw [orderedTagOffsets_fold]
  apply scan_pass L 0 (tagWord_zero hw) order (G.chooseTag (bitWordFinEquiv j) τ hcard)
    (fun i => rowWords T G order (order.symm i) (tagOperandRows d)) _ outside
  · intro m f i rep rows
    apply tag_visit G (order.symm i) τ f hcard hw m _ (T.addresses order) _
      (by simpa only [rowWords_tag] using rows)
    constructor
    · exact (fixed_value rep _ data.zeroOutside).trans data.zero
    · exact fun e => (fixed_value rep _ (data.displacementOutside e)).trans (data.displacement e)
    · rw [assignment_addresses (d := d) L T order labels]
      exact rep.labels
  · intro i
    rw [rowWords_tag_length, tagTests_length, Nat.mul_comm]


end CompressorRecords.Greedy.WalkLayout

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSliceArrays
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width arrays for shrinking-step kernel slices

The AB bundle and each surviving supply wire are repartitioned by the same
quotient and remainder rule. Each visit reads the total from external memory
and writes one subdivision width. A surviving supply total includes the
selected payload and one selector field per repetition.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceArrays

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression
open Compression.PackingData

variable {w : ℕ}

private theorem div_val (a b : Word w) : (div a b).val = a.val / b.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt a.isLt)

private theorem mod_val (a b : Word w) : (mod a b).val = a.val % b.val :=
  Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt a.isLt)

/-- Division of the remainder by the next cursor, followed by its nonzero
indicator, supplies the extra bit exactly to the initial remainder-many fields. -/
theorem splitValue_eq (b q i : Word w) (hi : i.val < q.val) :
    (splitValue b q i).val = splitWidth b.val q.val ⟨i.val,hi⟩ := by
  let t := div (mod b q) (i+1)
  have hone : (1 : Word w).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2^w by have := q.isLt; omega)]
  have hnext : (i+1).val = i.val+1 := by
    rw [Fin.val_add, hone, Nat.mod_eq_of_lt (by have := q.isLt; omega)]
  have ht : t.val = (b.val % q.val) / (i.val+1) := by rw [div_val,mod_val,hnext]
  have hq : 0 < q.val := by omega
  have hsum : (∑ j, splitWidth b.val q.val j) < 2^w := (sum_splitWidth _ _ hq) ▸ b.isLt
  have hfit : splitWidth b.val q.val ⟨i.val,hi⟩ < 2^w := (Finset.single_le_sum (fun j _ => Nat.zero_le (splitWidth b.val q.val j))
    (Finset.mem_univ (⟨i.val,hi⟩ : Fin q.val))).trans_lt hsum
  change (div b q + div t t).val = _
  rw [Fin.val_add,div_val,div_val]
  apply (Nat.mod_eq_of_lt _).trans
  · exact (show b.val / q.val + t.val / t.val = splitWidth b.val q.val ⟨i.val,hi⟩ by
      by_cases h : i.val < b.val % q.val
      · rw [Nat.div_self (ht ▸ Nat.div_pos h (Nat.zero_lt_succ _)), splitWidth, ite_eq_left h]
      · rw [ht, Nat.div_eq_of_lt (show b.val % q.val < i.val+1 by omega), Nat.zero_div, Nat.add_zero, splitWidth, ite_eq_right h])
  · by_cases h : i.val < b.val % q.val
    · rw [Nat.div_self (ht ▸ Nat.div_pos h (Nat.zero_lt_succ _))]
      simpa only [splitWidth,ite_eq_left h] using hfit
    · rw [ht,Nat.div_eq_of_lt (show b.val % q.val < i.val+1 by omega),Nat.zero_div,Nat.add_zero]
      exact (Nat.div_le_self ..).trans_lt b.isLt


open SliceSchedule

end CompressorRecords.ShrinkSliceArrays

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsABWidths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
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

theorem work (p : Fin 5 → Word w) (m : Memory w) (i : Word w) :
    (events p m i).length = 29 ∧ countProbes (events p m i) = 3 := ⟨rfl,rfl⟩

theorem prefix_succ (b q r : ℕ) (h : r < q) :
    pieceStart b q (r+1) = pieceStart b q r + splitWidth b q ⟨r,h⟩ := by
  unfold pieceStart splitWidth
  simp only [Nat.succ_mul]
  split <;> omega

theorem prefix_sum {b q : ℕ} (i : Fin q) :
    pieceStart b q i.val = PackingData.fieldStart (Equiv.refl (Fin q)) (splitWidth b q) i := by
  have aux (r : ℕ) (h : r ≤ q) : pieceStart b q r =
      ∑ t : Fin r, splitWidth b q (Fin.castLE h t) := by
    induction r with
    | zero => simp [pieceStart]
    | succ r ih =>
      rw [Fin.sum_univ_castSucc, prefix_succ b q r (by omega), ih (by omega)]
      rfl
  exact aux i.val i.isLt.le

private theorem div_val (a b : Word w) : (div a b).val = a.val/b.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt a.isLt)

private theorem mod_val (a b : Word w) : (mod a b).val = a.val%b.val :=
  Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt a.isLt)

theorem offset_exact (b q r : Word w) (h : r.val < q.val) :
    (offset b q r).val = pieceStart b.val q.val r.val := by
  have hp : 1 < 2^w := by have := q.isLt; omega
  have he : (r+1).val = r.val+1 := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (by have := q.isLt; omega)]
  have hsum : pieceStart b.val q.val r.val ≤ b.val := by
    unfold pieceStart
    have ht := Nat.mul_le_mul_right (b.val/q.val) h.le
    have hd := Nat.div_add_mod b.val q.val
    have hm := min_le_right r.val (b.val%q.val)
    omega
  let t := div (mod b q) (r+1)
  have ht : t.val = b.val % q.val / (r.val+1) := by rw [div_val, mod_val, he]
  have hx : select (extra b q r) (mod b q) r = if r.val < b.val%q.val then r else mod b q := by
    by_cases hl : r.val < b.val%q.val
    · have ht' : 0 < t.val := ht ▸ Nat.div_pos (by omega) (Nat.zero_lt_succ _)
      have h1 : extra b q r = 1 := Fin.ext (by
        change (div t t).val = (1 : Word w).val
        rw [div_val,Nat.div_self ht', Fin.val_one',Nat.mod_eq_of_lt hp])
      simp [hl, h1]
    · have hz : t.val = 0 := ht.trans (Nat.div_eq_of_lt (by omega))
      have h0 : extra b q r = 0 := Fin.ext (by change (div t t).val = 0; rw [div_val,hz])
      simp [hl,h0]
  rw [offset,hx,Fin.val_add,Fin.val_mul,div_val,Nat.mod_add_mod]
  split
  · rename_i hl
    simpa only [pieceStart,min_eq_left hl.le] using
      Nat.mod_eq_of_lt (hsum.trans_lt b.isLt)
  · rename_i hl
    rw [mod_val]
    simpa only [pieceStart,min_eq_right (Nat.le_of_not_gt hl)] using
      Nat.mod_eq_of_lt (hsum.trans_lt b.isLt)

end CompressorRecords.ABWidths

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsABScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The complete rectangular AB-piece scan

One finite program iterates over all piece ranks at all bundles. The total
column remains readable at every visit. Both output rectangles are directly
indexed by bundle and sorted rank; stride padding is untouched.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ABWidths

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression
variable {w : ℕ}

private theorem packed_lt {b i B q : ℕ} (hb : b<B) (hi : i<q) : b*q+i<B*q := by
  have h := Nat.mul_le_mul_right q hb
  rw [Nat.succ_mul] at h; omega

theorem Layout.regions {p : Fin 5 → Word w} {B : ℕ} (L : Layout p B) : Regions p (B*(p 0).val) := by
  let q := (p 0).val
  let s := (p 1).val
  have hfit : B*q ≤ 2^w := (Nat.mul_le_mul_left B L.stride).trans
    (by have := L.outFit 0; omega)
  have rowval (i : ℕ) (hi : i<B*q) : (row p (word i)).val = i/q := by
    change (i % (2^w)/q) % (2^w) = _
    rw [Nat.mod_eq_of_lt (hi.trans_le hfit),Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt (hi.trans_le hfit))]
  have rankval (i : ℕ) (hi : i<B*q) : (rank p (word i)).val = i%q := by
    change (i % (2^w)%q) % (2^w) = _
    rw [Nat.mod_eq_of_lt (hi.trans_le hfit),Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt (hi.trans_le hfit))]
  have off (i : ℕ) (hi : i<B*q) : (i/q)*s+i%q < B*s :=
    packed_lt ((Nat.div_lt_iff_lt_mul L.positive).mpr hi) ((Nat.mod_lt i L.positive).trans_le L.stride)
  have addr (t : Fin 2) (i : ℕ) (hi : i<B*q) :
      (address p t (word i)).val = (p (t.natAdd 3)).val + ((i/q)*s+i%q) := by
    have hh := off i hi
    have hf := L.outFit t
    change (p (t.natAdd 3)).val+B*s ≤ 2^w at hf
    rw [address,Fin.val_add,Fin.val_add,Fin.val_mul,rowval i hi,rankval i hi,Nat.mod_add_mod,
      Nat.add_mod_mod, Nat.mod_eq_of_lt (by change (p _).val + (i / q * s + i % q) < _; omega)]
  constructor
  · exact hfit
  · intro t u i hi j hj eqn
    have h := congrArg Fin.val eqn
    rw [addr t i hi,addr u j hj] at h
    have oi := off i hi
    have oj := off j hj
    have htu : t=u := by
      by_contra hne
      have ha := L.outputsApart
      change (p 3).val+B*s ≤ (p 4).val ∨ (p 4).val+B*s ≤ (p 3).val at ha
      fin_cases t <;> fin_cases u <;> first | exact hne rfl | change (p _).val + _ = (p _).val + _ at h
      all_goals first
        | change (p 3).val + ((i/q)*s+i%q) = (p 4).val + ((j/q)*s+j%q) at h; omega
        | change (p 4).val + ((i/q)*s+i%q) = (p 3).val + ((j/q)*s+j%q) at h; omega
    subst u
    have ho := Nat.add_left_cancel h
    have hr := congrArg (· % s) ho
    rw [Nat.mul_add_mod_of_lt ((Nat.mod_lt i L.positive).trans_le L.stride),
      Nat.mul_add_mod_of_lt ((Nat.mod_lt j L.positive).trans_le L.stride)] at hr
    have hb : i/q = j/q := Nat.eq_of_mul_eq_mul_right (L.positive.trans_le L.stride)
      (Nat.add_right_cancel (hr ▸ ho))
    exact ⟨rfl, (Nat.mod_add_div i q).symm.trans (by rw [hr,hb,Nat.mod_add_div])⟩
  · intro i hi t j hj h
    have h' := congrArg Fin.val h
    rw [input,Fin.val_add,rowval i hi,addr t j hj] at h'
    have hb : i/q < B := (Nat.div_lt_iff_lt_mul L.positive).mpr hi
    have hinput : (p 2).val+i/q < 2^w := by have := L.totalFit; omega
    rw [Nat.mod_eq_of_lt hinput] at h'
    have ho := off j hj
    have ha := L.totalApart t
    change (p 2).val+B ≤ (p (t.natAdd 3)).val ∨ (p (t.natAdd 3)).val+B*s ≤ (p 2).val at ha
    rcases ha with ha | ha
    · exact (Nat.ne_of_lt ((Nat.add_lt_add_left hb _).trans_le (ha.trans (Nat.le_add_right ..)))) h'
    · exact (Nat.ne_of_gt ((Nat.add_lt_add_left ho _).trans_le (ha.trans (Nat.le_add_right ..)))) h'

private theorem step {p : Fin 5 → Word w} {N k : ℕ} {initial m : Memory w}
    (reg : Regions p N) (old : Filled p initial m k) (hk : k<N) :
    Filled p initial (after m (events p m (word k))) (k+1) := by
  let i := word (w := w) k
  have hr : m (input p i).val = initial (input p i).val := old.frame _ fun t j hj e ↦
    reg.apart k hk t j (hj.trans hk) (Fin.ext e)
  have post : after m (events p m i) =
      writeMemory (writeMemory m (address p 0 i) (value p initial i 0))
        (address p 1 i) (value p initial i 1) := by
    change writeMemory (writeMemory m _ (ShrinkSliceArrays.splitValue (m _) _ _)) _
      (offset (m _) _ _) = _
    rw [hr]; rfl
  rw [post]
  constructor
  · intro t j hj
    have ha (u : Fin 2) : (address p t (word j)).val = (address p u i).val ↔ t=u ∧ j=k := by
      constructor
      · intro e; exact reg.unique t u j (by omega) k hk (Fin.ext e)
      · rintro ⟨rfl,rfl⟩; rfl
    simp only [writeMemory, ha]
    by_cases h : j=k
    · subst j; fin_cases t <;> simp [i]
    · simpa only [h,and_false,ite_false, if_false] using old.readback t j (by omega)
  · intro addr outside
    rw [writeMemory, ite_eq_right (outside 1 k (by omega)), writeMemory, ite_eq_right (outside 0 k (by omega))]
    exact old.frame _ fun t j hj ↦ outside t j (by omega)

private theorem segment {p : Fin 5 → Word w} {N k : ℕ} {initial m : Memory w}
    (reg : Regions p N) (old : Filled p initial m k) (steps : ℕ) (bound : k+steps ≤ N) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 30 (some (word k)) m (List.replicate steps []) = some rs ∧
      endState (some (word k)) rs = some (word (k+steps)) ∧
      Filled p initial (after m (eventLog rs)) (k+steps) ∧ rs.length = steps ∧
      (∀ r ∈ rs, r.events.length = 29 ∧ countProbes r.events = 3) ∧ RAMBuckets.cost Report.probes rs = 4*steps := by
  induction steps generalizing k m with
  | zero => exact ⟨[],rfl,rfl,old,rfl,by simp,rfl⟩
  | succ s ih =>
    let i := word (w := w) k
    let r : Report w := ⟨events p m i, some (i+1)⟩
    have hi : i+1 = word (k+1) := by
      apply Fin.ext
      simp [i, word, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
    have he : k+1+s = k+(s+1) := by omega
    obtain ⟨rs,hr,hl,hf,hn,hw,hc⟩ := ih (step reg old (by omega)) (by omega)
    refine ⟨r::rs,?_,?_,?_,by simp [hn],?_,?_⟩
    · rw [List.replicate_succ,runSegment,native]
      simp only [r, i, hi, hr, Option.map_some]
    · change endState (some (i+1)) rs = _
      rw [hi,hl,he]
    · change Filled p initial ((events p m i ++ eventLog rs).foldl BurstRAM.update m) _
      rw [List.foldl_append,← he]; exact hf
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact work p m i
      · exact hw z h
    · rw [RAMBuckets.cost, hc, Nat.mul_succ]
      have hx : r.probes = 3 := (work p m i).2
      omega

/-- One call and three external probes per piece in the combined AB rectangle. -/
theorem run (p : Fin 5 → Word w) (B : ℕ) (m : Memory w) (reg : Regions p (B*(p 0).val)) :
    let M := (template visit 0).instantiate w p
    let N := B*(p 0).val
    ∃ rs, runSegment M.program 30 (some (word 0)) m (List.replicate N []) = some rs ∧
      Filled p m (after m (eventLog rs)) N ∧ endState (some (word 0)) rs = some (word N) ∧
      rs.length = N ∧ (∀ r ∈ rs, r.events.length = 29 ∧ countProbes r.events = 3) ∧
      RAMBuckets.cost Report.probes rs = 4*N := by
  intro M N
  have h : Filled p m m 0 := ⟨fun _ _ hi ↦ by omega,fun _ _ ↦ rfl⟩
  obtain ⟨rs,hr,hc,hf,hn,hw,cost⟩ := segment reg h N (by omega)
  exact ⟨rs,hr,by simpa only [Nat.zero_add] using hf, by simpa only [Nat.zero_add] using hc,hn,hw,cost⟩

private theorem div_pack {b i q : ℕ} (hi : i < q) : (b*q+i)/q = b := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]

theorem Filled.piece {p : Fin 5 → Word w} {B : ℕ} {initial m : Memory w}
    (reg : Regions p (B*(p 0).val)) (h : Filled p initial m (B*(p 0).val))
    (b : Fin B) (r : Fin (p 0).val) :
    let idx := word (b.val*(p 1).val+r.val)
    let total := (initial (p 2+word b.val).val).val
    (m (p 3+idx).val).val = splitWidth total (p 0).val r ∧
      (m (p 4+idx).val).val = pieceStart total (p 0).val r.val := by
  intro idx total
  let n := b.val*(p 0).val + r.val
  have hn : n < B*(p 0).val := by
    have h' := Nat.mul_le_mul_right (p 0).val b.isLt
    rw [Nat.succ_mul] at h'
    have := r.isLt
    dsimp [n]; omega
  have hn' : (word (w := w) n).val = n := Nat.mod_eq_of_lt (hn.trans_le reg.fits)
  have rowEq : row p (word n) = word b.val := by
    change word ((word (w := w) n).val / (p 0).val) = _
    rw [hn',div_pack r.isLt]
  have rankEq : rank p (word n) = word r.val := by
    change word ((word (w := w) n).val % (p 0).val) = _
    rw [hn',Nat.mul_add_mod_of_lt r.isLt]
  have hval : (word (w := w) r.val).val = r.val := Nat.mod_eq_of_lt (r.isLt.trans (p 0).isLt)
  have hidx : row p (word n)*p 1+rank p (word n) = idx := by
    rw [rowEq,rankEq,Fin.ofNat_mul,Fin.ofNat_add]
    apply Fin.ext; simp only [Fin.val_ofNat, idx, word, Nat.add_mod_mod]
  have atWidth := h.readback 0 n hn
  have atStart := h.readback 1 n hn
  change m (p 3+(row p (word n)*p 1+rank p (word n))).val = ShrinkSliceArrays.splitValue
    (initial (p 2+row p (word n)).val) (p 0) (rank p (word n)) at atWidth
  change m (p 4+(row p (word n)*p 1+rank p (word n))).val = offset
    (initial (p 2+row p (word n)).val) (p 0) (rank p (word n)) at atStart
  rw [hidx,rowEq,rankEq] at atWidth atStart
  have hr : (word (w := w) r.val).val < (p 0).val := by rw [hval]; exact r.isLt
  constructor
  · rw [atWidth,ShrinkSliceArrays.splitValue_eq _ _ _ hr]
    exact congrArg _ (Fin.ext hval)
  · rw [atStart, offset_exact _ _ _ hr, hval]

end CompressorRecords.ABWidths

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsABGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# AB rows in the mathematical motif numbering

The bundle-total column is indexed by the assigned outgoing port. The native
piece scan constructs widths and starts in the same order as the AB demands
at their two packed endpoints, for every absolute lane and every parallel port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ABWidths

open Compression Compression.PackingData BurstRAM PrimedStackRAM

variable {V H T L : Type} {d c n w : ℕ}
variable [Fintype V] [Fintype H] [Fintype T] [Fintype L]
variable [DecidableEq V] [DecidableEq T] [DecidableEq L]
variable [AddCommGroup H] [AddCommGroup T] [AddCommGroup L]
variable (P : PackingData V H T L d c) (number : P.BundleNumbering) (site : Site V T L ≃ Fin n)
variable (old : Arc V H T L d c → ℕ)

private theorem width_in_fiber (b : Site V T L × Fin d) (z : P.MotifFiber b) :
    P.abWidth number old z.1 = splitWidth (P.bundleWidth old b) (pieceCount d c) (number b z) := by
  obtain ⟨m,h⟩ := z
  subst b
  rfl

private theorem offset_in_fiber (b : Site V T L × Fin d) (z : P.MotifFiber b) :
    pieceStart (P.bundleWidth old b) (pieceCount d c) (number b z).val =
      fieldStart (number b) (fun m ↦ P.abWidth number old m.val) z := by
  rw [prefix_sum, fieldStart, fieldStart]
  apply Finset.sum_congr rfl
  intro i _
  rw [width_in_fiber P number old, Equiv.apply_symm_apply]
  rfl

/-- All AB widths and offsets are computed in one native segment. -/
theorem graph_run (p : Fin 5 → Word w) (m : Memory w) (layout : Layout p (n*d))
    (count : (p 0).val = pieceCount d c)
    (totals : ∀ b : Site V T L × Fin d,
      (m ((p 2).val+(BundleLists.portIndex site b).val)).val = P.bundleWidth old b) :
    let N := (n*d)*pieceCount d c
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 30 (some (Fin.ofNat _ 0)) m (List.replicate N []) = some rs ∧
      ABColumns P number site old p (after m (eventLog rs)) ∧
      Filled p m (after m (eventLog rs)) N ∧ rs.length = N ∧
      RAMBuckets.cost Report.probes rs = 4*N := by
  intro N M
  obtain ⟨rs,hr,hf,_,hn,_,hc⟩ := run p (n*d) m layout.regions
  have size : (n*d)*(p 0).val = N := congrArg ((n*d)*·) count
  refine ⟨rs,size ▸ hr,⟨?_,?_⟩,size ▸ hf,size ▸ hn,size ▸ hc⟩
  all_goals
    intro b j
    let u := BundleLists.portIndex site b
    let s := j.cast count.symm
    have hs : s.val < (p 1).val := s.isLt.trans_le layout.stride
    have hidx : u.val*(p 1).val+s.val < (n*d)*(p 1).val := by
      have h := Nat.mul_le_mul_right (p 1).val u.isLt
      rw [Nat.succ_mul] at h; omega
    have idx (t : Fin 2) : (p (t.natAdd 3) + Fin.ofNat (2^w) (u.val*(p 1).val+s.val)).val =
        (p (t.natAdd 3)).val+u.val*(p 1).val+j.val := by
      have h := layout.outFit t
      have hj : j.val = s.val := rfl
      rw [Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega),Nat.add_assoc,hj]
    have htaddr : (p 2 + Fin.ofNat (2^w) u.val).val = (p 2).val+u.val := by
      have h := layout.totalFit; have hu := u.isLt
      rw [Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨hwidth,hstart⟩ := hf.piece layout.regions u s
    change (after m (eventLog rs) ((p (Fin.natAdd 3 (0 : Fin 2))+Fin.ofNat _ (u.val*(p 1).val+s.val)).val)).val =
      splitWidth (m (p 2+Fin.ofNat _ u.val).val).val (p 0).val s at hwidth
    change (after m (eventLog rs) ((p (Fin.natAdd 3 (1 : Fin 2))+Fin.ofNat _ (u.val*(p 1).val+s.val)).val)).val =
      pieceStart (m (p 2+Fin.ofNat _ u.val).val).val (p 0).val s.val at hstart
    rw [idx 0,htaddr,totals] at hwidth
    rw [idx 1,htaddr,totals] at hstart
    change _ = pieceStart (P.bundleWidth old b) (p 0).val j.val at hstart
    rw [count] at hstart
  · apply hwidth.trans
    rw [width_in_fiber,Equiv.apply_symm_apply]
    exact congrArg (fun q ↦ if j.val < P.bundleWidth old b % q then P.bundleWidth old b / q + 1
      else P.bundleWidth old b / q) count
  · apply hstart.trans
    simpa only [Equiv.apply_symm_apply] using offset_in_fiber P number old b ((number b).symm j)

end CompressorRecords.ABWidths

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundlePrefixRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

theorem events_work (p : Fin 5 → Word w) (mem : Memory w) (i : Word w) :
    countProbes (events p mem i) = 4 ∧ (events p mem i).length = 24 := ⟨rfl, rfl⟩

theorem prefix_succ (p : Fin 5 → Word w) (m : Memory w) (b j : ℕ) :
    prefixSum p m b (j + 1) = prefixSum p m b j + (m ((p 2).val + b * (p 1).val + j)).val :=
  Finset.sum_range_succ ..

private theorem prefix_mono (p : Fin 5 → Word w) (m : Memory w) (b : ℕ) :
    Monotone (prefixSum p m b) := monotone_nat_of_le_succ fun j => by rw [prefix_succ]; omega

private theorem gate_exact (j : Word w) (hj : j.val + 1 < 2 ^ w) :
    gate j = if j.val = 0 then 0 else 1 := by
  have one : (1 : Word w).val = 1 := by
    change 1 % (2 ^ w) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have inc : (j + 1).val = j.val + 1 := by rw [Fin.val_add, one, Nat.mod_eq_of_lt hj]
  have div : (BinaryOp.div.eval (1 : Word w) (j + 1)).val = 1 / (j.val + 1) := by
    change (1 : Word w).val / (j + 1).val % (2 ^ w) = _
    rw [one, inc, Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt (by omega))]
  by_cases h : j.val = 0
  · have d : BinaryOp.div.eval (1 : Word w) (j + 1) = 1 := by
      apply Fin.ext
      rw [div, h, one]
    simp [gate, h, d]
  · have d : BinaryOp.div.eval (1 : Word w) (j + 1) = 0 := by
      apply Fin.ext
      rw [div, Nat.div_eq_of_lt (by omega)]
      rfl
    simp [gate, h, d]

private theorem coord_bound {B k stride b j : ℕ} (hb : b < B) (hj : j < k) (hs : k ≤ stride) :
    b * stride + j < B * stride := by
  have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hb)
  rw [Nat.succ_mul] at h
  omega

private theorem coord_unique {s b a j l : ℕ} (hj : j < s) (hl : l < s)
    (h : b * s + j = a * s + l) : b = a ∧ j = l := by
  have js := Nat.mul_add_mod_of_lt hj (a := b)
  have ls := Nat.mul_add_mod_of_lt hl (a := a)
  have eq : j = l := js.symm.trans ((congrArg (· % s) h).trans ls)
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel (eq ▸ h)), eq⟩


private theorem starts_ne_total {p : Fin 5 → Word w} {B b j u : ℕ}
    (layout : Layout p B) (hb : b < B) (hj : j < (p 0).val) (hu : u < B) :
    (p 3).val + b * (p 1).val + j ≠ (p 4).val + u := by
  have h := coord_bound hb hj layout.size_le_stride
  have dis := layout.startsTotals
  omega

theorem Saved.widths {p : Fin 5 → Word w} {B t : ℕ} {initial mem : Memory w}
    (done : Saved p B t initial mem) (layout : Layout p B) (b j : ℕ)
    (hb : b < B) (hj : j < (p 0).val) :
    mem ((p 2).val + b * (p 1).val + j) = initial ((p 2).val + b * (p 1).val + j) := by
  have h := coord_bound hb hj layout.size_le_stride
  apply done.frame
  · intro a ha l hl
    have bound := coord_bound ha hl layout.size_le_stride
    have apart := layout.widthsStarts
    omega
  · intro a ha
    have apart := layout.widthsTotals
    omega

private theorem saved_step {p : Fin 5 → Word w} {B t : ℕ} {initial mem : Memory w}
    (layout : Layout p B) (fit : ∀ b < B, prefixSum p initial b (p 0).val < 2^w)
    (done : Saved p B t initial mem) (i : Word w) (hi : i.val = t)
    (ht : t < B * (p 0).val) :
    Saved p B (t+1) initial (stepMemory p mem i) := by
  let b := t / (p 0).val
  let j := t % (p 0).val
  have hb : b < B := (Nat.div_lt_iff_lt_mul layout.positive).mpr ht
  have hj : j < (p 0).val := Nat.mod_lt _ layout.positive
  have ht' : t = b * (p 0).val + j := by
    dsimp [b, j]
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hr : (row p i).val = b := by
    change (i.val / (p 0).val) % (2 ^ w) = _
    rw [Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt i.isLt), hi]
  have hp : (pos p i).val = j := by
    change (i.val % (p 0).val) % (2 ^ w) = _
    rw [Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt i.isLt), hi]
  have offBound := coord_bound hb hj layout.size_le_stride
  have wf := layout.widthsFit
  have sf := layout.startsFit
  have tf := layout.totalsFit
  have off : (index p i).val = b * (p 1).val + j := by
    rw [index, Fin.val_add, Fin.val_mul, hr, hp, Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
  have wa : (p 2 + index p i).val = (p 2).val + b * (p 1).val + j := by
    rw [Fin.val_add, off, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
  have sa : (p 3 + index p i).val = (p 3).val + b * (p 1).val + j := by
    rw [Fin.val_add, off, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
  have ta : (p 4 + row p i).val = (p 4).val + b := by
    rw [Fin.val_add, hr, Nat.mod_eq_of_lt (by omega)]
  have wval : width p mem i = initial ((p 2).val + b * (p 1).val + j) := by
    rw [width, wa, done.widths layout b j hb hj]
  have sval : (start p mem i).val = prefixSum p initial b j := by
    have kg := (p 0).isLt
    rw [start, gate_exact _ (by rw [hp]; omega), hp, ta]
    by_cases hzero : j = 0
    · simp [hzero, prefixSum]
    · rw [ite_eq_right hzero, one_mul]
      exact done.totals b hb j (by omega) hj.le (by omega) (.inr ht'.symm)
  have totalFit : prefixSum p initial b (j+1) < 2^w :=
    ((prefix_mono p initial b) (Nat.succ_le_of_lt hj)).trans_lt (fit b hb)
  have tval : (start p mem i + width p mem i).val = prefixSum p initial b (j+1) := by
    rw [Fin.val_add, sval, wval, ← prefix_succ, Nat.mod_eq_of_lt totalFit]
  constructor
  · intro a ha l hl hvisit
    have diff := starts_ne_total layout ha hl hb
    simp only [stepMemory, writeMemory, ta, sa, ite_eq_right diff]
    by_cases eq : (p 3).val + a * (p 1).val + l = (p 3).val + b * (p 1).val + j
    · obtain ⟨rfl, rfl⟩ := coord_unique (hl.trans_le layout.size_le_stride)
        (hj.trans_le layout.size_le_stride) (by omega : a * (p 1).val + l = b * (p 1).val + j)
      rw [ite_eq_left rfl]
      exact sval
    · rw [ite_eq_right eq]
      have hn : a * (p 0).val + l ≠ t := by
        intro same
        obtain ⟨rfl,rfl⟩ := coord_unique hl hj (same.trans ht')
        exact eq rfl
      exact done.starts a ha l hl (by omega)
  · intro a ha q hq hqk hvisit latest
    have diff := Ne.symm (starts_ne_total layout hb hj ha)
    simp only [stepMemory, writeMemory, ta, sa, ite_eq_right diff]
    by_cases same : a = b
    · subst a
      have eq : q = j+1 := by rcases latest with h | h <;> omega
      rw [ite_eq_left rfl, eq]
      exact tval
    · rw [ite_eq_right (fun h => same (Nat.add_left_cancel h))]
      have before : a * (p 0).val + q ≠ t + 1 := by
        intro eq
        have e : a * (p 0).val + (q-1) = b * (p 0).val + j := by omega
        exact same (coord_unique (by omega) hj e).1
      exact done.totals a ha q hq hqk (by omega) (.inl (latest.resolve_right before))
  · intro addr hs ht
    simp only [stepMemory, writeMemory, ta, sa, ite_eq_right (hs b hb j hj),
      ite_eq_right (ht b hb), done.frame addr hs ht]

theorem scan_run (p : Fin 5 → Word w) (B : ℕ) (initial : Memory w) (layout : Layout p B)
    (fit : ∀ b < B, prefixSum p initial b (p 0).val < 2^w)
    (t : ℕ) (ht : t ≤ B * (p 0).val) : ∃ rs, ScanRun p B t initial rs := by
  induction t with
  | zero =>
    refine ⟨[], rfl, rfl, ⟨?_, ?_, fun _ _ _ => rfl⟩, rfl, by simp, rfl⟩ <;> intros <;> omega
  | succ t ih =>
    obtain ⟨rs, prev⟩ := ih (by omega)
    let i := Fin.ofNat (2 ^ w) t
    let mem := after initial (eventLog rs)
    let r : Report w := ⟨events p mem i, some (i + 1)⟩
    have hbound := Nat.mul_le_mul_left B layout.size_le_stride
    have hw := layout.widthsFit
    have hv : i.val = t := Nat.mod_eq_of_lt (by omega)
    have inc : i+1 = Fin.ofNat (2 ^ w) (t+1) := by
      apply Fin.ext
      simp [i, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
    have afterBoth : after initial (eventLog (rs ++ [r])) = stepMemory p mem i := by
      simp only [eventLog, List.flatMap_append, List.flatMap_singleton, after, List.foldl_append, mem]
      rfl
    refine ⟨rs ++ [r], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.replicate_succ', PrimedSchedule.runSegment_append, prev.executed]
      simp only [Option.bind_some, prev.cursor, runSegment, Option.map_some]
      change (match execute ((template visit 0).instantiate w p).program 25
          (((template visit 0).instantiate w p).program.start i) mem [] with
        | none => none | some s => some [s]).map (rs ++ ·) = _
      rw [native p mem i]
      rfl
    · rw [endState_append, prev.cursor]
      exact congrArg some inc
    · rw [afterBoth]
      exact saved_step layout fit prev.saved i hv ht
    · simp [prev.length]
    · intro s hs
      rcases List.mem_append.mp hs with he | he
      · exact prev.work s he
      · obtain rfl := List.mem_singleton.mp he
        exact events_work p mem i
    · have hp : r.probes = 4 := (events_work p mem i).1
      rw [RAMBuckets.cost_append, prev.cost, RAMBuckets.cost, hp, RAMBuckets.cost, Nat.mul_succ]

/-- A single fixed program scans all `B*k` entries. Only input width sums
must fit in a word. Every row total is initialized by the worker itself. -/
theorem full_run (p : Fin 5 → Word w) (B : ℕ) (initial : Memory w) (layout : Layout p B)
    (fit : ∀ b < B, prefixSum p initial b (p 0).val < 2^w) :
    ∃ rs, FullRun p B initial rs := by
  obtain ⟨rs, run⟩ := scan_run p B initial layout fit (B * (p 0).val) (le_refl _)
  refine ⟨rs, run, ?_, ?_, run.saved.frame⟩
  · intro b hb j hj
    exact run.saved.starts b hb j hj (coord_bound hb hj (le_refl _))
  · intro b hb
    have bound := Nat.mul_le_mul_right (p 0).val (Nat.succ_le_of_lt hb)
    rw [Nat.succ_mul] at bound
    exact run.saved.totals b hb (p 0).val layout.positive (le_refl _) bound (.inl rfl)

end CompressorRecords.BundlePrefixRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundlePrefixGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

private theorem prefix_total {B k : ℕ} {S : Type*} {F : S → Type*} [∀ b, Fintype (F b)]
    (index : S ≃ Fin B) (number : ∀ b, F b ≃ Fin k) (width : ∀ b, F b → ℕ)
    (p : Fin 5 → Word w) (m : Memory w) (read : Widths index number width p m) (b : S) :
    prefixSum p m (index b).val k = ∑ x, width b x := by
  rw [prefixSum, ← Fin.sum_univ_eq_sum_range, ← (number b).symm.sum_comp (width b)]
  exact Finset.sum_congr rfl (fun j _ ↦ read b j)

private theorem prefix_start {B k : ℕ} {S : Type*} {F : S → Type*} (index : S ≃ Fin B)
    (number : ∀ b, F b ≃ Fin k) (width : ∀ b, F b → ℕ) (p : Fin 5 → Word w) (m : Memory w)
    (read : Widths index number width p m) (b : S) (x : F b) :
    prefixSum p m (index b).val (number b x).val = fieldStart (number b) (width b) x := by
  rw [prefixSum, ← Fin.sum_univ_eq_sum_range, fieldStart]
  exact Finset.sum_congr rfl (fun j _ ↦ read b (j.castLE (number b x).isLt.le))

/-- Execute the full row scan with a bound on the mathematical sum, recovering
every source-field start and total at its physical address. -/
theorem numbered_run {B k : ℕ} {S : Type*} {F : S → Type*} [∀ b, Fintype (F b)] (index : S ≃ Fin B)
    (number : ∀ b, F b ≃ Fin k) (width : ∀ b, F b → ℕ) (p : Fin 5 → Word w) (m : Memory w)
    (layout : BundlePrefixRAM.Layout p B) (hk : (p 0).val = k) (read : Widths index number width p m)
    (fit : ∀ b, (∑ x, width b x) < 2^w) :
    ∃ rs, FullRun p B m rs ∧ Starts index number width p (after m (eventLog rs)) ∧
      ∀ b, (after m (eventLog rs) ((p 4).val+(index b).val)).val = ∑ x, width b x := by
  have fits (b : ℕ) (hb : b < B) : prefixSum p m b (p 0).val < 2^w := by
    let s := index.symm ⟨b,hb⟩
    have he : (index s).val = b := congrArg Fin.val (index.apply_symm_apply _)
    rw [hk, ← he, prefix_total index number width p m read s]
    exact fit s
  obtain ⟨rs,run⟩ := full_run p B m layout fits
  refine ⟨rs,run,fun b x ↦ ?_,fun b ↦ ?_⟩
  · exact (run.starts _ (index b).isLt _ (hk ▸ (number b x).isLt)).trans
      (prefix_start index number width p m read b x)
  · exact (run.totals _ (index b).isLt).trans (hk ▸ prefix_total index number width p m read b)

private theorem slot_lt {B k stride b j : ℕ} (hb : b < B) (hj : j < k) (hk : k ≤ stride) :
    b * stride + j < B * stride := by
  have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hb)
  rw [Nat.succ_mul] at h
  omega

theorem Outside.preserve {p : Fin 5 → Word w} {B base size : ℕ} {m : Memory w} {rs}
    (h : Outside p B base size) (layout : BundlePrefixRAM.Layout p B) (run : FullRun p B m rs)
    (j : ℕ) (hj : j < size) : after m (eventLog rs) (base+j) = m (base+j) := by
  apply run.frame
  · intro b hb l hl
    have := slot_lt hb hl layout.size_le_stride
    have := h.starts.outside hj
    omega
  · intro b hb
    have := h.totals.outside hj
    omega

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

/-- Given the actual output rows of the width scatter, execute the thick and
CD prefix scans in sequence. The final tables retain every live sorted width,
its offset in the corresponding concatenation, and the row's total. -/
theorem prefix_runs (s t u : Fin 5 → Word w) (layout : RowLayout s t u A n d c)
    (m : Memory w)
    (th : ∀ b i, (m ((BundleWidthScatter.rowBase s site (.inl b)).val+i.val)).val = old ((dd b).symm i).1.1)
    (mo : ∀ b i, (m ((BundleWidthScatter.rowBase s site (.inr b)).val+i.val)).val = old ((cd b).symm i).1.1)
    (thFit : ∀ b, P.bundleWidth old b < 2^w) (moFit : ∀ b, motifTotal P old b < 2^w) :
    ∃ ts us, Completed P site old dd cd t u m ts us := by
  let idx := portIndex site (d := d)
  have thWidth : Widths idx dd (thickWidth P old) t m := by
    intro b i
    have h := th b i
    rw [BundleWidthScatter.rowBase_val site layout.scatter, show (bucketIndex site (.inl b)).val = (idx b).val from rfl] at h
    simpa only [layout.thickBase,layout.thickStride] using h
  have cdWidth : Widths idx cd (motifWidth P old) u m := by
    intro b i
    have h := mo b i
    rw [BundleWidthScatter.rowBase_val site layout.scatter, show (bucketIndex site (.inr b)).val = n*d+(idx b).val from rfl,
      Nat.add_mul, ← Nat.add_assoc] at h
    simpa only [layout.motifBase,layout.motifStride] using h
  obtain ⟨ts,ht,st,tt⟩ := numbered_run idx dd (thickWidth P old) t m layout.thick layout.thickSize thWidth thFit
  let mid := after m (eventLog ts)
  have cdMid : Widths idx cd (motifWidth P old) u mid := by
    intro b i
    have hs := slot_lt (idx b).isLt i.isLt (layout.motifSize ▸ layout.motif.size_le_stride)
    dsimp only [mid]
    rw [Nat.add_assoc, layout.keepMotif.preserve layout.thick ht _ hs, ← Nat.add_assoc]
    exact cdWidth b i
  obtain ⟨us,hu,su,tu⟩ := numbered_run idx cd (motifWidth P old) u mid layout.motif layout.motifSize cdMid moFit
  refine ⟨ts,us,ht,hu,?_,?_,?_,su,?_,tu⟩
  · intro b i
    have hlt : i.val < (t 0).val := by rw [layout.thickSize]; exact i.isLt
    have hs := slot_lt (idx b).isLt hlt layout.thick.size_le_stride
    rw [Nat.add_assoc, layout.keepThick.preserve layout.motif hu _ hs, ← Nat.add_assoc]
    dsimp only [mid]
    rw [ht.saved.widths layout.thick _ _ (idx b).isLt hlt]
    exact thWidth b i
  · intro b i
    rw [hu.saved.widths layout.motif _ _ (idx b).isLt (by rw [layout.motifSize]; exact i.isLt)]
    exact cdMid b i
  · intro b x
    have hs := slot_lt (idx b).isLt (dd b x).isLt (layout.thickSize ▸ layout.thick.size_le_stride)
    rw [Nat.add_assoc, layout.keepStarts.preserve layout.motif hu _ hs, ← Nat.add_assoc]
    exact st b x
  · intro b
    rw [layout.keepTotals.preserve layout.motif hu _ (idx b).isLt]
    exact tt b

theorem motifTotal_le (hc : 2 ≤ c) (W : ℕ) (hW : ∀ a, old a ≤ W) (b : _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.Port V Tag L d) :
    motifTotal P old b ≤ pieceCount d c * W := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x : P.MotifFiber b ↦ fun _ ↦ hW x.1.1)
  simpa [motifTotal, P.card_motifs_bundle hc] using h

/-- Scatter each old port once, then visit each occupied width cell exactly
once across the two prefix scans. Their combined call-plus-probe count is ten
times the number of old ports. A uniform bound on the old widths suffices. -/
theorem scatter_prefix_runs (arcs : Arc V H Tag L d c ≃ Fin A) (hc : 2 ≤ c)
    (s t u : Fin 5 → Word w) (layout : RowLayout s t u A n d c)
    (m : Memory w) (stored : BundleWidthScatter.RankedInput P cd dd arcs site s m old)
    (W : ℕ) (bound : ∀ a, old a ≤ W) (fit : pieceCount d c * W < 2^w) :
    let M := (PrimedStackRAM.template BundleWidthScatter.visit 0).instantiate w s
    ∃ ws ts us, let scattered := after m (eventLog ws)
      runSegment M.program 19 (some 0) m (List.replicate A []) = some ws ∧
      endState (some 0) ws = some (Fin.ofNat _ A) ∧ BundleWidthScatter.Filled s m scattered A ∧
      ws.length = A ∧ (∀ r ∈ ws, r.events.length = 18 ∧ r.probes = 4) ∧
      Completed P site old dd cd t u scattered ts us ∧
      RAMBuckets.cost Report.probes ws + RAMBuckets.cost Report.probes ts + RAMBuckets.cost Report.probes us = 10*A := by
  obtain ⟨ws,wr,we,wd,wl,ww,wcost,wth,wmo⟩ :=
    BundleWidthScatter.graph_run P cd dd arcs site s m old layout.scatter stored
  have hsmall : 2^c*d/4 ≤ pieceCount d c := by unfold pieceCount; omega
  have hth (b : _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.Port V Tag L d) : P.bundleWidth old b < 2^w :=
    ((P.bundleWidth_le hc old bound b).trans (Nat.mul_le_mul_right W hsmall)).trans_lt fit
  obtain ⟨ts,us,done⟩ := prefix_runs P site old dd cd s t u layout _ wth wmo hth
    (fun b ↦ (motifTotal_le P old hc W bound b).trans_lt fit)
  refine ⟨ws,ts,us,wr,we,wd,wl,ww,done,?_⟩
  let e : Arc V H Tag L d c ≃ Fin ((n*d)*(2^c*d)) :=
    ((portIndex site).prodCongr (((bitWordFinEquiv c).prodCongr P.slotLabel).trans finProdFinEquiv)).trans finProdFinEquiv
  have card : (n*d)*(2^c*d) = A := by simpa using Fintype.card_congr (e.symm.trans arcs)
  rw [wcost,done.thick.cost,done.motif.cost,layout.thickSize,layout.motifSize]
  have size := BundleKeys.bundle_row_lengths_add (d := d) hc
  calc
    5*A + 5*(n*d*(2^c*d/4)) + 5*(n*d*pieceCount d c) =
      5*A + 5*(n*d*(2^c*d/4+pieceCount d c)) := by ring
    _ = 10*A := by rw [size,card]; omega

end CompressorRecords.BundlePrefixGraph

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandWidths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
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

private theorem out_bounds {p : Fin 5 → Word w} (L : ABWidths.Layout p B)
    (t : Fin 2) (i : ℕ) (hi : i<B*(p 0).val) :
    (p (t.natAdd 3)).val ≤ (ABWidths.address p t (Fin.ofNat _ i)).val ∧
    (ABWidths.address p t (Fin.ofNat _ i)).val < (p (t.natAdd 3)).val + B*(p 1).val := by
  have hf := L.regions.fits
  have hiw := hi.trans_le hf
  have hr : i/(p 0).val < B := (Nat.div_lt_iff_lt_mul L.positive).mpr hi
  have hs : i%(p 0).val < (p 1).val := (Nat.mod_lt _ L.positive).trans_le L.stride
  have hprod := Nat.mul_le_mul_right (p 1).val hr
  rw [Nat.succ_mul] at hprod
  have ho : (i/(p 0).val)*(p 1).val + i%(p 0).val < B*(p 1).val := by omega
  have htotal := L.outFit t
  have hrv : (ABWidths.row p (Fin.ofNat _ i)).val = i/(p 0).val := by
    change (i%(2^w)/(p 0).val)%(2^w) = _
    rw [Nat.mod_eq_of_lt hiw, Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt hiw)]
  have hsv : (ABWidths.rank p (Fin.ofNat _ i)).val = i%(p 0).val := by
    change (i%(2^w)%(p 0).val)%(2^w) = _
    rw [Nat.mod_eq_of_lt hiw,Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt hiw)]
  rw [ABWidths.address, Fin.val_add,Fin.val_add,Fin.val_mul,hrv,hsv,Nat.mod_add_mod,
    Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem frame {p : Fin 5 → Word w} {m m' : Memory w} (layout : ABWidths.Layout p B)
    (h : ABWidths.Filled p m m' (B*(p 0).val)) {base length : ℕ} (apart : Outside p B base length)
    {addr : ℕ} (lo : base ≤ addr) (hi : addr < base+length) : m' addr = m addr := by
  apply h.frame
  intro t j hj e
  change addr = (ABWidths.address p t (Fin.ofNat (2^w) j)).val at e
  obtain ⟨hl,hu⟩ := out_bounds layout t j hj
  rcases apart t with a|a <;> omega

private theorem slot_bound {b j B s k : ℕ} (hb : b<B) (hj : j<k) (h : k ≤ s) :
    b*s+j < B*s := by
  have hm := Nat.mul_le_mul_right s hb
  rw [Nat.succ_mul] at hm
  omega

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

/-- A fixed scan gives both sides of the input to every demand motif and the
two orderings needed by the AB-copy kernel at its endpoints. -/
theorem complete (t u p : Fin 5 → Word w) (initial : Memory w) {ts us : List (Report w)}
    (h : BundlePrefixGraph.Completed P site old dd cd t u initial ts us)
    (layout : ABWidths.Layout p (n*d)) (count : (p 0).val = pieceCount d c)
    (total : p 2 = t 4)
    (thickStride : 2^c*d/4 ≤ (t 1).val) (cdStride : pieceCount d c ≤ (u 1).val)
    (apart : ∀ z ∈ [t,u], ∀ i ∈ ([2,3] : List (Fin 5)), Outside p (n*d) (z i).val ((n*d)*(z 1).val)) :
    let mem := after (after initial (eventLog ts)) (eventLog us)
    let N := n*d*pieceCount d c
    let M := (template ABWidths.visit 0).instantiate w p
    ∃ rs, runSegment M.program 30 (some (Fin.ofNat _ 0)) mem (List.replicate N []) = some rs ∧
      Stored P site old dd cd t u p (after mem (eventLog rs)) ∧ rs.length = N ∧
      RAMBuckets.cost Report.probes rs = 4*N := by
  intro mem N M
  have totals : ∀ b, (mem ((p 2).val+(portIndex site b).val)).val = P.bundleWidth old b := total ▸ h.thickTotals
  obtain ⟨rs,hr,hab,hf,hl,cost⟩ := ABWidths.graph_run P cd site old p mem layout count totals
  have hf' : ABWidths.Filled p mem (after mem (eventLog rs)) (n*d*(p 0).val) := count ▸ hf
  have keep (z : Fin 5 → Word w) (hz : z ∈ [t,u]) (i : Fin 5) (hi : i ∈ ([2,3] : List (Fin 5)))
      (b : Site V T L × Fin d) (j : ℕ) (hj : j < (z 1).val) :
      after mem (eventLog rs) ((z i).val+(portIndex site b).val*(z 1).val+j) =
        mem ((z i).val+(portIndex site b).val*(z 1).val+j) := by
    apply frame layout hf' (apart z hz i hi)
    · omega
    · have hb := slot_bound (portIndex site b).isLt hj le_rfl
      omega
  refine ⟨rs,hr,⟨?_,?_,?_,?_,hab⟩,hl,cost⟩
  · intro b j; rw [keep t (by simp) 2 (by simp) b j.val (j.isLt.trans_le thickStride)]; exact h.thickWidths b j
  · intro b j; rw [keep u (by simp) 2 (by simp) b j.val (j.isLt.trans_le cdStride)]; exact h.motifWidths b j
  · intro b x
    rw [keep t (by simp) 3 (by simp) b (dd b x).val ((dd b x).isLt.trans_le thickStride)]
    exact h.thickStarts b x
  · intro b x
    rw [keep u (by simp) 3 (by simp) b (cd b x).val ((cd b x).isLt.trans_le cdStride)]
    exact h.motifStarts b x

/-- Scatter the ranked actual widths, compute both old-field prefix rectangles, and
then materialize the AB widths. These four segments use one post-memory after
another. Their combined cost is ten units per old port plus four per motif. -/
theorem from_ranked_input {A : ℕ} (arcs : Arc V H T L d c ≃ Fin A) (hc : 2 ≤ c)
    (s t u p : Fin 5 → Word w) (oldLayout : BundlePrefixGraph.RowLayout s t u A n d c)
    (m : Memory w) (ranked : BundleWidthScatter.RankedInput P cd dd arcs site s m old)
    (W : ℕ) (bound : ∀ e, old e ≤ W) (fit : pieceCount d c*W < 2^w)
    (layout : ABWidths.Layout p (n*d)) (count : (p 0).val = pieceCount d c) (total : p 2=t 4)
    (apart : ∀ z ∈ [t,u], ∀ i ∈ ([2,3] : List (Fin 5)), Outside p (n*d) (z i).val ((n*d)*(z 1).val)) :
    let S := (template BundleWidthScatter.visit 0).instantiate w s
    let M := (template ABWidths.visit 0).instantiate w p
    ∃ ws ts us rs, let scattered := after m (eventLog ws)
      let prefixed := after (after scattered (eventLog ts)) (eventLog us)
      runSegment S.program 19 (some 0) m (List.replicate A []) = some ws ∧
      BundlePrefixGraph.Completed P site old dd cd t u scattered ts us ∧
      runSegment M.program 30 (some (Fin.ofNat _ 0)) prefixed (List.replicate (n*d*pieceCount d c) []) = some rs ∧
      Stored P site old dd cd t u p (after prefixed (eventLog rs)) ∧
      RAMBuckets.cost Report.probes ws + RAMBuckets.cost Report.probes ts +
        RAMBuckets.cost Report.probes us + RAMBuckets.cost Report.probes rs =
          10*A + 4*(n*d*pieceCount d c) := by
  intro S M
  obtain ⟨ws,ts,us,hr,_,_,_,_,done,hcost⟩ :=
    BundlePrefixGraph.scatter_prefix_runs P site old dd cd arcs hc s t u oldLayout m ranked W bound fit
  have ht : 2^c*d/4 ≤ (t 1).val := oldLayout.thickSize ▸ oldLayout.thick.size_le_stride
  have hu : pieceCount d c ≤ (u 1).val := oldLayout.motifSize ▸ oldLayout.motif.size_le_stride
  obtain ⟨rs,hab,stored,_,habcost⟩ :=
    complete P site old dd cd t u p _ done layout count total ht hu apart
  exact ⟨ws,ts,us,rs,hr,done,hab,stored,congrArg₂ (·+·) hcost habcost⟩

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedyPhases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # External state transfer between the shrinking assignment passes -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy

variable {w N width d : ℕ} {V A : Type*}

theorem assignment_exists (L : WalkLayout w N width) (T : PortTables w) (G : SlotGraph V d)
    (order : V ≃ Fin N) (rows : OperandRows d) (arity n : ℕ) (m : Memory w)
    (encode : A → Word w) (label : V → A) (labels : T.labels = Fin.ofNat _ L.origin)
    (rep : T.Represents G order m) (space : L.limit < 2 ^ w) (outside : GraphOutside (d := d) L T order)
    (size : ∀ i : Fin N, (rowWords T G order (order.symm i) rows).length = width)
    (reader : L.Pass (L.initialMemory (fun i => rowWords T G order (order.symm i) rows) m)
      arity n encode order label) : Nonempty (Assignment L T G order rows arity n m encode label) := by
  obtain ⟨prep, hp, hend, hm, hl, hc, hw⟩ :=
    Relocated.prepare_directory L T G order rows m labels rep space outside size
  rw [← hm] at reader
  obtain ⟨reads, hr, hrend, hmem, hlen, hwork⟩ := reader
  exact ⟨⟨prep, reads, hp, hend, hm, hc, hl, hw, hr, hrend, hmem, hlen, hwork⟩⟩

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkTagColumn
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

theorem row_after (p : Fin 5 → Word w) (i : Word w) (m : Memory w) :
    after m (row p i m).events = writeMemory m (p 1+i) (extract p (m (p 0+i).val)) := rfl

theorem row_native (p : Fin 5 → Word w) (i : Word w) (m : Memory w) :
    let P := (extractPass.table.instantiate w p).program
    execute P 14 (P.start i) m [] = some (row p i m) := by
  let M := (template extractOps 0).instantiate w p
  change execute M.program (1+extractOps.length) ⟨M.entry, i, fun _ ↦ 0, fun _ ↦ 0⟩ m [] = _
  rw [execute_template]
  simp (config := {decide := true}) [extractOps, run, Op.run, Op.effect, Function.update, BinaryOp.eval,
    row, extract, Report.prepend]

theorem zero_native (p : Fin 5 → Word w) (i : Word w) (m : Memory w) :
    let P := (zeroPass.table.instantiate w p).program
    execute P 5 (P.start i) m [] = some (zeroRow p) := by
  let M := (template zeroOps 0).instantiate w p
  change execute M.program (1+zeroOps.length) ⟨M.entry, i, fun _ ↦ 0, fun _ ↦ 0⟩ m [] = _
  rw [execute_template]
  simp (config := {decide := true}) [zeroOps, run, Op.run, Op.effect, Function.update, zeroRow,
    Report.prepend]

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

theorem scan_work (p : Fin 5 → Word w) (i n : ℕ) (m : Memory w) :
    let rs := scan p i n m
    rs.length = n ∧ RAMBuckets.cost Report.probes rs = 3*n ∧
    ∀ r ∈ rs, r.events.length = 13 ∧ r.probes = 2 ∧ choiceBits r.events = [] := by
  induction n generalizing i m with
  | zero => exact ⟨rfl, rfl, by simp [scan]⟩
  | succ n ih =>
    let r := row p (i : Word w) m
    obtain ⟨hl,hc,hw⟩ := ih (i+1) (after m r.events)
    refine ⟨congrArg Nat.succ hl, ?_, ?_⟩
    · change 1+2+RAMBuckets.cost _ _ = _
      rw [hc]; omega
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | ht
      · exact ⟨rfl,rfl,rfl⟩
      · exact hw _ ht

private theorem scan_after (p : Fin 5 → Word w) (i n : ℕ) (m : Memory w) :
    after m (eventLog (scan p i (n+1) m)) =
      after (after m (row p (i : Word w) m).events)
        (eventLog (scan p (i+1) n (after m (row p (i : Word w) m).events))) :=
  List.foldl_append

theorem scan_outside (p : Fin 5 → Word w) (i n : ℕ) (m : Memory w) (v : ℕ)
    (away : ∀ j, i ≤ j → j < i+n → v ≠ cell (p 1) j) :
    after m (eventLog (scan p i n m)) v = m v := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih =>
    rw [scan_after, ih _ _ (fun j lo hi ↦ away j (by omega) (by omega)), row_after]
    exact ite_eq_right (away i le_rfl (by omega))

private theorem cell_inj (base : Word w) {i j : ℕ} (hi : i < 2^w) (hj : j < 2^w)
    (e : cell base i = cell base j) : i = j := by
  have h : (i : Word w) = (j : Word w) :=
    add_left_cancel (Fin.ext e : base+(i : Word w) = base+(j : Word w))
  have hv : i % (2^w) = j % (2^w) := congrArg Fin.val h
  simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hv

theorem scan_read {p : Fin 5 → Word w} {B : ℕ} (reg : Regions p B)
    (i n : ℕ) (m : Memory w) (bound : i+n ≤ B) (j : ℕ) (lo : i ≤ j) (hi : j < i+n) :
    after m (eventLog (scan p i n m)) (cell (p 1) j) = extract p (m (cell (p 0) j)) := by
  induction n generalizing i m with
  | zero => omega
  | succ n ih =>
    rw [scan_after]
    rcases eq_or_lt_of_le lo with rfl | h
    · rw [scan_outside _ _ _ _ _ (fun k hk hlt eqn ↦ by
        have he := cell_inj (p 1) (by have := reg.fits; omega) (by have := reg.fits; omega) eqn
        omega), row_after]
      exact ite_eq_left rfl
    · rw [ih _ _ (by omega) (by omega) (by omega), row_after]
      exact congrArg (extract p) (ite_eq_right (reg.source j i (by omega) (by omega)))

private theorem after_reports (p : Fin 5 → Word w) (B : ℕ) (m : Memory w) :
    after m (eventLog (reports p B m)) = writeMemory (after m (eventLog (scan p 0 B m))) (p 2) 0 := by
  simp only [reports, eventLog, List.flatMap_append, after, List.foldl_append]
  rfl

theorem scan_result (p : Fin 5 → Word w) (B : ℕ) (m : Memory w) (reg : Regions p B) : Result p B m := by
  obtain ⟨hl,hc,hw⟩ := scan_work p 0 B m
  constructor
  · simpa using scan_native p 0 B m
  · dsimp only
    rw [runSegment, zero_native]
    rfl
  · intro i hi
    rw [after_reports, writeMemory, ite_eq_right (reg.zero i hi)]
    exact scan_read reg 0 B m (by omega) i (by omega) (by omega)
  · rw [after_reports, writeMemory, ite_eq_left rfl]
  · intro v hv h
    rw [after_reports, writeMemory, ite_eq_right hv]
    exact scan_outside p 0 B m v (fun j _ hlt ↦ h j (by omega))
  · simp [reports, hl]
  · rw [reports, RAMBuckets.cost_append, hc]
    rfl
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨he,hp,hb⟩ := hw r hr
      exact ⟨he.le,hp.le,hb⟩
    · rcases List.mem_singleton.mp hr with rfl
      exact ⟨show 4 ≤ 13 by decide,show 1 ≤ 2 by decide,rfl⟩

/-- The tag is the binary field directly above the residual lane. -/
theorem packedTagNumber {a g : ℕ} (x : BitWord (packingLaneBits a g)) :
    (bitWordFinEquiv _ x).val / 2^g % 2^(Shrink.J a) =
      (bitWordFinEquiv _ (packingFields a g x).2.2.1).val := by
  rw [Shrink.packingFields_number]
  let high := Shrink.join a (bitWordFinEquiv _ (packingFields a g x).1).val
    (bitWordFinEquiv _ (packingFields a g x).2.1).val
  let tag := bitWordFinEquiv _ (packingFields a g x).2.2.1
  let lane := bitWordFinEquiv _ (packingFields a g x).2.2.2
  change (high * 2^(Shrink.J a + g) + (tag.val * 2^g + lane.val)) / 2^g % 2^(Shrink.J a) = tag.val
  rw [show high * 2^(Shrink.J a + g) + (tag.val * 2^g + lane.val) =
    2^g * (high * 2^(Shrink.J a) + tag.val) + lane.val by rw [pow_add]; ring,
    Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt lane.isLt, Nat.add_zero]
  exact Nat.mul_add_mod_of_lt tag.isLt

private theorem extract_val (p : Fin 5 → Word w) (x : Word w) :
    (extract p x).val = x.val / (p 3).val % (p 4).val := by
  have h := (Nat.div_le_self x.val (p 3).val).trans_lt x.isLt
  simp only [extract, BinaryOp.eval, Fin.val_ofNat, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt h)]

/-- The emitted increments are exactly the tag fields used by the ordered
shrinking construction, with an initialized external zero operand. -/
theorem extract_directory (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w)
    (dst zero : Word w) (m : Memory w) (rep : T.Represents X m)
    (fullFit : packingLaneBits a g ≤ w)
    (reg : Regions (params T a g dst zero) (Fintype.card X.Base * 2^a)) :
    let p := params T a g dst zero
    let B := Fintype.card X.Base * 2^a
    Result p B m ∧ ∀ e : X.Base × Fin (2^a),
      after m (eventLog (reports p B m)) (dst+IncidenceDirectory.basePort X e).val =
        tagWord (radices_fit fullFit).2.2 ((packingFields a g) (X.slots.displacement e)).2.2.1 := by
  let p := params T a g dst zero
  have hr := scan_result p _ m reg
  refine ⟨hr, ?_⟩
  intro e
  let i := IncidenceDirectory.baseOrder X e
  have hs : cell (p 0) i.val = (T.shift+IncidenceDirectory.basePort X e).val := by
    rw [IncidenceDirectory.basePort_number]; rfl
  have hd : cell (p 1) i.val = (dst+IncidenceDirectory.basePort X e).val := by
    rw [IncidenceDirectory.basePort_number]; rfl
  rw [← hd, hr.readback _ i.isLt, hs, rep.shift]
  apply Fin.ext
  rw [extract_val, tagWord_val]
  obtain ⟨hg,hj,_⟩ := radices_fit fullFit
  have hx := (bitWordFinEquiv _ (X.slots.displacement e)).isLt.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) fullFit)
  change (_ % 2^w) / (2^g % 2^w) % (2^(Shrink.J a) % 2^w) = _
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt hj]
  exact packedTagNumber _

end CompressorRecords.ShrinkTagColumn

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


/-- Build the native color and offset setup in arbitrary scratch memory. The
input comprises exactly the old represented incidence table and the fresh range. -/
theorem build (X : ShrinkingState a g) (T : IncidenceDirectory w) (origin : ℕ) (m : Memory w)
    (rep : T.Represents X m) (old : OldBelow X T origin)
    (room : greedyStop origin (Fintype.card X.Base) a < 2 ^ w) : Nonempty (Run X T origin m) := by
  let n := Fintype.card X.Base
  let L := colorLayout w origin n a room
  let K := tagLayout w origin n a room
  let C := colorTables T origin n a
  let U := tagTables T origin n a
  let dst := CursorRAM.encode w (shiftBase origin n a)
  let zero := CursorRAM.encode w (zeroCell origin n a)
  let projected := projectedMemory X T origin m
  have hb := bounds origin n a
  change origin + n ≤ _ ∧ _ at hb
  change greedyStop origin n a < 2 ^ w at room
  have hr : origin < 2 ^ w := by omega
  have colorFit := colorFits origin n a w Fintype.card_pos room
  have degreeFit : 2 ^ a < 2 ^ w := by omega
  have baseFit := old.baseFits.trans hr.le
  have laneFit := old.laneFits hr
  have hw := (ShrinkTagColumn.radices_fit laneFit).2.2
  obtain ⟨projRun, projectedSlots⟩ := ShrinkTagColumn.extract_directory X T dst zero m rep laneFit (region X T origin old room)
  have preBelow : ∀ z < origin, projected z = m z :=
    fun z hz => projection_frame X T origin m room projRun z (by change z < shiftBase origin n a; omega)
  have preRep := old.preserve rep preBelow
  have hsC : L.limit < 2 ^ w := by change offsetBase origin n a < 2 ^ w; omega
  obtain ⟨colors⟩ := assignment_exists L C X.slots.base X.baseIndex (colorOperandRows (2 ^ a)) 1 (2 * 2 ^ a) projected
    (fun v : Fin (Shrink.colors a) => CursorRAM.encode w v.val) ((orderedDyadicPacking X.slots X.baseIndex).color) rfl
    (tables_rep preRep _ _ _ degreeFit baseFit) hsC (old.graphOutside L le_rfl _ _ _)
    (fun i => rowWords_color_length _ _ _ _) (WalkLayout.color_read_prepared L C X.slots.base X.baseIndex projected rfl colorFit)
  have colorBelow : ∀ z < origin, colors.post z = m z :=
    fun z hz => (colors.frame z (.inl hz)).trans (preBelow z hz)
  have hsK : K.limit < 2 ^ w := by change shiftBase origin n a < 2 ^ w; omega
  have zval : zero.val = zeroCell origin n a := Nat.mod_eq_of_lt (Nat.lt_of_succ_lt room)
  have zfar : K.limit ≤ zero.val := by rw [zval]; change shiftBase origin n a ≤ shiftBase origin n a + _; omega
  have sfar (e : X.Base × Fin (2 ^ a)) : K.limit ≤ (dst + IncidenceDirectory.basePort X e).val := by
    rw [shifted_port X origin room e]; change shiftBase origin n a ≤ shiftBase origin n a + _; omega
  have kl : L.limit ≤ K.limit := by change offsetBase origin n a ≤ shiftBase origin n a; omega
  have data : WalkLayout.OffsetData K U X.baseIndex hw (projectedTag X) colors.post := by
    constructor
    · exact (colors.frame zero.val (.inr (kl.trans zfar))).trans projRun.zero
    · exact Or.inr zfar
    · intro e
      exact (colors.frame _ (.inr (kl.trans (sfar e)))).trans (projectedSlots e)
    · exact fun e => Or.inr (sfar e)
  have hcard := packingTagBits_sufficient (2 ^ a)
  obtain ⟨offsets⟩ := assignment_exists K U X.slots.base X.baseIndex (tagOperandRows (2 ^ a)) 4
    (WalkLayout.tagCount (2 ^ a)) colors.post (tagWord hw) ((orderedDyadicPacking X.slots X.baseIndex).offset)
    rfl (tables_rep (old.preserve rep colorBelow) _ _ _ degreeFit baseFit) hsK
    (old.graphOutside K (by change origin ≤ offsetBase origin n a; omega) _ _ _)
    (fun i => by rw [rowWords_tag_length, tagTests_length, Nat.mul_comm])
    (WalkLayout.tag_read_prepared K U X.slots.base X.baseIndex colors.post rfl (projectedTag X) hw hcard data)
  exact ⟨⟨room, old, rep, hw, projRun, colors, offsets⟩⟩


end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkPlacement
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Four consecutive placement columns for a shrinking pass

The two short greedy columns are indexed by old base vertex. The mate and
shift columns are indexed by old base port. The output rectangles are
indexed by all old sites. These separate extents allow the four rectangles
to begin immediately after the old directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkPlacement

open BurstRAM Compression PrimedStackRAM ShrinkRAM

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w)
local notation "N" => Fintype.card X.Base
local notation "S" => N*2^(packingLaneBits a g)
local notation "D" => (2:ℕ)^a
local notation "C" => Shrink.colors a
local notation "J" => Shrink.J a

variable (color offset : Word w) (base : ℕ) (layout : Bool)
local notation "p" => bank X T color offset base layout

theorem params (room : stop X base < 2^w) : Params p a C J g layout := by
  have hsite : S < 2^w := by change base+4*S < _ at room; omega
  have hp : 2^(packingLaneBits a g) < 2^w := (Nat.le_mul_of_pos_left _ (Fintype.card_pos : 0 < N)).trans_lt hsite
  have fit (j : ℕ) (hj : j ≤ packingLaneBits a g) : 2^j < 2^w :=
    (Nat.pow_le_pow_right Nat.zero_lt_two hj).trans_lt hp
  have hg := fit g (by simp only [packingLaneBits]; omega)
  have hj := fit J (by simp only [packingLaneBits,Shrink.J]; omega)
  have hd := fit a (by simp only [packingLaneBits]; omega)
  have hc := fit C (by simp only [packingLaneBits,Shrink.colors]; omega)
  have hlow := fit (J+g) (by simp only [packingLaneBits,Shrink.J]; omega)
  have hc' := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hc
  have he : C-1 < 2^w := (Nat.sub_le ..).trans_lt (hc'.trans Nat.lt_two_pow_self)
  have h2 : 2 < 2^w := (Nat.pow_le_pow_right Nat.zero_lt_two (show 1 ≤ C by unfold Shrink.colors; omega)).trans_lt hc
  exact ⟨Nat.mod_eq_of_lt hg,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt he,
    rfl,hlow,by omega,h2⟩

private theorem divWord (x y : Word w) : (div x y).val = x.val / y.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)

private theorem modWord (x y : Word w) : (mod x y).val = x.val % y.val :=
  Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt)

private theorem offsets (hp : Params p a C J g layout) (i : Word w) (hi : i.val < S) :
    (decode p i).base.val < N ∧ (baseArc p (decode p i)).val < N*D := by
  have hchunk : (p 1*p 0).val = 2^(J+g) := by rw [Fin.val_mul,hp.tag,hp.lane,← pow_add,Nat.mod_eq_of_lt hp.low_fit]
  have hb : (decode p i).base.val < N := by
    change (div (div (div i (p 1*p 0)) (p 2)) (p 3)).val < _
    rw [divWord,divWord,divWord,hchunk,hp.degree,hp.mask]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    simpa only [packingLaneBits,Shrink.J,Shrink.colors,pow_add,Nat.mul_assoc] using hi
  have hs : (decode p i).slot.val < D := by
    change (mod (div i (p 1*p 0)) (p 2)).val < _
    rw [modWord,hp.degree]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨hb,?_⟩
  have hh := Nat.mul_le_mul_right D hb
  rw [Nat.succ_mul] at hh
  rw [baseArc,Fin.val_add,Fin.val_mul,hp.degree,Nat.mod_add_mod]
  exact (Nat.mod_le ..).trans_lt (by omega)

theorem regions (room : stop X base < 2^w) (colorBefore : color.val+N ≤ base) (offBefore : offset.val+N ≤ base)
    (old : ∀ t : Fin 6, (T.column t).val+S*D ≤ base) : Regions p S := by
  have hp := params X T color offset base layout room
  apply Regions.packed p room.le (starts X T color offset base layout room)
  intro c i hi
  obtain ⟨hb, ha⟩ := offsets X T color offset base layout hp i hi
  have hsmall : N*D ≤ S*D := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have access (addr k : Word w) (h : addr.val+k.val < base) : (addr+k).val < base :=
    (Nat.mod_le ..).trans_lt h
  left
  fin_cases c
  · exact access color _ ((Nat.add_lt_add_left hb _).trans_le colorBefore)
  · exact access offset _ ((Nat.add_lt_add_left hb _).trans_le offBefore)
  · exact access T.baseOut _ ((Nat.add_lt_add_left (ha.trans_le hsmall) _).trans_le (old 0))
  · exact access T.shift _ ((Nat.add_lt_add_left (ha.trans_le hsmall) _).trans_le (old 2))

theorem actual_run (m : Memory w) (dir : Shrink.Directory X.slots X.baseIndex
    (column p m 6) (column p m 7) (column p m 8) (column p m 9))
    (room : stop X base < 2^w) (colorBefore : color.val+N ≤ base) (offBefore : offset.val+N ≤ base)
    (old : ∀ t : Fin 6, (T.column t).val+S*D ≤ base) :
    ∃ rs, runSegment ((template ShrinkRAM.visit 0).instantiate w p).program 65 (some (word w 0)) m
      (List.replicate S []) = some rs ∧ ScanResult p S 0 S m rs ∧
      PlacementColumns X.slots X.baseIndex p layout (after m (eventLog rs)) ∧
      ∀ z < base, after m (eventLog rs) z = m z := by
  have reg := regions X T color offset base layout room colorBefore offBefore old
  have hx : N*(2^J*2^g)*D ≤ S := by
    simp only [packingLaneBits,pow_add,Shrink.J]
    have h := Nat.le_mul_of_pos_left (N*2^(packingTagBits (2^a))*2^g*2^a) (Nat.two_pow_pos (2*2^a+1))
    rw [Nat.mul_assoc N (2^(packingTagBits (2^a))) (2^g)] at h
    convert h using 1 <;> first | rfl | ring
  obtain ⟨rs,he,scan,rows⟩ := placement_run X.slots X.baseIndex p layout m
    (params X T color offset base layout room) dir reg (hx.trans reg.fits)
  refine ⟨rs,he,scan,rows,?_⟩
  intro z hz
  apply scan.preserve
  intro t i _ hi
  have hi' : i.val<S := by simpa only [Nat.zero_add] using hi
  have hpos := Nat.mul_le_mul_right S t.isLt
  rw [Nat.succ_mul] at hpos
  have hbound : base+t.val*S+i.val < 2^w := by change base+4*S<2^w at room; omega
  rw [outAddr,Fin.val_add,starts X T color offset base layout room,Nat.mod_eq_of_lt hbound]
  omega

end CompressorRecords.ShrinkPlacement

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkWidthArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
local notation "P" => X.packingData
local notation "arcs" => oldArcOrder (a := a) (g := g) X.baseIndex
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex

variable (T : IncidenceDirectory w) (q : Fin 6 → Word w) (dest : Word w) (start : ℕ)

local notation "s" => scatterBank T q dest start
local notation "t" => prefixBank X T q dest start false
local notation "u" => prefixBank X T q dest start true
local notation "p" => abBank X T q dest start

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

private theorem scatter_frame {m : Memory w} {ws : List (Report w)}
    (layout : BundleWidthScatter.Layout s A n D C)
    (ranked : BundleWidthScatter.RankedInput P X.shrinkNumber X.shrinkOrder arcs sites s m X.packingWidth)
    (run : runSegment ((template BundleWidthScatter.visit 0).instantiate w s).program 19 (some 0) m
      (List.replicate A []) = some ws) {addr : ℕ} (ha : addr < (s 4).val) :
    after m (eventLog ws) addr = m addr := by
  have regions := BundleWidthScatter.regions_of_layout P X.shrinkNumber X.shrinkOrder arcs sites layout ranked
  obtain ⟨ls,hr,_,filled,_⟩ := BundleWidthScatter.run s m A regions
  obtain rfl := Option.some.inj (hr.symm.trans run)
  apply filled.frame
  intro j hj
  let e := (arcs).symm ⟨j,hj⟩
  have he : (arcs e).val = j := congrArg Fin.val ((arcs).apply_symm_apply _)
  have h := BundleWidthScatter.output_eq P X.shrinkNumber X.shrinkOrder arcs sites layout ranked e
  unfold BundleWidthScatter.arcWord at h
  rw [he] at h
  exact Nat.ne_of_lt (h ▸ ha.trans_le (Nat.le_add_right ..))

private theorem prefix_frame {bank : Fin 5 → Word w} {count : ℕ} {m : Memory w} {ls : List (Report w)}
    (run : BundlePrefixRAM.FullRun bank count m ls) {addr : ℕ} (h₁ : addr < (bank 3).val)
    (h₂ : addr < (bank 4).val) : after m (eventLog ls) addr = m addr :=
  run.frame addr (fun _ _ _ _ ↦ by omega) (fun _ _ ↦ by omega)

private theorem ab_frame {bank : Fin 5 → Word w} {count : ℕ} {m : Memory w} {rs : List (Report w)}
    (layout : ABWidths.Layout bank count) (dense : (bank 1).val = (bank 0).val)
    (run : runSegment ((template ABWidths.visit 0).instantiate w bank).program 30 (some (Fin.ofNat _ 0)) m
      (List.replicate (count*(bank 0).val) []) = some rs)
    {addr : ℕ} (ha : ∀ i : Fin 2, addr < (bank (i.natAdd 3)).val) : after m (eventLog rs) addr = m addr := by
  obtain ⟨ls,hr,filled,_⟩ := ABWidths.run bank count m layout.regions
  obtain rfl := Option.some.inj (hr.symm.trans run)
  apply filled.frame
  intro i j hj
  have hjw := hj.trans_le layout.regions.fits
  have row : (ABWidths.row bank (Fin.ofNat _ j)).val = j/(bank 0).val := by
    change (j % (2^w)/(bank 0).val) % (2^w) = _
    rw [Nat.mod_eq_of_lt hjw,Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt hjw)]
  have rank : (ABWidths.rank bank (Fin.ofNat _ j)).val = j%(bank 0).val := by
    change (j % (2^w)%(bank 0).val) % (2^w) = _
    rw [Nat.mod_eq_of_lt hjw,Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt hjw)]
  have offset : j/(bank 0).val * (bank 0).val + j%(bank 0).val = j := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  have fit := layout.outFit i
  rw [dense] at fit
  change addr ≠ (ABWidths.address bank i (Fin.ofNat _ j)).val
  rw [ABWidths.address, Fin.val_add, Fin.val_add, Fin.val_mul, row, rank, dense,
    Nat.mod_add_mod, Nat.add_mod_mod, offset, Nat.mod_eq_of_lt (by omega)]
  exact Nat.ne_of_lt ((ha i).trans_le (Nat.le_add_right ..))

/-- Starting with the native rank directory, materialize all widths and starts.
The original directories and every other address below the allocation survive. -/
theorem build (m : Memory w) (stride : Q ≤ (q 4).val) (ownerBefore : (q 1).val+A ≤ start)
    (rankBefore : dest.val+A ≤ start) (widthBefore : T.width.val+A ≤ start)
    (room : stop X q start < 2^w) (widthFit : Q*X.maxWireWidth < 2^w)
    (ranked : BundleWidthScatter.RankedInput P X.shrinkNumber X.shrinkOrder arcs sites s m X.packingWidth) :
    ∃ ws ts us rs, Run X T q dest start m ws ts us rs := by
  let block := B*(q 4).val
  have hroom : start+2*block+2*block+2*B+2*(B*Q) < 2^w := room
  have hc : 2 ≤ C := by have := Nat.two_pow_pos a; unfold Shrink.colors; omega
  have layout := scatterLayout X T q dest start stride ownerBefore rankBefore widthBefore room
  have sorted : (s 4).val = start := Nat.mod_eq_of_lt (by omega)
  have endWidths : (s 4).val + 2*((n*D)*(s 3).val) ≤ prefixBase X q start := by
    rw [sorted]; exact le_rfl
  obtain ⟨rows,abLayout,cap,tot,apart⟩ := DemandWidths.allocation s (prefixBase X q start)
    hc (Nat.two_pow_pos a) layout endWidths room
  obtain ⟨ws,ts,us,rs,hs,hp,hab,stored,cost⟩ := DemandWidths.from_ranked_input P sites X.packingWidth
    X.shrinkOrder X.shrinkNumber arcs hc s t u p rows m ranked X.maxWireWidth
    (fun _ ↦ X.width_le_maxWireWidth _) widthFit abLayout cap tot apart
  refine ⟨ws,ts,us,rs,hs,hp,hab,stored,?_,cost⟩
  intro addr ha
  have baseT : (t 3).val = start+2*block :=
    Nat.mod_eq_of_lt (show start+2*block < 2^w by omega)
  have totalT : (t 4).val = start+2*block+2*block :=
    Nat.mod_eq_of_lt (show start+2*block+2*block < 2^w by omega)
  have baseU : (u 3).val = start+2*block+block :=
    Nat.mod_eq_of_lt (show start+2*block+block < 2^w by omega)
  have totalU : (u 4).val = start+2*block+2*block+B :=
    Nat.mod_eq_of_lt (show start+2*block+2*block+B < 2^w by omega)
  have baseP : (p 3).val = start+2*block+2*block+2*B :=
    Nat.mod_eq_of_lt (show start+2*block+2*block+2*B < 2^w by omega)
  have endP : (p 4).val = start+2*block+2*block+2*B+B*Q :=
    Nat.mod_eq_of_lt (show start+2*block+2*block+2*B+B*Q < 2^w by omega)
  have hab' : runSegment ((template ABWidths.visit 0).instantiate w p).program 30 (some (Fin.ofNat _ 0))
      (prefixedMemory m ws ts us) (List.replicate (B*(p 0).val) []) = some rs := by
    change (p 0).val = Q at cap
    rw [cap]; exact hab
  have final := ab_frame abLayout rfl hab' (addr := addr) (by
    intro i; fin_cases i
    · change addr < (p 3).val; omega
    · change addr < (p 4).val; omega)
  exact final.trans ((prefix_frame hp.motif (by omega) (by omega)).trans
    ((prefix_frame hp.thick (by omega) (by omega)).trans
    (scatter_frame X T q dest start layout ranked hs (ha.trans_le sorted.ge))))

end CompressorRecords.ShrinkWidthArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical input to term selection at a shrinking level

Starting from the old incidence directory, run the two greedy assignments, a
preliminary layout, arc classification and ranking, width sorting, and both
prefix constructions. The preliminary layout places thin sites at their bundle
source. The thick-wire and CD assignments computed before term selection
depend only on the two thickness flags, the old slot, and the assigned bundle.

The report lists in the execution begin with the memory produced by their
predecessors. All counters needed by the list pass are explicitly cleared.
The original directory, the greedy colors and offsets, and the preliminary
placement records remain readable alongside the sorted AB and CD inputs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput

open BurstRAM Compression PrimedStackRAM BundleKeys ShrinkRankSpace

variable {w a g : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w) (start : ℕ)
local notation "N" => Fintype.card X.Base
local notation "S" => N*2^(packingLaneBits a g)
local notation "A" => S*2^a

local notation "Z" => plan X start
local notation "sh" => placementBank X T start
local notation "classBank" => Shape.classifyBank (plan X start) T (placementBank X T start)
local notation "q" => Shape.collectBank (plan X start) w
local notation "dest" => ShrinkRAM.word w (Shape.ranks (plan X start))
local notation "wb" => widthBase X start

theorem build_oai (m : Memory w) (old : T.Represents X m)
    (before : ∀ c : Fin 6, (T.column c).val+A ≤ start) (room : stop X start < 2^w)
    (widthFit : (Z).Q*X.maxWireWidth < 2^w) : Nonempty (Run X T start m) := by
  let n := N
  obtain ⟨hstart,hpre,hrank,hwidth⟩ := range_bounds X start
  have hg := GreedyArena.bounds start n a
  have hgreedy := hpre.trans_lt (hrank.trans_lt (hwidth.trans_lt room))
  obtain ⟨greedy⟩ := GreedyArena.build X T start m old before hgreedy
  let c := ShrinkRAM.word w (GreedyArena.colorBase start)
  let t := ShrinkRAM.word w (GreedyArena.offsetBase start n a)
  have hc : c.val+n ≤ placementBase X start := (Nat.add_le_add_right (Nat.mod_le ..) _).trans
    (by change GreedyArena.colorBase start+n ≤ GreedyArena.greedyStop start n a; omega)
  have ht : t.val+n ≤ placementBase X start := (Nat.add_le_add_right (Nat.mod_le ..) _).trans
    (by change GreedyArena.offsetBase start n a+n ≤ GreedyArena.greedyStop start n a; omega)
  have hdir : Shrink.Directory X.slots X.baseIndex (ShrinkRAM.column sh greedy.post 6)
      (ShrinkRAM.column sh greedy.post 7) (ShrinkRAM.column sh greedy.post 8) (ShrinkRAM.column sh greedy.post 9) :=
    greedy.directory
  have hbefore : ∀ j : Fin 6, (T.column j).val+A ≤ placementBase X start := fun j ↦ (before j).trans hstart
  obtain ⟨ss,shrun,swork,sdata,sframe⟩ := ShrinkPlacement.actual_run X T c t (placementBase X start)
    false greedy.post hdir (hrank.trans_lt (hwidth.trans_lt room)) hc ht hbefore
  let ms := after greedy.post (eventLog ss)
  have inc := greedy.incidence.retain hbefore sframe
  obtain ⟨z,cs,ls,gs,rs,ranking⟩ := ShrinkRankArena.build X T sh (rankBase X start) ms inc false
    sdata (fun j ↦ (hbefore j).trans hpre) (pre_starts X T start room) (hwidth.trans_lt room)
  let ranked := ShrinkRankArena.finalMemory ms z cs ls gs rs
  have v := (Z).values T sh Fintype.card_pos (hwidth.trans_lt room)
  have hstride : (Z).Q ≤ (q 4).val := v.stride.ge
  have hown : (q 1).val+A ≤ wb := by
    change (classBank 9).val+A ≤ wb
    rw [v.owner]
    change rankBase X start + A ≤ (Z).ranks+A
    apply Nat.add_le_add_right
    change rankBase X start ≤ ((rankBase X start+2*A+2*(Z).B)+(Z).rectangleSize)+(Z).rectangleSize
    omega
  have hd : (dest).val+A ≤ wb := by rw [v.ranks]; exact le_rfl
  have hwidthBefore : T.width.val+A ≤ wb := (before 5).trans (hstart.trans (hpre.trans hrank))
  have hroom : ShrinkWidthArena.stop X q wb < 2^w := by
    change wb+2*((Z).B*(q 4).val)+2*((Z).B*(q 4).val)+2*(Z).B+2*((Z).B*(Z).Q) < _
    rw [v.stride]
    change wb+6*((Z).B*(Z).Q)+2*(Z).B < _ at room
    omega
  have bounds := ShrinkWidthArena.scatterLayout X T q dest wb hstride hown hd hwidthBefore hroom
  have qpos : 0 < (Z).Q := by
    unfold Shape.Q cap PackingData.pieceCount
    have hc : 2 ≤ Shrink.colors a := by unfold Shrink.colors; have := Nat.two_pow_pos a; omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hc
    change 0 < 3*(2^(Shrink.colors a)*2^a)/4
    rw [hk,pow_add,show 2^2=4 by decide,Nat.mul_assoc 4]
    have := Nat.mul_pos (Nat.two_pow_pos k) (Nat.two_pow_pos a)
    omega
  have hfit (e : OldArc X.Base a g) : X.packingWidth e < 2^w :=
    ((X.width_le_maxWireWidth _).trans (Nat.le_mul_of_pos_left _ qpos)).trans_lt widthFit
  have hinput := BundleWidthScatter.ranked_input X T q dest (ShrinkRAM.word w wb) ranked bounds hfit
    ranking.motifs ranking.thick ranking.widths ranking.owners
  obtain ⟨ws,ts,us,ab,wr⟩ := ShrinkWidthArena.build X T q dest wb ranked hstride hown hd hwidthBefore hroom widthFit hinput
  exact ⟨⟨greedy,ss,shrun,swork,sdata,sframe,z,cs,ls,gs,rs,ranking,ws,ts,us,ab,wr⟩⟩

end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.build_oai := @OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.build_oai
