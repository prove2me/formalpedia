-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkRankArena.build
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:39:55.389719+00:00
-- url     : https://prove2.me/submissions/13ae4a09-6b83-4f36-b44d-cb90a383eabe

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
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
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

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sequential generation of the endpoint owner table

The genuine-field and padding-field workers each scan a consecutive interval of
endpoint IDs. This pass lifts a single worker's native RAM execution to the
whole interval. The single-call proof may read any cell outside the completed
prefix, since all those cells still contain their initial words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwnerPass

open BurstRAM

variable {w : ℕ} {C : Type*}

/-- Running the worker with successive persistent cursors fills exactly the
specified interval of the table. Both the probe count and the instruction
trace length per call are exact. -/
theorem run (P : Program w C) (fuel probes ticks base start count : ℕ)
    (value : ℕ → Word w) (initial : Memory w) (fit : base + start + count ≤ 2 ^ w)
    (visit : Visit P fuel probes ticks base start count value initial) :
    ∃ rs, runSegment P fuel (some (Fin.ofNat _ start)) initial (List.replicate count []) = some rs ∧
      endState (some (Fin.ofNat _ start)) rs = some (Fin.ofNat _ (start + count)) ∧
      (∀ i, start ≤ i → i < start + count → after initial (eventLog rs) (base + i) = value i) ∧
      (∀ a, a < base + start ∨ base + start + count ≤ a → after initial (eventLog rs) a = initial a) ∧
      rs.length = count ∧ (∀ r ∈ rs, r.probes = probes ∧ r.events.length = ticks) ∧
      RAMBuckets.cost Report.probes rs = (1 + probes) * count := by
  induction count with
  | zero =>
    exact ⟨[], rfl, rfl, by omega, fun _ _ => rfl, rfl, by simp, by simp [RAMBuckets.cost]⟩
  | succ count ih =>
    obtain ⟨rs, hr, hs, hfilled, hframe, hlen, hwork, hcost⟩ :=
      ih (by omega) (fun i lo hi mem frame => visit i lo (by omega) mem frame)
    let k := start + count
    let mem := after initial (eventLog rs)
    obtain ⟨es, he, hw, hp, ht⟩ :=
      visit k (by dsimp [k]; omega) (by dsimp [k]; omega) mem
        (fun a ha => hframe a (by simpa only [k, Nat.add_assoc] using ha))
    let r : Report w := ⟨es, some (Fin.ofNat _ (k + 1))⟩
    have haddr : (Fin.ofNat (2 ^ w) (base + k)).val = base + k :=
      Nat.mod_eq_of_lt (by dsimp [k]; omega)
    have hm : after initial (eventLog (rs ++ [r])) =
        writeMemory mem (Fin.ofNat _ (base + k)) (value k) := by
      simpa only [eventLog, List.flatMap_append, List.flatMap_singleton, after, List.foldl_append, r,
        mem] using hw
    have hprobes : r.probes = probes := hp
    refine ⟨rs ++ [r], ?_, ?_, ?_, ?_, by simp [hlen], ?_, ?_⟩
    · rw [List.replicate_succ', PrimedSchedule.runSegment_append, hr]
      simp only [Option.bind_some, hs, runSegment, Option.map_some]
      change (match execute P fuel (P.start (Fin.ofNat _ k)) mem [] with
        | none => none | some t => some [t]).map (rs ++ ·) = some (rs ++ [r])
      rw [he]
      rfl
    · rw [endState_append]
      change some (Fin.ofNat _ (k + 1)) = _
      rw [show k + 1 = start + (count + 1) by dsimp [k]; omega]
    · intro i lo hi
      rw [hm, writeMemory, haddr]
      by_cases eq : i = k
      · simp [eq]
      · rw [ite_eq_right (fun h => eq (Nat.add_left_cancel h))]
        exact hfilled i lo (by dsimp [k] at eq; omega)
    · intro a ha
      rw [hm, writeMemory, haddr, ite_eq_right (by dsimp [k]; omega)]
      exact hframe a (by omega)
    · intro t h
      rcases List.mem_append.mp h with h | h
      · exact hwork t h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨hp, ht⟩
    · rw [RAMBuckets.cost_append, hcost, RAMBuckets.cost, hprobes, RAMBuckets.cost, Nat.mul_succ]
      omega

end CompressorRecords.SlotOwnerPass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerRuns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two native endpoint-owner scans

The genuine scan reads the role, the chosen site, the CD indicator, and the
subdivision count. The padding scan reads the cyclic successor of a site.
Disjointness of those inputs from the output interval suffices to compute
both scans from the original descriptor memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ} {C : Type*}

/-- Start a sequential output worker at zero and package its interval and frame. -/
theorem filled_run (P : Program w C) (fuel probes ticks count : ℕ)
    (base : Word w) (value : ℕ → Word w) (initial : Memory w) (fit : base.val+count ≤ 2^w)
    (visit : SlotOwnerPass.Visit P fuel probes ticks base.val 0 count value initial) :
    ∃ rs, FilledRun P fuel probes ticks count base value initial rs := by
  obtain ⟨rs,hr,hs,hf,ho,hl,hc,hcost⟩ :=
    SlotOwnerPass.run P fuel probes ticks base.val 0 count value initial (by simpa using fit) visit
  exact ⟨rs, hr, by simpa using hs, fun i hi => hf i (Nat.zero_le i) (by simpa using hi),
    fun a ha => ho a (by simpa using ha), hl, hc, hcost⟩

end CompressorRecords.SlotOwners

end VPVNP
end Computability
end OAI
end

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

/-- The physical write log implements precisely the two updates used in the next call. -/
theorem after_collectEvents (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w) :
    after mem (collectEvents pub mem i) = collectUpdate pub mem i := rfl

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordPreimageScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The preimage-list pass of the descriptor builder

Store the selected placement in increasing old-site order, followed by a count per new
site and a rectangular array of bounded preimage lists. The native visit from
`CompressorRecordPreimages` appends one old-site identifier to exactly its selected row.
The complete pass builds the placement fibers in scan order using five calls-plus-probes
per old site, starting with a zero count in each new-site row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

private theorem preimagePrefix_succ (place : Word w → Word w) (owner : Word w) (k : ℕ) :
    preimagePrefix place owner (k + 1) =
      preimagePrefix place owner k ++ (if place (Fin.ofNat (2 ^ w) k) = owner then [(Fin.ofNat (2 ^ w) k)] else []) := by
  simp only [preimagePrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.filter_append, List.filter_cons, List.filter_nil, beq_iff_eq]

private theorem preimagePrefix_mono (place : Word w → Word w) (owner : Word w) :
    Monotone (fun k => (preimagePrefix place owner k).length) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [preimagePrefix_succ, List.length_append]
  omega

/-- A valid row of a different owner is disjoint from the current owner's row. -/
private theorem rows_apart {pub : Fin 6 → Word w} (a : RowRegions pub)
    {v u : Word w} (hv : v < pub 2) (hu : u < pub 2) (hne : v ≠ u) :
    (rowAt pub v).val + (pub 4).val ≤ (rowAt pub u).val ∨
    (rowAt pub u).val + (pub 4).val ≤ (rowAt pub v).val := by
  rw [rowAt_val a hv, rowAt_val a hu]
  have hn : v.val ≠ u.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hn with h | h
  · left
    have hh := Nat.mul_le_mul_right (pub 4).val (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hh
    omega
  · right
    have hh := Nat.mul_le_mul_right (pub 4).val (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hh
    omega

private theorem count_before_row {pub : Fin 6 → Word w} (a : RowRegions pub)
    {u v : Word w} (hu : u < pub 2) (hv : v < pub 2) :
    (countAt pub u).val < (rowAt pub v).val := by
  rw [countAt_val a hu, rowAt_val a hv]
  change u.val < (pub 2).val at hu
  have := a.countsBeforeRows
  omega

theorem preimagesAt_step {pub : Fin 6 → Word w} (a : RowRegions pub) {place : Word w → Word w}
    (legal : ∀ i : Word w, i < pub 0 → place i < pub 2)
    (capacity : ∀ v : Word w, v < pub 2 →
      (preimagePrefix place v (pub 0).val).length ≤ (pub 4).val)
    {i : Word w} (hi : i < pub 0) {mem : Memory w} (h : PreimagesAt pub place mem i.val) :
    ownerAt pub mem i < pub 2 ∧ mem (countAt pub (ownerAt pub mem i)).val < pub 4 ∧
      PreimagesAt pub place (collectUpdate pub mem i) (i.val + 1) := by
  let v := place i
  have hv : v < pub 2 := legal i hi
  have howner : ownerAt pub mem i = v := h.owners i hi
  have row := h.rows v hv
  have hi' : i.val + 1 ≤ (pub 0).val := hi
  have hiCast : Fin.ofNat (2 ^ w) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hprefix : preimagePrefix place v (i.val + 1) = preimagePrefix place v i.val ++ [i] := by
    rw [preimagePrefix_succ, hiCast, ite_eq_left (show place i = v from rfl)]
  have hlen : (preimagePrefix place v i.val).length < (pub 4).val := by
    have hh := (preimagePrefix_mono place v hi').trans (capacity v hv)
    simp only [hprefix, List.length_append, List.length_singleton] at hh
    omega
  have hcap : (mem (countAt pub v).val).val < (pub 4).val := row.1.trans_lt hlen
  refine ⟨howner ▸ hv, howner ▸ hcap, ?_⟩
  let addr := rowAt pub v + mem (countAt pub v).val
  have haddr : addr.val = (rowAt pub v).val + (mem (countAt pub v).val).val := by
    have := row_fits a hv
    rw [show addr = _ from rfl, Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  have hwrite : collectUpdate pub mem i =
      writeMemory (writeMemory mem addr i) (countAt pub v) (mem (countAt pub v).val + 1) := by
    simp [collectUpdate, howner, addr]
  rw [hwrite]
  constructor
  · intro j hj
    have hstart := a.ownersBeforeCounts
    change j.val < (pub 0).val at hj
    have hbefore : (pub 1 + j).val < (countAt pub v).val := by
      rw [countAt_val a hv, Fin.val_add, Nat.mod_eq_of_lt (by have := (pub 3).isLt; omega)]
      omega
    have hrow := count_before_row a hv hv
    simpa [ownerAt, writeMemory, hbefore.ne, show (pub 1 + j).val ≠ addr.val by omega]
      using h.owners j hj
  · intro u hu
    by_cases he : u = v
    · subst u
      rw [hprefix]
      exact appendRecord_represents row hlen (row_fits a hv) (Or.inl (count_before_row a hv hv))
    · rw [preimagePrefix_succ, hiCast, ite_eq_right (Ne.symm he), List.append_nil]
      have hca : (countAt pub u).val ≠ (countAt pub v).val := by
        rw [countAt_val a hu, countAt_val a hv]
        exact fun hh => he (Fin.ext (Nat.add_left_cancel hh))
      have hur := count_before_row a hu hv
      have huc := count_before_row a hv hu
      obtain ⟨hl, hvals⟩ := h.rows u hu
      constructor
      · simpa [writeMemory, hca, show (countAt pub u).val ≠ addr.val by omega] using hl
      · intro b
        have hb := (preimagePrefix_mono place u (Nat.le_of_lt hi)).trans (capacity u hu)
        change (preimagePrefix place u i.val).length ≤ (pub 4).val at hb
        have hbl := b.isLt
        have hrows := rows_apart a hu hv he
        simpa [writeMemory, show (rowAt pub u).val + b.val ≠ (countAt pub v).val by omega,
          show (rowAt pub u).val + b.val ≠ addr.val by omega] using hvals b

/-- All calls of the actual preimage pass, starting at any valid intermediate cursor.
The final memory contains the complete ordered fibers through the resulting cursor. -/
theorem collectPreimages_run {pub : Fin 6 → Word w} (a : RowRegions pub)
    {place : Word w → Word w} (legal : ∀ i : Word w, i < pub 0 → place i < pub 2)
    (capacity : ∀ v : Word w, v < pub 2 →
      (preimagePrefix place v (pub 0).val).length ≤ (pub 4).val)
    {mem : Memory w} {k : ℕ} (h : PreimagesAt pub place mem k)
    (steps : ℕ) (hb : k + steps ≤ (pub 0).val) :
    let M := (template collectPreimage 3).instantiate w pub
    ∃ rs, runSegment M.program 23 (some (Fin.ofNat (2^w) k)) mem (List.replicate steps []) = some rs ∧
      PreimagesAt pub place (after mem (eventLog rs)) (k + steps) ∧
      rs.length = steps ∧ ∀ r ∈ rs, r.events.length = 22 ∧ countProbes r.events = 4 := by
  let M := (template collectPreimage 3).instantiate w pub
  induction steps generalizing k mem with
  | zero => exact ⟨[], rfl, h, rfl, by simp⟩
  | succ s ih =>
    let i := Fin.ofNat (2 ^ w) k
    have hmax := (pub 0).isLt
    have hval : i.val = k := Nat.mod_eq_of_lt (by omega)
    have hi : i < pub 0 := by change i.val < _; omega
    obtain ⟨ho, hcap, hnext⟩ := preimagesAt_step a legal capacity hi (hval ▸ h)
    have h1 : 1 % (2^w) = 1 := Nat.mod_eq_of_lt (by omega)
    have hnexti : i + 1 = Fin.ofNat (2^w) (k+1) := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one' _, h1, hval]
      rfl
    let es := collectEvents pub mem i
    let r : Report w := ⟨es, some (i + 1)⟩
    obtain ⟨rs, hrun, hrows, hlength, hcounts⟩ := ih (k := k + 1) (hval ▸ hnext) (by omega)
    refine ⟨r :: rs, ?_, ?_, by simp [hlength], ?_⟩
    · change runSegment M.program 23 (some i) mem (List.replicate (s+1) []) = _
      rw [List.replicate_succ, runSegment, collectPreimage_native pub mem i hi ho hcap]
      simp only [M, r, es, after_collectEvents, hnexti, hrun, Option.map_some]
    · have hm : after mem (eventLog (r :: rs)) = after (collectUpdate pub mem i) (eventLog rs) := by
        change List.foldl update mem (es ++ eventLog rs) = _
        rw [List.foldl_append]
        rfl
      simpa [hm, Nat.add_assoc, Nat.add_comm 1 s] using hrows
    · intro rep hr
      rcases List.mem_cons.mp hr with rfl | hs
      · exact collectEvents_work pub mem i
      · exact hcounts rep hs

/-- In particular the pass uses exactly one call and four external probes per old site. -/
theorem preimagePass_cost {rs : List (Report w)} (h : ∀ r ∈ rs, countProbes r.events = 4) :
    RAMBuckets.cost (fun r : Report w => countProbes r.events) rs = 5 * rs.length := by
  induction rs with
  | nil => simp [RAMBuckets.cost]
  | cons r rs ih =>
    rw [RAMBuckets.cost, h r (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      List.length_cons, Nat.mul_succ]
    omega

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrink
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

end CompressorRecords.Shrink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleKeys
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_motif _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.Slots.incidentBaseEquiv_val _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bundle addresses and relative sorting keys from physical source ports

The classifying scan reads both thickness flags and the bundle assignment at each
endpoint. Its table separates thick wires from CD wires while retaining every
old port as its absolute identifier. Sorting keys remove the residual lane and
retain the original port, mask, and slot-label fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleKeys

open Compression VPVNP.CompressorRecords.Shrink

variable {V : Type} {n a g : ℕ}
variable (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))) (order : V ≃ Fin n)
local notation "P" => orderedDyadicPacking G order

private theorem tag_value (z : BitWord (J a) × BitWord g) :
    lowNumber z / 2^g = (bitWordFinEquiv (J a) z.1).val := by
  unfold lowNumber join
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (bitWordFinEquiv g z.2).isLt,
    Nat.add_zero]

/-- The value emitted in a thick bundle equals its sort key at its actual lane. -/
theorem thick_key (b : Packed V a g × Fin (2^a)) (wire : (P).ThickFiber b) :
    keyAt order true wire.val.val = ((P).thickFiberIndex b wire).val := by
  rw [keyAt, decode_oldNumber, numericKey]
  change _ * 2^a + _ = _ + 2^a * _
  ac_rfl

/-- The CD sorting key is the key of the normalized original arc in Appendix C. -/
theorem motif_key (m : (P).Motif) :
    keyAt order false m.val = ((P).baseMotifIndex order (bitWordFinEquiv (J a)) ((P).baseMotif m)).val := by
  rw [keyAt, decode_oldNumber, numericKey]
  dsimp only
  rw [tag_value]
  change (((_ * 2^(J a) + _) * 2^a + _) * 2^(colors a) + _) * 2^a + _ =
    (_ + 2^a * _) + 2^(colors a)*2^a * _ + 2^a*(2^(colors a)*2^a) * _ +
      2^(J a)*(2^a*(2^(colors a)*2^a)) * _
  have arithmetic (x t s mask h d T C : ℕ) :
      (((x*T+t)*d+s)*C+mask)*d+h = (h+d*mask)+C*d*s+d*(C*d)*t+T*(d*(C*d))*x := by ring
  exact arithmetic ..

theorem thick_bucket (layout : Bool) (wire : (P).ThickWire) :
    bucketFromRows (numBundles n a g) (2^a) wire.val.1.2.val
      (siteRow G order layout (sourcePosition wire.val))
      (siteRow G order layout (sourcePosition ((P).actual wire.val))) =
      bundleAddress order wire.val.1 := by
  have ⟨hs,ht⟩ := wire.property
  simp [bucketFromRows, siteRow, numericBucket, hs, ht, PackingData.placement, bundleAddress]
  rfl

theorem motif_bucket (layout : Bool) (m : (P).Motif) :
    bucketFromRows (numBundles n a g) (2^a) m.val.1.2.val
      (siteRow G order layout (sourcePosition m.val)) (siteRow G order layout (sourcePosition ((P).actual m.val))) =
      numBundles n a g + bundleAddress order ((P).bundle m) := by
  by_cases hs : (P).thick (sourcePosition m.val)
  · have ht : ¬(P).thick (sourcePosition ((P).actual m.val)) := fun h ↦ m.property ⟨hs,h⟩
    simp [bucketFromRows, numericBucket, siteRow, hs, ht, bundleAddress, join, PackingData.bundle, PackingData.C]
  · simp [bucketFromRows, numericBucket, siteRow, hs, bundleAddress, join, PackingData.bundle, PackingData.C]

end CompressorRecords.BundleKeys

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleKeyTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- Both gather scans together read exactly the old physical arc count. -/
theorem bundle_rows_total (n a g : ℕ) :
    numBundles n a g * (2 ^ Shrink.colors a * 2 ^ a / 4) +
        numBundles n a g * PackingData.pieceCount (2 ^ a) (Shrink.colors a) =
      (n * 2 ^ (packingLaneBits a g)) * 2 ^ a := by
  have hc : 2 ≤ Shrink.colors a := by
    have hp := Nat.two_pow_pos a
    unfold Shrink.colors
    omega
  rw [← Nat.mul_add, bundle_row_lengths_add hc]
  simp only [numBundles, packingLaneBits, Shrink.J, Shrink.colors, pow_add]
  ring

namespace KeyTable

variable (t : KeyTable w)

theorem size_le_stride (reg : t.Layout) (b : ℕ) : t.rowSize b ≤ t.stride := by
  unfold rowSize
  split <;> first | exact reg.thickFits | exact reg.motifFits

private theorem rowBounds (reg : t.Layout) (b : ℕ) (hb : b < 2 * t.bundles) :
    t.idStart b + t.rowSize b ≤ t.idStart (2 * t.bundles) ∧
    t.outStart b + t.rowSize b ≤ t.outStart (2 * t.bundles) := by
  have h := Nat.mul_le_mul_right t.stride (Nat.succ_le_of_lt hb)
  rw [Nat.succ_mul] at h
  have hs := t.size_le_stride reg b
  dsimp [idStart, outStart]
  omega

theorem Completed.outside {initial final : Memory w} {k : ℕ}
    (done : t.Completed initial final k) (reg : t.Layout) (hk : k ≤ 2 * t.bundles)
    (addr : ℕ) (h : addr < t.outputBase.val ∨ t.outStart (2 * t.bundles) ≤ addr) :
    final addr = initial addr := by
  apply done.frame
  intro b hb
  have ob := (t.rowBounds reg b (hb.trans_le hk)).2
  have os : t.outputBase.val ≤ t.outStart b := Nat.le_add_right ..
  omega

/-- Throughout a prefix of the scan all cells of the ID, classifier-key,
and old-width inputs retain their original values. -/
theorem Completed.inputs {initial final : Memory w} {k : ℕ}
    (done : t.Completed initial final k) (reg : t.Layout) (hk : k ≤ 2 * t.bundles) :
    (∀ j < 2 * t.bundles * t.stride, final (t.idsBase.val + j) = initial (t.idsBase.val + j)) ∧
    (∀ e < t.arcCount, final (t.keyBase.val + e) = initial (t.keyBase.val + e)) ∧
    (∀ e < t.arcCount, final (t.widthBase.val + e) = initial (t.widthBase.val + e)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    apply done.outside t reg hk
    have := reg.idsApart
    dsimp [idStart] at this
    omega
  · intro e he
    apply done.outside t reg hk
    have := reg.keysApart
    omega
  · intro e he
    apply done.outside t reg hk
    have := reg.widthsApart
    omega

end KeyTable

end CompressorRecords.BundleKeys

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleFixedGather
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed-bank worker for gathering the complete pair of bundle key tables

The cursor visits a packed port's thick-wire entries followed by its motif
entries. The physical rectangular arrays keep all thick rows first and all
motif rows second. Integer division and a single bit computed from the
within-port position give the correct physical row without changing the
public parameter bank between calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open ShrinkRAM (div mod)

variable {w : ℕ}

theorem native (p : Fin 7 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 29 (M.program.start i) m [] = some ⟨events p m i,some (i+1)⟩ := by
  change execute ((template visit 0).instantiate w p).program (1+visit.length) ⟨_,i,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
  rw [execute_template,run_eq_trace]
  rfl

theorem after_events (p : Fin 7 → Word w) (m : Memory w) (i : Word w) :
    after m (events p m i) =
      writeMemory m (p 6+offset p i) (m (p 5 + m (p 4+offset p i).val).val) := rfl

theorem work (p : Fin 7 → Word w) (m : Memory w) (i : Word w) :
    (events p m i).length = 28 ∧ countProbes (events p m i) = 3 := ⟨rfl,rfl⟩

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleFixedGatherScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A complete fixed-program scan of the two bundle key tables

A cursor visits the live positions of the uniform-stride rectangle. At each
position the program reads the stored arc ID, follows it to the original key,
and writes the key at the same physical slot in the output. The slot embedding
determines every live address and lets the frame include all padding.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w N S A : ℕ}

private theorem filled_step {p : Fin 7 → Word w} {initial m : Memory w} {slot : Fin N ↪ Fin S}
    (reg : ScanLayout p S A) (decode : ∀ j : Fin N, (offset p (word j.val)).val = (slot j).val)
    (legal : ∀ j : Fin N, (initial ((p 4).val + (slot j).val)).val < A)
    {k : ℕ} (hk : k < N) (prior : Filled p initial m slot k) :
    Filled p initial (after m (events p m (word k))) slot (k+1) := by
  let j : Fin N := ⟨k,hk⟩
  let off := offset p (word k)
  have hOff : off.val = (slot j).val := decode j
  have hs := (slot j).isLt
  have src : (p 4 + off).val = (p 4).val + (slot j).val := by
    have fit := reg.idsFit
    rw [Fin.val_add, hOff, Nat.mod_eq_of_lt (by omega)]
  have dst : (p 6 + off).val = (p 6).val + (slot j).val := by
    have fit := reg.outputFits
    rw [Fin.val_add, hOff, Nat.mod_eq_of_lt (by omega)]
  have sameId : m (p 4 + off).val = initial ((p 4).val + (slot j).val) := by
    rw [src]
    apply prior.frame
    intro l _
    have := (slot l).isLt
    have := reg.idsApart
    omega
  let id := initial ((p 4).val + (slot j).val)
  have hi : id.val < A := legal j
  have key : (p 5 + id).val = (p 5).val + id.val := by
    have fit := reg.keysFit
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  have sameKey : m (p 5 + id).val = initial ((p 5).val + id.val) := by
    rw [key]
    apply prior.frame
    intro l _
    have := (slot l).isLt
    have := reg.keysApart
    omega
  rw [after_events]
  change Filled p initial (writeMemory m (p 6 + off) (m (p 5 + m (p 4 + off).val).val)) slot (k+1)
  rw [sameId, sameKey]
  constructor
  · intro l hl
    by_cases eq : l = j
    · subst l
      simp only [writeMemory, dst, ite_true, if_true, id]
    · have hne : (slot l).val ≠ (slot j).val := fun h => eq (slot.injective (Fin.ext h))
      have hn : l.val ≠ k := fun h => eq (Fin.ext h)
      rw [writeMemory, dst, ite_eq_right (fun h => hne (Nat.add_left_cancel h))]
      exact prior.readback l (by omega)
  · intro a h
    rw [writeMemory, dst, ite_eq_right (h j (Nat.lt_succ_self k))]
    exact prior.frame a fun l hl => h l (Nat.lt_succ_of_lt hl)

private theorem run_aux {p : Fin 7 → Word w} {initial m : Memory w} {slot : Fin N ↪ Fin S}
    (reg : ScanLayout p S A) (decode : ∀ j : Fin N, (offset p (word j.val)).val = (slot j).val)
    (legal : ∀ j : Fin N, (initial ((p 4).val + (slot j).val)).val < A)
    {k : ℕ} (prior : Filled p initial m slot k) (count : ℕ) (fit : k + count ≤ N) :
    let P := ((template visit 0).instantiate w p).program
    ∃ rs, runSegment P 29 (some (word k)) m (List.replicate count []) = some rs ∧
      endState (some (word k)) rs = some (word (k+count)) ∧
      Filled p initial (after m (eventLog rs)) slot (k+count) ∧
      rs.length = count ∧ (∀ r ∈ rs, r.events.length = 28 ∧ r.probes = 3) ∧
      RAMBuckets.cost Report.probes rs = 4*count := by
  induction count generalizing k m with
  | zero => exact ⟨[],rfl,rfl,prior,rfl,by simp,rfl⟩
  | succ n ih =>
    let r : Report w := ⟨events p m (word k), some (word k+1)⟩
    have inc : word (w := w) k + 1 = word (k+1) := by
      apply Fin.ext
      simp [word, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
    have shift : (k+1)+n = k+(n+1) := by omega
    obtain ⟨rs,hr,hs,hf,hl,hw,hc⟩ := ih (filled_step reg decode legal (by omega) prior) (by omega)
    refine ⟨r::rs, ?_, ?_, ?_, by simp [hl], ?_, ?_⟩
    · rw [List.replicate_succ, runSegment, native, inc]
      simpa only [r, inc, Option.map_some] using congrArg (Option.map (r :: ·)) hr
    · change endState (some (word k+1)) rs = _
      rw [inc, hs, shift]
    · change Filled p initial ((events p m (word k) ++ eventLog rs).foldl BurstRAM.update m) slot _
      rw [List.foldl_append, ← shift]
      exact hf
    · intro s h
      rcases List.mem_cons.mp h with rfl | h
      · exact work p m (word k)
      · exact hw s h
    · rw [RAMBuckets.cost, show r.probes = 3 from (work ..).2, hc, Nat.mul_succ]
      omega

/-- Run the whole native gather through its actual cursor in increasing order. -/
theorem full_run (p : Fin 7 → Word w) (initial : Memory w) (slot : Fin N ↪ Fin S)
    (reg : ScanLayout p S A) (decode : ∀ j : Fin N, (offset p (word j.val)).val = (slot j).val)
    (legal : ∀ j : Fin N, (initial ((p 4).val + (slot j).val)).val < A) :
    ∃ rs, FullRun p initial slot rs := by
  have empty : Filled p initial initial slot 0 := ⟨by simp, fun _ _ => rfl⟩
  obtain ⟨rs,hr,hs,hf,hl,hw,hc⟩ := run_aux reg decode legal empty N (by simp)
  rw [Nat.zero_add] at hs hf
  exact ⟨rs, hr, hs, fun j => hf.readback j j.isLt, fun a h => hf.frame a (fun j _ => h j), hl, hw, hc⟩

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleGatherCoordinates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense cursor order and physical addresses for the fixed-bank key gather

Each cursor decodes to a packed port and an element of the disjoint sum of
its thick and motif entries. The physical address embeds this sum into two
separate sets of equal-stride rows. Both maps work with empty classes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BundleKeys
open ShrinkRAM (div mod)
open scoped Fin.CommRing

variable {w : ℕ} (t : KeyTable w)

private theorem word_add (a b : ℕ) : word (w := w) a + word b = word (a+b) :=
  Fin.ext (Nat.add_mod ..).symm

private theorem word_mul (a b : ℕ) : word (w := w) a * word b = word (a*b) :=
  Fin.ext (Nat.mul_mod ..).symm

private theorem div_val (a b : Word w) : (div a b).val = a.val/b.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt a.isLt)

private theorem mod_val (a b : Word w) : (mod a b).val = a.val%b.val :=
  Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt a.isLt)

private theorem word_ext {i : Word w} {k : ℕ} (h : i.val = k) : i = word k := by
  subst k; exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm

private theorem mark (z k : Word w) (hz : z.val+1 < 2^w) :
    let q := div k (z+1)
    1-div q q = if z.val < k.val then 0 else 1 := by
  intro q
  have hs : (z+1).val = z.val+1 := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < 2^w by omega),Nat.mod_eq_of_lt hz]
  have hq : q.val = k.val/(z.val+1) := (div_val _ _).trans (by rw [hs])
  by_cases h : z.val < k.val
  · have hp := Nat.div_pos (Nat.succ_le_of_lt h) (Nat.zero_lt_succ z.val)
    have he : div q q = 1 := by
      apply Fin.ext
      rw [div_val,Nat.div_self (hq ▸ hp),Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    simp [he,h]
  · have he : q.val = 0 := hq.trans (Nat.div_eq_of_lt (by omega))
    have eqn : div q q = 0 := Fin.ext (by rw [div_val,he,Nat.div_zero,Fin.val_zero])
    simp [eqn,h]

/-- The native decoder gives the exact embedded slot. The stop word of the
absolute-port scan represents its full entry count. -/
theorem offset_eq (reg : t.Layout) (hsize : entryCount t < 2^w) (j : Fin (entryCount t)) :
    (offset (parameters t) (word j.val)).val = (slot t reg j).val := by
  obtain ⟨z,rfl⟩ := (entryIndex t).surjective j
  let b := z.1
  let u := finSumFinEquiv z.2
  let m := t.thickCount+t.motifCount
  let i := word (w := w) (entryIndex t z).val
  have hb : 0 < t.bundles := b.isLt.pos
  have hm : 0 < m := u.isLt.pos
  have hmf : m < 2^w := (Nat.le_mul_of_pos_left m hb).trans_lt hsize
  have hcf : t.thickCount < 2^w := (Nat.le_add_right ..).trans_lt hmf
  have hi : i.val = (entryIndex t z).val := Nat.mod_eq_of_lt ((entryIndex t z).isLt.trans hsize)
  have he : (entryIndex t z).val = m*b.val + u.val := by change u.val + m*b.val = _; omega
  have hmword : ((parameters t) 0).val = m := Nat.mod_eq_of_lt hmf
  have hd : (div i ((parameters t) 0)).val = b.val := by
    rw [div_val,hi,he,hmword,Nat.mul_add_div hm,Nat.div_eq_of_lt u.isLt,Nat.add_zero]
  have hu : (mod i ((parameters t) 0)).val = u.val := by
    rw [mod_val,hi,he,hmword,Nat.mul_comm m b.val,Nat.mul_add_mod_of_lt u.isLt]
  have hmkr := mark (mod i ((parameters t) 0)) ((parameters t) 1)
    (show (mod i ((parameters t) 0)).val+1 < 2^w by rw [hu]; exact (Nat.succ_le_of_lt u.isLt).trans_lt hmf)
  rw [hu, show ((parameters t) 1).val = t.thickCount from Nat.mod_eq_of_lt hcf] at hmkr
  change (offset (parameters t) i).val = _
  rw [offset,hmkr,word_ext hd,word_ext hu]
  have hslot : slot t reg (entryIndex t z) = finProdFinEquiv (physical t reg z) := by
    simp [slot]
  rw [hslot]
  obtain ⟨b', v | v⟩ := z
  · have hlt : u.val < t.thickCount := v.isLt
    rw [ite_eq_left hlt,zero_mul,add_zero,zero_mul,sub_zero]
    change (word b'.val * word t.stride + word v.val).val = _
    rw [word_mul,word_add,Fin.val_ofNat]
    change (b'.val*t.stride+v.val) % (2^w) = v.val + t.stride * b'.val
    have bound := Nat.mul_le_mul_right t.stride (b'.isLt.trans_le (Nat.le_mul_of_pos_left t.bundles (by decide : 0<2)))
    rw [Nat.succ_mul] at bound
    have fit := reg.outputFits
    change t.outputBase.val+(2*t.bundles)*t.stride ≤ 2^w at fit
    rw [Nat.mod_eq_of_lt (by have := v.isLt.trans_le reg.thickFits; omega)]
    ac_rfl
  · have uval : u.val = t.thickCount+v.val := rfl
    rw [ite_eq_right (by rw [uval]; omega : ¬ u.val < t.thickCount),one_mul,one_mul,uval]
    change ((word b'.val + word t.bundles) * word t.stride +
      (word (t.thickCount+v.val)-word t.thickCount)).val = _
    rw [← word_add,add_sub_cancel_left,word_add,word_mul,word_add,Fin.val_ofNat]
    change ((b'.val+t.bundles)*t.stride+v.val) % (2^w) = v.val + t.stride * (t.bundles+b'.val)
    have bound := Nat.mul_le_mul_right t.stride (show b'.val+t.bundles+1 ≤ 2*t.bundles by have := b'.isLt; omega)
    rw [Nat.succ_mul] at bound
    have fit := reg.outputFits
    change t.outputBase.val+(2*t.bundles)*t.stride ≤ 2^w at fit
    rw [Nat.mod_eq_of_lt (by have := v.isLt.trans_le reg.motifFits; omega)]
    ac_rfl

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleFixedGatherTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The complete key rectangle built by a single fixed native scan

The dense traversal visits the live prefixes of both row classes exactly
once and preserves all padding. The resulting key table has the same
readback and external frame as the bounded row-wise construction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM BundleKeys

variable {w : ℕ} (t : KeyTable w) (reg : t.Layout)

private theorem slot_at (b : Fin t.bundles) (i : Fin t.thickCount ⊕ Fin t.motifCount) :
    (slot t reg (entryIndex t (b,i))).val = i.elim
      (fun z ↦ b.val*t.stride+z.val) (fun z ↦ (t.bundles+b.val)*t.stride+z.val) := by
  cases i <;> simp [slot,physical,finProdFinEquiv, Nat.mul_comm,Nat.add_comm]

private theorem live (j : Fin (entryCount t)) :
    ∃ b i, b < 2*t.bundles ∧ i < t.rowSize b ∧ (slot t reg j).val = b*t.stride+i := by
  obtain ⟨⟨b,i | i⟩,rfl⟩ := (entryIndex t).surjective j
  · exact ⟨b.val,i.val,by have := b.isLt; omega,by simp [KeyTable.rowSize,b.isLt],slot_at t reg b (.inl i)⟩
  · exact ⟨t.bundles+b.val,i.val,by have := b.isLt; omega,by simp [KeyTable.rowSize],slot_at t reg b (.inr i)⟩

private theorem cover (b : ℕ) (hb : b < 2*t.bundles) (i : ℕ) (hi : i < t.rowSize b) :
    ∃ j, (slot t reg j).val = b*t.stride+i := by
  by_cases h : b < t.bundles
  · let z : Fin t.thickCount := ⟨i, by simpa [KeyTable.rowSize,h] using hi⟩
    exact ⟨entryIndex t (⟨b,h⟩,.inl z),slot_at t reg _ _⟩
  · let z : Fin t.motifCount := ⟨i, by simpa [KeyTable.rowSize,h] using hi⟩
    let r : Fin t.bundles := ⟨b-t.bundles,by omega⟩
    refine ⟨entryIndex t (r,.inr z), ?_⟩
    rw [slot_at]
    change (t.bundles + (b-t.bundles))*t.stride+i = _
    rw [Nat.add_sub_of_le (by omega)]

/-- Single native table and one public parameter bank for all old IDs.
The total call count is the sum of the exact two fiber sizes over all ports. -/
theorem table_run (hsize : entryCount t < 2^w) (m : Memory w)
    (legal : ∀ b < 2*t.bundles, ∀ i < t.rowSize b, (m (t.idStart b+i)).val < t.arcCount) :
    ∃ rs, FullRun (parameters t) m (slot t reg) rs ∧
      t.Completed m (after m (eventLog rs)) (2*t.bundles) := by
  have eqn : slots t = 2*t.bundles*t.stride := by rw [slots,two_mul]
  have regions : ScanLayout (parameters t) (slots t) t.arcCount := by
    rw [eqn]; exact ⟨reg.idsFit,reg.keysFit,reg.outputFits,reg.idsApart,reg.keysApart⟩
  obtain ⟨rs,run⟩ := full_run (parameters t) m (slot t reg) regions (offset_eq t reg hsize) (fun j ↦ by
    obtain ⟨b,i,hb,hi,he⟩ := live t reg j
    change (m (t.idsBase.val+(slot t reg j).val)).val < _
    rw [he,← Nat.add_assoc]; exact legal b hb i hi)
  refine ⟨rs,run,⟨fun b hb i hi ↦ ?_,fun addr outside ↦ ?_⟩⟩
  · obtain ⟨j,he⟩ := cover t reg b hb i hi
    simpa only [KeyTable.lookup,KeyTable.idStart,KeyTable.outStart,he,Nat.add_assoc,show parameters t 4 = t.idsBase from rfl,show parameters t 5 = t.keyBase from rfl,show parameters t 6 = t.outputBase from rfl] using run.readback j
  · apply run.frame
    intro j
    obtain ⟨b,i,hb,hi,he⟩ := live t reg j
    change addr ≠ t.outputBase.val+(slot t reg j).val
    have bound := outside b hb
    dsimp [KeyTable.outStart] at bound
    rw [he]; omega

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleLists
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.C_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.D_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.assignedBundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_coe _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.bundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.motifLaneEquiv_symm_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.placement_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleA_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleB_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleD_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.sourceLane_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.thick_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_add _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_zero _root_.OAI.Computability.VPVNP.Compression.sourcePosition_translate _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.translateArc_add _root_.OAI.Computability.VPVNP.Compression.translateArc_zero _root_.OAI.Computability.VPVNP.Compression.translateSite_add _root_.OAI.Computability.VPVNP.Compression.translateSite_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Slots.incidentBaseEquiv_val _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning original wires into the two lists of each packed bundle

In the first scan of Appendix E, an arc thick at both ends belongs to the
payload of its source bundle. Every other arc is a CD motif assigned to the
bundle of its thin C endpoint. The classified arc directory supplies one row
identifier per original arc. The native bounded-append pass then visits each
original arc once, recording its identifier in exactly one row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleLists

open Compression Compression.PackingData BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

variable {V H Tag L : Type} {d c A n : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

omit [AddCommGroup Tag] [AddCommGroup L] in
theorem bucketIndex_thick_val (site : Site V Tag L ≃ Fin n) (b : Port V Tag L d) :
    (bucketIndex site (.inl b)).val = (site b.1).val * d + b.2.val := by
  change b.2.val + d * (site b.1).val = _
  ac_rfl

omit [AddCommGroup Tag] [AddCommGroup L] in
theorem bucketIndex_motif_val (site : Site V Tag L ≃ Fin n) (b : Port V Tag L d) :
    (bucketIndex site (.inr b)).val = n*d + ((site b.1).val * d + b.2.val) := by
  change n*d + (b.2.val + d * (site b.1).val) = _
  ac_rfl

variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- Once the classification and zero counts occupy their physical arrays,
the native preimage pass fills every bundle's two lists. There is one call
and four external probes per original arc. -/
theorem fill_run (hc : 2 ≤ c) (p : Fin 6 → Word w) (reg : RowRegions p)
    (hA : (p 0).val = A) (hn : (p 2).val = n*d+n*d) (hcap : pieceCount d c ≤ (p 4).val)
    (mem : Memory w) (owners : ∀ i : Word w, i < p 0 → ownerAt p mem i = wordOwner P arcs site i)
    (zero : ∀ u : Word w, u < p 2 → mem (countAt p u).val = 0) :
    let M := (template collectPreimage 3).instantiate w p
    ∃ rs, runSegment M.program 23 (some 0) mem (List.replicate A []) = some rs ∧
      PreimagesAt p (wordOwner P arcs site) (after mem (eventLog rs)) A ∧
      (∀ b : Bucket V Tag L d, let u := Fin.ofNat (2^w) (bucketIndex site b).val
        rowRepresents (after mem (eventLog rs)) (countAt p u) (rowAt p u) (arcList P arcs site b)) ∧
      rs.length = A ∧ RAMBuckets.cost Report.probes rs = 5*A ∧
      ∀ r ∈ rs, r.events.length = 22 := by
  intro M
  have ha : A ≤ 2^w := hA ▸ (p 0).isLt.le
  have hb : n*d+n*d ≤ 2^w := hn ▸ (p 2).isLt.le
  have legal (i : Word w) (hi : i < p 0) : wordOwner P arcs site i < p 2 := by
    let j : Fin A := ⟨i.val, hA ▸ hi⟩
    have e : Fin.ofNat (2^w) j.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    change (encodedPlacement _ _ _ i).val < (p 2).val
    rw [← e, encodedPlacement_eq arcs (bucketIndex site) (bucketOf P) ha hb j, hn]
    exact (bucketIndex site _).isLt
  have capacity (u : Word w) (hu : u < p 2) :
      (preimagePrefix (wordOwner P arcs site) u (p 0).val).length ≤ (p 4).val := by
    let j : Fin (n*d+n*d) := ⟨u.val, hn ▸ hu⟩
    obtain ⟨b, he⟩ := (bucketIndex site (d := d)).surjective j
    have eu : Fin.ofNat (2^w) (bucketIndex site b).val = u := by
      rw [he]; exact Fin.ext (Nat.mod_eq_of_lt u.isLt)
    rw [← eu, hA]
    change (arcList P arcs site b).length ≤ _
    rw [arcList_length P arcs site hc ha hb]
    cases b with
    | inl b =>
      apply le_trans _ hcap
      exact Nat.div_le_div_right (by omega : 2^c*d ≤ 3*(2^c*d))
    | inr b => exact hcap
  have start : PreimagesAt p (wordOwner P arcs site) mem 0 := by
    refine ⟨owners, fun u hu ↦ ?_⟩
    simp [preimagePrefix, rowRepresents, zero u hu]
    exact fun i => i.elim0
  obtain ⟨rs,hr,hlists,hlen,hwork⟩ := collectPreimages_run reg legal capacity start A (by simp [hA])
  have full : PreimagesAt p (wordOwner P arcs site) (after mem (eventLog rs)) A := by
    simpa only [Nat.zero_add] using hlists
  refine ⟨rs,hr,full,fun b ↦ full.rows _ ?_,hlen,?_,fun r hr' ↦ (hwork r hr').1⟩
  · change (bucketIndex site b).val % (2^w) < (p 2).val
    have h := (bucketIndex site b).isLt
    rw [Nat.mod_eq_of_lt (h.trans_le hb), hn]; exact h
  · exact (preimagePass_cost (fun r hr' ↦ (hwork r hr').2)).trans (by rw [hlen])

end CompressorRecords.BundleLists

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleRank
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_motif _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ranks of the CD pieces and the old thick wires in an absolute bundle

Appendix E collects two bounded lists at each packed bundle. The old arc label
distinguishes parallel wires. A CD piece is ranked by its old arc after
discarding the residual lane. A thick wire is ranked by its color and slot.
Translating either list to role-A lane zero preserves these comparisons, so
the native unsigned rank scan computes the numbers used in the shrinking step.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRank

open Compression Compression.PackingData Slots

variable {V H Tag L : Type} {d c N J : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

private theorem row_length {E S : Type*} [Fintype E] [DecidableEq E] [DecidableEq S]
    {port : E → S} {b : S} (r : IncidentRow port b) :
    r.ids.length = Fintype.card {e // port e = b} := by
  rw [← List.toFinset_card_of_nodup r.nodup, Fintype.card_subtype]
  congr 1
  ext e
  simp [r.complete]

private theorem count_rank {E S : Type*} [Fintype E] [DecidableEq E] [DecidableEq S]
    {port : E → S} {b : S} (r : IncidentRow port b) {n k : ℕ} (key : E → Fin k)
    (num : {a // port a = b} ≃ Fin n)
    (hlt : ∀ x y, num x < num y ↔ key x.1 < key y.1) (a : {e // port e = b}) :
    (num a).val = r.ids.countP (fun e ↦ decide (key e < key a.1)) := by
  let lower := num.subtypeEquiv (p := fun x ↦ key x.1 < key a.1)
    (q := fun i ↦ i.val < (num a).val) (fun x ↦ (hlt x a).symm)
  let ids := r.ids.toFinset.filter (fun e ↦ key e < key a.1)
  let members : {x : {e // port e = b} // key x.1 < key a.1} ≃ ids := {
    toFun := fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((r.complete _).mpr x.1.2), x.2⟩⟩
    invFun := fun x ↦ ⟨⟨x.1, (r.complete _).mp (List.mem_toFinset.mp (Finset.mem_filter.mp x.2).1)⟩,
      (Finset.mem_filter.mp x.2).2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_fin_lt_of_le (num a).isLt.le, ← Fintype.card_congr lower,
    Fintype.card_congr members, Fintype.card_coe]
  exact r.nodup.card_eq_countP

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

theorem motifRow_length (hc : 2 ≤ c) (b : Site V Tag L × Fin d) (r : IncidentRow P.bundle b) :
    r.ids.length = 3 * (2 ^ c * d) / 4 := by
  classical
  exact (row_length r).trans (P.card_motifs_bundle hc b)

theorem thickRow_length (hc : 2 ≤ c) (b : Site V Tag L × Fin d)
    (r : IncidentRow (fun e : P.ThickWire ↦ e.1.1) b) :
    r.ids.length = 2 ^ c * d / 4 := by
  classical
  exact (row_length r).trans (P.card_thick_fiber hc b)

/-- The piece numbers of Appendix C compare by the relative keys even at an
arbitrary absolute bundle. Transport back uses the lane of role A. -/
theorem sortedBundle_lt (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (hc : 2 ≤ c)
    (b : Site V Tag L × Fin d) (x y : P.MotifFiber b) :
    P.sortedBundleNumbering vertices tags hc b x < P.sortedBundleNumbering vertices tags hc b y ↔
      motifKey P vertices tags x.1 < motifKey P vertices tags y.1 := by
  let z : Site V Tag L × Fin d := ((b.1.1, b.1.2.1, 0), b.2)
  let toZero (u : P.MotifFiber b) : P.MotifFiber z :=
    ⟨P.translateMotif u.1 (-b.1.2.2), by simp [z, u.2, translateSite]⟩
  let key := fun u : P.MotifFiber z ↦ motifKey P vertices tags u.1
  let := LinearOrder.lift' key (P.motifFiberIndex_injective vertices tags z)
  let e := (Fintype.orderIsoFinOfCardEq (P.MotifFiber z) (P.card_motifs_bundle hc z)).symm
  change e (toZero x) < e (toZero y) ↔ _
  rw [e.lt_iff_lt]
  change motifKey P vertices tags (P.translateMotif x.1 _) <
    motifKey P vertices tags (P.translateMotif y.1 _) ↔ _
  simp [motifKey]

theorem sortedThick_lt (hc : 2 ≤ c) (b : Site V Tag L × Fin d) (x y : P.ThickFiber b) :
    P.sortedThickNumbering hc b x < P.sortedThickNumbering hc b y ↔ thickKey P x.1 < thickKey P y.1 := by
  let z : Site V Tag L × Fin d := ((b.1.1, b.1.2.1, 0), b.2)
  let toZero (u : P.ThickFiber b) : P.ThickFiber z :=
    ⟨P.translateThickWire u.1 (-b.1.2.2), by
      change (translateSite u.1.1.1.1 _, u.1.1.1.2) = _
      simp [z, u.2, translateSite]⟩
  let := LinearOrder.lift' (P.thickFiberIndex z) (P.thickFiberIndex_injective z)
  let e := (Fintype.orderIsoFinOfCardEq (P.ThickFiber z) (P.card_thick_fiber hc z)).symm
  change e (toZero x) < e (toZero y) ↔ _
  rw [e.lt_iff_lt]
  rfl

/-- Count smaller keys in the collected CD row to recover its piece number. -/
theorem motif_rank (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (hc : 2 ≤ c)
    (b : Site V Tag L × Fin d) (r : IncidentRow P.bundle b) (x : P.MotifFiber b) :
    (P.sortedBundleNumbering vertices tags hc b x).val =
      r.ids.countP (fun y ↦ decide (motifKey P vertices tags y < motifKey P vertices tags x.1)) := by
  classical
  exact count_rank r _ _ (sortedBundle_lt P vertices tags hc b) x

/-- Count smaller keys in the collected thick row to recover its concatenation number. -/
theorem thick_rank (hc : 2 ≤ c) (b : Site V Tag L × Fin d)
    (r : IncidentRow (fun a : P.ThickWire ↦ a.1.1) b) (x : P.ThickFiber b) :
    (P.sortedThickNumbering hc b x).val =
      r.ids.countP (fun a ↦ decide (thickKey P a < thickKey P x.1)) := by
  classical
  exact count_rank r _ _ (sortedThick_lt P hc b) x

open BurstRAM

end CompressorRecords.BundleRank

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleGather
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recovering the two bundle numberings from the classified arc directory

The preimage pass stores original arc IDs. To rank one of them, gather the
keys at those IDs into a consecutive row and run the native rank scan on the
row. Both steps use the same actual arc order, including distinct parallel
arcs. Their order in memory can differ from their order by relative key.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather

open Compression Compression.PackingData BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open BundleLists Slots BundleRank

variable {V H Tag L : Type} {A n d c w N J : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)
variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)
variable (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w)

/-- Materialized row addresses correspond one-for-one to old thick wires.
The classifier column can be populated anywhere disjoint from the destination. -/
theorem thick_read (b : _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.Port V Tag L d) (mem out : Memory w) (g : Fin 3 → Word w)
    (hf : 2^c*d ≤ 2^w)
    (keys : ∀ a : P.ThickWire, mem ((g 1).val+(arcs a.val).val) = (thickKey P a).castLE hf)
    (copy : ∀ i : Fin (arcList (w := w) P arcs site (.inl b)).length,
      out ((g 2).val+i.val) = mem ((g 1).val+(arcs (ordinalEquiv P arcs site hA hn (.inl b) i).val).val)) :
    let r := thickRow P arcs site hA hn b
    ∀ i : Fin r.ids.length, out ((g 2).val+i.val) = (thickKey P r.ids[i.val]).castLE hf := by
  intro r i
  let j : Fin (arcList (w := w) P arcs site (.inl b)).length :=
    ⟨i.val, by simpa [r,thickRow,incident] using i.isLt⟩
  have he : r.ids[i.val] = (thickEquiv P b (ordinalEquiv P arcs site hA hn (.inl b) j)).val := by
    simp [r,thickRow,incident,j]
  rw [he, copy j]
  exact keys (thickEquiv P b (ordinalEquiv P arcs site hA hn (.inl b) j)).val

theorem motif_read (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (b : _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.Port V Tag L d)
    (mem out : Memory w) (g : Fin 3 → Word w) (hf : N*(J*(d*(2^c*d))) ≤ 2^w)
    (keys : ∀ m : P.Motif, mem ((g 1).val+(arcs m.val).val) = (motifKey P vertices tags m).castLE hf)
    (copy : ∀ i : Fin (arcList (w := w) P arcs site (.inr b)).length,
      out ((g 2).val+i.val) = mem ((g 1).val+(arcs (ordinalEquiv P arcs site hA hn (.inr b) i).val).val)) :
    let r := motifRow P arcs site hA hn b
    ∀ i : Fin r.ids.length, out ((g 2).val+i.val) = (motifKey P vertices tags r.ids[i.val]).castLE hf := by
  intro r i
  let j : Fin (arcList (w := w) P arcs site (.inr b)).length :=
    ⟨i.val, by simpa [r,motifRow,incident] using i.isLt⟩
  have he : r.ids[i.val] = (motifEquiv P b (ordinalEquiv P arcs site hA hn (.inr b) j)).val := by
    simp [r,motifRow,incident,j]
  rw [he, copy j]
  exact keys (motifEquiv P b (ordinalEquiv P arcs site hA hn (.inr b) j)).val

end CompressorRecords.BundleGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleTableReadback
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Typed readback of the complete rectangular bundle key table

The ID rows in the post-memory of the native append pass supply the addresses
for the complete key-gathering schedule. Every live cell of the resulting
rectangle contains the key of the corresponding thick wire or motif. The
whole schedule costs four calls-plus-probes per original arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather

open Compression Compression.PackingData BurstRAM BundleLists BundleRank BundleKeys

variable {V H Tag L : Type} {n d c A w N J : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)
variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)

omit [AddCommGroup Tag] [AddCommGroup L] in
private theorem size_index (p : Fin 6 → Word w) (keys out widths : Word w) (b : Bucket V Tag L d) :
    (table A n d c p keys out widths).rowSize (bucketIndex site b).val = rowLength (c := c) b := by
  cases b with
  | inl b =>
    change (if (portIndex site b).val < n*d then _ else _) = _
    rw [ite_eq_left (portIndex site b).isLt]; rfl
  | inr b =>
    change (if n*d+(portIndex site b).val < n*d then _ else _) = _
    rw [ite_eq_right (by omega)]; rfl

variable (p : Fin 6 → Word w) (keys out widths : Word w)
local notation "T" => table A n d c p keys out widths

omit [AddCommGroup Tag] [AddCommGroup L] in
private theorem idStart_eq (reg : (T).Layout) (hn : n*d+n*d ≤ 2^w) (b : Bucket V Tag L d) :
    (T).idStart (bucketIndex site b).val = (rowAt p (Fin.ofNat _ (bucketIndex site b).val)).val := by
  let i := (bucketIndex site b).val
  have hi : i < n*d+n*d := (bucketIndex site b).isLt
  have fit := reg.idsFit
  change (p 5).val + (2*(n*d))*(p 4).val ≤ 2^w at fit
  change (p 5).val + i*(p 4).val = (p 5+Fin.ofNat (2^w) i * p 4).val
  rw [Fin.val_add, Fin.val_mul, Fin.val_ofNat, Nat.mod_eq_of_lt (hi.trans_le hn), Nat.add_mod_mod]
  by_cases hs : (p 4).val = 0
  · simp [hs, Nat.mod_eq_of_lt (p 5).isLt]
  · have h := Nat.mul_le_mul_right (p 4).val (show i+1 ≤ 2*(n*d) by omega)
    rw [Nat.succ_mul] at h
    exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem id_at (reg : (T).Layout) (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w)
    (b : Bucket V Tag L d) (mem : Memory w) (stored : Stored P arcs site p mem)
    (i : Fin (arcList (w := w) P arcs site b).length) :
    (mem ((T).idStart (bucketIndex site b).val+i.val)).val = (arcs (ordinalEquiv P arcs site hA hn b i).val).val := by
  rw [idStart_eq site p keys out widths reg hn b, (stored b).2 i]
  change ((arcList P arcs site b).get i).val = _
  rw [ordinalEquiv_id P arcs site hA hn, Fin.val_ofNat, Nat.mod_eq_of_lt ((arcs _).isLt.trans_le hA)]

include P arcs site in
omit [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L] in
private theorem total_arcs (hc : 2 ≤ c) : (n*d)*(2^c*d/4 + pieceCount d c) = A := by
  let f : Arc V H Tag L d c ≃ Fin ((n*d)*(2^c*d)) :=
    ((portIndex site).prodCongr (((bitWordFinEquiv c).prodCongr P.slotLabel).trans finProdFinEquiv)).trans finProdFinEquiv
  have e : (n*d)*(2^c*d) = A := by simpa using Fintype.card_congr (f.symm.trans arcs)
  rw [← e]
  congr 1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hc
  unfold pieceCount
  rw [pow_add, show 2^2 = 4 by decide, Nat.mul_assoc]
  omega

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

private theorem size_arcList (hc : 2 ≤ c) (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w)
    (b : Bucket V Tag L d) :
    (T).rowSize (bucketIndex site b).val = (arcList (w := w) P arcs site b).length :=
  (size_index site p keys out widths b).trans (arcList_length P arcs site hc hA hn b).symm

private theorem table_legal (hc : 2 ≤ c) (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w) (reg : (T).Layout)
    (initial : Memory w) (stored : Stored P arcs site p initial) (j : ℕ) (hj : j < 2*(T).bundles)
    (i : ℕ) (hi : i < (T).rowSize j) :
    (initial ((T).idStart j+i)).val < (T).arcCount := by
  have size := size_arcList P arcs site p keys out widths hc hA hn
  change j < 2*(n*d) at hj
  obtain ⟨b,hb⟩ := (bucketIndex site (d := d)).surjective ⟨j,by omega⟩
  have he : (bucketIndex site b).val = j := congrArg Fin.val hb
  let k : Fin (arcList (w := w) P arcs site b).length := ⟨i, by rwa [← size b, he]⟩
  exact he ▸ (id_at P arcs site p keys out widths reg hA hn b initial stored k).trans_lt (arcs _).isLt

private theorem keyRows_completed (hc : 2 ≤ c) (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w) (reg : (T).Layout)
    (initial final : Memory w) (stored : Stored P arcs site p initial)
    (done : (T).Completed initial final (2*(T).bundles)) :
    KeyRows P arcs site p keys out widths hA hn initial final := by
  intro b i
  have size := size_arcList P arcs site p keys out widths hc hA hn
  have hb := (bucketIndex site b).isLt
  have h := done.filled (bucketIndex site b).val (show _ < 2*(n*d) by omega) i.val ((size b).symm ▸ i.isLt)
  rw [KeyTable.lookup, id_at P arcs site p keys out widths reg hA hn b initial stored i] at h
  exact h

/-- A single public bank supplies the cursor decoder and all three bases
for the entire gather. Its report sequence has the exact same physical
readback and cost as the row-wise schedule. -/
theorem fixed_gather_table (hc : 2 ≤ c) (hA : A < 2^w) (hn : n*d+n*d ≤ 2^w) (reg : (T).Layout)
    (initial : Memory w) (stored : Stored P arcs site p initial) :
    ∃ rs, Fixed.FullRun (Fixed.parameters T) initial (Fixed.slot T reg) rs ∧
      (T).Completed initial (after initial (eventLog rs)) (2*(T).bundles) ∧
      KeyRows P arcs site p keys out widths hA.le hn initial (after initial (eventLog rs)) ∧
      RAMBuckets.cost Report.probes rs = 4*A := by
  have count : Fixed.entryCount T = A := total_arcs P arcs site hc
  obtain ⟨rs,run,done⟩ := Fixed.table_run T reg (count ▸ hA) initial
    (table_legal P arcs site p keys out widths hc hA.le hn reg initial stored)
  exact ⟨rs,run,done,keyRows_completed P arcs site p keys out widths hc hA.le hn reg initial _ stored done,
    run.cost.trans (congrArg (4*·) count)⟩

end CompressorRecords.BundleGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPortRankRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-degree rank worker indexed by the old outgoing port

The burst call loads the port's classified owner, its key, and its owner's
count. It scans a fixed number of cells in the owner's key row. A saturating
countdown masks the unused tail of a thick row, so the initial contents of the
tail cells are immaterial. The resulting rank is written at the old port's
absolute address, and the returned cursor advances to the next port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRankRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

private theorem word_succ (k : ℕ) : Fin.ofNat (2^w) (k+1) = Fin.ofNat _ k+1 := by
  apply Fin.ext
  simp [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem samples_eq_ofFn (m : Memory w) (ptr : Word w) (n : ℕ) :
    samples m ptr n = List.ofFn (fun j : Fin n ↦ m (ptr + Fin.ofNat _ j.val).val) := by
  induction n generalizing ptr with
  | zero => rfl
  | succ n ih =>
    rw [samples, List.ofFn_succ, ih]
    simp only [Fin.val_zero, Fin.ofNat_zero, add_zero, Fin.val_succ, word_succ]
    congr 2
    funext j
    rw [add_right_comm, add_assoc]

theorem row_eq_map (p : Fin 6 → Word w) (m : Memory w) (i : Word w) (cap : ℕ) :
    row p m i cap = (List.range cap).map fun j ↦ m (start p m i + Fin.ofNat _ j).val := by
  rw [row, samples_eq_ofFn]
  apply List.ext_getElem <;> simp

theorem visit_length (cap : ℕ) : (visit cap).length = 19 + 9*cap := by
  have h (n : ℕ) : (walk n).length = 9*n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [walk, step, ih]; omega
  simp [visit, setup, finish, h]; omega

private theorem div_val (x y : Word w) : (div x y).val = x.val / y.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)

private theorem active (x : Word w) : div x x = if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · simp [hx, div, BinaryOp.eval]
  · rw [ite_eq_right hx]
    change Fin.ofNat _ (x.val / x.val) = _
    rw [Nat.div_self (Nat.pos_of_ne_zero (fun h ↦ hx (Fin.ext h)))]
    rfl

private theorem lessIndicator (x pivot : Word w) :
    div (div pivot (x+1)) (div pivot (x+1)) = if x < pivot then 1 else 0 := by
  rw [active]
  have hs : (x+1).val = (x.val+1) % (2^w) := by
    simp [Fin.val_add, Nat.add_mod_mod]
  by_cases h : x < pivot
  · have lt : x.val < pivot.val := h
    have hs' := Nat.mod_eq_of_lt (show x.val+1 < 2^w by have := pivot.isLt; omega)
    have hn : div pivot (x+1) ≠ 0 := by
      intro hz
      have := congrArg Fin.val hz
      rw [div_val, hs, hs'] at this
      exact (Nat.ne_of_gt (Nat.div_pos lt (Nat.zero_lt_succ _))) this
    simp [h, hn]
  · have le : pivot.val ≤ x.val := le_of_not_gt h
    have hz : div pivot (x+1) = 0 := by
      apply Fin.ext
      rw [div_val, hs]
      by_cases fit : x.val+1 < 2^w
      · rw [Nat.mod_eq_of_lt fit, Nat.div_eq_of_lt (by omega)]; rfl
      · have top : x.val+1 = 2^w := by have := x.isLt; omega
        rw [top, Nat.mod_self, Nat.div_zero]; rfl
    simp [h, hz]

private theorem setup_trace (p : Fin 6 → Word w) (m : Memory w) (i : Word w) :
    ∃ r, trace p i setup (fun _ ↦ 0) m = some (preEvents p m i,r,m) ∧
      r 0 = i ∧ r 1 = start p m i ∧ r 2 = pivot p m i ∧ r 3 = lengthAt p m i ∧
      r 4 = 0 ∧ r 5 = 1 := by
  simp (config := {decide := true}) [setup, preEvents, owner, pivot, start, lengthAt,
    trace, Op.effect, BinaryOp.eval, Function.update]
  rfl

private theorem step_trace (p : Fin 6 → Word w) (m : Memory w) (i : Word w)
    (r : Regs w 9) (h1 : r 5 = 1) :
    let live := if r 3 = 0 then 0 else (1 : Word w)
    let lt := if m (r 1).val < r 2 then (1 : Word w) else 0
    ∃ s, trace p i step r m =
      some ([.read (r 1) (m (r 1).val),.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick],s,m) ∧
      s 0 = r 0 ∧ s 1 = r 1+1 ∧ s 2 = r 2 ∧ s 3 = r 3-live ∧
      s 4 = r 4+live*lt ∧ s 5 = 1 := by
  dsimp only
  simp (config := {decide := true}) [step, trace, Op.effect, Function.update, h1,
    BinaryOp.eval] at *
  refine ⟨active (r 3), ?_⟩
  change div (r 3) (r 3) * div (div (r 2) (m (r 1).val + 1)) (div (r 2) (m (r 1).val + 1)) = _
  rw [active, lessIndicator]
  split <;> simp_all

private theorem walk_trace (p : Fin 6 → Word w) (m : Memory w) (i : Word w)
    (cap : ℕ) (r : Regs w 9) (hone : r 5 = 1) :
    ∃ s, trace p i (walk cap) r m = some (walkEvents m (r 1) cap,s,m) ∧
      s 0 = r 0 ∧ s 5 = 1 ∧ s 4 = r 4 +
        Fin.ofNat _ (((samples m (r 1) cap).take (r 3).val).countP fun x ↦ decide (x < r 2)) := by
  induction cap generalizing r with
  | zero => exact ⟨r, rfl, rfl, hone, by simp [samples]⟩
  | succ n ih =>
    obtain ⟨s, hs, h0, hptr, hpiv, hrem, hacc, hu⟩ := step_trace p m i r hone
    obtain ⟨t, ht, h0', hu', hv⟩ := ih s hu
    refine ⟨t, ?_, h0'.trans h0, hu', ?_⟩
    · simp [walk, trace_append, hs, ht, walkEvents, hptr]
    rw [hv, hacc, hptr, hpiv, hrem]
    by_cases hr : r 3 = 0
    · simp [hr]
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (fun h ↦ hr (Fin.ext h))
      have hleft : (r 3-1).val = k := by rw [Fin.val_sub_one_of_ne_zero hr, hk]; omega
      simp only [hr, ite_false, if_false, hleft, samples, hk, List.take_succ_cons, one_mul, List.countP_cons]
      by_cases hlt : m (r 1).val < r 2
      · simp only [hlt, decide_true, ite_true, if_true, word_succ]
        ac_rfl
      · simp [hlt]

private theorem finish_trace (p : Fin 6 → Word w) (m : Memory w) (i : Word w) (r : Regs w 9)
    (h0 : r 0 = i) (hu : r 5 = 1) :
    ∃ s, trace p i finish r m = some (finalEvents p i (r 4),s,writeMemory m (p 5+i) (r 4)) ∧
      s 0 = i+1 := by
  simp (config := {decide := true}) [finish, trace, Op.effect, BinaryOp.eval,
    finalEvents, Function.update, h0, hu]

private theorem walk_stats (m : Memory w) (ptr : Word w) (cap : ℕ) (tail : List (Event w)) :
    countProbes (walkEvents m ptr cap ++ tail) = cap + countProbes tail ∧
      (walkEvents m ptr cap ++ tail).length = 9*cap + tail.length ∧
      after m (walkEvents m ptr cap ++ tail) = after m tail := by
  induction cap generalizing ptr with
  | zero => simp [walkEvents]
  | succ n ih =>
    obtain ⟨hp,hl,hm⟩ := ih (ptr+1)
    refine ⟨?_, ?_, hm⟩
    · change 1 + countProbes (walkEvents m (ptr+1) n ++ tail) = _; omega
    · change (walkEvents m (ptr+1) n ++ tail).length + 9 = _; omega

/-- Actual native execution on arbitrary external words, including unused row
cells equal to the largest representable word. -/
theorem run_one (p : Fin 6 → Word w) (m : Memory w) (i : Word w) (cap : ℕ) :
    let M := (template (visit cap) 0).instantiate w p
    ∃ es, execute M.program (1+(visit cap).length) (M.program.start i) m [] = some ⟨es,some (i+1)⟩ ∧
      after m es = writeMemory m (p 5+i) (result p m i cap) ∧ countProbes es = cap+4 ∧
      es.length = (visit cap).length := by
  obtain ⟨r,hs,h0,hptr,hpiv,hrem,hacc,hu⟩ := setup_trace p m i
  obtain ⟨s,hw,hs0,hsu,hs4⟩ := walk_trace p m i cap r hu
  obtain ⟨t,hf,hret⟩ := finish_trace p m i s (hs0.trans h0) hsu
  have heq : s 4 = result p m i cap := by simpa only [result,row,hptr,hpiv,hrem,hacc,zero_add] using hs4
  rw [heq] at hf
  let tail := finalEvents p i (result p m i cap)
  obtain ⟨hp,hl,hm⟩ := walk_stats m (r 1) cap tail
  refine ⟨preEvents p m i ++ (walkEvents m (r 1) cap ++ tail), ?_, hm, ?_, ?_⟩
  · change execute ((template (visit cap) 0).instantiate w p).program (1+(visit cap).length)
      ⟨_, i, fun _ ↦ 0, fun _ ↦ 0⟩ m [] = _
    rw [execute_template, run_eq_trace, visit, trace_append, trace_append, hs]
    simp [hw,hf,hret,List.append_assoc,tail]
  · change 1+(1+(1+countProbes (walkEvents m (r 1) cap ++ tail))) = _
    change countProbes (walkEvents m (r 1) cap ++ tail) = cap+1 at hp
    omega
  · rw [List.length_append, visit_length, hl]
    change 15+(9*cap+4) = _
    omega

end CompressorRecords.PortRankRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPortRankScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Filling the absolute-port rank table

The classifier's owner and pivot columns, the bundle counts and the rectangular
key table are read-only throughout the scan. The output column is indexed by
the original arc's full outgoing-port ID, including the residual lane.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRankRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

private theorem result_congr (p : Fin 6 → Word w) (i : Word w) (cap : ℕ) {m init : Memory w}
    (eqv : ∀ a ∈ inputs p init i cap, m a.val = init a.val) :
    result p m i cap = result p init i cap := by
  have ho : owner p m i = owner p init i := eqv (p 0+i) (by simp [inputs])
  have hp : pivot p m i = pivot p init i := eqv (p 1+i) (by simp [inputs])
  have hlen : lengthAt p m i = lengthAt p init i := by
    simp only [lengthAt, ho]
    exact eqv _ (by simp [inputs])
  have hs : start p m i = start p init i := by simp only [start, ho]
  have hrow : row p m i cap = row p init i cap := by
    simp only [row_eq_map, hs]
    apply List.map_congr_left
    intro j hj
    exact eqv _ (List.mem_append_right _ (List.mem_map.mpr ⟨j,hj,rfl⟩))
  simp only [result, hp, hlen, hrow]

private theorem visit_segment {p : Fin 6 → Word w} {initial : Memory w} {cap A : ℕ}
    (reg : Regions p initial cap A) (k n : ℕ) (hk : k+n ≤ A) :
    SlotOwnerPass.Visit ((template (visit cap) 0).instantiate w p).program (1+(visit cap).length)
      (cap+4) (visit cap).length (p 5).val k n (fun i ↦ result p initial (Fin.ofNat _ i) cap) initial := by
  intro j _ hj m frame
  let i := Fin.ofNat (2^w) j
  have heq := result_congr p i cap (m := m) (init := initial)
    (fun a ha ↦ frame a.val (by have := reg.reads j (by omega) a ha; omega))
  obtain ⟨es,he,hm,hp,hl⟩ := run_one p m i cap
  have hs : i+1 = Fin.ofNat (2^w) (j+1) := by
    apply Fin.ext
    simp [i, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
  have hd : p 5+i = Fin.ofNat (2^w) ((p 5).val+j) := by
    apply Fin.ext
    simp [i, Fin.val_add, Nat.add_mod_mod]
  exact ⟨es, hs ▸ he, by rw [hm,hd,heq], hp,hl⟩

/-- The complete increasing-cursor rank scan has one call per old port,
`cap+4` probes per call, and a frame covering every other external array. -/
theorem scan_run (p : Fin 6 → Word w) (initial : Memory w) (cap A : ℕ)
    (reg : Regions p initial cap A) :
    let M := (template (visit cap) 0).instantiate w p
    ∃ rs, SlotOwners.FilledRun M.program (1+(visit cap).length) (cap+4) (visit cap).length
      A (p 5) (fun j ↦ result p initial (Fin.ofNat _ j) cap) initial rs := by
  apply SlotOwners.filled_run _ _ _ _ _ _ _ initial reg.outputFits
  exact visit_segment reg 0 A (by omega)

theorem StoredRow.result {E : Type*} {K : ℕ} {p : Fin 6 → Word w} {m : Memory w} {i : Word w}
    {cap : ℕ} {key : E → Fin K} {fit : K ≤ 2^w} {e : E} {ids : List E}
    (h : StoredRow p m i cap key fit e ids) :
    result p m i cap = Fin.ofNat _ (ids.countP (fun a ↦ decide (key a < key e))) := by
  let word := fun a ↦ (key a).castLE fit
  have he : (row p m i cap).take (lengthAt p m i).val = ids.map word := by
    rw [row_eq_map, h.count]
    apply List.ext_getElem
    · simp [h.capacity]
    · intro j hj hk
      have hi : j < ids.length := by simpa using hk
      have hp := h.rowFits
      have ha : (start p m i + Fin.ofNat _ j).val = (start p m i).val+j := by
        rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [List.getElem_take, List.getElem_map, List.getElem_range, ha]
      exact h.keys ⟨j,hi⟩
  rw [PortRankRAM.result, he, h.pivot_eq, List.countP_map]
  rfl

open Compression Compression.PackingData Slots BundleRank

variable {V H Tag L : Type} {N J A d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (arcs : Arc V H Tag L d c ≃ Fin A)
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L] [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- From the two materialized key tables, a single fixed template fills the
entire rank column. Its entries are the exact piece numbers and concatenation
numbers of the packed graph, including distinct old wires with shared endpoints. -/
theorem graph_scan (p : Fin 6 → Word w) (initial : Memory w) (cap : ℕ)
    (reg : Regions p initial cap A) (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (hc : 2 ≤ c)
    (fitM : N*(J*(d*(2^c*d))) ≤ 2^w) (fitT : 2^c*d ≤ 2^w)
    (motifs : ∀ b (x : P.MotifFiber b), ∃ r : IncidentRow P.bundle b,
      StoredRow p initial (Fin.ofNat _ (arcs x.1.1).val) cap (motifKey P vertices tags)
        fitM x.1 r.ids)
    (thick : ∀ b (x : P.ThickFiber b), ∃ r : IncidentRow (fun a : P.ThickWire ↦ a.1.1) b,
      StoredRow p initial (Fin.ofNat _ (arcs x.1.1).val) cap (thickKey P) fitT x.1 r.ids) :
    let M := (template (visit cap) 0).instantiate w p
    ∃ rs, SlotOwners.FilledRun M.program (1+(visit cap).length) (cap+4) (visit cap).length
        A (p 5) (fun j ↦ result p initial (Fin.ofNat _ j) cap) initial rs ∧
      (∀ b (x : P.MotifFiber b), after initial (eventLog rs) ((p 5).val+(arcs x.1.1).val) =
        Fin.ofNat _ (P.sortedBundleNumbering vertices tags hc b x).val) ∧
      (∀ b (x : P.ThickFiber b), after initial (eventLog rs) ((p 5).val+(arcs x.1.1).val) =
        Fin.ofNat _ (P.sortedThickNumbering hc b x).val) := by
  obtain ⟨rs,run⟩ := scan_run p initial cap A reg
  refine ⟨rs,run,?_,?_⟩
  · intro b x
    obtain ⟨r,h⟩ := motifs b x
    rw [run.filled _ (arcs _).isLt, h.result, motif_rank P vertices tags hc b r x]
  · intro b x
    obtain ⟨r,h⟩ := thick b x
    rw [run.filled _ (arcs _).isLt, h.result, thick_rank P hc b r x]

end CompressorRecords.PortRankRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleRankLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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
local notation "T" => table A n d c p keys out widths
local notation "R" => rankPublic p keys out dest

theorem separated.outside {a m b n i : ℕ} (h : separated a m b n) (hi : i < m) :
    a+i < b ∨ b+n ≤ a+i := by unfold separated at h; omega

theorem rank_start (reg : (T).Layout) (mem : Memory w) (i : Word w)
    (hu : (ownerAt p mem i).val < 2*(n*d)) :
    (start R mem i).val = (T).outStart (ownerAt p mem i).val := by
  let u := ownerAt p mem i
  have fit := reg.outputFits
  change out.val + (2*(n*d))*(p 4).val ≤ 2^w at fit
  change (out + u*p 4).val = out.val+u.val*(p 4).val
  rw [Fin.val_add, Fin.val_mul, Nat.add_mod_mod]
  by_cases h : (p 4).val = 0
  · simp [h,Nat.mod_eq_of_lt out.isLt]
  · have hh := Nat.mul_le_mul_right (p 4).val (Nat.succ_le_of_lt hu)
    rw [Nat.succ_mul] at hh
    exact Nat.mod_eq_of_lt (by change u.val*_+_ ≤ _ at hh; omega)

theorem rank_row_fits (reg : (T).Layout) (u : ℕ) (hu : u < 2*(n*d)) :
    (T).outStart u + pieceCount d c ≤ 2^w := by
  have fit := reg.outputFits
  have cap := reg.motifFits
  have hh := Nat.mul_le_mul_right (p 4).val (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at hh
  change out.val + (2*(n*d))*(p 4).val ≤ 2^w at fit
  change pieceCount d c ≤ (p 4).val at cap
  change out.val+u*(p 4).val+pieceCount d c ≤ 2^w
  omega

theorem rank_regions (reg : (T).Layout) (sep : RankLayout p keys out dest A (2*(n*d)))
    (pre : RowRegions p) (hA : (p 0).val = A) (hB : (p 2).val = n*d+n*d)
    (mem : Memory w) (legal : ∀ i : Word w, i.val < A → (ownerAt p mem i).val < 2*(n*d)) :
    Regions R mem (pieceCount d c) A := by
  constructor
  · exact sep.destFits
  · intro j hj v hv
    let i := Fin.ofNat (2^w) j
    let u := ownerAt p mem i
    have hf := sep.destFits
    have hi : i.val = j := Nat.mod_eq_of_lt (by omega)
    have hu : u.val < 2*(n*d) := legal i (hi ▸ hj)
    change v ∈ [p 1+i,keys+i,p 3+u] ++ (List.range (pieceCount d c)).map (fun z ↦ start R mem i + Fin.ofNat _ z) at hv
    change v.val < dest.val ∨ dest.val+A ≤ v.val
    rcases List.mem_append.mp hv with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl
      · have hb := pre.ownersBeforeCounts
        rw [Fin.val_add,hi,Nat.mod_eq_of_lt (by have := (p 3).isLt; omega)]
        exact sep.owners.outside hj
      · have hb := reg.keysFit
        change keys.val+A ≤ 2^w at hb
        rw [Fin.val_add,hi,Nat.mod_eq_of_lt (by omega)]
        exact sep.keys.outside hj
      · have hb := pre.countsBeforeRows
        rw [Fin.val_add,Nat.mod_eq_of_lt (by have := (p 5).isLt; omega)]
        exact sep.counts.outside hu
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      have hz' := List.mem_range.mp hz
      have fits := rank_row_fits p keys out widths reg u.val hu
      have cap := reg.motifFits
      change pieceCount d c ≤ (p 4).val at cap
      rw [Fin.val_add,rank_start p keys out widths dest reg mem i hu,Fin.val_ofNat,Nat.add_mod_mod,
        Nat.mod_eq_of_lt (by change (T).outStart u.val + z < _; omega)]
      change out.val+u.val*(p 4).val+z < dest.val ∨ dest.val+A ≤ out.val+u.val*(p 4).val+z
      simp only [Nat.add_assoc]
      have hh := Nat.mul_le_mul_right (p 4).val (Nat.succ_le_of_lt hu)
      rw [Nat.succ_mul] at hh
      exact sep.rows.outside (by omega)

end CompressorRecords.BundleGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleRankedTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ranking all old ports from the completed bundle lists

The native gather schedule runs on the append pass's memory. The rank
scan starts in the resulting memory, uses the same owner and count cells,
and writes the sorted bundle number for every original arc. No input about
the contents of the unused tail of a thick-wire row is required.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData
open BundleLists BundleRank BundleKeys PortRankRAM

variable {V H Tag L : Type} {n d c A w N J : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)
variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)
variable (p : Fin 6 → Word w) (keys out widths dest : Word w)
local notation "T" => table A n d c p keys out widths
local notation "R" => rankPublic p keys out dest

private theorem owner_preserved (reg : (T).Layout) (sep : RankLayout p keys out dest A (2*(n*d)))
    (pre : RowRegions p) (hA : (p 0).val = A) {m f : Memory w}
    (done : (T).Completed m f (2*(n*d))) (i : Word w) (hi : i.val < A) :
    ownerAt p f i = ownerAt p m i := by
  have fit := pre.ownersBeforeCounts
  unfold ownerAt
  rw [Fin.val_add,Nat.mod_eq_of_lt (by have := (p 3).isLt; omega)]
  exact done.outside T reg (le_refl _) _ (sep.keepOwners.outside hi)

private theorem count_preserved (reg : (T).Layout) (sep : RankLayout p keys out dest A (2*(n*d)))
    (pre : RowRegions p) (hB : (p 2).val = n*d+n*d) {m f : Memory w}
    (done : (T).Completed m f (2*(n*d))) (u : Word w) (hu : u.val < 2*(n*d)) :
    f (countAt p u).val = m (countAt p u).val := by
  have fit := pre.countsBeforeRows
  rw [countAt,Fin.val_add,Nat.mod_eq_of_lt (by have := (p 5).isLt; omega)]
  exact done.outside T reg (le_refl _) _ (sep.keepCounts.outside hu)

private theorem ranked_header (reg : (T).Layout) (sep : RankLayout p keys out dest A (2*(n*d)))
    (pre : RowRegions p) (hA : (p 0).val = A) (hB : (p 2).val = n*d+n*d)
    {m f : Memory w} (done : (T).Completed m f (2*(n*d)))
    (filled : PreimagesAt p (wordOwner P arcs site) m A) (a : Arc V H Tag L d c)
    (b : Bucket V Tag L d) (hb : bucketOf P a = b) :
    let i := Fin.ofNat (2^w) (arcs a).val
    (lengthAt R f i).val = (arcList (w := w) P arcs site b).length ∧
      (start R f i).val = (T).outStart (bucketIndex site b).val ∧
      pivot R f i = m (keys.val+(arcs a).val) := by
  intro i
  let u := Fin.ofNat (2^w) (bucketIndex site b).val
  have ha : A ≤ 2^w := hA ▸ (p 0).isLt.le
  have hn : n*d+n*d ≤ 2^w := hB ▸ (p 2).isLt.le
  have hi : i.val = (arcs a).val := Nat.mod_eq_of_lt ((arcs a).isLt.trans_le ha)
  have hui : u.val = (bucketIndex site b).val := Nat.mod_eq_of_lt ((bucketIndex site b).isLt.trans_le hn)
  have hu : u < p 2 := by change u.val < _; rw [hui,hB]; exact (bucketIndex site b).isLt
  have hu' : u.val < 2*(n*d) := by have h := (bucketIndex site b).isLt; omega
  have legal : i < p 0 := by change i.val < _; rw [hi,hA]; exact (arcs a).isLt
  have ho : ownerAt p f i = u := by
    rw [owner_preserved p keys out widths dest reg sep pre hA done i (hA ▸ legal), filled.owners i legal,
      wordOwner_at P arcs site ha hn a,hb]
  have hhead : lengthAt R f i = f (countAt p u).val := by
    change f (p 3+ownerAt p f i).val = _; rw [ho]; rfl
  refine ⟨?_,?_,?_⟩
  · rw [hhead, count_preserved p keys out widths dest reg sep pre hB done u hu']
    exact (filled.rows u hu).1
  · rw [rank_start p keys out widths dest reg f i (ho ▸ hu'),ho,hui]
  · have keyfit := reg.keysFit
    change keys.val+A ≤ 2^w at keyfit
    change f (keys+i).val = _
    rw [Fin.val_add,hi,Nat.mod_eq_of_lt (by have := (arcs a).isLt; omega)]
    exact (done.inputs T reg (le_refl _)).2.1 _ (arcs a).isLt

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

private theorem rank_after_scan (hc : 2 ≤ c) (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J)
    (fitM : N*(J*(d*(2^c*d))) ≤ 2^w) (fitT : 2^c*d ≤ 2^w)
    (reg : (T).Layout) (sep : RankLayout p keys out dest A (2*(n*d))) (pre : RowRegions p)
    (hA : (p 0).val = A) (hB : (p 2).val = n*d+n*d)
    (m : Memory w) (filled : PreimagesAt p (wordOwner P arcs site) m A)
    (motifs : ∀ x : P.Motif, m (keys.val+(arcs x.val).val) = (motifKey P vertices tags x).castLE fitM)
    (thick : ∀ x : P.ThickWire, m (keys.val+(arcs x.val).val) = (thickKey P x).castLE fitT) (scan : List (Report w) → Prop)
    (gather : ∀ (ha : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w), Stored P arcs site p m →
      ∃ rs, scan rs ∧ (T).Completed m (after m (eventLog rs)) (2*(n*d)) ∧
        KeyRows P arcs site p keys out widths ha hn m (after m (eventLog rs)) ∧
        RAMBuckets.cost Report.probes rs = 4*A) :
    let cap := pieceCount d c
    let M := (template (visit cap) 0).instantiate w R
    ∃ gs rs, let f := after m (eventLog gs)
      scan gs ∧ (T).Completed m f (2*(n*d)) ∧
      SlotOwners.FilledRun M.program (1+(visit cap).length) (cap+4) (visit cap).length A dest
        (fun j ↦ result R f (Fin.ofNat _ j) cap) f rs ∧
      Ranked P arcs vertices tags hc dest (after f (eventLog rs)) ∧
      RAMBuckets.cost Report.probes gs + RAMBuckets.cost Report.probes rs = (cap+9)*A := by
  intro cap M
  have ha : A ≤ 2^w := hA ▸ (p 0).isLt.le
  have hn : n*d+n*d ≤ 2^w := hB ▸ (p 2).isLt.le
  have stored : Stored P arcs site p m := by
    intro b
    exact filled.rows _ (show (bucketIndex site b).val % (2^w) < (p 2).val by
      rw [Nat.mod_eq_of_lt ((bucketIndex site b).isLt.trans_le hn),hB]; exact (bucketIndex site b).isLt)
  obtain ⟨gs,run,done,read,cost⟩ := gather ha hn stored
  let f := after m (eventLog gs)
  have legal (i : Word w) (hi : i.val < A) : (ownerAt p f i).val < 2*(n*d) := by
    let j : Fin A := ⟨i.val,hi⟩
    have he : Fin.ofNat (2^w) j.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [owner_preserved p keys out widths dest reg sep pre hA done i hi,filled.owners i (show i.val < (p 0).val from hA ▸ hi),
      ← he,wordOwner,encodedPlacement_eq arcs (bucketIndex site) (bucketOf P) ha hn]
    have h := (bucketIndex site (bucketOf P (arcs.symm j))).isLt
    omega
  have rreg := rank_regions p keys out widths dest reg sep pre hA hB f legal
  have header := ranked_header P arcs site p keys out widths dest reg sep pre hA hB done filled
  obtain ⟨rs,ranks,hm,ht⟩ := graph_scan P arcs R f cap rreg vertices tags hc fitM fitT (fun b x ↦ by
    let i := Fin.ofNat (2^w) (arcs x.val.val).val
    let g : Fin 3 → Word w := ![0,keys,start R f i]
    let r := motifRow P arcs site ha hn b
    have hnum := header x.val.val (.inr b) ((bucketOf_motif P x.val).trans (congrArg Sum.inr x.prop))
    obtain ⟨hl,hs,hp⟩ := hnum
    have hlen := motifRow_length P hc b r
    have hkey := motif_read P arcs site ha hn vertices tags b m f g fitM motifs
      (fun j ↦ by change f ((start R f i).val+j.val) = _; rw [hs]; exact read _ j)
    refine ⟨r, ⟨?_, hlen.le, hp.trans (motifs x.val), ?_, hkey⟩⟩
    · exact hl.trans ((arcList_length P arcs site hc ha hn (.inr b)).trans hlen.symm)
    · rw [hs, hlen]
      apply rank_row_fits p keys out widths reg
      have h := (bucketIndex site (.inr b)).isLt; omega)
    (fun b x ↦ by
      let i := Fin.ofNat (2^w) (arcs x.val.val).val
      let g : Fin 3 → Word w := ![0,keys,start R f i]
      let r := thickRow P arcs site ha hn b
      have hnum := header x.val.val (.inl b) ((bucketOf_thick P x.val).trans (congrArg Sum.inl x.prop))
      obtain ⟨hl,hs,hp⟩ := hnum
      have hlen := thickRow_length P hc b r
      have hcap : r.ids.length ≤ cap := hlen.le.trans (Nat.div_le_div_right (by omega : 2^c*d ≤ 3*(2^c*d)))
      have hkey := thick_read P arcs site ha hn b m f g fitT thick
        (fun j ↦ by change f ((start R f i).val+j.val) = _; rw [hs]; exact read _ j)
      refine ⟨r, ⟨?_, hcap, hp.trans (thick x.val), ?_, hkey⟩⟩
      · exact hl.trans ((arcList_length P arcs site hc ha hn (.inl b)).trans hlen.symm)
      · rw [hs]
        apply (Nat.add_le_add_left hcap _).trans (rank_row_fits p keys out widths reg _ ?_)
        have h := (bucketIndex site (.inl b)).isLt; omega)
  exact ⟨gs,rs,run,done,ranks,⟨hm,ht⟩,by rw [cost,ranks.cost,← Nat.add_mul]; congr 1; omega⟩

/-- Execute both whole-table scans using one fixed bank each. -/
theorem fixed_ranked_table (hc : 2 ≤ c) (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J)
    (fitM : N*(J*(d*(2^c*d))) ≤ 2^w) (fitT : 2^c*d ≤ 2^w)
    (reg : (T).Layout) (sep : RankLayout p keys out dest A (2*(n*d))) (pre : RowRegions p)
    (hA : (p 0).val = A) (hB : (p 2).val = n*d+n*d)
    (m : Memory w) (filled : PreimagesAt p (wordOwner P arcs site) m A)
    (motifs : ∀ x : P.Motif, m (keys.val+(arcs x.val).val) = (motifKey P vertices tags x).castLE fitM)
    (thick : ∀ x : P.ThickWire, m (keys.val+(arcs x.val).val) = (thickKey P x).castLE fitT) :
    let cap := pieceCount d c
    let M := (template (visit cap) 0).instantiate w R
    ∃ gs rs, let f := after m (eventLog gs)
      Fixed.FullRun (Fixed.parameters T) m (Fixed.slot T reg) gs ∧ (T).Completed m f (2*(n*d)) ∧
      SlotOwners.FilledRun M.program (1+(visit cap).length) (cap+4) (visit cap).length A dest
        (fun j ↦ result R f (Fin.ofNat _ j) cap) f rs ∧
      Ranked P arcs vertices tags hc dest (after f (eventLog rs)) ∧
      RAMBuckets.cost Report.probes gs + RAMBuckets.cost Report.probes rs = (cap+9)*A := by
  apply rank_after_scan P arcs site p keys out widths dest hc vertices tags fitM fitT reg sep pre hA hB m filled motifs thick
  intro ha hn stored
  exact fixed_gather_table P arcs site p keys out widths hc (hA ▸ (p 0).isLt) hn reg m stored

end CompressorRecords.BundleGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordIncidenceLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared incidence columns between compressor levels

The same slot numbering serves cursor, shrink and refresh states. This module records the
three actual columns independently of the three base columns. A packed six-column layout
assigns each cell a distinct address for the entire state, including at every parallel slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.IncidenceDirectory

open BurstRAM Compression CursorRAM

variable {w a l : ℕ}

theorem Represents.actual {T : IncidenceDirectory w} {X : State a l} {m : Memory w}
    (h : T.Represents X m) : T.ActualColumns X m := ⟨h.actualOut,h.actualIn,h.width⟩

end CompressorRecords.IncidenceDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native classification of old segments in a shrinking pass

For each old outgoing port, the worker follows the actual incidence once and
reads the shrinking placement at both endpoints. It emits a bundle identifier
and a key for the segment's order within that bundle. Thick-to-thick wires use
the source owner and old outgoing slot. The other wires use the thin endpoint's
assigned bundle. The old width column is already indexed by this same port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open ShrinkRAM (div mod select)

variable {w : ℕ}

theorem events_work (p : Fin 11 → Word w) (m : Memory w) (i : Word w) :
    (events p m i).length = visit.length ∧ countProbes (events p m i) = 8 := ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem visit_trace (p : Fin 11 → Word w) (m : Memory w) (i : Word w) :
    ∃ rs, trace p i visit (fun _ ↦ 0) m = some (events p m i,rs,update p m i) ∧ rs 0 = i+1 := by
  simp (config := {decide := true}) [visit, classify, readColumn, writeColumn, events, update, bucket,
    key, decode, readValue, readAddress, sourceSite, targetSite, select, div, mod, trace, Op.effect,
    BinaryOp.eval, Function.update, List.replicate_succ]
  rfl

/-- The actual interpreter returns the next source port and the six reads
followed by two writes, with fresh private registers on every call. -/
theorem visit_native (p : Fin 11 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program (1 + visit.length) (M.program.start i) m [] =
      some ⟨events p m i, some (i+1)⟩ := by
  obtain ⟨rs, ht, hr⟩ := visit_trace p m i
  let M := (template visit 0).instantiate w p
  change execute M.program (1 + visit.length) ⟨M.entry, i, fun _ ↦ 0, fun _ ↦ 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]
  simp [hr]

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scan classifying each old outgoing port

The old port's mate selects two of the six input addresses. During the scan
these addresses and their contents agree with their values in the initial
memory. Each old port receives a bucket and a sorting key in separate output
columns. A complete scan costs nine units per old port, including the call.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Two consecutive output regions of capacity `N`. Old columns on either
side of the interval can be shared with other passes. -/
theorem Regions.packed (p : Fin 11 → Word w) (snapshot : Memory w) {base N : ℕ}
    (fit : base + 2*N ≤ 2 ^ w) (cols : ∀ t : Fin 2, (p (t.natAdd 9)).val = base+t.val*N)
    (old : ∀ (c : Fin 6) (i : Word w), i.val < N →
      (readAddress p snapshot i c).val < base ∨ base+2*N ≤ (readAddress p snapshot i c).val) :
    Regions p snapshot N := by
  have within (t : Fin 2) (i : Word w) (hi : i.val < N) : t.val*N + i.val < 2*N := by
    have h := Nat.mul_le_mul_right N t.isLt
    rw [Nat.succ_mul] at h
    omega
  have addr (t : Fin 2) (i : Word w) (hi : i.val < N) :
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

private theorem store_other (p : Fin 11 → Word w) (snapshot m : Memory w) (i : Word w)
    (addr : ℕ) (h : ∀ t : Fin 2, addr ≠ outAddr p t i) :
    store p snapshot m i addr = m addr := by
  have h₀ : addr ≠ (p 9+i).val := h 0
  have h₁ : addr ≠ (p 10+i).val := h 1
  simp [store, writeMemory, h₀, h₁]

private theorem store_field {p : Fin 11 → Word w} {snapshot : Memory w} {N : ℕ}
    (reg : Regions p snapshot N) (m : Memory w) (i : Word w) (hi : i.val < N) (t : Fin 2) :
    store p snapshot m i (outAddr p t i) = field p snapshot i t := by
  have eqv (u : Fin 2) : (outAddr p t i = outAddr p u i) ↔ t = u := by
    simp only [reg.unique t u i i hi hi, and_true]
  change (if outAddr p t i = outAddr p 1 i then key p snapshot i
    else if outAddr p t i = outAddr p 0 i then bucket p snapshot i else _) = _
  simp only [eqv]
  fin_cases t <;> rfl

/-- The mate read alone determines the choice of input addresses. -/
theorem readAddress_eq {p : Fin 11 → Word w} {snapshot m : Memory w} (i : Word w)
    (h : m (readAddress p snapshot i 0).val = snapshot (readAddress p snapshot i 0).val) :
    readAddress p m i = readAddress p snapshot i := by
  change m (p 5+i).val = snapshot (p 5+i).val at h
  simp only [readAddress, targetSite, h]

private theorem events_same {p : Fin 11 → Word w} {m snapshot : Memory w} (i : Word w)
    (agree : ∀ c : Fin 6, m (readAddress p snapshot i c).val = snapshot (readAddress p snapshot i c).val) :
    events p m i = events p snapshot i := by
  have ha := readAddress_eq i (agree 0)
  have hv : readValue p m i = readValue p snapshot i := by
    funext t
    simpa [readValue, ha] using agree t
  simp only [events, bucket, key, ha, hv]

private theorem after_snapshot (p : Fin 11 → Word w) (snapshot m : Memory w) (i : Word w) :
    after m (events p snapshot i) = store p snapshot m i := rfl

private theorem after_succ (p : Fin 11 → Word w) (snapshot m : Memory w) (k n : ℕ) :
    after m (eventLog (scanReports p snapshot k (n+1))) =
      after (store p snapshot m (Fin.ofNat _ k))
        (eventLog (scanReports p snapshot (k+1) n)) := by
  simp only [scanReports, eventLog, List.flatMap_cons, after, List.foldl_append]
  rfl

private theorem scan_native_aux {p : Fin 11 → Word w} {N : ℕ} (snapshot : Memory w)
    (reg : Regions p snapshot N) (k n : ℕ) (m : Memory w) (bound : k+n ≤ N)
    (agree : ∀ c i, i.val < N → m (readAddress p snapshot i c).val = snapshot (readAddress p snapshot i c).val) :
    let M := (template visit 0).instantiate w p
    runSegment M.program (1+visit.length) (some (Fin.ofNat _ k)) m (List.replicate n []) =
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
    have hnext := ih (k+1) (store p snapshot m i) (by omega)
      (fun c j hj ↦ (store_other _ _ _ _ _ (fun t ↦ reg.inputs c t j i hj hi)).trans (agree c j hj))
    dsimp only
    rw [List.replicate_succ, runSegment, visit_native p m i, he, hn]
    simp only [after_snapshot, hnext, Option.map_some, scanReports, i]

/-- The complete native segment, with no change to the six input addresses. -/
theorem scan_native (p : Fin 11 → Word w) (N k n : ℕ) (m : Memory w) (reg : Regions p m N)
    (bound : k+n ≤ N) :
    let M := (template visit 0).instantiate w p
    runSegment M.program (1+visit.length) (some (Fin.ofNat _ k)) m (List.replicate n []) =
      some (scanReports p m k n) :=
  scan_native_aux m reg k n m bound (fun _ _ _ ↦ rfl)

private theorem scan_preserve {p : Fin 11 → Word w} {N : ℕ} {snapshot : Memory w}
    (reg : Regions p snapshot N) (m : Memory w) (k n addr : ℕ) (bound : k+n ≤ N)
    (outside : ∀ (t : Fin 2) (i : Word w), k ≤ i.val → i.val < k+n → addr ≠ outAddr p t i) :
    after m (eventLog (scanReports p snapshot k n)) addr = m addr := by
  induction n generalizing k m with
  | zero => rfl
  | succ n ih =>
    let i := Fin.ofNat (2^w) k
    have hv : i.val = k := Nat.mod_eq_of_lt (by have := reg.fits; omega)
    rw [after_succ, ih _ (k+1) (by omega) (fun t j hj hlt ↦ outside t j (by omega) (by omega))]
    exact store_other _ _ _ _ _ (fun t ↦ outside t i (by omega) (by omega))

private theorem scan_field {p : Fin 11 → Word w} {N : ℕ} {snapshot : Memory w}
    (reg : Regions p snapshot N) (m : Memory w) (k n : ℕ) (bound : k+n ≤ N)
    (t : Fin 2) (i : Word w) (hi : k ≤ i.val) (hi' : i.val < k+n) :
    after m (eventLog (scanReports p snapshot k n)) (outAddr p t i) = field p snapshot i t := by
  induction n generalizing k m with
  | zero => omega
  | succ n ih =>
    rw [after_succ]
    rcases eq_or_lt_of_le hi with he | he
    · have hv : Fin.ofNat (2^w) k = i := Fin.ext (by simp [he])
      rw [hv]
      rw [scan_preserve reg _ _ _ _ (by omega)]
      · exact store_field reg _ i (by omega) t
      · intro u j hj hlt h
        have hij := ((reg.unique t u i j (by omega) (by omega)).mp h).2
        subst j
        omega
    · exact ih _ _ (by omega) (by omega) (by omega)

private theorem scan_accounting (p : Fin 11 → Word w) (m : Memory w) (k n : ℕ) :
    let rs := scanReports p m k n
    endState (some (Fin.ofNat _ k)) rs = some (Fin.ofNat _ (k+n)) ∧ rs.length = n ∧
      (∀ r ∈ rs, r.events.length = visit.length ∧ countProbes r.events = 8) ∧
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
      · exact events_work p m _
      · exact hwork r h
    · rw [scanReports, RAMBuckets.cost, (events_work p m _).2, hcost, Nat.mul_succ]
      omega

/-- Execute the whole interval from its initial memory. Every one of the
two output columns agrees with the classification computed from the six
original input values. -/
theorem scan_run (p : Fin 11 → Word w) (N k n : ℕ) (m : Memory w) (regions : Regions p m N)
    (bound : k+n ≤ N) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program (1+visit.length) (some (Fin.ofNat _ k)) m (List.replicate n []) = some rs ∧
      ScanResult p N k n m rs := by
  obtain ⟨he,hl,hw,hc⟩ := scan_accounting p m k n
  refine ⟨scanReports p m k n, scan_native p N k n m regions bound, he, hl, hw, hc,
    scan_field regions m k n bound, fun addr ↦ scan_preserve regions m k n addr bound, ?_⟩
  intro c i hi
  apply scan_preserve regions m k n _ bound
  exact fun t j _ hlt ↦ regions.inputs c t i j hi (hlt.trans_le bound)

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact bundle keys from the native classifier

An old physical site ends in a tag and a residual lane. Successive word
quotients separate those digits without multiplying their radices in a word.
The old outgoing port is a further least-significant digit. The resulting
keys agree with the thick-fiber and motif numbering of the compressor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open BurstRAM Compression
open ShrinkRAM (div mod select)
open scoped Fin.CommRing

variable {w : ℕ}

private theorem of_val {x : Word w} {n : ℕ} (h : x.val = n) : x = (n : Word w) := by
  subst n
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt).symm

private theorem div_val (x y : Word w) : (div x y).val = x.val / y.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)

private theorem mod_val (x y : Word w) : (mod x y).val = x.val % y.val :=
  Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt)

theorem decode_exact {p : Fin 11 → Word w} {a c j g B : ℕ}
    (hp : Params p a c j g B) (i : Word w) :
    let f := Shrink.decode a c (j+g) (i.val / 2^a)
    decode p i = ⟨(f.base : Word w), (f.low / 2^g : ℕ), (i.val % 2^a : ℕ),
      (f.mask : Word w), (f.slot : Word w)⟩ := by
  have q (x : ℕ) : x / 2^g / 2^j = x / 2^(j+g) := by
    rw [Nat.div_div_eq_div_mul, pow_add, Nat.mul_comm (2^j)]
  have t (x : ℕ) : x / 2^g % 2^j = x % 2^(j+g) / 2^g := by
    rw [pow_add, Nat.mod_mul_left_div_self]
  dsimp only [decode, Shrink.decode]
  congr 1 <;> apply of_val <;>
    simp only [div_val, mod_val, hp.degree, hp.residual, hp.tag, hp.mask, q, t]

/-- The emitted words encode the combined bucket and its numerical sorting key,
with the layout and the two endpoint rows supplied by the previous pass. -/
theorem classify_rows {p : Fin 11 → Word w} {a c j g B : ℕ} (hp : Params p a c j g B)
    {m : Memory w} {i : Word w} {src dst : Shrink.Row ℕ} (hr : ReadsPlacement p m i src dst) :
    let f := Shrink.decode a c (j+g) (i.val / 2^a)
    let slot := i.val % 2^a
    bucket p m i = (BundleKeys.bucketFromRows B (2^a) slot src dst : Word w) ∧
      key p m i = (BundleKeys.numericKey (2^a) (2^j) (2^c) f.base (f.low / 2^g) slot f.mask
        f.slot (src.thick && dst.thick) : Word w) := by
  dsimp only [bucket, key]
  rw [decode_exact hp, hr.srcThick, hr.dstThick, hr.owner, hr.srcAssigned, hr.dstAssigned,
    hp.offset, of_val hp.degree, of_val hp.tag, of_val hp.mask]
  cases hs : src.thick <;> cases hd : dst.thick <;>
    simp [BundleKeys.bucketFromRows, BundleKeys.numericBucket, BundleKeys.numericKey, hs, hd]

/-- The persistent index of a typed old arc gives the same source site and
outgoing port to the native classifier and to the two fiber orders. -/
theorem classify_oldArc {V : Type} {n a g : ℕ} (order : V ≃ Fin n)
    {p : Fin 11 → Word w} (hp : Params p a (Shrink.colors a) (Shrink.J a) g (BundleKeys.numBundles n a g))
    (e : BundleKeys.OldArc V a g) {i : Word w} (hi : i.val = (BundleKeys.oldArcOrder order e).val)
    {m : Memory w} {src dst : Shrink.Row ℕ} (hr : ReadsPlacement p m i src dst) :
    bucket p m i = (BundleKeys.bucketFromRows (BundleKeys.numBundles n a g) (2^a) e.1.2.val src dst : Word w) ∧
      key p m i = (BundleKeys.keyAt order (src.thick && dst.thick) e : Word w) := by
  obtain ⟨hb, hk⟩ := classify_rows hp hr
  rw [BundleKeys.oldArcOrder_val] at hi
  have hs : i.val % 2^a = e.1.2.val := hi ▸ Nat.mul_add_mod_of_lt e.1.2.isLt
  have hv : i.val / 2^a = Shrink.oldNumber order (sourcePosition e) := by
    rw [hi, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt e.1.2.isLt, Nat.add_zero]
  rw [hs, hv] at hk
  exact ⟨hs ▸ hb, hk⟩

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.Slots.incidentBaseEquiv_val _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Classification of all actual old arcs in a shrinking pass

The complete native scan assigns every absolute outgoing slot to its thick-wire
or CD bundle and writes its relative sorting key. Distinct parallel wires retain
their original array indices. The combined bucket column can serve immediately
as the owner array of the bounded-append pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open Compression BurstRAM PrimedStackRAM BundleKeys
open scoped Fin.CommRing

variable {V : Type} {n a g w : ℕ}
variable (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))) (order : V ≃ Fin n)
local notation "P" => orderedDyadicPacking G order
local notation "A" => n*2^(packingLaneBits a g)*2^a

private theorem bucket_number (layout : Bool) (e : OldArc V a g) :
    bucketFromRows (numBundles n a g) (2^a) e.1.2.val
      (siteRow G order layout (sourcePosition e))
      (siteRow G order layout (sourcePosition ((P).actual e))) =
      (BundleLists.bucketIndex (Shrink.packedIndex order) (BundleLists.bucketOf P e)).val := by
  by_cases h : (P).thick (sourcePosition e) ∧ (P).thick (sourcePosition ((P).actual e))
  · let wire : (P).ThickWire := ⟨e,h⟩
    rw [thick_bucket G order layout wire, BundleLists.bucketOf_thick P wire,
      BundleLists.bucketIndex_thick_val, Shrink.packedIndex_val]
    rfl
  · let m : (P).Motif := ⟨e,h⟩
    rw [motif_bucket G order layout m, BundleLists.bucketOf_motif P m,
      BundleLists.bucketIndex_motif_val, Shrink.packedIndex_val]
    rfl

private theorem key_fits (e : OldArc V a g) : keyAt order (bothThick G order e) e < A := by
  let C := Shrink.colors a
  let J := Shrink.J a
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt (order e.1.1.1).isLt)
  have hA : A = n * 2^J * 2^a * (2^C * 2^a) * 2^g := by
    simp only [packingLaneBits, pow_add, C, J, Shrink.colors, Shrink.J] <;> ring
  rw [hA]
  unfold bothThick
  by_cases h : (P).thick (sourcePosition e) ∧ (P).thick (sourcePosition ((P).actual e))
  · let wire : (P).ThickWire := ⟨e,h⟩
    let fib : (P).ThickFiber e.1 := ⟨wire,rfl⟩
    rw [decide_eq_true h, thick_key G order e.1 fib]
    exact (Fin.isLt _).trans_le ((Nat.le_mul_of_pos_left _ (by positivity :
      0 < n*2^J*2^a)).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g)))
  · let m : (P).Motif := ⟨e,h⟩
    rw [decide_eq_false h, motif_key G order m]
    have hk := ((P).baseMotifIndex order (bitWordFinEquiv J) ((P).baseMotif m)).isLt
    apply hk.trans_le
    exact (show n*(2^J*(2^a*(2^C*2^a))) = n*2^J*2^a*(2^C*2^a) by ring).le.trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g))

/-- The typed key is the bounded mask/slot key on the entire thick fiber. -/
theorem Classified.thick_key {p : Fin 11 → Word w} {m : Memory w} (h : Classified G order p m)
    (b : Shrink.Packed V a g × Fin (2^a)) (z : (P).ThickFiber b) :
    (m (p 10 + Fin.ofNat _ (oldArcOrder order z.val.val).val).val).val = ((P).thickFiberIndex b z).val := by
  rw [h.key, show bothThick G order z.val.val = true from decide_eq_true z.val.property]
  exact BundleKeys.thick_key G order b z

/-- All motif keys are indexed using the zero-residual-lane representative of the CD arc. -/
theorem Classified.motif_key {p : Fin 11 → Word w} {m : Memory w} (h : Classified G order p m)
    (z : (P).Motif) :
    (m (p 10 + Fin.ofNat _ (oldArcOrder order z.val).val).val).val =
      ((P).baseMotifIndex order (bitWordFinEquiv (Shrink.J a)) ((P).baseMotif z)).val := by
  rw [h.key, show bothThick G order z.val = false from decide_eq_false z.property]
  exact BundleKeys.motif_key G order z

theorem classified_run (p : Fin 11 → Word w) (layout : Bool) (m : Memory w)
    (hp : Params p a (Shrink.colors a) (Shrink.J a) g (numBundles n a g))
    (regions : Regions p m A)
    (read : ∀ e : OldArc V a g, ∀ i : Word w, i.val = (oldArcOrder order e).val →
      ReadsPlacement p m i (siteRow G order layout (sourcePosition e))
        (siteRow G order layout (sourcePosition ((P).actual e)))) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program (1+visit.length) (some (Fin.ofNat _ 0)) m
        (List.replicate A []) = some rs ∧ ScanResult p A 0 A m rs ∧
      Classified G order p (after m (eventLog rs)) := by
  intro M
  obtain ⟨rs,he,h⟩ := scan_run p A 0 A m regions (by omega)
  refine ⟨rs,he,h,⟨?_,?_⟩⟩
  · intro i hi
    let e := (oldArcOrder order).symm ⟨i.val,hi⟩
    have hv : i.val = (oldArcOrder order e).val :=
      (congrArg Fin.val ((oldArcOrder order).apply_symm_apply ⟨i.val,hi⟩)).symm
    have hc := (classify_oldArc order hp e hv (read e i hv)).1
    rw [bucket_number G order layout e] at hc
    change after m (eventLog rs) (outAddr p 0 i) = _
    rw [h.readback 0 i (Nat.zero_le _) (by simpa only [Nat.zero_add] using hi)]
    change bucket p m i = _
    exact hc.trans (by simp [BundleLists.wordOwner, encodedPlacement, hi,e])
  · intro e
    let i := Fin.ofNat (2^w) (oldArcOrder order e).val
    have hv : i.val = (oldArcOrder order e).val :=
      Nat.mod_eq_of_lt ((oldArcOrder order e).isLt.trans_le regions.fits)
    have hi : i.val < 0 + A := by rw [hv, Nat.zero_add]; exact Fin.isLt _
    change (after m (eventLog rs) (outAddr p 1 i)).val = _
    rw [h.readback 1 i (Nat.zero_le _) hi]
    change (key p m i).val = _
    rw [(classify_oldArc order hp e hv (read e i hv)).2]
    have hb : ((siteRow G order layout (sourcePosition e)).thick &&
        (siteRow G order layout (sourcePosition ((P).actual e))).thick) =
          bothThick G order e := by simp [siteRow, bothThick]
    rw [hb]
    exact Nat.mod_eq_of_lt ((key_fits G order e).trans_le regions.fits)

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the classifier inputs from the two preceding directories

The first probe follows the actual outgoing column of the old state. The
quotient of its value is the site index of the destination in the completed
shrinking scan. The source quotient is the corresponding source site index.
Thus the five placement lookups address the rows of the two typed endpoints.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open BurstRAM Compression
open scoped Fin.CommRing

variable {w a g : ℕ}

private theorem input_number (X : State a (packingLaneBits a g)) (e : BundleKeys.OldArc X.Base a g) :
    IncidenceDirectory.actualPort (w := w) X (packingInputEdges X.Base a g e) =
      ShrinkRAM.word w (BundleKeys.oldArcOrder X.baseIndex e).val := by
  rw [BundleKeys.oldArcOrder_val, Shrink.oldNumber_original]
  rfl

/-- Reassembling the typed arc preserves its actual destination and incoming slot. -/
theorem input_target (X : State a (packingLaneBits a g)) (e : BundleKeys.OldArc X.Base a g) :
    packingInputEdges X.Base a g (X.packingData.actual e) =
      X.slots.actualGraph.target (packingInputEdges X.Base a g e) := by
  let A := packingArcEquiv X.Base a g
  obtain ⟨z, rfl⟩ := A.surjective e
  have pack (v : (X.Base × Fin (2^a)) × BitWord (packingLaneBits a g)) :
      packingInputEdges X.Base a g (A v) = ((v.1.1,v.2),v.1.2) :=
    (packingInputEdges X.Base a g).apply_symm_apply ((v.1.1,v.2),v.1.2)
  rw [orderedDyadicPacking_actual X.slots X.baseIndex z, pack, pack]
  rfl

private theorem word_eq {x : Word w} {v : ℕ} (h : x.val = v) : x = (v : Word w) := by
  subst v
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt).symm

/-- The source and destination words read by the classifier are the entries
computed by the typed placement scan, at the two ends of this old arc. -/
theorem ReadsPlacement.of_directory (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w)
    {p : Fin 11 → Word w} {shrPub : Fin 14 → Word w} {m : Memory w} {layout : Bool}
    (inc : T.ActualColumns X m)
    (placement : ShrinkRAM.PlacementColumns X.slots X.baseIndex shrPub layout m)
    (hdegree : (p 0).val = 2^a) (hOut : p 5 = T.actualOut)
    (hThick : p 6 = shrPub 11) (hOwner : p 7 = shrPub 10) (hAssigned : p 8 = shrPub 12)
    (fit : Fintype.card X.Base * 2^(packingLaneBits a g) * 2^a ≤ 2^w)
    (e : BundleKeys.OldArc X.Base a g) {i : Word w} (hi : i.val = (BundleKeys.oldArcOrder X.baseIndex e).val) :
    ReadsPlacement p m i (BundleKeys.siteRow X.slots X.baseIndex layout (sourcePosition e))
      (BundleKeys.siteRow X.slots X.baseIndex layout (sourcePosition (X.packingData.actual e))) := by
  let src := sourcePosition e
  let dst := sourcePosition (X.packingData.actual e)
  let idx (x : Shrink.Old X.Base a g) := ShrinkRAM.word w (Shrink.oldNumber X.baseIndex x)
  have hsrc : sourceSite p i = idx src := site_quotient X _ hdegree e _ hi
  have hid : i = IncidenceDirectory.actualPort X (packingInputEdges X.Base a g e) := by
    rw [input_number]; exact word_eq hi
  have hm : m (p 5+i).val = ShrinkRAM.word w (BundleKeys.oldArcOrder X.baseIndex (X.packingData.actual e)).val := by
    rw [hOut, hid, inc.actualOut, ← input_target, input_number]
  have hdst : targetSite p m i = idx dst := by
    apply site_quotient X _ hdegree (X.packingData.actual e)
    rw [hm]
    exact Nat.mod_eq_of_lt ((BundleKeys.oldArcOrder X.baseIndex (X.packingData.actual e)).isLt.trans_le fit)
  let siteRow := BundleKeys.siteRow X.slots X.baseIndex layout
  have row (x : Shrink.Old X.Base a g) :
      (m (shrPub 10+idx x).val).val = (siteRow x).owner ∧
      (m (shrPub 11+idx x).val).val = (siteRow x).thick.toNat ∧
      (m (shrPub 12+idx x).val).val = (siteRow x).assigned := by
    have h := placement.atSite x
    exact ⟨congrArg Prod.fst h, congrArg (Prod.fst ∘ Prod.snd) h,
      congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h⟩
  constructor
  all_goals
    simp only [readValue, readAddress, Matrix.cons_val, hsrc, hdst, hThick, hOwner, hAssigned]
  · exact word_eq (row src).2.1
  · exact word_eq (row dst).2.1
  · exact word_eq (row src).1
  · exact word_eq (row src).2.2
  · exact word_eq (row dst).2.2

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotFrames
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The persistent cursor and memory frame of the preimage pass

Every successful call checks the owner and the current row length before its two
writes. Thus a scan in one descriptor level preserves other levels' tables, even
when the initial contents of the latter are arbitrary. The persistent cursor
advances once per call, including in a partial scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

private theorem collectPreimage_reject (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w)
    (bad : ¬ (i < pub 0 ∧ ownerAt pub mem i < pub 2 ∧ mem (countAt pub (ownerAt pub mem i)).val < pub 4)) :
    let M := (template collectPreimage 3).instantiate w pub
    execute M.program 23 (M.program.start i) mem [] = none := by
  change execute ((template collectPreimage 3).instantiate w pub).program (1 + collectPreimage.length)
    ⟨_, i, fun _ => 0, fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace, collectPreimage_invalid pub i _ mem bad]
  rfl

private theorem collectUpdate_frame {pub : Fin 6 → Word w} (regions : RowRegions pub)
    (mem : Memory w) (i : Word w) (ho : ownerAt pub mem i < pub 2)
    (hcap : mem (countAt pub (ownerAt pub mem i)).val < pub 4) (addr : ℕ)
    (outside : OutsidePreimageWrites pub addr) : collectUpdate pub mem i addr = mem addr := by
  let owner := ownerAt pub mem i
  let length := mem (countAt pub owner).val
  change owner.val < (pub 2).val at ho
  change length.val < (pub 4).val at hcap
  have hc := regions.countsBeforeRows
  have hf := regions.rowsFit
  have hb := (pub 5).isLt
  have hcval : (countAt pub owner).val = (pub 3).val + owner.val := by
    rw [countAt, Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  have hmul := Nat.mul_le_mul_right (pub 4).val (Nat.succ_le_of_lt ho)
  rw [Nat.succ_mul] at hmul
  have hrval : (rowAt pub owner + length).val = (pub 5).val + owner.val * (pub 4).val + length.val := by
    rw [Fin.val_add, rowAt, Fin.val_add, Fin.val_mul, Nat.add_mod_mod,
      Nat.mod_eq_of_lt (show (pub 5).val + owner.val * (pub 4).val < 2^w by omega),
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hcount, hrow⟩ := outside
  have ha : addr ≠ (countAt pub owner).val := by rw [hcval]; omega
  have hd : addr ≠ (rowAt pub owner + length).val := by rw [hrval]; omega
  change writeMemory (writeMemory mem (rowAt pub owner + length) i) (countAt pub owner) (length+1) addr = _
  simp only [writeMemory, ite_eq_right ha, ite_eq_right hd]

/-- Any successful native scan retains its exact end cursor and preserves each
address outside the two writable intervals. This applies directly to the reports
produced by `collectPreimages_run`. -/
theorem collectPreimages_cursor_frame {pub : Fin 6 → Word w} (regions : RowRegions pub)
    {mem : Memory w} {k steps : ℕ} {rs : List (Report w)}
    (hrun : runSegment ((template collectPreimage 3).instantiate w pub).program 23
      (some (Fin.ofNat (2^w) k)) mem (List.replicate steps []) = some rs) :
    endState (some (Fin.ofNat (2^w) k)) rs = some (Fin.ofNat (2^w) (k+steps)) ∧
      ∀ addr, OutsidePreimageWrites pub addr → after mem (eventLog rs) addr = mem addr := by
  induction steps generalizing k mem rs with
  | zero =>
    change some [] = some rs at hrun
    cases hrun
    exact ⟨rfl, fun _ _ => rfl⟩
  | succ steps ih =>
    let i := Fin.ofNat (2^w) k
    let owner := ownerAt pub mem i
    let valid := i < pub 0 ∧ owner < pub 2 ∧ mem (countAt pub owner).val < pub 4
    rw [List.replicate_succ, runSegment] at hrun
    by_cases h : valid
    · obtain ⟨hi, ho, hcap⟩ := h
      rw [collectPreimage_native pub mem i hi ho hcap] at hrun
      have hnext : i + 1 = Fin.ofNat (2^w) (k+1) := by
        apply Fin.ext
        simp [i, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
      simp only [after_collectEvents, hnext, Option.map_eq_some_iff] at hrun
      obtain ⟨tail, htail, rfl⟩ := hrun
      obtain ⟨hs, hf⟩ := ih htail
      refine ⟨?_, ?_⟩
      · change endState (some (Fin.ofNat (2^w) (k+1))) tail = _
        rw [hs, show k+1+steps = k+(steps+1) by omega]
      · intro addr ha
        change ((collectEvents pub mem i ++ eventLog tail).foldl update mem) addr = _
        rw [List.foldl_append]
        exact (hf addr ha).trans (collectUpdate_frame regions mem i ho hcap addr ha)
    · rw [collectPreimage_reject pub mem i h] at hrun
      cases hrun

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundlePass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native classification and list construction in a shrinking pass

The classification worker follows the old graph's outgoing incidence and reads
both endpoints' placement rows. Its owner output supplies the physical input of
the bounded-append worker. The two passes together charge fourteen calls plus
probes per old outgoing port. Widths remain indexed by these same absolute IDs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open BurstRAM PrimedStackRAM Compression BundleKeys

variable {w a g : ℕ}
variable (X : State a (packingLaneBits a g))
local notation "N" => Fintype.card X.Base
local notation "A" => N * 2^(packingLaneBits a g) * 2^a

/-- Complete classification from the two constructed directories, with the precise
source width still addressable by old absolute ID wherever the width column is
reserved outside the two new columns. -/
theorem classify_directory (T : IncidenceDirectory w) (p : Fin 11 → Word w)
    (shrPub : Fin 14 → Word w) (layout : Bool) (m : Memory w)
    (inc : T.ActualColumns X m) (placement : ShrinkRAM.PlacementColumns X.slots X.baseIndex shrPub layout m)
    (hp : Params p a (Shrink.colors a) (Shrink.J a) g (numBundles N a g)) (reg : Regions p m A)
    (hOut : p 5 = T.actualOut) (hThick : p 6 = shrPub 11) (hOwner : p 7 = shrPub 10)
    (hAssigned : p 8 = shrPub 12) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program (1+visit.length) (some (Fin.ofNat _ 0)) m (List.replicate A []) = some rs ∧
      ScanResult p A 0 A m rs ∧ Classified X.slots X.baseIndex p (after m (eventLog rs)) :=
  classified_run X.slots X.baseIndex p layout m hp reg fun e _ hi ↦
    ReadsPlacement.of_directory X T inc placement hp.degree hOut hThick hOwner hAssigned reg.fits e hi

theorem ScanResult.width_at {p : Fin 11 → Word w} {m : Memory w} {rs : List (Report w)}
    (h : ScanResult p A 0 A m rs) (T : IncidenceDirectory w) (inc : T.ActualColumns X m)
    (apart : ∀ e : OldArc X.Base a g, ∀ t : Fin 2, ∀ i : Word w, i.val < A →
      (T.width + Fin.ofNat _ (oldArcOrder X.baseIndex e).val).val ≠ outAddr p t i)
    (e : OldArc X.Base a g) :
    after m (eventLog rs) (T.width + Fin.ofNat _ (oldArcOrder X.baseIndex e).val).val =
      Fin.ofNat _ (X.packingWidth e) := by
  rw [h.preserve _ (fun t i _ hi ↦ apart e t i (by simpa only [Nat.zero_add] using hi))]
  have he : Fin.ofNat (2^w) (oldArcOrder X.baseIndex e).val =
      IncidenceDirectory.actualPort X (packingInputEdges X.Base a g e) := by
    rw [oldArcOrder_val, Shrink.oldNumber_original]
    rfl
  rw [he]; exact inc.width (packingInputEdges X.Base a g e)

/-- The classifier's bucket column supplies every owner word needed to append all
old arc IDs. The combined cost uses the same old-port count for both passes. -/
theorem classify_and_collect (T : IncidenceDirectory w) (p : Fin 11 → Word w)
    (shrPub : Fin 14 → Word w) (layout : Bool) (m : Memory w)
    (inc : T.ActualColumns X m) (placement : ShrinkRAM.PlacementColumns X.slots X.baseIndex shrPub layout m)
    (hp : Params p a (Shrink.colors a) (Shrink.J a) g (numBundles N a g)) (reg : Regions p m A)
    (hOut : p 5 = T.actualOut) (hThick : p 6 = shrPub 11) (hOwner : p 7 = shrPub 10)
    (hAssigned : p 8 = shrPub 12) (q : Fin 6 → Word w) (qreg : RowRegions q)
    (hinput : q 1 = p 9) (hA : (q 0).val = A)
    (hcount : (q 2).val = numBundles N a g + numBundles N a g)
    (hcap : PackingData.pieceCount (2^a) (Shrink.colors a) ≤ (q 4).val)
    (zero : ∀ u : Word w, u < q 2 → m (countAt q u).val = 0)
    (apart : ∀ u : Word w, u < q 2 → ∀ t : Fin 2, ∀ i : Word w, i.val < A →
      (countAt q u).val ≠ outAddr p t i) :
    let M := (template visit 0).instantiate w p
    let L := (template collectPreimage 3).instantiate w q
    let arcs := oldArcOrder (a := a) (g := g) X.baseIndex
    let sites := Shrink.packedIndex (a := a) (g := g) X.baseIndex
    ∃ rs ls, runSegment M.program (1+visit.length) (some (Fin.ofNat _ 0)) m (List.replicate A []) = some rs ∧
      runSegment L.program 23 (some 0) (after m (eventLog rs)) (List.replicate A []) = some ls ∧
      ScanResult p A 0 A m rs ∧ Classified X.slots X.baseIndex p (after m (eventLog rs)) ∧
      PreimagesAt q (BundleLists.wordOwner X.packingData arcs sites)
        (after (after m (eventLog rs)) (eventLog ls)) A ∧
      (∀ addr, OutsidePreimageWrites q addr →
        after (after m (eventLog rs)) (eventLog ls) addr = after m (eventLog rs) addr) ∧
      (∀ b : BundleLists.Bucket X.Base (BitWord (Shrink.J a)) (BitWord g) (2^a),
        let u := Fin.ofNat (2^w) (BundleLists.bucketIndex sites b).val
        rowRepresents (after (after m (eventLog rs)) (eventLog ls)) (countAt q u) (rowAt q u)
          (BundleLists.arcList X.packingData arcs sites b)) ∧
      RAMBuckets.cost Report.probes rs + RAMBuckets.cost Report.probes ls = 14*A := by
  classical
  intro M L arcs sites
  obtain ⟨rs,he,hr,hc⟩ := classify_directory X T p shrPub layout m inc placement hp reg hOut hThick hOwner hAssigned
  let afterClass := after m (eventLog rs)
  have owners (i : Word w) (hi : i < q 0) :
      ownerAt q afterClass i = BundleLists.wordOwner X.packingData arcs sites i := by
    unfold ownerAt; rw [hinput]
    exact hc.owner i (hA ▸ hi)
  have zeros (u : Word w) (hu : u < q 2) : afterClass (countAt q u).val = 0 :=
    (hr.preserve _ (fun t i _ hi ↦ apart u hu t i (by simpa only [Nat.zero_add] using hi))).trans (zero u hu)
  have hcolors : 2 ≤ Shrink.colors a := by unfold Shrink.colors; have := Nat.two_pow_pos a; omega
  obtain ⟨ls,hl,hpre,hrows,_,hcost,_⟩ := BundleLists.fill_run X.packingData arcs sites hcolors
    q qreg hA hcount hcap afterClass owners zeros
  refine ⟨rs,ls,he,hl,hr,hc,hpre,(collectPreimages_cursor_frame (k := 0) qreg hl).2,hrows,?_⟩
  change RAMBuckets.cost (fun r : Report w ↦ countProbes r.events) rs + _ = _
  rw [hr.cost, hcost]
  omega

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsRankedDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The first four native passes for a shrinking state

Starting with the incidence and placement directories, the four passes classify
the arcs, append their IDs, gather their sorting keys, and write their ranks.
The output rank and original width of every port are now both directly
addressed by its actual outgoing ID. Each pass starts in the post-memory of
the preceding one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData BundleKeys
open BundleGather BundleRank

variable {w a g : ℕ}
variable (X : State a (packingLaneBits a g))
local notation "N" => Fintype.card X.Base
local notation "A" => N * 2^(packingLaneBits a g) * 2^a
local notation "D" => (2:ℕ)^a
local notation "C" => Shrink.colors a
local notation "J" => Shrink.J a
local notation "cap" => pieceCount D C
local notation "P" => X.packingData
local notation "arcs" => oldArcOrder (a := a) (g := g) X.baseIndex
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex

variable (T : IncidenceDirectory w) (p : Fin 11 → Word w) (q : Fin 6 → Word w)
variable (out dest : Word w)
local notation "K" => KeyTable.dyadic (q 5) (p 10) out T.width (Fin.val (q 4)) N a g

private theorem key_sizes (ha : A ≤ 2^w) : N*(2^J*(D*(2^C*D))) ≤ 2^w ∧ 2^C*D ≤ 2^w := by
  have arith : A = N*(2^J*(D*(2^C*D)))*2^g := by
    simp only [packingLaneBits, Shrink.J, Shrink.colors,pow_add] <;> ring
  have h := (Nat.le_mul_of_pos_right (N*(2^J*(D*(2^C*D)))) (Nat.two_pow_pos g)).trans (arith ▸ ha)
  have hN : 0 < N := Fintype.card_pos
  exact ⟨h,((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a)).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos J)).trans (Nat.le_mul_of_pos_left _ hN))).trans h⟩

/-- All four native report sequences, their combined cost, and the final
`shrinkNumber`, `shrinkOrder` and width entries. -/
theorem ranked_directory (shrPub : Fin 14 → Word w) (layout : Bool) (m : Memory w)
    (inc : T.ActualColumns X m) (placement : ShrinkRAM.PlacementColumns X.slots X.baseIndex shrPub layout m)
    (hp : Params p a C J g (numBundles N a g)) (reg : Regions p m A)
    (hOut : p 5 = T.actualOut) (hThick : p 6 = shrPub 11) (hOwner : p 7 = shrPub 10)
    (hAssigned : p 8 = shrPub 12) (qreg : RowRegions q) (hinput : q 1 = p 9) (hA : (q 0).val = A)
    (hcount : (q 2).val = numBundles N a g + numBundles N a g)
    (zero : ∀ u : Word w, u < q 2 → m (countAt q u).val = 0)
    (apart : ∀ u : Word w, u < q 2 → ∀ t : Fin 2, ∀ i : Word w, i.val < A →
      (countAt q u).val ≠ outAddr p t i)
    (kreg : (K).Layout) (rreg : RankLayout q (p 10) out dest A (2*numBundles N a g))
    (keysOutside : ∀ j < A, OutsidePreimageWrites q ((p 10).val+j))
    (widthFits : T.width.val+A ≤ 2^w)
    (widthClass : ∀ e : OldArc X.Base a g, ∀ t : Fin 2, ∀ i : Word w, i.val < A →
      (T.width + Fin.ofNat _ (arcs e).val).val ≠ outAddr p t i)
    (widthAppend : ∀ j < A, OutsidePreimageWrites q (T.width.val+j))
    (widthRank : separated T.width.val A dest.val A) :
    ∃ cs ls gs rs, RankedDirectoryRun X T p q out dest m cs ls gs rs ∧
      let f := after (after (after (after m (eventLog cs)) (eventLog ls)) (eventLog gs)) (eventLog rs)
      (∀ b (x : (P).MotifFiber b), f (dest.val+(arcs x.val.val).val) = Fin.ofNat _ (X.shrinkNumber b x).val) ∧
      (∀ b (x : (P).ThickFiber b), f (dest.val+(arcs x.val.val).val) = Fin.ofNat _ (X.shrinkOrder b x).val) ∧
      (∀ e : OldArc X.Base a g, f (T.width.val+(arcs e).val) = Fin.ofNat _ (X.packingWidth e)) ∧
      ∀ e : OldArc X.Base a g, f ((q 1).val+(arcs e).val) =
        Fin.ofNat _ (BundleLists.bucketIndex sites (BundleLists.bucketOf P e)).val := by
  classical
  obtain ⟨cs,ls,hc,hl,scan,cls,pre,frame,_,cost⟩ := classify_and_collect X T p shrPub layout m inc
    placement hp reg hOut hThick hOwner hAssigned q qreg hinput hA hcount kreg.motifFits zero apart
  let classMem := after m (eventLog cs)
  let lists := after classMem (eventLog ls)
  obtain ⟨fitM,fitT⟩ := key_sizes X reg.fits
  have lookup (e : OldArc X.Base a g) :
      lists ((p 10).val+(arcs e).val) = classMem (p 10+Fin.ofNat _ (arcs e).val).val := by
    have fit := kreg.keysFit
    change (p 10).val+A ≤ 2^w at fit
    rw [Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,Nat.mod_eq_of_lt (by have := (arcs e).isLt; omega)]
    exact frame _ (keysOutside _ (arcs e).isLt)
  have hkM (x : (P).Motif) : lists ((p 10).val+(arcs x.val).val) =
      (motifKey P X.baseIndex (bitWordFinEquiv J) x).castLE fitM := by
    rw [lookup]; exact Fin.ext (cls.motif_key X.slots X.baseIndex x)
  have hkT (x : (P).ThickWire) : lists ((p 10).val+(arcs x.val).val) = (thickKey P x).castLE fitT := by
    rw [lookup]; exact Fin.ext (cls.thick_key X.slots X.baseIndex x.val.1 ⟨x,rfl⟩)
  obtain ⟨gs,rs,hg,done,rank,read,total⟩ := fixed_ranked_table P arcs sites q (p 10) out T.width dest
    (State.two_le_packingColors a) X.baseIndex (bitWordFinEquiv J) fitM fitT kreg rreg qreg hA hcount lists pre hkM hkT
  have count : Fixed.entryCount K = A := by
    change numBundles N a g * (2^C*D/4+cap) = _
    rw [Nat.mul_add]; exact bundle_rows_total N a g
  have gathered : runSegment ((template Fixed.visit 0).instantiate w (Fixed.parameters K)).program 29
      (some 0) lists (List.replicate A []) = some gs := count ▸ hg.executed
  have gatherCursor : endState (some 0) gs = some (Fin.ofNat _ A) := count ▸ hg.cursor
  refine ⟨cs,ls,gs,rs,⟨hc,hl,pre,gathered,gatherCursor,hg.work,rank,fun e ↦ ?_,?_,?_⟩,read.motif,read.thick,fun e ↦ ?_,fun e ↦ ?_⟩
  · have hi := (arcs e).isLt
    have keep := rank.frame _ (rreg.keys.outside hi)
    have keep' := (done.inputs K kreg (le_refl _)).2.1 _ hi
    refine keep.trans (keep'.trans ((lookup e).trans ?_))
    exact Fin.ext ((cls.key e).trans (Nat.mod_eq_of_lt ((cls.key e) ▸ (classMem _).isLt)).symm)
  · intro addr outside hrows hkeys hdest
    exact (rank.frame addr (.inl hdest)).trans ((done.outside K kreg (le_refl _) addr (.inl hkeys)).trans
      ((frame addr hrows).trans (scan.preserve addr (fun t i _ hi ↦ outside t i (by simpa only [Nat.zero_add] using hi)))))
  · rw [cost,Nat.add_assoc,total,← Nat.add_mul]; congr 1; unfold Shrink.colors; omega
  · let j := (arcs e).val
    have keep := rank.frame (T.width.val+j) (widthRank.outside (arcs e).isLt)
    have keep' := (done.inputs K kreg (le_refl _)).2.2 j (arcs e).isLt
    have ht := scan.width_at X T inc widthClass e
    rw [Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,Nat.mod_eq_of_lt (by have := (arcs e).isLt; omega)] at ht
    exact keep.trans (keep'.trans ((frame _ (widthAppend j (arcs e).isLt)).trans ht))

  · let i := Fin.ofNat (2^w) (arcs e).val
    have hi := (arcs e).isLt
    have hv : i.val = (arcs e).val := Nat.mod_eq_of_lt (hi.trans_le reg.fits)
    have hown := pre.owners i (show i.val < (q 0).val by rw [hv,hA]; exact hi)
    have hb : numBundles N a g+numBundles N a g ≤ 2^w := hcount ▸ (q 2).isLt.le
    rw [BundleLists.wordOwner_at P arcs sites reg.fits hb e] at hown
    have hfit := qreg.ownersBeforeCounts
    change lists (q 1+i).val = _ at hown
    rw [Fin.val_add,hv,Nat.mod_eq_of_lt (by have := (q 3).isLt; omega)] at hown
    exact (rank.frame _ (rreg.owners.outside hi)).trans
      ((done.outside K kreg (le_refl _) _ (rreg.keepOwners.outside hi)).trans hown)

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkRankSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The rectangular work area for ranking old arcs

Starting at a fresh address, reserve absolute owner and key columns, a count
per bucket, two bounded ID and key rectangles, and the final absolute rank
column. The two classes of bundles share the larger CD stride.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRankSpace

open BurstRAM Compression Compression.PackingData BundleKeys BundleGather

namespace Shape

variable (s : Shape)

variable {w : ℕ}

/-- All count/row, gather, and rank layout conditions follow from the final
address bound and the position of the old width array. -/
theorem regions (T : IncidenceDirectory w) (shr : Fin 14 → Word w) (hv : 0 < s.vertices)
    (before : T.width.val+s.A ≤ s.origin) (room : s.stop<2^w) :
    RowRegions (s.collectBank w) ∧ (s.gatheredTable w T).Layout ∧
      RankLayout (s.collectBank w) (Fin.ofNat _ s.key) (Fin.ofNat _ s.gathered) (Fin.ofNat _ s.ranks) s.A (2*s.B) := by
  have v := s.values T shr hv room
  let q := s.collectBank w
  have own : (q 1).val = s.owner := v.owner
  have hkey : (Fin.ofNat (2^w) s.key).val = s.key := v.key
  have big : 2^(Shrink.colors s.degreeBits)*2^s.degreeBits/4 ≤ s.Q := by unfold Q cap pieceCount; omega
  have arith : s.origin+s.A ≤ s.key ∧ s.key+s.A ≤ s.counts ∧ s.counts+2*s.B = s.ids ∧
      s.ids+2*s.B*s.Q = s.gathered ∧ s.gathered+2*s.B*s.Q = s.ranks ∧ s.ranks+s.A = s.stop := by
    exact ⟨le_rfl, by change s.origin+s.A+s.A ≤ s.origin+2*s.A; omega,rfl,rfl,rfl,rfl⟩
  obtain ⟨hok,hkc,hci,hig,hgr,hrs⟩ := arith
  have hreg : RowRegions q := by
    constructor
    · rw [own,v.count,v.counts]; change s.origin+s.A ≤ _; omega
    · rw [v.counts,v.buckets,v.ids]; omega
    · rw [v.ids,v.buckets,v.stride]; omega
  let K := s.gatheredTable w T
  have idsEnd : K.idStart (2*K.bundles) = s.gathered := by
    change ((s.collectBank w) 5).val+2*s.B*((s.collectBank w) 4).val = _
    rw [v.ids,v.stride,hig]
  have outEnd : K.outStart (2*K.bundles) = s.ranks := by
    change (Fin.ofNat (2^w) s.gathered).val+2*s.B*((s.collectBank w) 4).val = _
    rw [v.gathered,v.stride,hgr]
  have kg : K.Layout := by
    constructor
    · change 2^(Shrink.colors s.degreeBits)*2^s.degreeBits/4 ≤ ((s.collectBank w) 4).val
      rw [v.stride]; exact big
    · exact v.stride.ge
    · rw [idsEnd]; omega
    · rw [outEnd]; omega
    · change (Fin.ofNat (2^w) s.key).val+s.A ≤ _; rw [hkey]; omega
    · left; rw [idsEnd]; exact v.gathered.ge
    · left; change (Fin.ofNat (2^w) s.key).val+s.A ≤ (Fin.ofNat (2^w) s.gathered).val; rw [hkey,v.gathered]; omega
    · left; change T.width.val+s.A ≤ (Fin.ofNat (2^w) s.gathered).val; rw [v.gathered]; omega
  refine ⟨hreg,kg,?_⟩
  have own' : ((s.collectBank w) 1).val = s.origin := v.owner
  constructor
  · left; rw [own',v.gathered]; omega
  · left; rw [v.counts,v.gathered]; omega
  · rw [v.ranks]; omega
  · left; rw [own',v.ranks]; omega
  · left; rw [v.counts,v.ranks]; omega
  · left; rw [hkey,v.ranks]; omega
  · left; rw [v.gathered,v.stride,v.ranks,hgr]

end Shape

end CompressorRecords.ShrinkRankSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlicePreparation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- The clearing segment starts from arbitrary memory and writes each visited
cell once. All addresses outside its interval retain their original contents. -/
theorem clearPass_run (base : Word w) (n : ℕ) (hfit : base.val + n ≤ 2^w)
    (hlen : n < 2^w) (mem : Memory w) :
    let M := (template clearOps 0).instantiate w (fun _ => base)
    ∃ rs, runSegment M.program 8 (some 0) mem (List.replicate n []) = some rs ∧
      (∀ x, base.val ≤ x → x < base.val + n → after mem (eventLog rs) x = 0) ∧
      (∀ x, (x < base.val ∨ base.val + n ≤ x) → after mem (eventLog rs) x = mem x) ∧
      endState (some 0) rs = some (Fin.ofNat (2^w) n) ∧ rs.length = n ∧
      ∀ r ∈ rs, r.probes = 1 ∧ r.events.length + 1 = 8 := by
  let M := (template clearOps 0).instantiate w (fun _ => base)
  induction n with
  | zero => exact ⟨[], rfl, fun _ _ _ => by omega, fun _ _ => rfl, rfl, rfl, by simp⟩
  | succ n ih =>
    let i := Fin.ofNat (2^w) n
    have hi : i.val = n := Nat.mod_eq_of_lt (by omega)
    have ha : (base + i).val = base.val + n := by
      rw [Fin.val_add, hi, Nat.mod_eq_of_lt (by omega)]
    have he : i + 1 = Fin.ofNat (2^w) (n+1) := by
      apply Fin.ext
      rw [Fin.val_add, hi, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2^w by omega)]
      rfl
    obtain ⟨rs,hr,hzero,hout,hend,hℓ,hcost⟩ := ih (by omega) (by omega)
    let r := clearReport base i
    have hm : after mem (eventLog (rs ++ [r])) =
        writeMemory (after mem (eventLog rs)) (base + i) 0 := by
      simp only [eventLog, List.flatMap_append, after, List.foldl_append]
      rfl
    refine ⟨rs ++ [r], ?_, ?_, ?_, ?_, by simp [hℓ], ?_⟩
    · rw [List.replicate_succ', PrimedSchedule.runSegment_append, hr]
      simp only [Option.bind_some, hend, runSegment, clearVisit_native, Option.map_some]
      rfl
    · intro x h₁ h₂
      rw [hm]
      by_cases hx : x = base.val + n
      · simp [writeMemory, ha, hx]
      · simpa [writeMemory, ha, hx] using hzero x h₁ (by omega)
    · intro x hx
      rw [hm]
      simpa [writeMemory, ha, show x ≠ base.val + n by omega] using hout x (by omega)
    · rw [endState_append]
      change some (i + 1) = _
      rw [he]
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact hcost _ h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨rfl,rfl⟩

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkRankArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running the packed rank and list arena from arbitrary memory

The preliminary placement rows and old incidence precede the fresh rank
arena. Clear its count column, then run classification, append, uniform key
gather and ranking. Every preceding memory cell remains available to later
shrinking passes, including a second placement scan in the chosen layout.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRankArena

open BurstRAM PrimedStackRAM Compression Compression.PackingData BundleKeys BundleGather
open ShrinkRankSpace

variable {w a g : ℕ} (X : State a (packingLaneBits a g))
local notation "N" => Fintype.card X.Base
local notation "S" => N*2^(packingLaneBits a g)
local notation "A" => S*2^a
local notation "O" => oldArcOrder (a := a) (g := g) X.baseIndex
local notation "P" => X.packingData

variable (T : IncidenceDirectory w) (shr : Fin 14 → Word w) (origin : ℕ)
local notation "Z" => shape X origin
local notation "p" => Shape.classifyBank (shape X origin) T shr
local notation "q" => Shape.collectBank (shape X origin) w
local notation "keys" => Fin.ofNat (2^w) (Shape.gathered (shape X origin))
local notation "dest" => Fin.ofNat (2^w) (Shape.ranks (shape X origin))

private theorem site_lt (m : Memory w) (inc : T.ActualColumns X m)
    (v : (Z).Values T shr) (fit : A≤2^w) (i : Word w) (hi : i.val<A) :
    (BundleRAM.sourceSite p i).val < S ∧ (BundleRAM.targetSite p m i).val < S := by
  let z : Fin A := ⟨i.val,hi⟩
  let e := (O).symm z
  have he : i.val = (O e).val := (congrArg Fin.val ((O).apply_symm_apply z)).symm
  have hport (f : OldArc X.Base a g) :
      IncidenceDirectory.actualPort (w := w) X (packingInputEdges X.Base a g f) = Fin.ofNat _ (O f).val := by
    rw [oldArcOrder_val, Shrink.oldNumber_original]; rfl
  have hew : i = IncidenceDirectory.actualPort X (packingInputEdges X.Base a g e) := by
    rw [hport]; exact Fin.ext (he.trans (Nat.mod_eq_of_lt ((O e).isLt.trans_le fit)).symm)
  have mate : m (p 5 + i).val = Fin.ofNat _ (O ((P).actual e)).val := by
    change m (T.actualOut+i).val = _
    rw [hew,inc.actualOut,← BundleRAM.input_target,hport]
  have hsize (f : OldArc X.Base a g) : (ShrinkRAM.word w (Shrink.oldNumber X.baseIndex (sourcePosition f))).val < S := by
    rw [← Shrink.oldIndex_val]
    exact (Nat.mod_le ..).trans_lt (Fin.isLt _)
  constructor
  · change (ShrinkRAM.div i (p 0)).val < S
    rw [BundleRAM.site_quotient X _ v.params.degree e i he]
    exact hsize e
  · unfold BundleRAM.targetSite; rw [mate]
    rw [BundleRAM.site_quotient X _ v.params.degree ((P).actual e) _
      (Nat.mod_eq_of_lt ((O ((P).actual e)).isLt.trans_le fit))]
    exact hsize _

private theorem classifyRegions (m : Memory w) (inc : T.ActualColumns X m)
    (old : ∀ c, (T.column c).val+A ≤ origin) (pre : ∀ t : Fin 4, (shr (t.natAdd 10)).val+S ≤ origin)
    (room : (Z).stop < 2^w) : BundleRAM.Regions p m A := by
  have v := (Z).values T shr Fintype.card_pos room
  have fit := ((Z).scalarFits Fintype.card_pos room).1.le
  have hc : (Z).counts ≤ (Z).stop := by
    simp only [Shape.stop,Shape.ranks,Shape.gathered,Shape.ids]; omega
  apply BundleRAM.Regions.packed p m (base := origin)
  · exact hc.trans room.le
  · intro t; fin_cases t
    · change (p 9).val = origin+0*A
      rw [Nat.zero_mul,Nat.add_zero]; exact v.owner
    · change (p 10).val = origin+1*A
      rw [Nat.one_mul]; exact v.key
  · intro c i hi; left
    obtain ⟨hs,hd⟩ := site_lt X T shr origin m inc v fit i hi
    have source (z : Word w) {size : ℕ} (h : z.val+size ≤ origin) (k : Word w) (hk : k.val < size) :
        (z+k).val < origin := by rw [Fin.val_add]; exact (Nat.mod_le ..).trans_lt ((Nat.add_lt_add_left hk _).trans_le h)
    fin_cases c
    · exact source T.actualOut (old 3) i hi
    · exact source (shr 11) (pre 1) _ hs
    · exact source (shr 11) (pre 1) _ hd
    · exact source (shr 10) (pre 0) _ hs
    · exact source (shr 12) (pre 2) _ hs
    · exact source (shr 12) (pre 2) _ hd

private theorem clear_cost (z : List (Report w)) (hw : ∀ r ∈ z, r.probes=1) :
    RAMBuckets.cost Report.probes z = 2*z.length := by
  induction z with
  | nil => rfl
  | cons r rs ih =>
    rw [RAMBuckets.cost,hw r (by simp),ih (fun z hz ↦ hw z (by simp [hz])),List.length_cons,Nat.mul_succ]
    omega

/-- Initialize the bounded count lists, run all four ranking stages, and retain
the earlier arrays below the arena. -/
theorem build_oai (m : Memory w) (old : T.Represents X m) (layout : Bool)
    (pre : ShrinkRAM.PlacementColumns X.slots X.baseIndex shr layout m)
    (before : ∀ c, (T.column c).val+A ≤ origin)
    (preBefore : ∀ t : Fin 4, (shr (t.natAdd 10)).val+S ≤ origin) (room : (Z).stop<2^w) :
    ∃ z cs ls gs rs, Run X T shr origin m z cs ls gs rs := by
  have v := (Z).values T shr Fintype.card_pos room
  have fit := (Z).scalarFits Fintype.card_pos room
  have wz : T.width.val+A ≤ origin := before 5
  obtain ⟨qreg,kreg,rreg⟩ := (Z).regions T shr Fintype.card_pos wz room
  have oid : (Z).owner = origin := rfl
  have kid : (Z).key = origin+A := rfl
  have cid : (Z).counts = origin+2*A := rfl
  have iid : (Z).ids = (Z).counts+2*(Z).B := rfl
  have gid : (Z).gathered = (Z).ids+2*(Z).B*(Z).Q := rfl
  have rid : (Z).ranks = (Z).gathered+2*(Z).B*(Z).Q := rfl
  have eid : (Z).stop = (Z).ranks+A := rfl
  have za : (Z).A = A := rfl
  have hcids : (Z).counts ≤ (Z).ids := Nat.le_add_right ..
  have hig : (Z).ids ≤ (Z).gathered := Nat.le_add_right ..
  have hgr : (Z).gathered ≤ (Z).ranks := Nat.le_add_right ..
  have hrc : (Z).ranks ≤ (Z).stop := Nat.le_add_right ..
  have org : origin ≤ (Z).counts := Nat.le_add_right ..
  have hfit : (q 3).val+2*(Z).B ≤ 2^w := by rw [v.counts]; omega
  obtain ⟨z,hzero,hvals,hout,_,hlen,hwork⟩ := SliceRAM.clearPass_run (q 3) (2*(Z).B) hfit fit.2.1 m
  let m₀ := after m (eventLog z)
  have zeroFrame (addr : ℕ) (h : addr < origin) : m₀ addr = m addr :=
    hout _ (.inl (by rw [v.counts,cid]; omega))
  have hOld := old.retain before zeroFrame
  have hPre := pre.retain preBefore zeroFrame
  have reg := classifyRegions X T shr origin m₀ hOld.actual before preBefore room
  have hz (u : Word w) (hu : u<q 2) : m₀ (countAt q u).val = 0 := by
    have hu' : u.val < 2*(Z).B := v.buckets ▸ hu
    have eqn : (countAt q u).val = (q 3).val+u.val := by rw [countAt,Fin.val_add,Nat.mod_eq_of_lt (by omega)]
    rw [eqn]; exact hvals _ (Nat.le_add_right ..) (by omega)
  have ha (t : Fin 2) (i : Word w) (hi : i.val<A) : origin ≤ BundleRAM.outAddr p t i ∧
      BundleRAM.outAddr p t i < (Z).counts := by
    fin_cases t
    · change origin ≤ (p 9+i).val ∧ (p 9+i).val < (Z).counts
      rw [Fin.val_add,v.owner,oid,Nat.mod_eq_of_lt (by omega)]; omega
    · change origin ≤ (p 10+i).val ∧ (p 10+i).val < (Z).counts
      rw [Fin.val_add,v.key,kid,Nat.mod_eq_of_lt (by omega)]; omega
  have happ (u : Word w) (hu : u<q 2) (t : Fin 2) (i : Word w) (hi : i.val<A) :
      (countAt q u).val ≠ BundleRAM.outAddr p t i := by
    have hu' : u.val < 2*(Z).B := v.buckets ▸ hu
    rw [countAt,Fin.val_add,Nat.mod_eq_of_lt (by omega),v.counts]
    exact Nat.ne_of_gt ((ha t i hi).2.trans_le (Nat.le_add_right ..))
  have hskip (addr : ℕ) (h : addr<(Z).counts) : OutsidePreimageWrites q addr :=
    ⟨.inl (v.counts ▸ h),.inl (v.ids ▸ (by omega))⟩
  have hk (j : ℕ) (hj : j<A) : OutsidePreimageWrites q ((p 10).val+j) :=
    hskip _ (by rw [v.key,kid,cid]; omega)
  have hwClass (e : OldArc X.Base a g) (t : Fin 2) (i : Word w) (hi : i.val<A) :
      (T.width+Fin.ofNat _ (O e).val).val ≠ BundleRAM.outAddr p t i := by
    have he := (O e).isLt
    rw [Fin.val_add, Fin.val_ofNat,Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
    exact Nat.ne_of_lt ((Nat.add_lt_add_left he _).trans_le (wz.trans (ha t i hi).1))
  have hwAppend (j : ℕ) (hj : j<A) : OutsidePreimageWrites q (T.width.val+j) := hskip _ (by omega)
  have hwRank : separated T.width.val A (dest).val A := by left; rw [v.ranks]; omega
  have count : (q 2).val=(Z).B+(Z).B := v.buckets.trans (two_mul (Z).B)
  obtain ⟨cs,ls,gs,rs,hr,hm,ht,hw,ho⟩ := BundleRAM.ranked_directory X T p q keys dest shr layout m₀
    hOld.actual hPre v.params reg rfl rfl rfl rfl qreg rfl v.count count hz happ kreg rreg hk
    (by omega) hwClass hwAppend hwRank
  refine ⟨z,cs,ls,gs,rs,⟨hzero,hr,?_,hm,ht,hw,ho,?_⟩⟩
  · intro addr hlt
    have ha₁ : addr < (keys).val := by rw [v.gathered]; omega
    have ha₂ : addr < (dest).val := by rw [v.ranks]; omega
    apply (hr.frame addr (fun t i hi ↦ Nat.ne_of_lt (hlt.trans_le (ha t i hi).1))
      (hskip _ (by omega)) ha₁ ha₂).trans
    exact zeroFrame addr hlt
  · rw [clear_cost z (fun r hr ↦ (hwork r hr).1),hlen]; ring

end CompressorRecords.ShrinkRankArena

end VPVNP
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkRankArena.build_oai := @OAI.Computability.VPVNP.CompressorRecords.ShrinkRankArena.build_oai
