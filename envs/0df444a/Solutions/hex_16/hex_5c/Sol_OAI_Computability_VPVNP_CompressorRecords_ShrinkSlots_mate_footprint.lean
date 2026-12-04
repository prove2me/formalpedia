-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.mate_footprint
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:24:27.864573+00:00
-- url     : https://prove2.me/submissions/ab47814f-8e36-4f98-8b7b-48917df3444c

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
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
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
import Definitions.hex_12.hex_af.Def_OAIQ684E030
import Definitions.hex_12.hex_2a.Def_OAIQ684E011

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotScatter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

private theorem address_val (base : Word w) {limit : ℕ} (fit : base.val + limit ≤ 2^w)
    (i : Fin limit) : (base + Fin.ofNat (2^w) i.val).val = base.val + i.val := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (show i.val < 2^w by omega), Nat.mod_eq_of_lt (by omega)]

private theorem word_succ (k : ℕ) : Fin.ofNat (2^w) k + 1 = Fin.ofNat (2^w) (k+1) := by
  apply Fin.ext
  simp [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem prefix_step {pub : Fin 2 → Word w} (regions : Regions pub n capacity)
    (field : Fin n ↪ Fin capacity) {initial mem : Memory w} (i : Fin n)
    (stored : ∀ j : Fin n, initial ((pub 0).val + j.val) = Fin.ofNat _ (field j).val)
    (prior : Prefix (pub 1).val field initial mem i.val) :
    let idx := Fin.ofNat (2^w) i.val
    let v := Fin.ofNat (2^w) (field i).val
    mem (pub 0 + idx).val = v ∧
      Prefix (pub 1).val field initial (after mem (events pub idx v)) (i.val+1) := by
  intro idx v
  have ha := address_val (pub 0) regions.fieldsFit i
  have hd : (pub 1 + v).val = (pub 1).val + (field i).val :=
    address_val (pub 1) regions.inverseFit (field i)
  have hm : after mem (events pub idx v) = writeMemory mem (pub 1 + v) idx := rfl
  refine ⟨?_, ?_⟩
  · rw [ha, prior.frame, stored]
    intro j _
    have hi := i.isLt
    have hj := (field j).isLt
    rcases regions.disjoint with h | h <;> omega
  · rw [hm]
    constructor
    · intro j hj
      by_cases he : j = i
      · subst j; rw [writeMemory, hd, ite_eq_left rfl]
      · have hne : (field j).val ≠ (field i).val := fun h => he (field.injective (Fin.ext h))
        have hv : j.val ≠ i.val := fun h => he (Fin.ext h)
        simpa only [writeMemory, hd, Nat.add_left_cancel_iff, ite_eq_right hne] using prior.inverse j (by omega)
    · intro addr h
      have hhead := h i (Nat.lt_succ_self _)
      simpa only [writeMemory, hd, ite_eq_right hhead] using prior.frame addr (fun j hj => h j (by omega))

private theorem run_from {pub : Fin 2 → Word w} (regions : Regions pub n capacity)
    (field : Fin n ↪ Fin capacity) {initial : Memory w}
    (stored : ∀ i : Fin n, initial ((pub 0).val + i.val) = Fin.ofNat _ (field i).val)
    (k steps : ℕ) (mem : Memory w) (prior : Prefix (pub 1).val field initial mem k)
    (bound : k + steps ≤ n) :
    let M := (template visit 0).instantiate w pub
    let state := some (Fin.ofNat (2^w) k)
    ∃ rs, runSegment M.program 10 state mem (List.replicate steps []) = some rs ∧
      endState state rs = some (Fin.ofNat _ (k+steps)) ∧
      Prefix (pub 1).val field initial (after mem (eventLog rs)) (k+steps) ∧
      rs.length = steps ∧ (∀ r ∈ rs, r.events.length = 9 ∧ r.probes = 2) ∧
      RAMBuckets.cost Report.probes rs = 3 * steps := by
  induction steps generalizing k mem with
  | zero => exact ⟨[], rfl, rfl, prior, rfl, by simp, rfl⟩
  | succ steps ih =>
    let i : Fin n := ⟨k, by omega⟩
    let idx := Fin.ofNat (2^w) k
    let v := Fin.ofNat (2^w) (field i).val
    let es := events pub idx v
    let r : Report w := ⟨es, some (idx+1)⟩
    obtain ⟨hread, hnext⟩ := prefix_step regions field i stored prior
    obtain ⟨rs, hrun, hstate, hmem, hlen, hwork, hcost⟩ :=
      ih (k+1) (after mem es) hnext (by omega)
    have hstart : idx + 1 = Fin.ofNat _ (k+1) := word_succ k
    have harr : k + 1 + steps = k + (steps + 1) := by omega
    refine ⟨r :: rs, ?_, ?_, ?_, by simp [hlen], ?_, ?_⟩
    · rw [List.replicate_succ, runSegment, visit_native, hread]
      simpa only [hstart, Option.map_some, idx, v, r, es] using
        congrArg (Option.map (r :: ·)) hrun
    · change endState (some (idx+1)) rs = _
      rwa [hstart, ← harr]
    · change Prefix _ field initial ((es ++ eventLog rs).foldl update mem) _
      rw [List.foldl_append, ← harr]
      exact hmem
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact ⟨rfl, rfl⟩
      · exact hwork t h
    · rw [RAMBuckets.cost, show r.probes = 2 from rfl, hcost, Nat.mul_succ]
      omega

/-- The complete scatter pass constructs the inverse at every occupied endpoint
field, returns the end cursor, and preserves all other cells. It spends exactly
three calls-plus-probes units per incidence, with ten instructions of fuel per call. -/
theorem run {pub : Fin 2 → Word w} (regions : Regions pub n capacity)
    (field : Fin n ↪ Fin capacity) (mem : Memory w)
    (stored : ∀ i : Fin n, mem ((pub 0).val + i.val) = Fin.ofNat _ (field i).val) :
    let M := (template visit 0).instantiate w pub
    ∃ rs, runSegment M.program 10 (some 0) mem (List.replicate n []) = some rs ∧
      endState (some 0) rs = some (Fin.ofNat (2^w) n) ∧
      (∀ i : Fin n, after mem (eventLog rs) ((pub 1).val + (field i).val) = Fin.ofNat _ i.val) ∧
      (∀ addr, (∀ i : Fin n, addr ≠ (pub 1).val + (field i).val) →
        after mem (eventLog rs) addr = mem addr) ∧
      rs.length = n ∧ (∀ r ∈ rs, r.events.length = 9 ∧ r.probes = 2) ∧
      RAMBuckets.cost Report.probes rs = 3 * n := by
  have h0 : Prefix (pub 1).val field mem mem 0 := ⟨by simp, fun _ _ => rfl⟩
  obtain ⟨rs, hrun, hstate, hmem, hlen, hwork, hcost⟩ := run_from regions field stored 0 n mem h0 (by simp)
  rw [Nat.zero_add] at hstate hmem
  exact ⟨rs, hrun, hstate, fun i => hmem.inverse i i.isLt,
    fun addr h => hmem.frame addr (fun i _ => h i), hlen, hwork, hcost⟩

end CompressorRecords.SlotScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotState
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Passing the sorted shrinking graph to the next compressor state

The graph used by `State.shrinkNext` uses the same current base index, binary
tag index, subdivisions and common layout as the native slot builder. Its
base-arc numbers are exactly the ordinary port numbers in the shared
incidence directory. A scatter of the forward base table constructs the
inverse at the same numerical indices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel SlotOwners SlotSchedule
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {a b g w : ℕ}
  {δ factor : ℝ}
  {k : Type*}
  [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.instDecidableEqBase_p0
/-- Inverting the canonical base-mate permutation needs one two-probe
scatter per base port. Forward and shift columns survive in separate arrays. -/
theorem scatterBaseIn {a l : ℕ} (Y : State a l) (m : Memory w) (p : Fin 2 → Word w) (shift : ℕ)
    (regions : SlotScatter.Regions p (Fintype.card Y.Base * 2^a) (Fintype.card Y.Base * 2^a))
    (forward : BaseForward Y (p 0).val shift m)
    (hshift : shift+(Fintype.card Y.Base * 2^a) ≤ (p 1).val ∨ (p 1).val+(Fintype.card Y.Base * 2^a) ≤ shift) :
    let n := Fintype.card Y.Base * 2^a
    let worker := ((template SlotScatter.visit 0).instantiate w p).program
    ∃ rs, runSegment worker 10 (some 0) m (List.replicate n []) = some rs ∧
      endState (some 0) rs = some (Fin.ofNat _ n) ∧
      BaseForward Y (p 0).val shift (after m (eventLog rs)) ∧
      (∀ e, after m (eventLog rs) ((p 1).val+(IncidenceDirectory.baseOrder Y e).val) =
        Fin.ofNat _ (IncidenceDirectory.baseOrder Y (Y.slots.base.target.symm e)).val) ∧
      (∀ addr, addr < (p 1).val ∨ (p 1).val+n ≤ addr → after m (eventLog rs) addr = m addr) ∧
      RAMBuckets.cost Report.probes rs = 3*n := by
  intro n worker
  let o := IncidenceDirectory.baseOrder Y
  let t := o.symm.trans (Y.slots.base.target.trans o)
  have stored (i : Fin n) : m ((p 0).val+i.val) = Fin.ofNat _ (t i).val := by
    have h := forward.mate (o.symm i)
    change m ((p 0).val+(o (o.symm i)).val) = _ at h
    rwa [o.apply_symm_apply] at h
  obtain ⟨rs,hr,hc,hvals,hframe,_,_,hcost⟩ := SlotScatter.run regions t.toEmbedding m stored
  refine ⟨rs,hr,hc,⟨?_,?_⟩,?_,?_,hcost⟩
  · intro e
    rw [hframe,forward.mate]
    intro i; have he := (o e).isLt; have ht := (t i).isLt; have := regions.disjoint; change _+ (o e).val ≠ _+(t i).val; omega
  · intro e
    rw [hframe,forward.displacement]
    intro i; have he := (o e).isLt; have ht := (t i).isLt; change _+(o e).val ≠ _+(t i).val; omega
  · intro e
    have hx : t (o (Y.slots.base.target.symm e)) = o e := by simp [t]
    simpa only [Equiv.coe_toEmbedding,hx] using hvals (o (Y.slots.base.target.symm e))
  · intro addr ha
    exact hframe addr (fun i ↦ by have hi := (t i).isLt; change addr ≠ _+(t i).val; omega)

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotFillFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe addresses in the shrinking slot array passes

The append pass reads the owner and count columns and writes the count and row
columns. Scattering the resulting real rows, or the base-mate permutation, reads
the forward column and writes the inverse column. These bounds apply to the
actual chronological event log, so a scheduler can change unrelated control cells
and replay the same native calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotFillFootprint

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport
open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SlotScatter (address_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SlotScatter (word_succ)

variable {w : ℕ}

private theorem append_visit {p : Fin 6 → Word w} (regions : RowRegions p) (m : Memory w) (i : Word w)
    (hi : i < p 0) (ho : ownerAt p m i < p 2) (hcap : m (countAt p (ownerAt p m i)).val < p 4) :
    Reads (AppendReads p) (collectEvents p m i) ∧ Writes (AppendWrites p) (collectEvents p m i) := by
  let u := ownerAt p m i
  let len := m (countAt p u).val
  have hb := regions.ownersBeforeCounts
  have hw := (p 3).isLt
  have hfit := regions.rowsFit
  change i.val < (p 0).val at hi
  change u.val < (p 2).val at ho
  change len.val < (p 4).val at hcap
  have oaddr : InColumn (p 1).val (p 0).val (p 1 + i).val := by
    rw [InColumn, Fin.val_add, Nat.mod_eq_of_lt (by omega)]; omega
  have caddr : InColumn (p 3).val (p 2).val (countAt p u).val := by
    rw [InColumn, countAt_val regions ho]; omega
  have mul := Nat.mul_le_mul_right (p 4).val (Nat.succ_le_of_lt ho)
  rw [Nat.succ_mul] at mul
  have daddr : InColumn (p 5).val ((p 2).val*(p 4).val) (rowAt p u + len).val := by
    rw [InColumn, Fin.val_add, rowAt_val regions ho, Nat.mod_eq_of_lt (by omega)]; omega
  constructor <;> intro a v h
  · simp only [collectEvents, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq,
      Event.read.injEq] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inl oaddr
    · exact .inr caddr
  · simp only [collectEvents, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq,
      Event.write.injEq] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inr daddr
    · exact .inl caddr

/-- Bounds for the native inverse pass with a bounded forward column. The values
may repeat. Each write lies in the disjoint inverse interval, so all remaining
source reads see their initial values. -/
theorem scatter_run_bounded {n cap : ℕ} {p : Fin 2 → Word w} (regions : SlotScatter.Regions p n cap)
    {m : Memory w} (bounded : ∀ i : Fin n, (m ((p 0).val+i.val)).val < cap)
    {k steps : ℕ} (size : k + steps ≤ n) {rs : List (Report w)}
    (run : runSegment ((template SlotScatter.visit 0).instantiate w p).program 10
      (some (Fin.ofNat (2^w) k)) m (List.replicate steps []) = some rs) :
    Reads (InColumn (p 0).val n) (eventLog rs) ∧ Writes (InColumn (p 1).val cap) (eventLog rs) := by
  let M := (template SlotScatter.visit 0).instantiate w p
  let I := fun (_ : ℕ) (mem : Memory w) => ∀ i : Fin n, (mem ((p 0).val+i.val)).val < cap
  apply OrdinalRun.footprint M.program 10 (Fin.ofNat (2^w)) n I _ _ _ k (List.replicate steps [])
    m rs (by simpa only [List.length_replicate] using size) bounded run
  intro j hj mem hmem bits rep he
  let idx := Fin.ofNat (2^w) j
  let v := mem (p 0 + idx).val
  have hs : (p 0 + idx).val = (p 0).val + j := address_val (p 0) regions.fieldsFit ⟨j,hj⟩
  have hv : v.val < cap := by change (mem (p 0 + idx).val).val < cap; rw [hs]; exact hmem ⟨j,hj⟩
  have hf := regions.inverseFit
  have hd : (p 1 + v).val = (p 1).val + v.val := by rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]
  have hr := (execute_prefix_unique (suffix := bits) (SlotScatter.visit_native p mem idx) he).2
  subst rep
  refine ⟨congrArg some (word_succ j), ?_, ?_, ?_⟩
  · intro b
    have hb := b.isLt
    have sep := regions.disjoint
    have neq : (p 0).val+b.val ≠ (p 1 + v).val := by rw [hd]; omega
    change (writeMemory mem (p 1+v) idx ((p 0).val+b.val)).val < cap
    rw [writeMemory,ite_eq_right neq]; exact hmem b
  · intro a x h
    simp only [SlotScatter.events,List.mem_cons,List.not_mem_nil,or_false,false_or,reduceCtorEq,Event.read.injEq] at h
    obtain ⟨rfl,_⟩ := h
    change InColumn _ _ (p 0 + idx).val
    rw [InColumn,hs]; omega
  · intro a x h
    simp only [SlotScatter.events,List.mem_cons,List.not_mem_nil,or_false,false_or,reduceCtorEq,Event.write.injEq] at h
    obtain ⟨rfl,_⟩ := h
    change InColumn _ _ (p 1 + v).val
    rw [InColumn,hd]; omega

/-- Footprint of the reports returned by `SlotScatter.run`, for any occupied
endpoint embedding. -/
theorem scatter_run {n cap : ℕ} {p : Fin 2 → Word w} (regions : SlotScatter.Regions p n cap)
    (field : Fin n ↪ Fin cap) {m : Memory w}
    (stored : ∀ i : Fin n, m ((p 0).val+i.val) = Fin.ofNat _ (field i).val)
    {rs : List (Report w)} (run : runSegment ((template SlotScatter.visit 0).instantiate w p).program 10
      (some 0) m (List.replicate n []) = some rs) :
    Reads (InColumn (p 0).val n) (eventLog rs) ∧ Writes (InColumn (p 1).val cap) (eventLog rs) :=
  scatter_run_bounded regions (fun i => by rw [stored i]; exact (Nat.mod_le ..).trans_lt (field i).isLt)
    (k := 0) (by simp) run

variable {E : Type*} [Fintype E] {A B : ℕ}

/-- A selected state's forward mate column is a permutation in its canonical
base-port ordering. Its inverse pass reads and writes only those two columns. -/
theorem baseInverse {a l : ℕ} (Y : Compression.State a l) {shift : ℕ} {m : Memory w}
    {p : Fin 2 → Word w} (regions : SlotScatter.Regions p (Fintype.card Y.Base*2^a) (Fintype.card Y.Base*2^a))
    (forward : ShrinkSlots.BaseForward Y (p 0).val shift m) {rs : List (Report w)}
    (run : runSegment ((template SlotScatter.visit 0).instantiate w p).program 10
      (some 0) m (List.replicate (Fintype.card Y.Base*2^a) []) = some rs) :
    Reads (InColumn (p 0).val (Fintype.card Y.Base*2^a)) (eventLog rs) ∧
      Writes (InColumn (p 1).val (Fintype.card Y.Base*2^a)) (eventLog rs) := by
  let order := IncidenceDirectory.baseOrder Y
  let mate := order.symm.trans (Y.slots.base.target.trans order)
  apply scatter_run regions mate.toEmbedding _ run
  intro i
  have he := forward.mate (order.symm i)
  change m ((p 0).val+(order (order.symm i)).val) = _ at he
  rwa [order.apply_symm_apply] at he

open SlotLevel

end CompressorRecords.SlotFillFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

private theorem unpack {x d : Word w} {hi lo : ℕ} (h : x.val = hi*d.val+lo) (hl : lo < d.val) :
    (divW x d).val = hi ∧ (modW x d).val = lo := by
  have hd := Nat.zero_lt_of_lt hl
  constructor
  · change (x.val/d.val) % _ = hi
    rw [Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt),h,Nat.mul_comm hi,
      Nat.mul_add_div hd,Nat.div_eq_of_lt hl,Nat.add_zero]
  · change (x.val%d.val) % _ = lo
    rw [Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt),h,Nat.mul_add_mod_of_lt hl]

private theorem unpack_port (Y : State a l) (hd : (p 0).val = 2^a) (hl : (p 1).val = 2^l)
    (room : Fintype.card Y.Base * 2^a ≤ 2^w) (e : (Y.Base × BitWord l) × Fin (2^a))
    (i : Word w) (hi : i.val = (actualOrder Y e).val) :
    (base p i).val = (baseOrder Y (e.1.1,e.2)).val ∧
      (lane p i).val = (bitWordFinEquiv l e.1.2).val := by
  have digits : i.val =
      ((Y.baseIndex e.1.1).val * (p 1).val + (bitWordFinEquiv l e.1.2).val) * (p 0).val + e.2.val := by
    rw [hi,actualOrder_val,hl,hd]
  have hq := unpack digits (by rw [hd]; exact e.2.isLt)
  have hv := unpack hq.1 (by rw [hl]; exact (bitWordFinEquiv l e.1.2).isLt)
  refine ⟨?_,hv.2⟩
  rw [base,Fin.val_add,Fin.val_mul,hv.1,hq.2,hd,Nat.mod_add_mod,← baseOrder_val Y (e.1.1,e.2)]
  exact Nat.mod_eq_of_lt ((baseOrder Y _).isLt.trans_le room)

/-- Each native visit reads a base mate and a source displacement, then writes
the current actual port. The reverse visit uses the stored mate as its source
index, so a range bound on that word suffices for both directions. -/
theorem row_footprint (rev : Bool) (Y : State a l) (m : Memory w)
    (hd : (p 0).val = 2^a) (hl : (p 1).val = 2^l)
    (ht : (p 2).val + Fintype.card Y.Base*2^a ≤ (p 4).val)
    (hs : (p 3).val + Fintype.card Y.Base*2^a ≤ (p 4).val)
    (fit : (p 4).val + Fintype.card Y.Base*2^l*2^a ≤ 2^w)
    (hm : ∀ e, (m ((p 2).val + (baseOrder Y e).val)).val < Fintype.card Y.Base * 2^a)
    (j : ℕ) (hj : j < Fintype.card Y.Base * 2^l * 2^a) :
    Reads (fun x ↦ ((p 2).val ≤ x ∧ x < (p 2).val + Fintype.card Y.Base * 2^a) ∨
      ((p 3).val ≤ x ∧ x < (p 3).val + Fintype.card Y.Base * 2^a)) (events p rev m (Fin.ofNat _ j)) ∧
    Writes (fun x ↦ (p 4).val ≤ x ∧ x < (p 4).val + Fintype.card Y.Base * 2^l * 2^a)
      (events p rev m (Fin.ofNat _ j)) := by
  let i := Fin.ofNat (2^w) j
  let e := (actualOrder Y).symm ⟨j,hj⟩
  let b := (e.1.1,e.2)
  have hi : i.val = j := Nat.mod_eq_of_lt (by omega)
  have he : (actualOrder Y e).val = j := congrArg Fin.val ((actualOrder Y).apply_symm_apply ⟨j,hj⟩)
  have room := (p 4).isLt
  have hb : (base p i).val = (baseOrder Y b).val :=
    (unpack_port p Y hd hl (by omega) e i (hi.trans he.symm)).1
  have b_lt := (baseOrder Y b).isLt
  have atMate : (p 2 + base p i).val = (p 2).val + (baseOrder Y b).val := by
    rw [Fin.val_add,hb,Nat.mod_eq_of_lt (by omega)]
  have src_lt : (if rev then mate p m i else base p i).val < Fintype.card Y.Base * 2^a := by
    cases rev
    · simpa only [Bool.false_eq_true,ite_false, if_false,hb] using b_lt
    · simpa only [ite_true, if_true,mate,atMate] using hm b
  have atShift : (shiftAddr p rev m i).val =
      (p 3).val + (if rev then mate p m i else base p i).val := by
    rw [shiftAddr,Fin.val_add,Nat.mod_eq_of_lt (by omega)]
  constructor <;> intro addr val mem
  · change Event.read addr val ∈ events p rev m i at mem
    simp [events] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · left; rw [atMate]; omega
    · right; rw [atShift]; omega
  · change Event.write addr val ∈ events p rev m i at mem
    simp [events] at mem
    rw [mem.1,Fin.val_add,hi,Nat.mod_eq_of_lt (by omega)]
    omega

end CompressorRecords.SlotIncidencePass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotScanFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External events of a dense native slot scan

Each successful call advances the cursor by one. A memory invariant can
retain initialized input columns while the scan fills its output.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotEventBounds

open BurstRAM SourceTransport

variable {w : ℕ}

/-- Lift the address bounds of one empty-tape call to the entire ordinal scan. -/
theorem scan {Q : Type*} (P : Program w Q) (fuel n : ℕ)
    (events : Memory w → Word w → List (Event w)) (I : Memory w → Prop) (read write : ℕ → Prop)
    (native : ∀ m i, execute P fuel (P.start i) m [] = some ⟨events m i,some (i+1)⟩)
    (step : ∀ j < n, ∀ m, I m → let es := events m (Fin.ofNat (2^w) j)
      Reads read es ∧ Writes write es ∧ I (after m es))
    (m : Memory w) (rs : List (Report w)) (init : I m)
    (run : runSegment P fuel (some 0) m (List.replicate n []) = some rs) :
    Reads read (eventLog rs) ∧ Writes write (eventLog rs) := by
  apply OrdinalRun.footprint P fuel (Fin.ofNat (2^w)) n (fun _ ↦ I) read write _ 0 _ m rs (by simp) init run
  intro j hj m hm bits rep executed
  let i := Fin.ofNat (2^w) j
  have equal := (execute_prefix_unique (native m i)
    (show execute P fuel (P.start i) m ([]++bits) = some rep from executed)).2
  subst rep
  obtain ⟨rd,wr,inv⟩ := step j hj m hm
  refine ⟨congrArg some ?_,inv,rd,wr⟩
  apply Fin.ext; simp [i,Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod]

end CompressorRecords.SlotEventBounds

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotMateFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses of the three mate-table passes

The first pass inverts the base permutation. The other two expand that
matching to all lanes, once in each direction. On the reverse pass the
inverse table determines the index of the displacement read. Its entries
remain bounded by the base-port count after the forward expansion.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport
open Compression IncidenceDirectory SlotLevel SlotFillFootprint

variable {a l w : ℕ}

/-- The lifted incidence pass reads the selected base-mate and displacement
columns. It writes one cell in its output column per actual port. -/
theorem actual_scan_footprint (p : Fin 5 → Word w) (reverse : Bool) (Y : State a l)
    (m : Memory w) (rs : List (Report w))
    (hd : (p 0).val = 2^a) (hl : (p 1).val = 2^l)
    (ht : (p 2).val + Fintype.card Y.Base * 2^a ≤ (p 4).val)
    (hs : (p 3).val + Fintype.card Y.Base * 2^a ≤ (p 4).val)
    (fit : (p 4).val + Fintype.card Y.Base * 2^l * 2^a ≤ 2^w)
    (bounded : ∀ e, (m ((p 2).val + (baseOrder Y e).val)).val < Fintype.card Y.Base * 2^a)
    (run : runSegment ((template (SlotIncidencePass.visit reverse) 0).instantiate w p).program
      28 (some 0) m (List.replicate (Fintype.card Y.Base * 2^l * 2^a) []) = some rs) :
    Reads (fun x ↦ InColumn (p 2).val (Fintype.card Y.Base * 2^a) x ∨
      InColumn (p 3).val (Fintype.card Y.Base * 2^a) x) (eventLog rs) ∧
    Writes (InColumn (p 4).val (Fintype.card Y.Base * 2^l * 2^a)) (eventLog rs) := by
  let I (mem : Memory w) := ∀ e, (mem ((p 2).val + (baseOrder Y e).val)).val < Fintype.card Y.Base * 2^a
  apply SlotEventBounds.scan _ 28 _ (SlotIncidencePass.events p reverse) I _ _
    (SlotIncidencePass.native p reverse) _ m rs bounded run
  intro j hj mem hmem
  obtain ⟨rd,wr⟩ := SlotIncidencePass.row_footprint p reverse Y mem hd hl ht hs fit hmem j hj
  refine ⟨rd, wr, fun e ↦ ?_⟩
  have he := (baseOrder Y e).isLt
  rw [after_outside mem wr (fun hx ↦ by omega)]
  exact hmem e

/-- The three chronological native scans read within the five mate columns
and write only the inverse-base and two actual columns. The bounds include
the data-dependent displacement reads of the reverse scan. -/
theorem mate_footprint_oai (Y : State a l) (s : Shape) (h : Heads) (m : Memory w) (r : MateReports w)
    (base : BaseForward Y (targetsHead s h) (shiftsHead s h) m)
    (hB : Fintype.card Y.Base * 2^a = baseArcs s)
    (hA : Fintype.card Y.Base * 2^l * 2^a = actualCount s)
    (hd : s.newDegree = 2^a) (hl : s.lanes = 2^l) (hdw : 2^a < 2^w) (hlw : 2^l < 2^w)
    (hfit : finish s h < 2^w) (native : r.Native s h m) :
    Reads (fun x ↦ targetsHead s h ≤ x ∧ x < widthHead s h) (eventLog r.all) ∧
    Writes (fun x ↦ inverseBaseHead s h ≤ x ∧ x < widthHead s h) (eventLog r.all) := by
  let p := inverseBank s h w
  let q := actualBank s h false w
  let t := actualBank s h true w
  have h₀ : targetsHead s h + baseArcs s = shiftsHead s h := rfl
  have h₁ : shiftsHead s h + baseArcs s = inverseBaseHead s h := rfl
  have h₂ : inverseBaseHead s h + baseArcs s = outHead s h := rfl
  have h₃ : outHead s h + actualCount s = inHead s h := rfl
  have h₄ : inHead s h + actualCount s = widthHead s h := rfl
  have h₅ : widthHead s h + actualCount s = finish s h := rfl
  have p0 : (p 0).val = targetsHead s h := Nat.mod_eq_of_lt (by omega : targetsHead s h < 2^w)
  have p1 : (p 1).val = inverseBaseHead s h := Nat.mod_eq_of_lt (by omega : inverseBaseHead s h < 2^w)
  have q0 : (q 0).val = 2^a := (Nat.mod_eq_of_lt (hd ▸ hdw)).trans hd
  have q1 : (q 1).val = 2^l := (Nat.mod_eq_of_lt (hl ▸ hlw)).trans hl
  have q2 : (q 2).val = targetsHead s h := p0
  have q3 : (q 3).val = shiftsHead s h := Nat.mod_eq_of_lt (by omega : shiftsHead s h < 2^w)
  have q4 : (q 4).val = outHead s h := Nat.mod_eq_of_lt (by omega : outHead s h < 2^w)
  have t2 : (t 2).val = inverseBaseHead s h := p1
  have t3 : (t 3).val = shiftsHead s h := q3
  have t4 : (t 4).val = inHead s h := Nat.mod_eq_of_lt (by omega : inHead s h < 2^w)
  let m₁ := after m (eventLog r.baseIn)
  let m₂ := after m₁ (eventLog r.actualOut)
  obtain ⟨rb,ro,ri⟩ := native
  rw [← hB] at rb
  rw [← hA] at ro ri
  have reg : SlotScatter.Regions p (Fintype.card Y.Base*2^a) (Fintype.card Y.Base*2^a) :=
    ⟨by rw [p0,hB]; omega, by rw [p1,hB]; omega, Or.inl (by rw [p0,p1,hB]; omega)⟩
  obtain ⟨readB,writeB⟩ := baseInverse Y reg (p0 ▸ base) rb
  obtain ⟨bs,hbr,_,forward,inv,_⟩ := scatterBaseIn Y m p (shiftsHead s h) reg (p0 ▸ base)
    (Or.inl (by rw [p1,hB]; omega))
  obtain rfl := Option.some.inj (rb.symm.trans hbr)
  have outBound (e) : (m₁ ((q 2).val + (baseOrder Y e).val)).val < Fintype.card Y.Base * 2^a := by
    change (after m (eventLog r.baseIn) ((p 0).val + (baseOrder Y e).val)).val < _
    rw [forward.mate e]
    exact (Nat.mod_le ..).trans_lt (baseOrder Y (Y.slots.base.target e)).isLt
  obtain ⟨readO,writeO⟩ := actual_scan_footprint q false Y m₁ r.actualOut q0 q1
    (by rw [q2,q4,hB]; omega) (by rw [q3,q4,hB]; omega) (by rw [q4,hA]; omega) outBound ro
  have inBound (e) : (m₂ ((t 2).val + (baseOrder Y e).val)).val < Fintype.card Y.Base * 2^a := by
    have he : (baseOrder Y e).val < baseArcs s := (baseOrder Y e).isLt.trans_le hB.le
    have away : ¬ InColumn (q 4).val (Fintype.card Y.Base * 2^l * 2^a) ((p 1).val + (baseOrder Y e).val) := by
      rw [InColumn,q4,p1]; omega
    change (after m₁ (eventLog r.actualOut) ((p 1).val + (baseOrder Y e).val)).val < _
    rw [after_outside m₁ writeO away, show m₁ ((p 1).val + (baseOrder Y e).val) = _ from inv e]
    exact (Nat.mod_le ..).trans_lt (baseOrder Y (Y.slots.base.target.symm e)).isLt
  obtain ⟨readI,writeI⟩ := actual_scan_footprint t true Y m₂ r.actualIn q0 q1
    (by rw [t2,t4,hB]; omega) (by rw [t3,t4,hB]; omega) (by rw [t4,hA]; omega) inBound ri
  constructor <;> intro addr val member <;>
    simp only [MateReports.all,eventLog,List.flatMap_append,List.mem_append] at member
  · rcases member with (hb | ho) | hi
    · have hr := readB addr val hb
      rw [InColumn,p0,hB] at hr
      omega
    · have hr := readO addr val ho
      simp only [InColumn,q2,q3,hB] at hr
      omega
    · have hr := readI addr val hi
      simp only [InColumn,t2,t3,hB] at hr
      omega
  · rcases member with (hb | ho) | hi
    · have hw := writeB addr val hb
      rw [InColumn,p1,hB] at hw
      omega
    · have hw := writeO addr val ho
      rw [InColumn,q4,hA] at hw
      omega
    · have hw := writeI addr val hi
      rw [InColumn,t4,hA] at hw
      omega

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.mate_footprint_oai := @OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.mate_footprint_oai
