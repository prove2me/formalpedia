-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe.walk_unique
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:32:03.818886+00:00
-- url     : https://prove2.me/submissions/9a0e0853-dfe2-4d25-9164-a9623b0f67a2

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
import Definitions.hex_a1.hex_c9.Def_OAIQ684E016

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
-- module Solutions.OAIQ684.VPVNP_CompressorSliceAdjacencyNative
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledSliceRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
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
open ShrinkSliceSweep

variable {w : ℕ}

open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (execute_reads)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (execute_stores)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (wordStores)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SliceRAM.IndexedPair (reads)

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

end CompressorRecords.ScheduledRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceObservableFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

end CompressorRecords.SourceTransport

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABTraceReplay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Replay of an admitted AB trace with another clock and header snapshot

The flattened parameters depend only on the eight planner head values.
Thus the accepted deterministic trace is unique even when the graph
builder and the online packet maker use different source clocks or
equivalent saved header memories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM PhaseRecipe BlockPlanner
open scoped Fin.CommRing

variable {w m n rows first : ℕ} {t p : Fin 5 → Word w}
variable {pub : Fin 5 → Word w} {state : Word w} {ref mem : Memory w} (I : Inputs)
local notation "eqWord" => fun e : Expr => Expr.eval pub state ref e = Expr.eval pub state mem e

private theorem args_eq {k : ℕ} (par : Fin k → Affine) (cursor : ℕ)
    (parEq : ∀ j, eqWord (par j).1 ∧ eqWord (par j).2) (j : Fin (FlatRows.Params k)) :
    eqWord (arguments par cursor j) := by
  let a := finProdFinEquiv.symm j
  have all (i : Fin (k+1)) : let e := Fin.snoc (α := fun _ => Affine) par (constant cursor) i
      eqWord e.1 ∧ eqWord e.2 := by
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact ⟨rfl,rfl⟩
    | cast j => simpa only [Fin.snoc_castSucc] using parEq j
  let e := Fin.snoc (α := fun _ => Affine) par (constant cursor) a.1
  change eqWord (![e.1,e.2,.lit 0] a.2)
  have pair := all a.1
  generalize a.2 = c
  fin_cases c <;> first | exact pair.1 | exact pair.2 | rfl

theorem params_eq (d : Describes I pub state ref t p rows first) (e : Describes I pub state mem t p rows first)
    (j : Stage m n) (i : Fin (stage I j).worker.params) : eqWord ((stage I j).params i) := by
  have bank (off : ℕ) : eqWord (bankField I m n off).1 ∧ eqWord (bankField I m n off).2 :=
    ⟨congrArg (·+(off : Word w)) (d.start.trans e.start.symm),rfl⟩
  cases j with
  | clear k => exact args_eq (clearParams I m n) k.val (fun _ => bank 0) i
  | pair k =>
    apply args_eq (pairParams I m n) k.val _ i
    intro u; fin_cases u
    exacts [⟨rfl,rfl⟩,⟨d.oldStarts.trans e.oldStarts.symm,d.oldStride.trans e.oldStride.symm⟩,
      ⟨d.oldWidths.trans e.oldWidths.symm,d.oldStride.trans e.oldStride.symm⟩,
      ⟨d.newStarts.trans e.newStarts.symm,d.newStride.trans e.newStride.symm⟩,
      ⟨d.newWidths.trans e.newWidths.symm,d.newStride.trans e.newStride.symm⟩,bank (m+n)]
  | refs k =>
    apply args_eq (refParams I m n) k.val _ i
    intro u; fin_cases u
    exacts [⟨rfl,rfl⟩,⟨rfl,rfl⟩,bank (m+n),bank 0,bank (m+n+3*(m*n)),bank m,bank (m+n+4*(m*n))]

open _root_.OAI.Computability.VPVNP.CompressorRecords.ScheduledRates (useFixedFuel)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ScheduledRates (abTotal)

private theorem short_walk (d : Describes I pub state ref t p rows first) (e : Describes I pub state mem t p rows first)
    {js : List (Stage m n)} {s : Memory w} {rs : List (Report w)} {cap : ℕ}
    (walk : SourceWalk (Source I pub state ref rows cap) js s rs) : SourceWalk
      (fun j cur xs => Source I pub state mem rows (ScheduledRates.abFuel j) j cur xs) js s rs := by
  induction walk with
  | done => exact .done _
  | @next j _ cur xs _ h _ ih =>
    let P := stage I j
    change runSegment (P.worker.table.instantiate w (fun k => (P.params k).eval pub state ref)).program cap
      (some 0) cur (List.replicate rows []) = some xs at h
    rw [show (fun k => (P.params k).eval pub state ref) = (fun k => (P.params k).eval pub state mem) from
      funext (params_eq I d e j)] at h
    exact .next (useFixedFuel _ (abTotal I j _) h) ih

/-- Accepted native AB schedules with the same installed heads give the
same report list and memory endpoint, independently of the source cap. -/
theorem walk_unique_oai (d : Describes I pub state ref t p rows first) (e : Describes I pub state mem t p rows first)
    {js : List (Stage m n)} {s : Memory w} {xs ys : List (Report w)} {c₁ c₂ : ℕ}
    (a : SourceWalk (Source I pub state ref rows c₁) js s xs)
    (b : SourceWalk (Source I pub state mem rows c₂) js s ys) : xs = ys :=
  SourceTransport.walk_deterministic (fun _ _ _ _ h g => Option.some.inj (h.symm.trans g))
    (short_walk I d e a) (short_walk I e e b)

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe.walk_unique_oai := @OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe.walk_unique_oai
