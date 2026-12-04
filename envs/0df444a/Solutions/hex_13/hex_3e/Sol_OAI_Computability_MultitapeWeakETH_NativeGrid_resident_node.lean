-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.NativeGrid.resident_node
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:37:57.973004+00:00
-- url     : https://prove2.me/submissions/7b65c418-88b4-418e-a5e2-8dc664221c32

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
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
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Complex.Basic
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
import Mathlib.Data.Finset.Dedup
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
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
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
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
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
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Definitions.hex_81.hex_88.Def_OAIQ684E012
import Definitions.hex_43.hex_b9.Def_OAIQ684E014

section
-- module Solutions.OAIQ684.VPVNP_PairTypedVertexJobs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Half-wire packets in the selected vertex traversal

At a visit the input packet names the current row and contains its actual
outgoing and incoming half-wire bits. Its children receive the old halves
chosen by this occurrence, in placement-fiber order. Running the resulting
jobs in preorder consumes the root and preserves every pending suffix.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel Compression NodeArguments
open scoped Fin.CommRing

variable {L : Type}

variable {A : Type*} [CommRing A] [Fintype L] {κ : L → A} {N Y : Network}

/-- For a state-indexed term parser this is the private arena's outgoing-then-
incoming bit layout, with each incoming width taken at its matched source. -/
theorem TermParsers.childPackets_state {d g : ℕ} (X : State d g) {t : Term A X.network}
    (r : TermParsers κ t) (hp : r.payload = statePayload X)
    (ho : ∀ u, r.order.outgoing u = outgoingOrder X u)
    (hi : ∀ u, r.order.incoming u = incomingOrder X u)
    (previous : X.network.Site → ℕ) (v : t.output.Site) (a : Placed t.place X.network.Half v) :
    r.childPackets previous v a = List.ofFn fun j =>
      let u := (r.order.children v).entries j
      ⟨previous u.val, packed X u.val (a u.val u.prop)⟩ := by
  unfold childPackets
  congr 1
  funext j
  simp only [halfBits, hp, ho, hi, packed_eq_encode]

open _root_.OAI.Computability.VPVNP.PairSimulation.NodeArguments (fiber_encode)

theorem TermParsers.nodeBits_eq_childPackets {t : Term A N} (r : TermParsers κ t)
    (previous : N.Site → ℕ) (v : t.output.Site) (a : Placed t.place N.Half v)
    (z : t.output.Half v) (x : (r.witness v a z).Choice) :
    r.nodeBits v a z x =
      (r.childPackets previous v a).flatMap Packet.bits ++ (r.read v a z).encode x := by
  rw [TermParsers.nodeBits, fiber_encode]
  simp [childPackets, halfBits, List.flatMap_def, Function.comp_def]

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_VisitedTape
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Passive absolute-coordinate instrumentation for the primitive machine.
The interval on every tape includes its initial input cells and every visited
head coordinate. The instrumentation never changes a primitive transition. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

open OAI.Algorithms.SubexponentialSAT.Computation
open scoped BigOperators

@[simp] theorem LocatedCfg.monitor_config {machine : PrimitiveMachine}
    (c : LocatedCfg machine) (config : machine.Cfg) :
    (c.monitor config).config = config := by
  cases hs : c.config.state with
  | inl answer => simp [LocatedCfg.monitor, hs]
  | inr q =>
      cases ht : machine.transition q (c.config.tapes (machine.scan q)).head with
      | inl answer => simp [LocatedCfg.monitor, hs, ht]
      | inr result =>
          obtain ⟨next, action⟩ := result
          simp [LocatedCfg.monitor, hs, ht]


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryVisit
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A tape visitor for the three chronological witness roles -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code WitnessWalk CNFNetwork.SwitchFactor
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)

theorem childJobs_ordered {I : Type} (level : Tally) (ids : I → Tally) (packets : I → Bits.Word) (xs : List I) :
    childJobs (level,xs.map ids,xs.map packets) = xs.map (fun i => ((level,ids i),packets i)) := by
  unfold childJobs
  rw [fair,List.map_map]
  rfl

theorem passVisit_iff (children : HistorySite × Bits.Word → Option ChildResult) (kernel : Kernel)
    (q : NodeQuery) (jobs : List Job) (tail : Bits.Word) (labels : List Tally) :
    passVisit children kernel q = some ((jobs,tail),labels) ↔
      ∃ ids bank rest, children (q.1.1,q.2) = some ((ids,bank),rest) ∧
        kernel ((q.1.1,bank,q.1.2),rest) = some (labels,tail) ∧
        jobs = childJobs (q.1.1.1.2,ids,bank.2) := by
  simp only [passVisit,atNode,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,Prod.exists]
  grind

end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryVisitCases
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact source and successor cases of the chronological tape visitor -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code WitnessWalk CNFNetwork.SwitchFactor VPVNP CompressorRecords

open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (leaf)

variable {stages : ℕ} (K : ℕ) (children : HistorySite × Bits.Word → Option ChildResult)
  (shrinking : Fin stages → Kernel) (refresh : RefreshQuery → Option (List Tally))
  (q : LeafSyntax.Query) (log : WriteBytes)

theorem visitor_succ (i j : ℕ) (packet bits tail : Bits.Word) (jobs : List Job) (labels : List Tally) :
    let point : HistorySite := (((q.1,log),tally i),tally j)
    visitor K children shrinking refresh (((q,log),((tally (i+1),tally j),packet)),bits) = some ((jobs,tail),labels) ↔
      ∃ ids bank rest, children (point,bits) = some ((ids,bank),rest) ∧
        dispatch shrinking (refreshKernel refresh) (tally i,((point,bank,packet),rest)) = some (labels,tail) ∧
        jobs = childJobs (tally i,ids,bank.2) := by
  intro point
  exact passVisit_iff children (fun x => dispatch shrinking (refreshKernel refresh) (x.1.1.1.2,x)) ((point,packet),bits) jobs tail labels

end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryVisitChildren
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Child jobs and private prefixes in the selected term parser's order -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM Compression CompressorRecords NetworkKernel PairSimulation
open LocalHistory NodeArguments TraversalRows TreeDecode WitnessWalk
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
    {f : B.Entry → R} {hf : B.IsSolution f}

local notation "rdr(" V ")" => originReader B f hf (SelectedLevel.origin V) (SelectedLevel.term V)

private theorem selected_order (V : SelectedLevel B f hf) :
    (∀ u, (rdr(V)).order.children u = (siteOrder V.input).restrict
      (fun p => u = (V.pass.step.term V.term).place p)) ∧
    (∀ u, (rdr(V)).order.outgoing u = outgoingOrder V.input u) ∧
    (∀ u, (rdr(V)).order.incoming u = incomingOrder V.input u) ∧
    (rdr(V)).payload = statePayload V.input := by
  rcases V with ⟨a,g,b,n,X,pass,origin,term,tape⟩
  cases origin with
  | shrink i h X => subst g; exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  | refresh X => exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,rfl⟩

variable (V : SelectedLevel B f hf) (j : Fin (levelLayer B f hf V).count) (w level : ℕ)
local notation "v" => outputSite V j
local notation "o" => childOrder V j
local notation "t" => V.pass.step.term V.term


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 6000 in
theorem visit_child_jobs (old : Placed (V.pass.step.term V.term).place V.input.network.Half (outputSite V j)) :
    let ids := ((levelLayer B f hf V).ids j).map tally
    let bank := NamedPackets.placedBank V.input _ (v) (o) old w
    childJobs (tally level,ids,bank.2) =
      WitnessWalk.children (rdr(V)) (inputJob V.input level) (v) old := by
  intro ids bank
  have order := (selected_order V).1 (v)
  let ordered (os : Order ((t).Preimage (v))) :=
    List.ofFn fun i => let u := os.entries i; inputJob V.input level u.val (old u.val u.prop)
  apply Eq.trans _ (congrArg ordered order.symm)
  let name (i : Fin (o).length) := tally ((siteOrder V.input).entries.symm ((o).entries i).val).val
  let packet (i : Fin (o).length) := packed V.input ((o).entries i).val (old _ ((o).entries i).prop)
  have num : ids = (List.finRange (o).length).map name := by
    change (List.ofFn (fun i => ((siteOrder V.input).entries.symm ((o).entries i).val).val)).map tally = _
    rw [List.map_ofFn,List.ofFn_eq_map]; rfl
  have bs : bank.2 = (List.finRange (o).length).map packet := List.ofFn_eq_map ..
  rw [num,bs,childJobs_ordered]
  exact List.ofFn_eq_map.symm

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 6000 in
theorem visit_node_bits (old : Placed (V.pass.step.term V.term).place V.input.network.Half (outputSite V j)) (new : (t).output.Half (v)) (x : ((rdr(V)).witness (v) old new).Choice) :
    let bank := NamedPackets.placedBank V.input _ (v) (o) old w
    (rdr(V)).nodeBits (v) old new x = bank.2.flatten ++ ((rdr(V)).read (v) old new).encode x := by
  intro bank
  obtain ⟨order,out,inc,payload⟩ := selected_order V
  apply (TermParsers.nodeBits_eq_childPackets (rdr(V)) (fun _ => 0) (v) old new x).trans
  apply congrArg (· ++ _)
  rw [TermParsers.childPackets_state V.input (rdr(V)) payload out inc,order (v),List.flatMap_def,List.map_ofFn]
  rfl

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryVisitExact
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete local visitor on a retained chronological row -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM Compression CompressorRecords NetworkKernel PairSimulation LocalHistory
open NodeArguments TraversalRows TreeDecode WitnessWalk
open scoped Classical Fin.CommRing
noncomputable section

private theorem joinChoices {A : Type} {X : A → Type}
    (ids : List Tally) (bank : A → NamedPackets.Bank) (stage : Tally) (code : ∀ a, X a → Bits.Word)
    (tags : ∀ a, X a → List Tally) (js : A → List Job) (word : ∀ a, X a → Bits.Word)
    (read : Bits.Word → Option ChildResult) (kernel : NamedPackets.Bank → Bits.Word → Option (List Tally × Bits.Word))
    (go : Bits.Word → Option Answer)
    (call : ∀ bits jobs tail labels, go bits = some ((jobs,tail),labels) ↔ ∃ nums mem rest,
      read bits = some ((nums,mem),rest) ∧ kernel mem rest = some (labels,tail) ∧ jobs = childJobs (stage,nums,mem.2))
    (parse : ∀ bits nums mem rest, read bits = some ((nums,mem),rest) ↔ ∃ a,
      nums = ids ∧ mem = bank a ∧ bits = mem.2.flatten ++ rest)
    (check : ∀ a bits labels tail, kernel (bank a) bits = some (labels,tail) ↔ ∃ x,
      bits = code a x ++ tail ∧ labels = tags a x)
    (jobsEq : ∀ a, childJobs (stage,ids,(bank a).2) = js a)
    (bitsEq : ∀ a x, word a x = (bank a).2.flatten ++ code a x) :
    ∀ bits jobs tail labels, go bits = some ((jobs,tail),labels) ↔ ∃ a x,
      jobs = js a ∧ bits = word a x ++ tail ∧ labels = tags a x := by
  intro bits jobs tail labels
  rw [call]
  constructor
  · rintro ⟨nums,mem,rest,found,hit,rfl⟩
    obtain ⟨a,rfl,rfl,rfl⟩ := (parse _ _ _ _).mp found
    obtain ⟨x,rfl,rfl⟩ := (check _ _ _ _).mp hit
    exact ⟨a,x,jobsEq a,by rw [bitsEq,List.append_assoc],rfl⟩
  · rintro ⟨a,x,rfl,rfl,rfl⟩
    rw [bitsEq,List.append_assoc]
    exact ⟨_,_,_,(parse _ _ _ _).mpr ⟨a,rfl,rfl,rfl⟩,(check _ _ _ _).mpr ⟨x,rfl,rfl⟩,(jobsEq a).symm⟩

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
    {hist : ℕ} (order : B.Entry ≃ Fin hist) {f : B.Entry → R} {hf : B.IsSolution f}

variable (H : ResidentHistory B f hf) (K : ℕ)
    (children : HistorySite × Bits.Word → Option ChildResult) (sh : Fin S.steps → Kernel)
    (refresh : RefreshQuery → Option (List Tally)) (q : LeafSyntax.Query)

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels

set_option maxHeartbeats 1600000 in
theorem resident_node_oai (hq : q.1 = H.volume) (hc : H.Children children) (j : Fin H.passes.length)
    (hk : LevelKernelSpec order f hf H.passes[j.val] (gridWidth B H.volume) (H.point j.val)
      (fun x => dispatch sh (refreshKernel refresh) (tally j.val,x))) :
    let V := H.passes[j.val]
    NodeSpec order (visitor K children sh refresh) (q,writes H.log) (originReader B f hf V.origin V.term)
      (inputJob V.input j.val) (outputJob V j.val) := by
  intro V u
  obtain ⟨id,rfl⟩ := (outputOrder V).entries.surjective u
  intro b
  let r := originReader B f hf V.origin V.term
  let site := outputSite V id
  let w := gridWidth B H.volume
  let bank a := NamedPackets.placedBank V.input _ site (childOrder V id) a w
  let packet := pullBits (V.pass.output_eq V.term) (packed (V.pass.next V.term)) site b
  let point := H.point j.val id.val
  have num : ((outputOrder V).entries.symm site).val = id.val :=
    congrArg Fin.val ((outputOrder V).entries.symm_apply_apply id)
  let kernel (mem : NamedPackets.Bank) (bits : Bits.Word) := dispatch sh (refreshKernel refresh)
    (tally j.val,((point,mem,packet),bits))
  have exactKernel a : KernelSpec order (r.read site a b).encode (r.witness site a b).exponents (kernel (bank a)) := by
    have ok := hk site a b
    dsimp only at ok
    change KernelSpec _ _ _ (fun bits => dispatch _ _ (tally j.val,((H.point j.val _,bank a,packet),bits))) at ok
    rw [num] at ok
    exact ok
  choose names counts checks using exactKernel
  refine ⟨names,counts,?_⟩
  apply joinChoices _ bank (tally j.val) (fun a => (r.read site a b).encode)
    (fun a x => (names a x).map (tally ∘ Fin.val)) _ _ (fun bs => children (point,bs)) kernel
  · intro bits jobs tail labels
    change visitor _ _ _ _ (((q,writes H.log),((tally (j.val+1),tally _),packet)),bits) = _ ↔ _
    rw [Equiv.symm_apply_apply]
    have h := visitor_succ K children sh refresh q (writes H.log) j.val id.val packet bits tail jobs labels
    simpa only [point,ResidentHistory.point,hq,kernel] using h
  · exact hc j id
  · exact checks
  · exact visit_child_jobs V id w j.val
  · exact fun a x => visit_node_bits V id w a b x

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.NativeGrid.resident_node_oai := @OAI.Computability.MultitapeWeakETH.NativeGrid.resident_node_oai
