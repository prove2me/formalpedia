-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_enumeration
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:50:32.48187+00:00
-- url     : https://prove2.me/submissions/89e749a2-4b99-4634-b2fa-175d46d46332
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
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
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
import Definitions.hex_e2.hex_fa.Def_OAIQ684E037
import Definitions.hex_4c.hex_98.Def_OAIQ684E020
import Theorems.hex_27.hex_8c.Thm_OAI_Computability_MultitapeWeakETH_DyadicBudget_enumeration_bits
import Theorems.hex_0b.hex_72.Thm_OAI_Computability_MultitapeWeakETH_NativeGrid_descriptor_replay
import Theorems.hex_81.hex_d2.Thm_OAI_Computability_MultitapeWeakETH_NativeGrid_shared_program
import Theorems.hex_12.hex_b7.Thm_OAI_Computability_MultitapeWeakETH_NativeGrid_terminal_size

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
-- module Solutions.OAIQ684.VPVNP_CompressorLevelOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Order of the selected compressor levels

The native calendar repeats a fixed list of pass types. Choices alter the
data of the next level but preserve the scheduled order. The first indices
in a block enumerate shrinking transitions in increasing order, and the
last index is its refresh.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open Compression PairSimulation.LocalHistory
open _root_.OAI.Computability.VPVNP.CompressorRecords (bindOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (idOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (passOriginsOfPass)
open _root_.OAI.Computability.VPVNP.CompressorRecords (shrinkOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (refreshOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (prefixOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (blockOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (repeatOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.seq)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.reindex)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

private theorem order_bind {a g b n b' n' : ℕ} {X : State a g} (E : StateExecution R b n X)
    (next : (z : E.Choices) → StateExecution R b' n' (E.finalState z)) (o : PassOrigins B f hf E)
    (after : ∀ z, PassOrigins B f hf (next z)) {js ks : List ℕ}
    (h : OrderMatches E o js) (h' : ∀ z, OrderMatches (next z) (after z) ks) :
    OrderMatches (E.bind next) (bindOrigins B f hf E next o after) (js++ks) := by
  induction E generalizing js with
  | done => change js = [] at h; subst js; exact h' ()
  | more p tail ih =>
    obtain ⟨t,rfl,ht⟩ := h
    exact ⟨t++ks,rfl,fun i ↦ ih i _ (o.2 i) _ (ht i) (fun z ↦ h' ⟨i,z⟩)⟩

variable {a b l d : ℕ} {μ : ℝ}

private theorem order_id (a : ℕ) : ProcedureOrder (idOrigins B f hf a) [] := by
  intro g n h X
  have hn := h.trans (Nat.zero_add g)
  subst g; rfl

private theorem order_seq {c l' d' : ℕ} {ν : ℝ} {P : Procedure R a b l d μ} {Q : Procedure R b c l' d' ν}
    {o : ProcedureOrigins B f hf P} {p : ProcedureOrigins B f hf Q} {js ks : List ℕ}
    (ho : ProcedureOrder o js) (hp : ProcedureOrder p ks) : ProcedureOrder (ProcedureOrigins.seq B f hf o p) (js++ks) :=
  fun g n h X ↦
    let E := P.run (l'+g) n (h.trans (Nat.add_assoc l l' g)) X
    order_bind E _ _ _ (ho _ _ _ X) (fun z ↦ hp _ _ _ (E.finalState z))

private theorem order_reindex {a' b' l' d' : ℕ} {ν : ℝ} {P : Procedure R a b l d μ}
    {o : ProcedureOrigins B f hf P} {js : List ℕ} (ho : ProcedureOrder o js)
    {ha : a=a'} {hb : b=b'} {hl : l=l'} {hd : d=d'} {hμ : μ=ν} :
    ProcedureOrder (ProcedureOrigins.reindex B f hf o (ha := ha) (hb := hb) (hl := hl) (hd := hd) (hμ := hμ)) js := by
  subst a' b' l' d' ν; exact ho

variable (B f hf)

private theorem order_shrink (i : Fin S.steps) : ProcedureOrder (shrinkOrigins B f hf i) [i.val] := by
  intro g n h X; subst n
  exact ⟨[],rfl,fun _ ↦ rfl⟩

private theorem order_refresh : ProcedureOrder (refreshOrigins B f hf) [S.steps] := by
  intro g n h X; subst n
  exact ⟨[],rfl,fun _ ↦ rfl⟩

private theorem order_prefix (j : ℕ) (hj : j ≤ S.steps) :
    ProcedureOrder (prefixOrigins B f hf j hj) (List.range j) := by
  induction j with
  | zero => rw [prefixOrigins]; exact order_reindex (order_id _)
  | succ j ih =>
    rw [prefixOrigins,List.range_succ]
    exact order_reindex (order_seq (ih _) (order_reindex (order_shrink B f hf ⟨j,hj⟩)))

private theorem order_block : ProcedureOrder (blockOrigins B f hf) (List.range (S.steps+1)) := by
  rw [List.range_succ]
  exact order_reindex (order_seq (order_reindex (order_prefix B f hf S.steps le_rfl)) (order_refresh B f hf))

private theorem order_repeat (g T n : ℕ) (h : n=T*S.laneBits+g) (X : State (S.degreeExponent 0) n) :
    OrderMatches _ (repeatOrigins B f hf g T n h X) (List.replicate T (List.range (S.steps+1))).flatten := by
  induction T generalizing n with
  | zero => exact order_id _ _ _ _ _
  | succ t ih =>
    let E := (B.procedure f hf).run (t*S.laneBits+g) n (by rw [h,Nat.succ_mul]; omega) X
    exact order_bind E _ _ _ (order_block B f hf _ _ _ X) (fun z ↦ ih _ rfl (E.finalState z))

private theorem collect_ordinals {a g b n : ℕ} {X : State a g} (E : StateExecution R b n X)
    (W : E.MapWitnesses f) (r : ExecutionReaders E W) (o : PassOrigins B f hf E) {js : List ℕ}
    (ho : OrderMatches E o js) (z : E.Choices) :
    (collectLevels B f hf E W r o z).map (fun v ↦ v.origin.ordinal) = js := by
  induction E generalizing js with
  | done => exact ho.symm
  | more p tail ih =>
    obtain ⟨t,rfl,ht⟩ := ho
    exact congrArg (o.1.ordinal :: ·) (ih z.1 (W.2 z.1) (r.2 z.1) (o.2 z.1) (ht z.1) z.2)

/-- On every branch, the exact chronological kernel sequence is the fixed
calendar block repeated the prescribed number of times. -/
theorem executeLevels_order {n : ℕ} (T : ℕ) (h : T*S.laneBits ≤ n) (X : State (S.degreeExponent 0) n)
    (z : (B.execute f hf T h X).Choices) :
    (executeLevels B f hf T h X z).map (fun v ↦ v.origin.ordinal) =
      (List.replicate T (List.range (S.steps+1))).flatten :=
  collect_ordinals B f hf _ _ _ _ (order_repeat B f hf _ T n (Nat.add_sub_of_le h).symm X) z

end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairVertexLevelSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The level locator on the selected compression branch

Each block has one shrinking pass at each index, followed by its refresh.
The locator returns the ordinal of the pass producing the popped row. Its
remainder within the block selects the degree of the actual kernel reader.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.VertexLevel

open BurstRAM BurstRAM.PrivateRAM CompressorRecords Compression LocalHistory CursorNetwork
open TraversalRoles TraversalRows NodeArguments.ChildScan
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)
variable {lanes : ℕ} (T : ℕ) (hT : T * S.laneBits ≤ lanes) (X : State (S.degreeExponent 0) lanes)
variable (z : (B.execute f hf T hT X).Choices)
local notation "passes" => executeLevels B f hf T hT X z

/-- Every block contributes exactly its shrinking passes and one refresh. -/
theorem selected_pass_count : (passes).length = T * (S.steps + 1) := by
  simpa [List.length_flatten] using congrArg List.length (executeLevels_order B f hf T hT X z)

end PairSimulation.VertexLevel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CallExecution
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Equality of bounded physical calls and the native RAM interpreter -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM NativeGrid
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (advance)
noncomputable section

variable {p r k w : ℕ}

theorem memory_storeEvents (base : Memory w) (log : Stores w) (es : List (Event w)) :
    memory base (storeEvents log es) = after (memory base log) es := by
  induction es generalizing log with
  | nil => rfl
  | cons e es ih => cases e <;> apply ih

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationScanTrace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native final-arc calls inside the compressed occurrence count

A trace retains the selector bit strings by level, the chronological native
calls that write the shared final arcs, and one private expansion string
per final site. The final shared assignment is decoded from the very same
native calls used in the trace. Distinct traces remain distinguishable
even when all their parameter exponents agree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel Compression CompressorRecords BurstRAM BurstRAM.PrivateRAM
open scoped Classical

variable {A : Type*} [CommRing A] {L : Type} [Fintype L] {κ : L → A}

section State

variable {a g w p r k : ℕ}
  (X : State a g)
  (M : Machine w p r k)
  (pc : Fin 10 → Fin p)
  (reg : Fin 2 ↪ Fin r)
  (base : Fin k)
  (done : Fin p)
  (he : M.entry = pc 0)
  (low : ℕ)
  (m : Memory w)
  (extra : ℕ)

private theorem scanWidth_sum : ∑ i, scanWidth X i = X.totalWidth := by
  let e : X.network.Edge ≃ (X.Base × Fin (2 ^ a)) × BitWord g := ⟨
    fun x => ((x.1.1,x.2),x.1.2), fun y => ((y.1.1,y.2),y.1.2), fun _ => rfl, fun _ => rfl⟩
  exact Fintype.sum_equiv ((edgeOrder X).entries.trans e) _ _ fun _ => rfl

end State

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FrameDecoding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Soundness and zero-padding checks for the physical history reader -/

namespace OAI.Computability.MultitapeWeakETH.FrameProgram

open IntegerMultiplication.Code Algorithms.SubexponentialSAT Encoding
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (State)
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (base)
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (step)
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (walk)

private theorem zeros_iff (bits : Word) : zeros bits = true ↔ bits = List.replicate bits.length false := by
  induction bits with
  | nil => simp [zeros]
  | cons b bs ih => cases b <;> simp_all [zeros,List.replicate_succ]

end OAI.Computability.MultitapeWeakETH.FrameProgram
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

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_DescriptorReplay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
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

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SearchWidth
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the exact real-power cutoff by integer comparisons -/

namespace OAI.Computability.MultitapeWeakETH.DyadicBudget

open IntegerMultiplication Code Strip Staff Carry

private theorem count_prefix (N m : ℕ) :
    ((List.ofFn (fun i : Fin N => decide (i.val < m))).filter id).length = min N m := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.filter_append,List.length_append]
    change ((List.ofFn (fun i : Fin n => decide (i.val < m))).filter id).length +
      ([decide (n < m)].filter id).length = _
    rw [ih]
    by_cases h : n < m <;> simp [h] <;> omega

private theorem test_iff (d N j : ℕ) (hd : 1<d) :
    (j+1)^d ≤ N^(d-1) ↔ j < ⌊(N:ℝ)^(1-1/(d:ℝ))⌋₊ := by
  have pos : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
  have exp : 1-1/(d:ℝ) = ((d-1:ℕ):ℝ)*(d:ℝ)⁻¹ := by
    rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
    field_simp
  rw [Nat.lt_iff_add_one_le,Nat.le_floor_iff (by positivity),exp,Real.rpow_mul (by positivity),
    Real.rpow_natCast,Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) pos,Real.rpow_natCast]
  norm_cast

/-- The polynomial tape calculation produces the precise natural floor in
the outer history, shared assignment and local search bounds. -/
theorem searchWidth_eq (d N : ℕ) (hd : 1<d) :
    searchWidth d (tally N) = tally ⌊(N:ℝ)^(1-1/(d:ℝ))⌋₊ := by
  let m := ⌊(N:ℝ)^(1-1/(d:ℝ))⌋₊
  have le : m ≤ N := by
    by_cases hN : N=0
    · subst N
      have pos : (0:ℝ) < 1-1/(d:ℝ) := by
        have h : (1:ℝ)<d := by exact_mod_cast hd
        have := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) h
        linarith
      simp only [m,Nat.cast_zero]
      rw [Real.zero_rpow pos.ne',Nat.floor_zero]
    · exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)
        (sub_le_self _ (by positivity)))
  rw [← recover_tally (searchWidth d (tally N))]
  simp only [searchWidth,ruler_length,Iter.lined,List.map_ofFn,Function.comp_def,test,tally_length,
    test_iff d N _ hd,count_prefix]
  exact congrArg tally (Nat.min_eq_right le)

end OAI.Computability.MultitapeWeakETH.DyadicBudget
end

section
-- module Solutions.OAIQ684.VPVNP_PairTerminalPrefix
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing final arc offsets and total bit width

The terminal prefix worker reads the final state's outgoing widths in physical
base, lane and slot order. The running total before each arc is precisely the
offset expected by the endpoint reader. The accumulator after the last arc
holds the exclusive end of the shared bit array, relative to its base.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TerminalPrefix

open BurstRAM BurstRAM.PrivateRAM CompressorRecords Compression LocalHistory PrimedStackRAM
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (actualWidth)
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (scanWidth)
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (scanWidth_sum)

variable {a g w : ℕ}

theorem width_sum (X : State a g) : ∑ i, width X i = X.totalWidth := scanWidth_sum X

end PairSimulation.TerminalPrefix

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Enumerating all shared payloads of a terminal graph on the decision tapes -/

namespace OAI.Computability.MultitapeWeakETH.TerminalWords

open IntegerMultiplication Code VPVNP Compression PairSimulation
open scoped Classical
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (zeros)
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (zeros_iff)

theorem unpack_iff (n : ℕ) (bits row : Bits.Word) : unpack (tally n,bits) = some row ↔
    row.length=n ∧ bits=row++List.replicate (bits.length-n) false := by
  simp only [unpack,Iter.small,Prod.swap,cutLists,tally_length]
  by_cases h : bits.length < n
  · simp [h]
    intro len eq
    have := congrArg List.length eq
    simp [len] at this
    omega
  · simp only [decide_eq_false h,Bool.cond_false]
    cases z : zeros (bits.drop n) with
    | false =>
      change none = some row ↔ _
      simp only [reduceCtorEq,false_iff,not_and]
      intro len eq
      have all : zeros (bits.drop n) = true := (zeros_iff _).mpr (by
        conv_lhs => rw [eq,← len,List.drop_left]
        simp [List.length_drop,len])
      simp [z] at all
    | true =>
      change some (bits.take n) = some row ↔ _
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        refine ⟨by simp [Nat.min_eq_left (by omega : n ≤ bits.length)],?_⟩
        have tail := (zeros_iff _).mp z
        rw [List.length_drop] at tail
        exact (List.take_append_drop n bits).symm.trans (congrArg _ tail)
      · rintro ⟨len,eq⟩
        conv_lhs => rw [eq,← len,List.take_left]

private theorem unpack_decode (n : ℕ) (bits : Bits.Word) :
    unpack (tally n,bits) = (ReaderEnumeration.decode (LocalHistory.bitField n) bits).map List.ofFn := by
  cases h : ReaderEnumeration.decode (LocalHistory.bitField n) bits with
  | some f =>
    apply (unpack_iff ..).mpr
    have d := (ReaderEnumeration.decode_iff _).mp h
    simpa [ReaderEnumeration.padded,PrivateFields.bitField_encode] using d.2
  | none =>
    cases e : unpack (tally n,bits) with
    | none => rfl
    | some row =>
      obtain ⟨len,eq⟩ := (unpack_iff ..).mp e
      let f (i : Fin n) := row[i.val]'(len ▸ i.isLt)
      have rows : List.ofFn f = row := by apply List.ext_getElem <;> simp [f,len]
      have read : ReaderEnumeration.decode (LocalHistory.bitField n) bits = some f := by
        apply (ReaderEnumeration.decode_iff _).mpr
        rw [LocalHistory.bitField_length]
        refine ⟨?_,?_⟩
        · have l := congrArg List.length eq
          simp [len] at l
          omega
        · simpa [ReaderEnumeration.padded,PrivateFields.bitField_encode,rows,len] using eq
      simp [h] at read

/-- A fixed-depth Boolean search yields each shared assignment once for
arbitrary widths, including zero-width edges and empty terminal graphs. -/
theorem payload_sum {a g : ℕ} (X : State a g) {V : Type} [AddCommMonoid V]
    (L : ℕ) (fits : X.totalWidth ≤ L) (value : Bits.Word → V) :
    ReaderEnumeration.treeSum (fun bits => (unpack (tally X.totalWidth,bits)).elim 0 value) L [] =
      ∑ h : (e : X.network.Edge) → X.network.Payload e,
        value (List.ofFn ((TerminalGatherGeometry.payload X).symm h)) := by
  rw [← TerminalPrefix.width_sum X,← (TerminalGatherGeometry.payload X).sum_comp]
  simp only [Equiv.symm_apply_apply]
  let t := ∑ i, TerminalPrefix.width X i
  let parser := LocalHistory.bitField t
  have term (bits : Bits.Word) : (unpack (tally t,bits)).elim 0 value =
      (ReaderEnumeration.decode parser bits).elim 0 (fun f => value (List.ofFn f)) := by
    rw [unpack_decode]
    cases ReaderEnumeration.decode parser bits <;> rfl
  exact (congrArg (fun F => ReaderEnumeration.treeSum F L []) (funext term)).trans
    (ReaderEnumeration.sum_decode parser L (fun f => by
      simpa [parser,t,TerminalPrefix.width_sum] using fits) _)

end OAI.Computability.MultitapeWeakETH.TerminalWords
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalBanks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering both terminal graph columns from the descriptor's actual write log -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM DyadicBudget
open DescriptorSpace PairSimulation LocalHistory TraversalRoles TraversalRows TerminalWords
open scoped Fin.CommRing
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory

/-- The incidence heads computed from the public volume locate the current
graph of every selected branch in its terminal descriptor memory. -/
theorem terminal_actual {R : Type} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f) (s : ℕ)
    {w n : ℕ} (z : (B.execute f hf s (lanes_fit B s) (source B s)).Choices)
    (initial : TaggedLayer) (frame : Fin 8 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (m : Memory w)
    (stored : CompiledResident.resident B f hf 0 (source B s).positions s n initial frame
      (executeLevels B f hf s (lanes_fit B s) (source B s) z)
      ((B.execute f hf s (lanes_fit B s) (source B s)).finalState z) m) :
    (lastDirectory B s w).ActualColumns ((B.execute f hf s (lanes_fit B s) (source B s)).finalState z) m := by
  let Y := (B.execute f hf s (lanes_fit B s) (source B s)).finalState z
  have storedCols := stored.1.2.1.incidence.actual
  have slots : count B s = IncidenceDirectory.slotCount Y := (terminal_size B f hf s z).2
  rw [VertexLevel.selected_pass_count] at storedCols
  simpa only [lastDirectory,slots,Y,Fin.val_zero] using storedCols

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A physical candidate for the outer and shared-wire searches -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM DyadicBudget TerminalWords
noncomputable section

theorem widths_flatten {a g : ℕ} (X : State a g) : (widths X).flatten = tally X.totalWidth := by
  rw [← recover_tally (widths X).flatten]
  simp only [widths,List.length_flatten,List.map_ofFn,Function.comp_def,tally_length,List.sum_ofFn,PairSimulation.TerminalPrefix.width_sum]

attribute [local irreducible] BlockProgram.script OnlineWorkspace.table source scale entryMemory

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalEnumeration
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two outer finite tape searches on the sparse formula grid -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM DyadicBudget TerminalWords
open PairSimulation LocalHistory TraversalRoles TraversalRows Filter DescriptorSpace ScheduledTrace
open FactorizedCompression
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (source_shape)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (index_tends)
open scoped Classical Fin.CommRing
noncomputable section

variable {k R V : Type} [Field k] [Field R] [AddCommMonoid V] {S : BlockSchedule k} (B : S.Templates)

private theorem room :
    let b := 4*stepSize B
    ∀ᶠ N : ℕ in atTop,
      let s := index b N
      let w := CursorBounds.wordBits 1 (scale B s)
      count B s ≤ 2^w ∧ N < 2^w := by
  intro b
  have hb : 0 < b := by have := step_pos B; dsimp [b]; omega
  have grows := index_tends hb
  have scaled : Tendsto (fun N => scale B (index b N)) atTop atTop :=
    tendsto_atTop_mono (fun N => scale_ge B (index b N)) grows
  let D := 2^S.degreeExponent 0
  filter_upwards [scaled.eventually (CursorRAM.eventual_word_room 1 le_rfl
    (PolynomiallyBounded.id.mul (.const D))),grows.eventually (eventually_ge_atTop 1),eventually_ge_atTop 2] with N fit late hN
  intro s w
  let n := scale B s
  have pos := source_positions B late
  have small : sites B s ≤ n := (Nat.div_le_self ..).trans pos
  have lim : n*D < 2^w := fit
  have cov := (grid_cover hb (by omega : 1<N)).1
  have full : N ≤ n := cov.trans (Nat.pow_le_pow_right (by decide) (by dsimp [n,scale,b,s]; ring_nf; omega))
  exact ⟨(Nat.mul_le_mul_right D small).trans lim.le,
    full.trans_lt ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans_lt lim)⟩

attribute [local irreducible] BlockProgram.script BlockProgram.layout OnlineWorkspace.table source scale entryMemory BlockClock.small

set_option maxHeartbeats 1400000 in
/-- A deterministic polynomial-time callback for two nested Boolean-tree
searches of the same power-saving depth. Their sum is the exact sum over
compression histories and terminal assignments. The local count may depend
on the full write log, including retained earlier descriptor levels. -/
theorem terminal_enumeration_oai (f : B.Entry → R) (hf : B.IsSolution f) :
    ∃ eval : SharedQuery → Option SharedData, Poly eval ∧
    let b := 4*stepSize B
    ∀ᶠ N : ℕ in atTop, ∀ volume : Tally, volume.length=N →
      let s := index b volume.length
      let budget := (searchWidth (2*b) volume).length
      let u := stepSize B*s
      let n := scale B s
      let w := CursorBounds.wordBits 1 n
      let X := source B s
      let E := B.execute f hf s (lanes_fit B s) X
      let _ : Fintype E.Choices := choiceFintype E
      let pub : Fin 11 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w := fun _ => 0
      let layout := BlockProgram.layout B 0 X.positions s
      let m := entryMemory B (3*u) u n s w
      let initial : TaggedLayer := ⟨leafLayer (siteOrder X),.cursor⟩
      let resident := CompiledResident.resident B f hf 0 X.positions s n initial
        (Frame.data (k:=8) (BlockHeaderRun.header w layout 0+6) m)
      let rate := nativePassRate (BlockProgram.script B) (descriptorRate B)
      ∃ H : Result resident pub (levelWords layout) (directoryRows layout) n (BlockClock.small B 1 n)
        (s*(S.steps+1)*(rate*X.positions)+4) E (executeOrigins B f hf s (lanes_fit B s) X) _
        (nativeReaders (B:=B) (f:=f) (hf:=hf) (lanes_fit B s) X) [] (some 0) m,
        ∀ weight : SharedData → V,
          ReaderEnumeration.treeSum (fun outer => ReaderEnumeration.treeSum
            (fun inner => (eval ((volume,outer),inner)).elim 0 weight) budget []) budget [] =
          ∑ z, let Y := E.finalState z
               let log := writes (CallProgram.storeEvents [] (eventLog (H.trace.cut.part z).logs))
               ∑ h : (e : Y.network.Edge) → Y.network.Payload e,
                 weight ((log,widths Y,inverse Y), List.ofFn ((TerminalGatherGeometry.payload Y).symm h)) := by
  obtain ⟨banks,eval,_,p,run⟩ := shared_program B
  refine ⟨eval,p,?_⟩
  intro b
  have hb : 1 < 2*b := by have := step_pos B; dsimp [b]; omega
  filter_upwards [descriptor_replay (R:=R) (V:=V) B,enumeration_bits B f hf,room B,eventually_ge_atTop 2] with N desc en capacity large
  intro volume len
  subst N
  intro s budget u n w X E inst pub layout m initial resident rate
  obtain ⟨H,bounded,_⟩ := desc f hf
  refine ⟨H,fun weight => ?_⟩
  let P := OnlineWorkspace.program (BlockProgram.script B).plan pub
  have endAt : budget = ⌊(volume.length:ℝ)^(1-1/(2*b:ℝ))⌋₊ := by
    dsimp only [budget]
    conv_lhs => rw [← recover_tally volume,searchWidth_eq _ _ hb,tally_length]
    push_cast
    rfl
  let active (z : E.Choices) := H.trace.cut.part z
  let log (rs : List (Report w)) := writes (CallProgram.storeEvents [] (eventLog rs))
  let callback (rs : List (Report w)) (inner : Bits.Word) :=
    withBanks banks (((volume,[]),inner),log rs)
  let subtotal (rs : List (Report w)) :=
    ReaderEnumeration.treeSum (fun inner => (callback rs inner).elim 0 weight) budget []
  obtain ⟨simulate,read⟩ := run volume
  have byOuter (outer : Bits.Word) :
      ReaderEnumeration.treeSum (fun inner => (eval ((volume,outer),inner)).elim 0 weight) budget [] =
      (replay P (n+24) (some 0) m outer).elim 0 subtotal := by
    have eq (inner : Bits.Word) : eval ((volume,outer),inner) =
      (replay P (n+24) (some 0) m outer).bind (fun rs => callback rs inner) := simulate outer inner
    simp_rw [eq]
    cases replay P (n+24) (some 0) m outer with
    | some rs => rfl
    | none =>
      simp [ReaderEnumeration.treeSum_eq]
  rw [congrArg (fun F => ReaderEnumeration.treeSum F budget []) (funext byOuter),
    report_sum P _ _ m H.trace budget (fun z => endAt ▸ bounded z)]
  apply Finset.sum_congr rfl
  intro z _
  let Y := E.finalState z
  let seg := active z
  let stores := CallProgram.storeEvents [] (eventLog seg.logs)
  have mem : memory m stores = seg.memory := CallProgram.memory_storeEvents m [] _
  have hW := (en X (source_shape B s).1 (source_shape B s).2 z).2.1
  have width : Y.totalWidth ≤ budget := endAt ▸ Nat.le_floor hW
  have cap : Y.totalWidth ≤ volume.length := by
    apply width.trans
    rw [endAt]
    exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1≤volume.length))
      (sub_le_self _ (by positivity)))
  have actual := terminal_actual B f hf s z initial _ seg.memory (H.final z).stored
  rw [← mem] at actual
  have size := (terminal_size B f hf s z).2
  have cols := read Y stores size (size ▸ capacity.1) cap (cap.trans_lt capacity.2) actual
  have result (inner : Bits.Word) : (callback seg.logs inner).elim 0 weight =
      (unpack (tally Y.totalWidth,inner)).elim 0 (fun bits => weight ((writes stores,widths Y,inverse Y),bits)) := by
    change ((unpack ((banks (volume,writes stores)).1.flatten,inner)).map _).elim 0 weight = _
    rw [cols,widths_flatten]
    cases unpack (tally Y.totalWidth,inner) <;> rfl
  exact (congrArg (fun F => ReaderEnumeration.treeSum F budget []) (funext result)).trans
    (payload_sum Y budget width _)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_enumeration_oai := @OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_enumeration_oai
