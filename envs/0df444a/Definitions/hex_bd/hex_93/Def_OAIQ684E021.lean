-- Prove2me | Definitions.hex_bd.hex_93.Def_OAIQ684E021
-- name    : OAIQ684E021
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:54:29.210199+00:00
-- url     : https://prove2.me/theorems/bd93c1d7-4f11-55c9-ab97-9c9d3efe26d9
-- title:
--   Definitions bundle OAIQ684E021 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 11 declarations of OpenAI's Lean: 5 definitions, 1 inductive type or structure and 5 theorems. The definitions and types are `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.EmitAt`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.LocatedRuns`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.PassRun`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.PassRun.ofIntervals`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.RunTree`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledTail.Result.emission`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: [`MultitapeWeakETH_ShrinkABPlaced`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/ShrinkABPlaced.lean), [`MultitapeWeakETH_ShrinkABTape`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/ShrinkABTape.lean), [`MultitapeWeakETH_ShrinkCDTape`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/ShrinkCDTape.lean), [`MultitapeWeakETH_ShrinkDemandInputs`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/ShrinkDemandInputs.lean), [`VPVNP_CompressorBlockMetadataShrinkReadback`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorBlockMetadataShrinkReadback.lean), [`VPVNP_CompressorPassRunIntervals`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorPassRunIntervals.lean), [`VPVNP_CompressorScheduledExecution`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorScheduledExecution.lean), [`VPVNP_CompressorScheduledPassCases`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorScheduledPassCases.lean), [`VPVNP_CompressorScheduledTraceData`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorScheduledTraceData.lean), [`VPVNP_CompressorShrinkCurrentResident`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorShrinkCurrentResident.lean).
--
--   **Imports.** It imports the bundles `OAIQ684E018` and `OAIQ684E037` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ684E025`; the statements `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.PassRun.ofPacketGroups`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.eventually_locatedRuns_at` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledRun.ofSources`; the proofs of `OAI.Computability.MultitapeWeakETH.NativeGrid.descriptor_replay`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.PassRun.ofPacketGroups`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.eventually_locatedRuns_at` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledRun.ofSources`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra at commit 3344da5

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
import Definitions.hex_a5.hex_ee.Def_OAIQ684E018
import Definitions.hex_e2.hex_fa.Def_OAIQ684E037

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledTraceData
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Threading the physical descriptor program through the selected execution

The fixed finite table uses the calendar of the compiled block program.
At each shrinking or refresh pass the next interval starts at its proved
absolute ordinal, in the memory returned on that choice. The final call
uses the true exclusive bound. The construction retains the full selected
history, the source reports at their private clock, and the low-address
frame even on successful partial streams which cannot extend to acceptance.
-/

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

variable {resident : Resident B f hf w}

/-- Evidence for one physical interval of the repeating calendar. The
reports and memory of each branch are those of the concrete cut. -/
structure PassRun (resident : Resident B f hf w) (pub : Fin 11 → Word w) (pitch : Word w)
    (total cap small rate : ℕ) (loc : Located S.steps) {a g b n : ℕ} {X : State a g} {p : StatePass R X b n}
    (o : PassOrigin B f hf p) (encode : p.step.Choice → List Bool) (past : List (SelectedLevel B f hf)) (m : Memory w) where
  /-- Native pass segments indexed by term choice, with disjoint tape prefixes covering every
  halting run. -/
  cut : Cut (OnlineWorkspace.program (BlockProgram.script B).plan pub) (cap+24) (some 0) m p.step.Choice
  frame : cut.PrefixFrame ((pub 2).val+6)
  state : ∀ i, (cut.part i).state = some 0
  /-- Source reports recovered from the native segment for each choice of the current pass. -/
  source : ∀ i, OnlineWorkspace.Core (clock := cap+24) (BlockProgram.script B) pub (cut.part i) small
  cost : ∀ i, RAMBuckets.cost Report.probes (source i).logs ≤ rate
  next : ∀ i, Boundary resident pub pitch total (loc.finish B) (past++[level o encode i]) (p.next i) (cut.part i).memory

/-- Local constructors are needed only on the actual mathematical tree,
with the concrete reader, earlier selected history and physical window.
No extension of a prefix to a complete accepting branch is required. -/
def RunTree (resident : Resident B f hf w) (pub : Fin 11 → Word w) (pitch : Word w)
    (total cap small rate : ℕ) {a g b n : ℕ} {X : State a g} :
    (E : StateExecution R b n X) → PassOrigins B f hf E → (W : E.MapWitnesses f) →
    ExecutionReaders E W → List (Located S.steps) → List (SelectedLevel B f hf) → Prop
  | .done _, _, _, _, _, _ => True
  | .more _ _, _, _, _, [], _ => False
  | @StateExecution.more _ _ _ _ _ _ _ _ X _ tail, o, W, r, loc::rest, past =>
    (ExecutionCalendar.kind o.1 = loc.phase → ∀ m,
      Boundary resident pub pitch total (loc.first B) past X m →
      Nonempty (PassRun resident pub pitch total cap small rate loc o.1 r.1.select.encode past m)) ∧
      ∀ i, RunTree resident pub pitch total cap small rate (tail i) (o.2 i) (W.2 i) (r.2 i) rest
        (past++[level o.1 r.1.select.encode i])

end CompressorRecords.ScheduledTrace

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadataShrinkReadback
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the installed DFS operands of a selected shrinking substep -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockMetadata

open BurstRAM Compression DescriptorSpace BlockPlanner Schedule ShrinkBlockInputs
open scoped Fin.CommRing

open _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedTailPackets (roleEnd_value)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedTailPackets (rows_value)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
    {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)

local notation "term" => ShrinkInput.termHead (w := w) X start

variable (base : Word w) (positions blocks t : ℕ)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Ports.data pt
local notation "first" => Script.levelsPerBlock scr*t
local notation "st" => (levelStart L first : Word w)
local notation "I" => ShrinkBlockInputs.selectedInputs B (BlockProgram.geometry B) i (BlockProgram.arena B i.val 0)
local notation "pre" => ShrinkInput.placementBank X T start

/-- The physical owner, count and rows of the new node family are the
same native arrays filled by the selected shrinking passes. -/
theorem Published.shrink_payload {m : Memory w} {rs : List (Report w)}
    (P : Published B base positions blocks t i.val .shrink (shrinkFields B i) m (ShrinkPreimages.oldCount X) rs)
    (header : ShrinkHeaderReads.Header i X T start L first m)
    (entry : LevelFields.Entry L first pub st m) (termFits : ShrinkInput.termEnd X start 10 < 2^w)
    (rows : m (pt).rows.val = (directoryRows L : Word w))
    (n : ℕ) (nCell : m (levelStart L 0+29) = (n : Word w)) (j : Fin 12) :
    after m (eventLog rs) (levelStart L (first+i.val)+15+j.val) =
      (BlockMetadata.payload B.recordLimit (slotDegree S) (2^(a i)) n T.actualIn.val T.width.val
        (ShrinkPreimages.oldCount X) (shrinkPlacement (w := w) i X start) j : Word w) := by
  have lo := levelStart_mono L (Nat.zero_le (first+i.val))
  have ten : 10 < 2^w := by have := header.room; omega
  have read := (SelectedTailPackets.header_values B i X T start pub st m header entry termFits ten
    (fun _ => True) trivial (fun _ _ => trivial)).1
  have basic := header.reads B entry
  have initial : BlockHeaderPlan.firstHeader.eval pub st m = (levelStart L 0 : Word w) :=
    BlockHeaderPlan.firstHeader_eval L base m st (Fin.cast_val_eq_self _).symm rows
  have stride : ((I).termStride : Word w) = 10 := by
    change ((10 : ℕ) : Word w) = 10
    simp only [Nat.cast_ofNat]
  have owner : (SelectedPlan.placementColumn I 0).eval pub st m =
      (SelectedArena.placementBase X term 10 : Word w) := by
    have h := SelectedPlan.placement_column I X pre T term pub st m read 0
    simpa only [SelectedArena.placementWord,Fin.val_zero,Nat.zero_mul,Nat.add_zero,stride,Fin.ofNat_eq_cast] using h
  have count := roleEnd_value I X term pre T pub st m read
  have row := rows_value I X term pre T pub st m read
  rw [stride] at count row
  have placement : (shrinkPlacement (w := w) i X start).reads (shrinkFields B i) pub st m :=
    ⟨read.nextSites,owner,count.trans (Fin.ofNat_eq_cast _ _),row.trans (Fin.ofNat_eq_cast _ _),rfl⟩
  have hin : (LevelFields.incidence (L).shape i.val 4).eval pub st m = (T.actualIn.val : Word w) :=
    (basic.incidence 4).trans (Fin.cast_val_eq_self _).symm
  have hwid : (LevelFields.incidence (L).shape i.val 5).eval pub st m = (T.width.val : Word w) :=
    (basic.incidence 5).trans (Fin.cast_val_eq_self _).symm
  exact (P.payload j).trans (field_values B.recordLimit (slotDegree S) (shrinkFields B i)
    (shrinkPlacement (w := w) i X start) initial (by have := header.room; omega) nCell basic.degree read.sites
    hin hwid placement j)

end CompressorRecords.BlockMetadata

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPassRunIntervals
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Joining the physical intervals of one shrinking or refresh pass

The deterministic preparation and completion can each contain many data
workers. Between them the native selecting row chooses the mathematical
term. The three actual inner report lists concatenate, at the same small
clock, and the final state and resident records belong to the selected
successor. Every partial physical run preserves the low-address frame.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.ScheduledTrace

open BurstRAM BranchSegments SourceBankFrame BlockPlanner Compression PassTimeline

variable {w cap small : ℕ} {Q : Type*} {P : BurstRAM.Program w Q} {st st' : Option (Word w)} {m : Memory w}
  {A : Script} {pub : Fin 11 → Word w} {I : Type*}

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
  {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f} {resident : Resident B f hf w}
  {pitch : Word w} {total rate : ℕ} {loc : Located S.steps} {a g b n : ℕ} {X : State a g}
  {p : StatePass R X b n} {o : PassOrigin B f hf p} {encode : p.step.Choice → List Bool}
  {past : List (SelectedLevel B f hf)}
local notation "script" => BlockProgram.script B

/-- Assemble one mathematical pass from its actual before/selection/after
workspace intervals. The side conditions concern only the physical sums and
the data resident in the actual final memory of the completion interval. -/
def PassRun.ofIntervals (before : QuietInterval script pub cap small (some 0) m)
    (select : SelectorInterval script pub cap small (some 0) before.segment.memory p.step.Choice)
    (after : ∀ i, QuietInterval script pub cap small (some 0) (select.cut.part i).memory)
    (charge : ∀ i, RAMBuckets.cost Report.probes before.source.logs +
      RAMBuckets.cost Report.probes (select.source i).logs +
      RAMBuckets.cost Report.probes (after i).source.logs ≤ rate)
    (boundary : ∀ i, Boundary resident pub pitch total (loc.finish B) (past++[level o encode i])
      (p.next i) (after i).segment.memory) :
    PassRun resident pub pitch total cap small rate loc o encode past m := by
  let choose := select.atState before.state
  let endAt (i : p.step.Choice) := (after i).atState (choose.state i)
  let rest := choose.cut.afterChoice (fun i => (endAt i).segment)
    (fun i => (endAt i).segment.bits.length) (fun i => (endAt i).quiet)
  let combined := Cut.before before.segment before.segment.bits.length before.quiet rest
  let core (i : p.step.Choice) : OnlineWorkspace.Core script pub (combined.part i) small :=
    before.source.append ((choose.source i).append (endAt i).source)
  refine ⟨combined,?_,?_,core,?_,?_⟩
  · exact Cut.PrefixFrame.before before.segment before.segment.bits.length before.quiet before.stable
      (choose.frame.afterChoice (fun i => (endAt i).segment) (fun i => (endAt i).segment.bits.length)
        (fun i => (endAt i).quiet) (fun i => (endAt i).stable))
  · intro i
    change (before.segment.append ((choose.cut.part i).append (endAt i).segment)).state = some 0
    exact (Segment.append_state _ _).trans ((Segment.append_state (choose.cut.part i) (endAt i).segment).trans (endAt i).state)
  · intro i
    change RAMBuckets.cost Report.probes (before.source.logs ++ ((select.source i).logs ++ (after i).source.logs)) ≤ rate
    rw [RAMBuckets.cost_append,RAMBuckets.cost_append,← Nat.add_assoc]
    exact charge i
  · intro i
    change Boundary _ _ _ _ _ _ _ (before.segment.append ((choose.cut.part i).append (endAt i).segment)).memory
    have h := (Segment.append_memory before.segment ((choose.cut.part i).append (endAt i).segment)).trans
      (Segment.append_memory (choose.cut.part i) (endAt i).segment)
    exact h.symm ▸ boundary i

end CompressorRecords.ScheduledTrace

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledExecution
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The native per-pass constructor is needed only in its true block and
substep and only for graph sizes permitted by the initial allocation. -/
abbrev LocatedRuns (resident : Resident B f hf w) (pub : Fin 11 → Word w) (pitch : Word w)
    (total cap small rate T P M : ℕ) :=
  ∀ {a g b n : ℕ} {X : State a g} {p : StatePass R X b n} (o : PassOrigin B f hf p)
    (encode : p.step.Choice → List Bool) (loc : Located S.steps) (past : List (SelectedLevel B f hf))
    (m : Memory w), ExecutionCalendar.kind o = loc.phase → loc.block < T → past.length = loc.depth →
    X.positions ≤ P → X.maxWireWidth ≤ M →
    (∀ i, (p.next i).positions ≤ P ∧ (p.next i).maxWireWidth ≤ M) → Boundary resident pub pitch total (loc.first B) past X m →
    Nonempty (PassRun resident pub pitch total cap small rate loc o encode past m)

end CompressorRecords.ScheduledTrace

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledPassCases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two concrete source constructors of the descriptor calendar

The semantic origin fixes the input graph and the precise shrinking index
or refresh pass. Equality with the physical window index identifies the
native worker in the finite script. The remaining bounds are available for
the input graph and every immediate selected successor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace
open Compression PassTimeline
attribute [local irreducible] BlockProgram.script

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}
variable {w cap small rate total T P M : ℕ} {pub : Fin 11 → BurstRAM.Word w} {pitch : BurstRAM.Word w}
variable {resident : Resident B f hf w}

/-- A native execution for one pass origin at its specified block and substep, from every ready memory. -/
abbrev EmitAt (resident : Resident B f hf w) (pub : Fin 11 → BurstRAM.Word w) (pitch : BurstRAM.Word w)
    (total cap small rate T P M : ℕ) {a g b n : ℕ} {X : State a g} {p : StatePass R X b n}
    (o : PassOrigin B f hf p) (loc : Located S.steps) :=
  ∀ (encode : p.step.Choice → List Bool) (past : List (SelectedLevel B f hf)) (m : BurstRAM.Memory w),
    loc.block < T → past.length = loc.depth → X.positions ≤ P → X.maxWireWidth ≤ M →
    (∀ i, (p.next i).positions ≤ P ∧ (p.next i).maxWireWidth ≤ M) →
    Boundary resident pub pitch total (loc.first B) past X m →
    Nonempty (PassRun resident pub pitch total cap small rate loc o encode past m)

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkCurrentResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The resident boundary after a shrinking pass

The three final publication groups install the old-level directory operands
and successor DFS fields. Their writes leave the canonical successor
incidence columns, previously recorded levels and original cursor frame
available to the next calendar interval.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledTail

open BurstRAM Compression DescriptorSpace BlockPlanner SourceOnline BlockHeaderRun
open SelectedDirectoryHistory PairSimulation.TraversalRows PairSimulation.TraversalRoles
open PairSimulation.LocalHistory
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
variable {f : B.Entry → R} {hf : B.IsSolution f} {i : Fin S.steps} {w g : ℕ}
variable {X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g)}
variable {sel : SelectedScore.Selection B X} {tape : List Bool}
variable {workspace : Word w} {positions blocks t cap n : ℕ} {m : Memory w}
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B workspace.val positions blocks
local notation "first" => Script.levelsPerBlock scr * t
local notation "cur" => first + i.val
local notation "head" => levelStart L cur
local notation "nxt" => levelStart L (cur + 1)
local notation "start" => tableBase L cur (0 : Fin 6)
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "pt" => Workspace.ports (Schedule.arity (Script.catalog scr)) workspace
local notation "v" => shrinkLevel B f hf i X sel tape
variable {ms ps : List (Packet (BlockProgram.script B) w)}
variable (r : Result (g := g) B workspace positions blocks t cap i X m ms ps)

/-- The exact operand vector at offsets 21, 22, 24, 25 and 26 agrees
with the bank used to collect this pass's child directory. -/
def Result.emission (T : IncidenceDirectory w)
    (d : LevelDirectory v m nxt) (shr : Fin 14 → Word w)
    (bank : d.pub = SelectedFinish.params X term 10 shr) (lower : head + 54 ≤ (d.pub 1).val)
    (header : ShrinkHeaderReads.Header i X T start L first m)
    (pitch : m ((pt).directory - 1).val = (levelWords L : Word w))
    (termFit : ShrinkInput.termEnd X start 10 < 2 ^ w)
    (rows : m (pt).rows.val = (directoryRows L : Word w))
    (length : m (levelStart L 0 + 29) = (n : Word w)) :
    Emission L cur v m (post m ps) := by
  have oldCount : (v).input.positions = ShrinkPreimages.oldCount X := by
    change X.positions = _
    rw [State.positions, Fintype.card_prod, Fintype.card_congr (bitWordFinEquiv _),
      Fintype.card_fin]
  have p : BlockMetadata.Published B workspace positions blocks t i.val
    (BlockMetadata.producingRole (v).origin)
      (BlockMetadata.shrinkFields B i) m (v).input.positions
        (ms.flatMap SourceWalk.Packet.reports) :=
    oldCount.symm ▸ r.baseFields
  have payload := r.baseFields.shrink_payload B i X T start workspace positions blocks t
    header ⟨rfl, pitch⟩ termFit rows n length
  have values : PlacementWords (fun j => post m ms (head + 15 + j.val)) d.pub := by
    rw [bank]
    exact ⟨payload 6, payload 7, payload 9, payload 10, payload 11⟩
  let emitted := Emission.ofPublished p d (by omega) values
  have gap : head + 66 ≤ nxt := room_between
  have pubEq : emitted.dir.pub = d.pub := by
    unfold emitted Emission.ofPublished
    rcases values with ⟨_, _, _, _, _⟩
    rfl
  apply emitted.transfer
  · intro x hx
    rw [pubEq] at hx
    have lo := (Directory.cells_interval d hx).1
    exact (r.metaCell x (.inr (lower.trans lo))).symm
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    exact r.metaCell _ (.inl (by omega))
  · intro o _
    exact r.metaCell _ (.inr (by omega))

end CompressorRecords.ShrinkScheduledTail

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkABTape
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gathering the repartitioned AB shrinking demand on tapes -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NodeArguments NativeGrid CompressorRecords
open DescriptorSpace ShrinkBlockInputs MapResidentRows
open _root_.OAI.Computability.MultitapeWeakETH.ShrinkHidden (publicWords)
open scoped Classical Fin.CommRing
noncomputable section

variable {D k : Type} [Codec D] [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  (read : D × Bits.Word → Bits.Word) (hr : Poly read)
local notation "Q" => ShrinkHidden.Indexed D
variable (cell : ShrinkHidden.Indexed D × Bits.Word → Bool) (hc : Poly cell)
local notation "a₀" => a i
local notation "pieces" => Compression.PackingData.pieceCount (2^a₀) (Shrink.colors a₀)
local notation "count" => 2^(Shrink.colors a₀) * 2^a₀ / 4

include hr hc in
set_option maxHeartbeats 1500000 in
/-- Read the old independent halves of every member of the thick fiber,
copy its recorded slice and return the AB word in its new coordinate order. -/
theorem ab_program (dir : Bool) :
    ∃ run : Q × Tally → Bits.Word, Poly run ∧ ∀ {g w : ℕ} (ctx : D)
      (X : State a₀ (packingLaneBits a₀ g)) (sel : SelectedScore.Selection B X)
      (base : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (positions blocks n cur cap : ℕ) (mem : Memory w)
      (v : Site X) (j : Fin (order X (SelectedFinish.chosen B X sel) v).length),
      let side := SelectedFinish.chosen B X sel
      let m := rowMotif X side v j
      let L := BlockProgram.layout B base.val positions blocks
      let q : Q := (ShrinkHidden.query ctx ((levelStart L cur : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) cap (siteIndex X v).val,tally j.val)
      let arena : Arena := ⟨0,2*n*n⟩
      let nodes := PortRefresh.ArgumentAddress.siteOrdinal X
      let priv := SliceLookup.physical (w:=w) q cell
      let width := X.packingData.abWidth X.shrinkNumber X.packingWidth m
      ∀ x : X.packingData.PlacedHalf X.packingWidth side (ShrinkOldHalves.abSite X m dir),
      (∀ p : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, read (ctx,wordBits p) = wordBits (mem p.val)) →
      CompiledResident.ShrinkPayload B base positions blocks n cur i X sel mem →
      ShrinkOldHalves.PlacedPackets X side arena nodes priv _ x 0 → width ≤ 2^w →
      run (q,tally width) = List.ofFn (ShrinkAB.operand X.packingData X.shrinkNumber X.shrinkOrder X.packingWidth
        ⟨m,rfl⟩ (State.two_le_packingColors _) (Nat.two_pow_pos _) (ShrinkOldHalves.abData X side m dir x)) := by
  choose eval ep ev using ShrinkHidden.expression read hr
  let setups (k : Fin count) := (demandHeader a₀).fields.setup (2^a₀) count pieces dir k.val
  let prior : Q × Bits.Word → Bool := fun _ => false
  let col := SliceLookup.column eval cell prior setups (List.finRange count)
  have cp : Poly col := SliceLookup.column_poly eval ep cell prior hc (Code.Poly.const false) setups _
  let run (x : Q × Tally) := NamedPackets.range col ((x.1,eval (.lit 0) x.1),x.2)
  have rp : Poly run := (((Easy.fst.poly.pair (Easy.fst.poly.compose (ep (.lit 0)))).pair Easy.snd.poly)).compose
    (NamedPackets.range_poly col cp)
  refine ⟨run,rp,?_⟩
  intro g w ctx X sel base positions blocks n cur cap mem v j side m L q arena nodes priv width x rd data ready size
  let head := ((levelStart L cur : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  let p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w := publicWords (siteIndex X v).val j.val
  let cut := tableBase L cur (0 : Fin 6)
  let first := tableBase L cur (1 : Fin 6)
  let T := packedIncidence L w cur (DemandRAM.oldCount X)
  have one (e : PhaseRecipe.Expr) := ev e ctx head cap (siteIndex X v).val j.val mem rd
  obtain ⟨ab,child,_,_,space⟩ := demand_heads B i X sel base positions blocks n cur mem data v j p rfl rfl
  have G := ShrinkCallHeader.geometry X T cut space
  have geom := ShrinkCanonicalJob.geometry B i X (S.shrink i) sel m base positions blocks cur data.bounds
  let rows (k : Fin count) := ShrinkAB.Physical.row X m G.arcFit G.bucketFit k arena nodes side dir x (first:=first) (dest:=0)
  have record (k : Fin count) : (rows k).Recorded (setups k) p head mem := by
    have countBound : count ≤ pieces := by unfold Compression.PackingData.pieceCount; omega
    have result := ShrinkAB.Physical.recorded X (demandHeader a₀).fields p head mem m ab G.arcFit G.bucketFit
      G.piecesFit k arena side dir x T 0 1 child data.sources.old.incidence G.degreeFit G.regions G.nrows
      (countBound.trans G.cap) data.sources.old.preimages data.sources.old.ranked geom.ab ⟨mem,data.sources.slices.abFields _,fun _ _ _ => rfl⟩
    simpa only [Nat.one_mul,Nat.zero_add] using result
  have reads (k : Fin count) : (rows k).reads priv :=
    ShrinkAB.Physical.reads X m G.arcFit G.bucketFit k arena nodes side dir x priv ready
  have room (k : Fin count) (pos : 0 < (rows k).bits.length) :
      (rows k).destination + (rows k).targetOffset + (rows k).bits.length ≤ 2^w := by
    let member := ShrinkAB.Physical.members X G.arcFit G.bucketFit (X.packingData.bundle m) k
    let slice := X.packingData.demandSlice X.shrinkNumber X.shrinkOrder X.packingWidth _ member ⟨m,rfl⟩
    have len : (rows k).bits.length = slice.length := List.length_ofFn
    have h := ShrinkAB.target_bound X.packingData X.shrinkNumber X.shrinkOrder X.packingWidth
      (⟨m,rfl⟩ : X.packingData.MotifFiber (X.packingData.bundle m)) member (len ▸ pos)
    change 0 + slice.targetOffset + (rows k).bits.length ≤ _
    rw [Nat.zero_add,len]
    exact h.trans size
  have image := SliceLookup.column_eq eval cell prior q p head mem one setups rows (List.finRange count) record reads room
  have wide : 0 < w := by
    by_contra! h
    have bound := data.words.oldRoom
    simp [Nat.eq_zero_of_le_zero h] at bound
  change NamedPackets.range col ((q,eval (.lit 0) q),tally width) = _
  rw [one (.lit 0)]
  apply NamedPackets.range_eq col wide q 0
  intro k
  exact (congrFun image _).trans (ShrinkAB.Physical.writes_operand X m G.arcFit G.bucketFit arena nodes side dir x
    (first:=first) (dest:=0) _ (by simpa only [Nat.zero_add] using size) k)

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkABPlaced
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The assembled AB word on the actual child assignment of a resident -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NodeArguments NativeGrid CompressorRecords
open DescriptorSpace ShrinkBlockInputs MapResidentRows
open _root_.OAI.Computability.MultitapeWeakETH.ShrinkHidden (publicWords)
open scoped Classical Fin.CommRing
noncomputable section

variable {D k : Type} [Codec D] [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  (read : D × Bits.Word → Bits.Word) (hr : Poly read) (bank : D → NamedPackets.Bank) (hb : Poly bank)
local notation "Q" => ShrinkHidden.Indexed D

include hr hb in
set_option maxHeartbeats 1200000 in
theorem ab_placed (dir : Bool) :
    ∃ run : Q × Tally → Bits.Word, Poly run ∧ ∀ {g w : ℕ} (ctx : D)
      (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
      (base : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (positions blocks n cur cap : ℕ) (mem : Memory w)
      (v : Site X) (j : Fin (order X (SelectedFinish.chosen B X sel) v).length),
      let side := SelectedFinish.chosen B X sel
      let m := rowMotif X side v j
      let L := BlockProgram.layout B base.val positions blocks
      let q : Q := (ShrinkHidden.query ctx ((levelStart L cur : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) cap (siteIndex X v).val,tally j.val)
      let place := X.packingData.shrinkPlace side ∘ X.packingInputIso.site.symm
      let width := X.packingData.abWidth X.shrinkNumber X.packingWidth m
      ∀ (o : Order {u // v = place u}) (x : Placed place X.network.Half v),
      (∀ p : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, read (ctx,wordBits p) = wordBits (mem p.val)) →
      CompiledResident.ShrinkPayload B base positions blocks n cur i X sel mem →
      bank ctx = NamedPackets.placedBank X place v o x w →
      (siteOrder X).length ≤ 2^w → 2*n*n < 2^w → (siteOrder X).length * (2*n*n) ≤ 2^w →
      2^(a i) ≤ n → X.maxWireWidth ≤ n → width ≤ 2^w →
      ∀ h : v = packedSiteEquiv (ShrinkOldHalves.abSite X m dir),
      let arg := X.packingData.shrinkPlacedHalf X.packingWidth side _ h (ShrinkRole.MapWitness.placedOld B i X sel v x)
      run (q,tally width) = List.ofFn (ShrinkAB.operand X.packingData X.shrinkNumber X.shrinkOrder
        X.packingWidth ⟨m,rfl⟩ (State.two_le_packingColors _) (Nat.two_pow_pos _) (ShrinkOldHalves.abData X side m dir arg)) := by
  obtain ⟨cell,cc,stored⟩ := NamedPackets.placed_memory
  obtain ⟨stride,sc,se⟩ := ShrinkHidden.expression read hr packetStride
  let src (q : Q) := (bank q.1.1.1.1,stride q)
  have cp : Poly src := ((show Poly (fun q : Q => q.1.1.1.1) by fun_prop).compose hb).pair sc
  let get (s : Q × Bits.Word) := cell (src s.1,s.2)
  have gc : Poly get := ((Easy.fst.poly.compose cp).pair Easy.snd.poly).compose cc
  obtain ⟨run,cost,actual⟩ := ab_program B i read hr get gc dir
  refine ⟨run,cost,?_⟩
  intro g w ctx X sel base positions blocks n cur cap mem v j side m L q place width o x rd data bk sites sf space degree maxW fit h arg
  let head := ((levelStart L cur : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  let p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w := publicWords (siteIndex X v).val j.val
  let reg := (NamedPackets.placedBank X place v o x w,wordBits ((2*n*n : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))
  let priv (addr : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := PrivateFields.bitValue w (cell (reg,wordBits addr))
  have fields := stored X place v o x (2*n*n) sites sf space (fun u hu =>
    (packed_length_le X u (x u hu)).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ degree) maxW))
  have srcEq : src q = reg := Prod.ext bk ((se ctx head cap _ _ mem rd).trans
    (congrArg wordBits (packetStride_eval B i X sel base positions blocks n cur mem data p)))
  have eqn : SliceLookup.physical (w:=w) q get = priv := by
    funext addr
    change PrivateFields.bitValue w (cell (src q,wordBits addr)) = _
    rw [srcEq]
  apply actual ctx X sel base positions blocks n cur cap mem v j arg rd data _ fit
  change ShrinkOldHalves.PlacedPackets X side _ _ (SliceLookup.physical q get) _ arg 0
  rw [eqn]
  exact NamedPackets.placed_readback B i X sel _ v h x ⟨0,2*n*n⟩ priv fields

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkCDTape
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the unsplit shrinking demand directly from the placed child packets -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NodeArguments NativeGrid CompressorRecords
open DescriptorSpace ShrinkBlockInputs MapResidentRows
open _root_.OAI.Computability.MultitapeWeakETH.ShrinkHidden (publicWords)
open scoped Classical Fin.CommRing
noncomputable section

variable {D k : Type} [Codec D] [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  (read : D × Bits.Word → Bits.Word) (hr : Poly read) (bank : D → NamedPackets.Bank) (hb : Poly bank)
local notation "Q" => ShrinkHidden.Indexed D
local notation "a₀" => a i
local notation "pieces" => Compression.PackingData.pieceCount (2^a₀) (Shrink.colors a₀)

include hr hb in
set_option maxHeartbeats 2400000 in
/-- One fixed program reads both ends of the unsplit CD demand. The bank is
the ordered placement fiber and contains the actual decoded child assignments. -/
theorem cd_program (atD : Bool) :
    ∃ run : Q × Tally → Bits.Word, Poly run ∧ ∀ {g w : ℕ} (ctx : D)
      (X : State a₀ (packingLaneBits a₀ g)) (sel : SelectedScore.Selection B X)
      (base : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (positions blocks n cur cap : ℕ) (mem : Memory w)
      (v : Site X) (j : Fin (order X (SelectedFinish.chosen B X sel) v).length),
      let side := SelectedFinish.chosen B X sel
      let motif := (entry X side v j).1
      let L := BlockProgram.layout B base.val positions blocks
      let q : Q := (ShrinkHidden.query ctx ((levelStart L cur : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) cap (siteIndex X v).val,tally j.val)
      let place := X.packingData.shrinkPlace side ∘ X.packingInputIso.site.symm
      ∀ (o : Order {u // v = place u}) (x : Placed place X.network.Half v),
      (∀ p : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, read (ctx,wordBits p) = wordBits (mem p.val)) →
      CompiledResident.ShrinkPayload B base positions blocks n cur i X sel mem →
      bank ctx = NamedPackets.placedBank X place v o x w →
      (siteOrder X).length ≤ 2^w → 2*n*n < 2^w → (siteOrder X).length * (2*n*n) ≤ 2^w →
      2^a₀ ≤ n → X.maxWireWidth ≤ n →
      let old := ShrinkRole.MapWitness.placedOld B i X sel v x
      let bits := run (q,tally (X.packingWidth motif.1))
      (∀ (h : v = packedSiteEquiv (X.packingData.placement side (X.packingData.C motif))), atD = false →
        bits = List.ofFn (X.packingData.localCWord X.packingWidth side motif
          (X.packingData.shrinkPlacedHalf X.packingWidth side _ h old))) ∧
      (∀ (h : v = packedSiteEquiv (X.packingData.roleD side motif)), atD = true →
        bits = List.ofFn (X.packingData.localDWord X.packingWidth side motif
          (X.packingData.shrinkPlacedHalf X.packingWidth side _ h old))) := by
  obtain ⟨cell,cc,stored⟩ := NamedPackets.placed_memory
  obtain ⟨offset,oc,oe⟩ := ShrinkHidden.expression read hr ((demandHeader a₀).field (2^a₀) pieces atD)
  obtain ⟨stride,sc,se⟩ := ShrinkHidden.expression read hr packetStride
  let src (q : Q) := (bank q.1.1.1.1,stride q)
  have cp : Poly src := ((show Poly (fun q : Q => q.1.1.1.1) by fun_prop).compose hb).pair sc
  let run (s : Q × Tally) := NamedPackets.range cell (((src s.1,offset s.1)),s.2)
  have pc : Poly run := (((Easy.fst.poly.compose (cp.pair oc)).pair Easy.snd.poly)).compose
    (NamedPackets.range_poly cell cc)
  refine ⟨run,pc,?_⟩
  intro g w ctx X sel base positions blocks n cur cap mem v j side motif L q place o x rd data bk sites sf space degree width old bits
  let head := ((levelStart L cur : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  let p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w := publicWords (siteIndex X v).val j.val
  let A : Arena := ⟨0,2*n*n⟩
  let reg := (NamedPackets.placedBank X place v o x w,wordBits ((2*n*n : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))
  let priv (addr : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := PrivateFields.bitValue w (cell (reg,wordBits addr))
  have fields := stored X place v o x (2*n*n) sites sf space (fun u hu =>
    (packed_length_le X u (x u hu)).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ degree) width))
  have srcEq : src q = reg := Prod.ext bk ((se ctx head cap _ _ mem rd).trans
    (congrArg wordBits (packetStride_eval B i X sel base positions blocks n cur mem data p)))
  have ptr := (oe ctx head cap (siteIndex X v).val j.val mem rd).trans (congrArg wordBits
    (cd_address B i X sel base positions blocks n cur mem data v j p rfl rfl atD))
  have wide : 0 < w := by
    have bound := data.words.oldRoom
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at bound
  have span : bits = NamedPackets.range cell ((reg,offset q),tally (X.packingWidth motif.1)) :=
    congrArg (fun s => NamedPackets.range cell ((s,offset q),tally (X.packingWidth motif.1))) srcEq
  constructor
  · intro h dir
    rw [dir] at ptr
    rw [span,ptr]
    apply NamedPackets.range_eq cell wide
    exact ShrinkOldHalves.read_C X side motif
      (NamedPackets.placed_readback B i X sel _ v h x A priv fields)
  · intro h dir
    rw [dir] at ptr
    rw [span,ptr]
    apply NamedPackets.range_eq cell wide
    exact ShrinkOldHalves.read_D X side motif
      (NamedPackets.placed_readback B i X sel _ v h x A priv fields)

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkDemandInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # All incident demand bits of a selected shrinking map on tape -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NodeArguments NativeGrid CompressorRecords
open DescriptorSpace PhaseRecipe ShrinkBlockInputs MapResidentRows
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkRole.MapWitness (layout)
open scoped Classical Fin.CommRing
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] Compression.PackingData.shrinkTermLayout
set_option allowUnsafeReducibility true in
attribute [local irreducible] Compression.ShrinkEnergy.chosenLayout

variable {D k : Type} [Codec D] [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  (read : D × Bits.Word → Bits.Word) (hr : Poly read)
local notation "layoutOf(" z ")" => SelectedFinish.chosen B (SiteArguments.state z) (SiteArguments.choice z)
local notation "Q" => ShrinkHidden.Indexed (Buffers D)

include hr in
set_option maxHeartbeats 2000000 in
theorem demand_programs :
    ∃ get : Bool × Bool → Q × Tally → Bits.Word, (∀ e, Poly (get e)) ∧ ∀ {g w : ℕ} (ctx : D)
      (z : SiteArguments B i g) (d : Level w) (j : z.Row),
      let arg := z.input j
      let q := z.query d ctx j
      z.Ready d → (∀ p : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, read (ctx,wordBits p) = wordBits (d.memory p.val)) →
      (∀ e (h : arg.party=demandSource e), get (false,e) (q,tally (arg.demand e)) =
        List.ofFn (MotifEntry.inputBits (arg.demandBits.1 e h))) ∧
      (∀ e (h : arg.party=demandTarget e), get (true,e) (q,tally (arg.demand e)) =
        List.ofFn (MotifEntry.inputBits (arg.demandBits.2 e h))) := by
  let bank (ctx : Buffers D) := ctx.1.1.2
  have bp : Poly bank := by unfold bank; fun_prop
  choose ab ac ar using ab_placed B i (external read) (external_poly hr) bank bp
  choose cd cc cr using cd_program B i (external read) (external_poly hr) bank bp
  let get (e : Bool × Bool) := if e.2 then cd e.1 else ab e.1
  refine ⟨get,fun e => ?_,?_⟩
  · rcases e with ⟨dir,_ | _⟩
    · exact ac dir
    · exact cc dir
  intro g w ctx z d j arg q ready rd
  let native := (order z.state (layoutOf(z)) z.owner).entries j
  let m := rowMotif z.state (layoutOf(z)) z.owner j
  let dem := z.state.packingData.shrinkDemandWidths z.state.shrinkNumber z.state.packingWidth m
  let old := ShrinkRole.MapWitness.placedOld B i z.state z.choice z.owner z.old
  let bits dir e := get (dir,e) (q,tally (dem e))
  obtain ⟨sites,frame,heap,_,cap⟩ := z.space d ready
  have width (e : Bool) : dem e ≤ d.n*d.n := (z.state.packingData.shrinkDemandWidths_le
    (State.two_le_packingColors _) (Nat.two_pow_pos _) z.state.shrinkNumber z.state.packingWidth
    (fun _ => z.state.width_le_maxWireWidth _) m e).trans (z.space d ready).2.2.2.1
  have fit : z.state.packingData.abWidth z.state.shrinkNumber z.state.packingWidth m ≤ 2^w := by
    have bound := (width false).trans cap.le
    exact bound
  have coords := demand_coordinates (a:=a i) (g:=g) z.state (layoutOf(z)) native.val.1 native.val.2 z.owner native.property.symm old bits
  specialize coords ?_ ?_ ?_
  · intro dir h
    have ans := ar dir (z.buffers ctx w) z.state z.choice d.base d.positions d.blocks d.n d.cur (d.n*d.n) d.memory z.owner j
      z.children z.old rd ready.data rfl sites frame heap ready.degree ready.width
    have equation := ans fit h
    dsimp only [bits,get,q,SiteArguments.query,Level.head,dem,PackingData.shrinkDemandWidths,
      demandWidths,m,native,rowMotif,MapResidentRows.entry,old] at equation ⊢
    simp only [Bool.false_eq_true,ite_false, if_false]
    exact equation
  · intro h
    have both := cr false (z.buffers ctx w) z.state z.choice d.base d.positions d.blocks d.n d.cur (d.n*d.n) d.memory z.owner j
      z.children z.old rd ready.data rfl sites frame heap ready.degree ready.width
    dsimp only [native,m,rowMotif,MapResidentRows.entry] at h both
    have equation := both.1 h rfl
    dsimp only [bits,get,q,SiteArguments.query,Level.head,dem,PackingData.shrinkDemandWidths,
      demandWidths,m,native,rowMotif,MapResidentRows.entry,old] at equation ⊢
    simp only [ite_true, if_true]
    exact equation
  · intro h
    have both := cr true (z.buffers ctx w) z.state z.choice d.base d.positions d.blocks d.n d.cur (d.n*d.n) d.memory z.owner j
      z.children z.old rd ready.data rfl sites frame heap ready.degree ready.width
    dsimp only [native,m,rowMotif,MapResidentRows.entry] at h both
    have equation := both.2 h rfl
    dsimp only [bits,get,q,SiteArguments.query,Level.head,dem,PackingData.shrinkDemandWidths,
      demandWidths,m,native,rowMotif,MapResidentRows.entry,old] at equation ⊢
    simp only [ite_true, if_true]
    exact equation

  dsimp +instances only [arg,SiteArguments.input,ShrinkRole.MapWitness.input,bits,dem,native,
    m,rowMotif,MapResidentRows.entry,old,ShrinkRole.MapWitness.rowEquiv,Equiv.trans_apply,Equiv.subtypeEquivRight_apply,
    a,MapResidentRows.Site,SelectedFinish.chosen,layout,ShrinkRole.MapWitness.instDecidableEqBase,Classical.decEq] at coords ⊢
  delta a MapResidentRows.Site SelectedFinish.chosen layout ShrinkRole.MapWitness.instDecidableEqBase
    Classical.decEq Shrink.J PackingData.shrinkTermLayout at coords ⊢
  exact coords

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end


