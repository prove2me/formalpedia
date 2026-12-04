-- Prove2me | Definitions.hex_4a.hex_0e.Def_OAIQ684E036
-- name    : OAIQ684E036
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:45:32.562688+00:00
-- url     : https://prove2.me/theorems/4a0e3fe6-0fd3-58ca-a4da-2a868b53048b
-- title:
--   Definitions bundle OAIQ684E036 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 32 declarations of OpenAI's Lean: 10 definitions, 13 inductive types or structures and 9 theorems. The definitions and types are `OAI.Computability.VPVNP.CompressorRecords.ChosenGeometry.Run`, `OAI.Computability.VPVNP.CompressorRecords.GreedyVisit.Source`, `OAI.Computability.VPVNP.CompressorRecords.PassTimeline.Consecutive`, `OAI.Computability.VPVNP.CompressorRecords.PassTimeline.Located.finish`, `OAI.Computability.VPVNP.CompressorRecords.PassTimeline.Located.first`, `OAI.Computability.VPVNP.CompressorRecords.PassTimeline.Located.window`, `OAI.Computability.VPVNP.CompressorRecords.RefreshEmit.Sources`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.Output`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.Residents`, `OAI.Computability.VPVNP.CompressorRecords.SelectedArena.demandWords`, `OAI.Computability.VPVNP.CompressorRecords.SelectedArena.selectedWords`, `OAI.Computability.VPVNP.CompressorRecords.SelectedArena.shrinkWords`, `OAI.Computability.VPVNP.CompressorRecords.SelectedFinish.Built`, `OAI.Computability.VPVNP.CompressorRecords.SelectedFinish.Collected`, `OAI.Computability.VPVNP.CompressorRecords.SelectedFinish.params`, `OAI.Computability.VPVNP.CompressorRecords.SelectedFinish.shr`, `OAI.Computability.VPVNP.CompressorRecords.SelectedStage.Execution`, `OAI.Computability.VPVNP.CompressorRecords.SelectedStage.Stored`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.Complete`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.CompleteTables`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.Resident`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.ScheduledReadbacks`, `OAI.Computability.VPVNP.CompressorRecords.SurvivingPackets.window`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_DemandCoordinates`, `VPVNP_CompressorBlockLevelFit`, `VPVNP_CompressorGreedyVisitWalk`, `VPVNP_CompressorPassTimeline`, `VPVNP_CompressorRecordsChosenGeometry`, `VPVNP_CompressorRecordsSelectedArena`, `VPVNP_CompressorRecordsSelectedFinish`, `VPVNP_CompressorRecordsSelectedPreimages`, `VPVNP_CompressorRecordsSelectedStage`, `VPVNP_CompressorRefreshEmitSources`, `VPVNP_CompressorScriptSnapshot`, `VPVNP_CompressorShrinkAllocatedTables`, `VPVNP_CompressorShrinkLevelSpace`, `VPVNP_CompressorShrinkScheduledOutput`, `VPVNP_CompressorShrinkScheduledResidents`, `VPVNP_CompressorShrinkScheduledRetention`, `VPVNP_CompressorShrinkSelectedOutput`, `VPVNP_CompressorShrinkSurvivingPackets`.
--
--   **Imports.** It imports the bundles `OAIQ684E013`, `OAIQ684E014` and `OAIQ684E015` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ684E037`; the statements `OAI.Computability.VPVNP.CompressorRecords.ChosenGeometry.build`, `OAI.Computability.VPVNP.CompressorRecords.PassTimeline.Located.finish_le_calendar`, `OAI.Computability.VPVNP.CompressorRecords.RefreshEmit.build`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.Output.rate`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.Output.tapes`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.scheduled_readbacks`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.withAB_physical` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotCalendar.physical_group`; the proofs of `OAI.Computability.VPVNP.CompressorRecords.PassTimeline.Located.finish_le_calendar`, `OAI.Computability.VPVNP.CompressorRecords.RefreshEmit.build`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.Output.rate`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.Output.tapes` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch.selected_geometry_fit`.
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
import Definitions.hex_d0.hex_1a.Def_OAIQ684E013
import Definitions.hex_43.hex_b9.Def_OAIQ684E014
import Definitions.hex_02.hex_79.Def_OAIQ684E015

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Consecutive score, placement and role arrays for a selected shrinking term

The two scores and the chosen layout follow the actual motif term rows.
Four old-position columns then contain the selected placement, and four
words per absolute old arc contain its demand-role record.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedArena

open Compression BurstRAM
open scoped Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

variable (termBase stride : Word w)

/-- Build the fourteen shrink-worker operands from the existing geometry and input pointers,
the selected layout word and the four placement-column addresses. -/
def shrinkWords (p₀ : Fin 14 → Word w) (layout : Word w) : Fin 14 → Word w :=
  ![p₀ 0,p₀ 1,p₀ 2,p₀ 3,p₀ 4,layout,p₀ 6,p₀ 7,p₀ 8,p₀ 9,
    placementWord X termBase stride 0,placementWord X termBase stride 1,
    placementWord X termBase stride 2,placementWord X termBase stride 3]

/-- The dynamic operand is read from the cell written by the strict score comparison. -/
def selectedWords (p₀ : Fin 14 → Word w) (m : Memory w) : Fin 14 → Word w :=
  shrinkWords X termBase stride p₀ (m (origin X termBase stride+2))

/-- Assemble the eleven demand-worker operands from shrink geometry, the old outgoing incidence
array, the selected placement columns and the role-record destination. -/
def demandWords (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w) : Fin 11 → Word w :=
  ![p₀ 2,p₀ 0,p₀ 1,p₀ 3,0,T.actualOut,placementWord X termBase stride 1,
    placementWord X termBase stride 0,placementWord X termBase stride 2,
    placementWord X termBase stride 3,Fin.ofNat _ (roleBase X termBase stride)]

end CompressorRecords.SelectedArena

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScriptSnapshot
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The operands loaded by each actual compressor-script visit

The calendar and recipe compute an address and all public worker operands in
the current memory. The launcher copies these operands to the active frame,
increments the ordinal and preserves the row count. All addresses are derived
from the declared workspace layout.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockPlanner.Script

open BurstRAM DescriptorSpace Schedule
open scoped Fin.CommRing

variable {w : ℕ} (A : Script) (L : Layout) (base : Word w)
local notation "g₀" => arity A.catalog
local notation "P₀" => Workspace.ports g₀ base

/-- The row directory, active frame, and controller counter properties all
hold on the actual output of the calendar and its selected recipe. -/
theorem snapshot (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base)
    (fit : levelStart L 0 < 2^w) (m : Memory w) (j : Fin A.size)
    (room : (m (P₀).ordinal.val).val < directoryRows L) (live : m (P₀).ordinal.val < m (P₀).rows.val) :
    let entry := Online.rowInput A.plan P₀ m j
    let prepared := Directory.prepared A.catalog P₀ entry
    let visit := A.visit j
    entry (P₀).ordinal.val = m (P₀).ordinal.val ∧ entry (P₀).rows.val = m (P₀).rows.val ∧
      entry (P₀).tag.val = 0 ∧
      Directory.start A.catalog P₀ entry = operand A base m j visit.initial ∧
      Directory.bound A.catalog P₀ entry = operand A base m j visit.stop ∧
      Directory.words A.catalog P₀ j entry = (fun i => operand A base m j (visit.params i)) ∧
      Ready A.catalog j P₀ (fun i => operand A base m j (visit.params i)) (operand A base m j visit.stop) prepared ∧
      (prepared (P₀).ordinal.val).val = (m (P₀).ordinal.val).val+1 ∧
      prepared (P₀).rows.val = m (P₀).rows.val := by
  intro entry prepared visit
  have hdir : directoryBase L = base.val+(11+g₀) := by
    rw [hg,hb]
    simp only [directoryBase,plannerTag,frameBase]
    omega
  have hend : levelStart L 0 = directoryBase L + directoryRows L*(g₀+3) := by
    simp [levelStart,levelsBase,hg]
  have hfit : base.val + (11+g₀) < 2^w := by rw [← hdir]; omega
  obtain ⟨tag,ord,total,dir,bank⟩ := field_addresses g₀ base hfit
  have ot : (P₀).ordinal ≠ (P₀).tag := fun h => by have := congrArg Fin.val h; omega
  have tt : (P₀).rows ≠ (P₀).tag := fun h => by have := congrArg Fin.val h; omega
  have frame : Directory.FrameFits A.catalog P₀ := by
    refine ⟨by omega,fun i => ?_⟩
    have h := bank i
    constructor <;> intro he <;> have hh := congrArg Fin.val he <;> omega
  have high := OnlineFootprint.row_bound A L base hg hb fit m room
  have addrFit : (P₀).directory.val + (m (P₀).ordinal.val).val*(g₀+3) < 2^w := by
    have h := Nat.mul_le_mul_right (g₀+3) room
    rw [Nat.succ_mul] at h
    omega
  have addr := Directory.rowBase_val A.catalog P₀ m addrFit
  have away (k : Word w) (h : k ∈ [(P₀).tag,(P₀).ordinal,(P₀).rows]) :
      k.val < (Directory.rowBase A.catalog P₀ m).val ∨ (Directory.rowBase A.catalog P₀ m).val+(g₀+3) ≤ k.val := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> exact Or.inl (by omega)
  let st := operand A base m j visit.initial
  let stop := operand A base m j visit.stop
  let params := fun i => operand A base m j ((A.phase j).params i)
  have src := Online.computed_ready A.plan P₀ m j j st stop params frame ot tt
    (PhaseRecipe.recipe_address (A.phase j) ..) (PhaseRecipe.recipe_words (A.phase j) ..) (high.trans fit.le) away
  obtain ⟨eo,er,es,ready⟩ := src
  have eqParams : (fun u => params (Fin.castLE (params_le_arity A.catalog j) u)) =
      (fun i => operand A base m j (visit.params i)) := by
    funext i
    exact congrArg (operand A base m j) (A.phase_param j i)
  rw [eqParams] at ready
  have rt : entry (Directory.rowBase A.catalog P₀ entry).val = LiveStageLink.tagWord w j.succ :=
    (Controller.after_row_tag g₀ (P₀).data entry).symm.trans ready.1
  have actual := Directory.ready A.catalog P₀ entry j frame rt
  have entryLive : entry (P₀).ordinal.val < entry (P₀).rows.val := by
    rw [show entry (P₀).ordinal.val = _ from eo, show entry (P₀).rows.val = _ from er]
    exact live
  refine ⟨eo,er,by simp [entry,Online.rowInput,writeMemory],es,
    actual.2.1.symm.trans ready.2.1,actual.2.2.symm.trans ready.2.2,ready,?_,?_⟩
  · exact (Controller.after_row_ordinal_val g₀ (P₀).data entry ot entryLive).trans
      (congrArg (fun x : Word w => x.val+1) eo)
  · apply Eq.trans _ er
    apply Controller.after_row_outside g₀ (P₀).data entry
    · change (P₀).rows.val ≠ (P₀).ordinal.val; omega
    · exact Fin.val_ne_of_ne tt
    · intro i
      have h := bank i
      change (P₀).rows.val ≠ ((P₀).activeFrame+(i.val : Word w)).val
      omega

end CompressorRecords.BlockPlanner.Script

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two-pass native preimage directory following the selected role rows -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedFinish

open Compression BurstRAM PrimedStackRAM SelectedArena
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (term stride : Word w)

/-- The public operands for collecting preimages, including the placement data and the
addresses of the counts and rows. -/
abbrev params (shr : Fin 14 → Word w) := ShrinkPreimages.params X shr (counts X term stride) (rows X term stride)

/-- Evidence that the two preimage scans ran, produced the selected layout's directory,
preserved memory outside it, and incurred their stated cost. -/
structure Collected (shr : Fin 14 → Word w) (layout : Bool) (m : Memory w) (p : Passes w) : Prop where
  clear : let C := (template SliceRAM.clearOps 0).instantiate w (fun _ => counts X term stride)
    runSegment C.program 8 (some 0) m (List.replicate (ShrinkPreimages.newCount X) []) = some p.clear
  collect : let C := (template collectPreimage 3).instantiate w (params X term stride shr)
    runSegment C.program 23 (some 0) (p.middle m) (List.replicate (ShrinkPreimages.oldCount X) []) = some p.collect
  preimages : PreimagesAt (params X term stride shr) (ShrinkPreimages.place X layout) (p.final m) (ShrinkPreimages.oldCount X)
  directory : ShrinkPreimages.Directory X layout (counts X term stride) (rows X term stride) (p.final m)
  frame : ∀ j, j < countStart X term stride ∨ stop X term stride ≤ j → p.final m j = m j
  clearEnd : endState (some 0) p.clear = some (Fin.ofNat _ (ShrinkPreimages.newCount X))
  collectEnd : endState (some 0) p.collect = some (Fin.ofNat _ (ShrinkPreimages.oldCount X))
  clearCount : p.clear.length = ShrinkPreimages.newCount X
  collectCount : p.collect.length = ShrinkPreimages.oldCount X
  cost : RAMBuckets.cost Report.probes (p.clear++p.collect) = 2*ShrinkPreimages.newCount X+5*ShrinkPreimages.oldCount X

end CompressorRecords.SelectedFinish

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkLevelSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear external address ranges of a selected shrinking level

Each coefficient uses the fixed input and output degree exponents. The areas
for demand slices, surviving slices, and sorted slots can be assigned their
own table heads. The bound for the contiguous construction starts the supply
and slot arrays after the selected child-preimage rows.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkLevelSpace

open BurstRAM Compression Compression.PackingData Compression.ShrinkMotif
open SlotLevel ShrinkSlots

variable {a b g w : ℕ} (X : State a (packingLaneBits a g))

theorem selected_stop (term stride : Word w) :
    SelectedFinish.stop X term stride ≤ term.val+ShrinkOutput.motifCount
      X*stride.val+X.positions*selectedRate a := by
  change term.val+SelectedArena.motifs X*stride.val+3+4*(Fintype.card X.Base*2^(packingLaneBits
    a g))+
    4*ShrinkOutput.absoluteCount X+ShrinkPreimages.newCount
      X+(Fintype.card X.Base*2^(packingLaneBits a g)) ≤ _
  rw [selected_motifs X,positions_eq X,absolute_eq X,selectedRate]
  linarith only [X.positions_pos,packed_le X]

/-- The end of table zero with the actual allocated word head. Modulo conversion of
the head or stride can only decrease its natural value. -/
theorem table_zero (start stride : ℕ) :
    SelectedFinish.stop X (ShrinkInput.termHead (w := w) X start) (Fin.ofNat (2^w) stride) ≤
      start+X.positions*(termRate a stride+selectedRate a) := by
  let term := ShrinkInput.termHead (w := w) X start
  let step := Fin.ofNat (2^w) stride
  let M := ShrinkOutput.motifCount X
  have ht : term.val ≤ ShrinkInput.stop X start+2*M := Nat.mod_le ..
  have hs : step.val ≤ stride := Nat.mod_le ..
  have he := term_end X start stride
  change ShrinkInput.stop X start+2*M+M*stride ≤ _ at he
  have hc := selected_stop X term step
  change SelectedFinish.stop X term step ≤ term.val+M*step.val+X.positions*selectedRate a at hc
  linarith only [he,hc,ht,Nat.mul_le_mul_left M hs]

/-- The ordinary contiguous output build starts its new width arrays after every
retained input, then allocates its ordered slots. -/
theorem output_end (term stride : Word w) :
    let role := SelectedArena.roleBase X term stride
    let retained := SelectedFinish.stop X term stride
    ShrinkOutput.stop (b := b) X term.val stride.val role retained ≤
      retained+X.positions*(survivingRate a b+slotRate a b) := by
  intro role retained
  have hs : term.val+ShrinkOutput.motifCount X*stride.val ≤ role := by
    change _ ≤ term.val+SelectedArena.motifs X*stride.val+3+4*SelectedArena.positions X
    rw [selected_motifs X]; omega
  have hr : role+4*ShrinkOutput.absoluteCount X ≤ retained := by
    change _ ≤ role+4*ShrinkOutput.absoluteCount X+ShrinkPreimages.newCount
      X+ShrinkPreimages.oldCount X
    omega
  have hmax : ShrinkOutput.widthBase X term.val stride.val role retained = retained := by
    unfold ShrinkOutput.widthBase
    rw [max_eq_right hr,max_eq_right ((hs.trans (Nat.le_add_right ..)).trans hr)]
  let width := ShrinkOutput.widthBase X term.val stride.val role retained
  let slot := ShrinkOutput.slotsBase X width (levelShape (b := b) X)
  have hw := surviving_end (b := b) X width
  have hc := slot_end (b := b) X role slot
  change ShrinkOutput.stop (b := b) X term.val stride.val role retained ≤
    slot+X.positions*slotRate a b at hc
  change slot ≤ width+X.positions*survivingRate a b at hw
  change width = retained at hmax
  linarith only [hc,hw,hmax]

theorem resident_end (first : ℕ) :
    (ShrinkResidentLayout.layout X first).endAddr ≤ first+X.positions*residentRate a := by
  let P := ShrinkPreimages.newCount X
  change first+SelectedArena.motifs X*4+P+SelectedArena.motifs X*4+SelectedArena.motifs
    X*6+P+SelectedArena.motifs X*6 ≤ _
  rw [selected_motifs X,residentRate]
  dsimp only [P]; linarith only [packed_le X,motif_le X]

variable {k : Type*} [_root_.Field k]

/-- The contiguous shrinking branch is housed in a single linear-capacity arena.
The same uniform factor also bounds each of the separate slice and slot tables. -/
theorem packed_ends (S : BlockSchedule k) (i : Fin S.steps) {g : ℕ}
    (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g))
    (start ab supply slots : ℕ) (w : ℕ) :
    let a := S.degreeExponent i.castSucc
    let b := S.degreeExponent i.succ
    let s := levelShape (b := b) X
    let term := ShrinkInput.termHead (w := w) X start
    let stride := Fin.ofNat (2^w) 10
    let role := SelectedArena.roleBase X term stride
    let selected := SelectedFinish.stop X term stride
    let size := X.positions*tableFactor S
    ShrinkInput.stop X start ≤ start+size ∧ ShrinkInput.termEnd X start 10 ≤ start+size ∧
      selected ≤ start+size ∧ ShrinkOutput.stop (b := b) X term.val stride.val role selected ≤
        start+size ∧
      ab+ShrinkTermSelection.bundles X*IndexedStarts.capacity (2^(Shrink.colors a)*2^a/4)
        (ShrinkRankSpace.cap a) ≤ ab+size ∧
      ShrinkOutput.slotsBase X supply s ≤ supply+size ∧ finish s
        (ShrinkOutput.heads s role slots) ≤ slots+size := by
  intro a b s term stride role selected size
  have hi := input_stop X start
  have ht := term_end X start 10
  have hp := table_zero (w := w) X start 10
  have ho := output_end (b := b) X term stride
  have ha := ab_end X ab
  have hs := surviving_end (b := b) X supply
  have hw := slot_end (b := b) X role slots
  have hf : X.positions*levelRate a b ≤ size := Nat.mul_le_mul_left _ (levelRate_le_tableFactor S i)
  change selected ≤ start+X.positions*(termRate a 10+selectedRate a) at hp
  change ShrinkOutput.stop (b := b) X term.val stride.val role selected ≤
    selected+X.positions*(survivingRate a b+slotRate a b) at ho
  unfold levelRate at hf
  have input : inputRate a ≤ termRate a 10 := Nat.le_add_right ..
  have inputWords := Nat.mul_le_mul_left X.positions input
  dsimp only [a,b,s] at *
  simp only [Nat.mul_add] at hf hp ho
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

/-- The resident arrays may follow the chosen preimage rows in table zero or
occupy their own table. The fixed schedule rate covers either address convention. -/
theorem resident_table (S : BlockSchedule k) (i : Fin S.steps) {g : ℕ}
    (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g))
    (start separate w : ℕ) :
    let term := ShrinkInput.termHead (w := w) X start
    let stride := Fin.ofNat (2^w) 10
    let next := SelectedFinish.stop X term stride
    let size := X.positions*tableFactor S
    (ShrinkResidentLayout.layout X next).endAddr ≤ start+size ∧
      (ShrinkResidentLayout.layout X separate).endAddr ≤ separate+size := by
  intro term stride next size
  have h := table_zero (w := w) X start 10
  change next ≤ _ at h
  have hr := resident_end X next
  have hs := resident_end X separate
  have hf := Nat.mul_le_mul_left X.positions (levelRate_le_tableFactor S i)
  unfold levelRate at hf
  change _ ≤ size at hf
  simp only [Nat.mul_add] at hf h
  exact ⟨by omega,by omega⟩

end CompressorRecords.ShrinkLevelSpace

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPassTimeline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k}

/-- Contiguous script window occupied by the located pass's visits within its block. -/
def Located.window (z : Located S.steps) (B : S.Templates) :
    Window (BlockProgram.script B) (z.visits B) := by
  cases z with | mk t p =>
    cases p with
    | shrink i => exact BlockGroups.shrinkWindow B i
    | refresh => exact BlockGroups.refreshWindow B

/-- Absolute directory ordinal of the first visit, accounting for initialization, preceding
blocks, and the within-block offset. -/
def Located.first (z : Located S.steps) (B : S.Templates) :=
  (BlockProgram.script B).initial.length + z.block * (BlockProgram.script B).block.length + (z.window B).before.length

/-- First directory ordinal following the last visit of this pass occurrence. -/
def Located.finish (z : Located S.steps) (B : S.Templates) := z.first B + (z.visits B).length

/-- The listed pass windows meet consecutively and span exactly the supplied start and finish
ordinals. -/
def Consecutive (B : S.Templates) (start : ℕ) : List (Located S.steps) → ℕ → Prop
  | [], stop => start = stop
  | z :: zs, stop => z.first B = start ∧ Consecutive B (z.finish B) zs stop

end CompressorRecords.PassTimeline

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockLevelFit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical endpoints of selected shrink and refresh substeps

The static table dimensions of the block program fit the actual graph
at any level having at most the initially reserved number of positions.
Each exclusive endpoint stays within its named table, before the next
level and strictly below the machine word modulus.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockLevelFit

open BurstRAM Compression DescriptorSpace ShrinkSlots SlotLevel

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (base positions blocks : ℕ)

variable {L : Layout} (level : Fin L.levels)
local notation "head" => tableStart L level.val

/-- All seven packed arenas and both resident placements use the native
indices of the actual shrink calendar. Table zero also admits the contiguous
output and resident variants. -/
theorem shrink (physical : L = BlockProgram.layout B base positions blocks) (i : Fin S.steps) {g : ℕ}
    (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g))
    (size : X.positions ≤ positions) (fit : endAddress L < 2^w) :
    let a := S.degreeExponent i.castSucc
    let b := S.degreeExponent i.succ
    let sh := levelShape (b := b) X
    let term := ShrinkInput.termHead (w := w) X (head 0)
    let stride := Fin.ofNat (2^w) 10
    let role := SelectedArena.roleBase X term stride
    let selected := SelectedFinish.stop X term stride
    Endpoint w L level.val 0 (ShrinkInput.stop X (head 0)) ∧
      Endpoint w L level.val 0 (ShrinkInput.termEnd X (head 0) 10) ∧
      Endpoint w L level.val 0 selected ∧
      Endpoint w L level.val 0 (ShrinkOutput.stop (b := b) X term.val stride.val role selected) ∧
      Endpoint w L level.val 1 (head 1+ShrinkTermSelection.bundles X*
        IndexedStarts.capacity (2^(Shrink.colors a)*2^a/4) (ShrinkRankSpace.cap a)) ∧
      Endpoint w L level.val 2 (ShrinkOutput.slotsBase X (head 2) sh) ∧
      Endpoint w L level.val 3 (finish sh (ShrinkOutput.heads sh role (head 3))) ∧
      Endpoint w L level.val 0 (ShrinkResidentLayout.layout X selected).endAddr ∧
      Endpoint w L level.val 5 (ShrinkResidentLayout.layout X (head 5)).endAddr := by
  intro a b sh term stride role selected
  have capacity : X.positions * ShrinkLevelSpace.tableFactor S ≤ tableWords L := by
    rw [physical]
    unfold tableWords slotCapacity
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul size (BlockProgram.field_rates B base positions blocks).1
  have tables : L.shape.tables = 6 := physical ▸ rfl
  have bound (j : Fin 6) {n : ℕ}
      (h : n ≤ head j + X.positions*ShrinkLevelSpace.tableFactor S) : Endpoint w L level.val j n :=
    endpoint level (tables.symm ▸ j.isLt) (h.trans (Nat.add_le_add_left capacity _)) fit
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := ShrinkLevelSpace.packed_ends S i X (head 0) (head 1) (head 2) (head 3) w
  obtain ⟨r₀,r₅⟩ := ShrinkLevelSpace.resident_table S i X (head 0) (head 5) w
  exact ⟨bound 0 h₁,bound 0 h₂,bound 0 h₃,bound 0 h₄,bound 1 h₅,bound 2 h₆,bound 3 h₇,bound 0 r₀,bound 5 r₅⟩

end CompressorRecords.BlockLevelFit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyVisitWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Six consecutive native visits that compute the shrinking directory

The tag projection and zero publication precede the color directory. Both
offset visits begin in the post-memory of the color reader. Each packet keeps
its exact native program, public parameters, cursor interval and choice tapes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyVisit

open BurstRAM PrivateRAM Compression BlockPlanner PhaseRecipe Greedy GreedyArena
open scoped Fin.CommRing

variable {w a g z : ℕ} {X : GreedyArena.ShrinkingState a g} {T : IncidenceDirectory w}
  {m : Memory w} (r : GreedyArena.Run X T z m)

/-- Evidence that the native stage produces the stated reports from its input memory and
advances to its prescribed stop cursor. -/
structure Source (shape : DescriptorSpace.Shape) (step : ℕ) (origin : Expr) (j : Stage)
    (input : Memory w) (reports : List (Report w)) : Prop where
  native : runSegment (((visit shape step a origin j).worker.table.instantiate w (params r shape step origin j)).program)
    (fuel a j) (some (start r j)) input (choices X j) = some reports
  progress : SourceOnline.Progress (stop r j) (start r j) reports

end CompressorRecords.GreedyVisit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedStage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological layout, position and demand-record passes

After the selected motif records have been written, compare their two layout
scores. Use the resulting memory word as the placement scan's operand, then use
the newly written positions and the original incidence table to materialize the
absolute A/B/D/CD directory. The three groups of calls occupy consecutive,
disjoint workspace intervals.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedStage

open Compression BurstRAM BurstRAM.PrivateRAM PrimedStackRAM ShrinkMotif
open SelectedArena
open scoped Fin.CommRing Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))
variable (term stride selectors : Word w) (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w)

/-- The score writes, old-position scan, and final old-arc scan all run in this same memory. -/
structure Execution (mem : Memory w) (p : Passes w) : Prop where
  scores : TermScores.run (scoreTables X term stride selectors) (motifs X)
      (List.ofFn SelectedScore.axes) mem = some p.scores
  positions : let pub := selectedWords X term stride p₀ (p.afterScores mem)
    let M := (template ShrinkRAM.visit 0).instantiate w pub
    runSegment M.program 65 (some 0) (p.afterScores mem) (List.replicate (SelectedArena.positions X) []) = some p.positions
  roles : let M := (template DemandRAM.visit 0).instantiate w (demandWords X term stride p₀ T)
    runSegment M.program 65 (some 0) (p.afterPositions mem) (List.replicate (DemandRAM.oldCount X) []) = some p.roles
  incidenceBeforeRoles : T.ActualColumns X (p.afterPositions mem)

/-- The workspace cells still available after constructing the old-arc record table. -/
structure Stored (s : SelectedScore.Selection B X) (mem : Memory w) (p : Passes w) : Prop where
  chosen : (p.final mem) (origin X term stride+2) =
    ((X.packingData.shrinkTermLayout B.shrink X.shrinkNumber X.packingWidth s).toNat : Word w)
  placement : ShrinkRAM.PlacementColumns X.slots X.baseIndex
    (selectedWords X term stride p₀ (p.afterScores mem))
    (X.packingData.shrinkTermLayout B.shrink X.shrinkNumber X.packingWidth s) (p.final mem)
  placementBeforeRoles : ShrinkRAM.PlacementColumns X.slots X.baseIndex
    (selectedWords X term stride p₀ (p.afterScores mem))
    (X.packingData.shrinkTermLayout B.shrink X.shrinkNumber X.packingWidth s) (p.afterPositions mem)
  roles : DemandRAM.RoleColumns X (X.packingData.shrinkTermLayout B.shrink X.shrinkNumber X.packingWidth s)
    (roleBase X term stride) (p.final mem)
  frame : ∀ j, j<origin X term stride ∨ endAddr X term stride ≤ j → p.final mem j = mem j

end CompressorRecords.SelectedStage

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedFinish
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the selected term and its complete preimage directory

The new arrays are allocated after the old-arc role table. Clearing the
counts and appending children therefore preserves the chosen term, layout,
placement and role records at their original addresses.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedFinish

open Compression BurstRAM ShrinkMotif SelectedArena
open PairSimulation.LocalHistory PairSimulation.TraversalRows
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))
variable (term stride selectors : Word w) (p₀ : Fin 14 → Word w) (s : SelectedScore.Selection B X)
variable (mem : Memory w) (p : SelectedStage.Passes w)

/-- The shrink-worker operand vector using the chosen-layout word actually stored by the
completed score passes. -/
abbrev shr := selectedWords X term stride p₀ (p.afterScores mem)

/-- All physical artifacts of the selected shrinking branch, after the two
new native passes in their chronological memory. -/
structure Built (q : Passes w) : Prop where
  raw : Collected X term stride (shr X term stride p₀ mem p) (chosen B X s) (p.final mem) q
  chosenCell : q.final (p.final mem) (origin X term stride+2) = ((chosen B X s).toNat : Word w)
  placement : ShrinkRAM.PlacementColumns X.slots X.baseIndex (shr X term stride p₀ mem p)
    (chosen B X s) (q.final (p.final mem))
  roles : DemandRAM.RoleColumns X (chosen B X s) (roleBase X term stride) (q.final (p.final mem))
  terms : SelectedScore.Stored B X s (SelectedScore.headAt X (scoreTables X term stride selectors))
    (q.final (p.final mem))
  frame : ∀ j, j < origin X term stride ∨ stop X term stride ≤ j → q.final (p.final mem) j = mem j

end CompressorRecords.SelectedFinish

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed output workers after a selected shrinking pass

The four role programs read the layout bit, dense-to-absolute motif table,
and selected term fields from one post-selection memory. The slot passes
consume their absolute width rectangle. Their complete trace preserves
the preimage directory and gives the next state's six incidence columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif MotifBlocks MotifGrid
open BurstRAM SlotLevel ShrinkSlots ShrinkSliceSweep SurvivingNative
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {a b g w : ℕ} {δ : ℝ}
variable (B : S.Templates) (X : State a (packingLaneBits a g))
variable (ready : Ready (2^a) (Shrink.colors a) (2^b) δ) (sel : SelectedScore.Selection B X)
variable (term stride abs : Word w)

local notation "sh" => levelShape (b := b) X
local notation "role" => SelectedArena.roleBase X term stride
local notation "keepEnd" => SelectedFinish.stop X term stride
local notation "side" => SelectedFinish.chosen B X sel

local notation "bankAt" => splitBank (b := b) X B.shrink sel term stride.val role
local notation "sizesAt" => fun floor : ℕ => selected X.packingData X.shrinkNumber (Shrink.packedIndex X.baseIndex)
  (bankAt floor) B.shrink X.packingWidth sel

/-- The actual fixed controls and final readback on one selected branch. -/
structure Complete (cap : ℕ) (mem : Memory w) (p : Passes w) (floor : ℕ := keepEnd)
    (slotStart : ℕ := (slotHeads (b := b) X term.val stride.val role floor).role) : Prop where
  sweep : SurvivingPass.Roles (bankAt floor) (sizesAt floor) (fun t => program (bankAt floor) t abs (layoutWord X term stride)) (fun _ => cap)
    (fun t => SurvivingNative.Site (bankAt floor) t abs (layoutWord X term stride)) (List.finRange 4) mem p.postWidths p.widthRows
  construction : Constructed X B.shrink ready sel term stride.val role floor mem p.postWidths p.slots slotStart
  preimages : ShrinkPreimages.Directory X side (SelectedFinish.counts X term stride) (SelectedFinish.rows X term stride) p.final
  directory : MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber abs p.final
  replay : after mem (eventLog p.reports) = p.final
  probes : RAMBuckets.cost Report.probes p.reports = 18*(motifCount X*(bankAt floor).stride)+slotProbes sh
  rowCounts : p.widthRows.map List.length = List.ofFn (fun t => motifCount X*(bankAt floor).subdiv t)

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkAllocatedTables
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Separate AB, surviving-width and ordered-slot tables in the physical block

The block calendar builds the AB intersections before its four surviving
role scans. Each table has its own advised base address. The incidence
directory, endpoint lists, and both kinds of interval descriptors are
readable in the same final memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif MotifBlocks MotifGrid
open BurstRAM PhaseRecipe ShrinkSliceSweep ShrinkBlockInputs SlotLevel ShrinkSlots
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} {δ : ℝ} (X : State (a i) (packingLaneBits (a i) g))
variable (ready : Ready (2^(a i)) (Shrink.colors (a i)) (2^(b i)) δ) (sel : SelectedScore.Selection B X)
variable (term stride abs : Word w) (T : IncidenceDirectory w) (start : ℕ)

local notation "role" => SelectedArena.roleBase X term stride
local notation "ns" => ShrinkBundlePlan.thickCount (a i)
local notation "nt" => ShrinkBundlePlan.cap (a i)
local notation "z" => ShrinkInput.plan X start
local notation "sitesOrd" => Shrink.packedIndex (a := a i) (g := g) X.baseIndex
local notation "thick" => ShrinkInput.thickBank X T start
local notation "cd" => ShrinkInput.cdBank X T start
local notation "pieces" => ShrinkInput.piecesBank X T start
local notation "chosenSide" => SelectedFinish.chosen B X sel
local notation "bankAt" => splitBank (b := b i) X B.shrink sel term stride.val role

/-- Readbacks inherited by the AB and surviving-width workers from the
term, placement and preimage passes. -/
structure Resident (width : ℕ) (mem : Memory w) : Prop where
  demand : DemandWidths.Stored X.packingData sitesOrd X.packingWidth X.shrinkOrder X.shrinkNumber thick cd pieces mem
  directory : MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber abs mem
  terms : Terms X.packingData X.shrinkNumber sitesOrd (bankAt width) B.shrink X.packingWidth sel mem
  roles : DemandRAM.RoleColumns X chosenSide role mem
  chosen : mem (SelectedArena.origin X term stride+2) = ((chosenSide).toNat : Word w)
  preimages : ShrinkPreimages.Directory X chosenSide (SelectedFinish.counts X term stride) (SelectedFinish.rows X term stride) mem

variable {F : DescriptorSpace.Shape} {origin abArena : Expr} {pub : Fin 5 → Word w} {state : Word w} {ref : Memory w}

/-- The chronological AB and remaining passes build all three tables, preserve memory outside
the AB bank during its construction, and replay to the claimed final memory. -/
structure CompleteTables (I : ShrinkABSliceRecipe.Inputs) (pub : Fin 5 → Word w) (state : Word w) (ref : Memory w)
    (first width slotStart cap : ℕ) (mem : Memory w) (r : TablesRun w) : Prop where
  abRun : SourceWalk (ShrinkABSliceRecipe.Source I pub state ref (z).B cap) (ShrinkABSliceRecipe.phases ns nt)
    mem r.intersections
  abFrame : ∀ x, x < first ∨ first+(z).B*IndexedStarts.capacity ns nt ≤ x → r.postAB mem x = mem x
  remainder : Complete B X ready sel term stride abs cap (r.postAB mem) r.remainder width slotStart
  abFields : ABFields i X first r.final
  replay : after mem (eventLog r.reports) = r.final

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsChosenGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shrinking geometry after an admitted native term stream

The term pass writes each CD motif's grid row, repetition count and eight payload
widths. Its post-memory goes directly into the comparison, chosen placement,
absolute role scan, and bounded preimage builder. All previously written term rows
remain accessible at their original motif ordinals throughout.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ChosenGeometry

open Compression BurstRAM ShrinkMotif SelectedArena
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))
variable (dense term stride selectors : Word w) (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w)
variable (cap : ℕ) (s : SelectedScore.Selection B X) (before : Memory w) (terms : List (Report w))

/-- Execution and readback evidence for constructing the chosen geometry from the admitted
terms, including probe and scan costs. -/
structure Run (r : Construction w) : Prop where
  placed : SelectedStage.Execution X term stride selectors p₀ T (after before (eventLog terms)) r.placed
  selected : SelectedStage.Stored B X term stride p₀ s (after before (eventLog terms)) r.placed
  geometry : SelectedFinish.Built B X term stride selectors p₀ s (after before (eventLog terms)) r.placed r.children
  scores : r.placed.scores.length = 8*motifs X+2
  scoreProbes : RAMBuckets.probeCount Report.probes r.placed.scores = 32*motifs X+5
  placementCost : RAMBuckets.cost Report.probes r.placed.positions = 9*positions X
  roleCost : RAMBuckets.cost Report.probes r.placed.roles = 11*DemandRAM.oldCount X

end CompressorRecords.ChosenGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledRetention
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Readbacks after the shrinking slot packets and the canonical incidence copy

The six copy workers write at the next level. The current level retains the
old demand and selected terms in table zero, the two slice directories in
tables one and two, the ordered endpoint table in table three and both
resident directories in table five.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule ShrinkBlockInputs
open ShrinkSlots SlotLevel SourceOnline
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (base : Word w) (positions blocks t : ℕ)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "blockStart" => Script.levelsPerBlock prog*t
local notation "old" => blockStart+i.val
local notation "nxt" => blockStart+(i.val+1)
local notation "tab" => (fun j : Fin 6 => tableBase L old j)
local notation "term" => ShrinkInput.termHead (w := w) X (tab 0)
local notation "ids" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X (tab 0)) w
local notation "step" => (10 : Word w)
local notation "role" => SelectedArena.roleBase X term step
local notation "sh" => levelShape (b := b i) X
local notation "h" => heads sh role (tab 3)
local notation "side" => SelectedFinish.chosen B X sel
local notation "Y" => X.shrinkNext B.shrink (S.shrink i) sel
local notation "dst" => packedIncidence L w nxt (actualCount sh)

/-- All shrinking directories in the packet memory immediately following Part 8. -/
structure ScheduledReadbacks (T : IncidenceDirectory w) (out : Memory w) : Prop where
  resident : Resident B i X sel term step ids T (tab 0) (tab 2) out
  slices : SliceReadbacks B i X sel term step (tab 1) (tab 2) out
  ordered : Build.OrderedTables X (S.shrink i) side h out
  hidden : HiddenReadbacks B i X sel base positions blocks t out
  incidence : (dst).Represents Y out

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshEmitSources
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source packets of a complete refresh occurrence -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshEmit

open BurstRAM BlockPlanner Compression DescriptorSpace PassTimeline Schedule SourceOnline
open ScheduledTrace PairSimulation.TraversalRoles PairSimulation.LocalHistory PortRefresh
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable (f : B.Entry → R) (hf : B.IsSolution f) {g w : ℕ} (base : Word w)
variable (positions blocks t cap n : ℕ) (initial : TaggedLayer) (initialFrame : Fin 8 → Word w)
variable (past : List (SelectedLevel B f hf)) (X : State S.portExponent (S.portExponent + g))

local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "loc" => (Located.mk t (Pass.refresh (steps := S.steps)))
local notation "start" => Located.first loc B
local notation "o" => PassOrigin.refresh (B := B) (f := f) (hf := hf) X
local notation "hc" => And.left (S.port_bound.connected_and_pos S.port_order)
local notation "he" => Nat.two_pow_pos S.expanderExponent
local notation "Choice" => Refresh.DyadicRefreshChoice X S.graph he hc B.refresh
local notation "P" => SourceOnline.Packet scr w
local notation "logs" => (fun ps : List P => List.flatMap SourceWalk.Packet.reports ps)
local notation "hr" => ScheduledRates.headerRate (BlockProgram.geometry B)
  (Scalars.Pass.refresh S.portExponent (S.degreeExponent 0) S.expanderExponent)
local notation "cr" => Build.chargeFactor S.graph he hc B.refresh
  (LevelRecipe.Shape.ties (RefreshBlockPlan.shape B))
local notation "res" =>
  CompiledResident.resident B f hf base positions blocks n initial initialFrame

/-- All branches begin at the same completed preparation. The only choice
packet is the native motif selector, with the term's own encoded choices. -/
structure Sources (encode : Choice → List Bool) (m : Memory w) (hs ds : List P)
    (term : Choice → P) (tail : Choice → List P) : Prop where
  before : RefreshBefore.Before B f hf base positions blocks t X cap m hs ds
  first : SourceOnline.Group scr L base cap start (directoryRows L) m (hs ++ ds)
  middle : ∀ c, SourceOnline.Group scr L base cap (start + (hs ++ ds).length) (directoryRows L)
    (post m (hs ++ ds)) [term c]
  last : ∀ c, SourceOnline.Group scr L base cap (start + (hs ++ ds).length + 1) (directoryRows L)
    (term c).output (tail c)
  termBits : ∀ c, (term c).stage.choices = List.ofFn (workerTapes o w c)
  emptyTail : ∀ c, ∀ p ∈ tail c, p.stage.choices = List.replicate p.stage.choices.length []
  lengths : ∀ c, start + (hs ++ ds).length + 1 + (tail c).length = (loc).finish B
  stored : ∀ c, res (past ++ [RefreshPlacement.selectedLevel B f hf X c (encode c)])
    (Refresh.dyadicRefreshNext X S.graph he hc B.refresh S.port_order (And.right S.degree_bounds) c)
    (post (term c).output (tail c))
  rawCharge : ∀ c, RAMBuckets.cost Report.probes (logs ((hs ++ ds) ++ term c :: tail c)) ≤
    hr + cr * X.positions + X.positions * (18 * 2 ^ (S.degreeExponent 0) + 4) + 27

end CompressorRecords.RefreshEmit

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledResidents
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hidden and map directories on a selected shrinking branch

The twelve resident visits consume the score bit, role columns and compact
absolute-ID table on the same branch that chose the terms. The six header
writes precede the two slice calendars, with all their scratch inputs intact.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScheduledShrink

open BurstRAM Compression ShrinkBlockInputs DescriptorSpace SourceOnline BlockPlanner
open ShrinkResidentRun ShrinkResidentLayout ShrinkOutput SlotLevel ShrinkSlots
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (base : Word w) (positions blocks round : ℕ)
local notation "prog" => BlockProgram.script B
local notation "space" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (Schedule.arity (Script.catalog prog)) base
local notation "first₀" => Script.levelsPerBlock prog * round
local notation "old₀" => first₀+i.val
local notation "next₀" => old₀+1
local notation "tab" => tableBase space old₀
local notation "head₀" => levelStart space old₀
local notation "start₀" => tableBase space old₀ (0 : Fin 6)
local notation "term" => ShrinkInput.termHead (w := w) X start₀
local notation "abs₀" => ShrinkResidentPackets.absoluteWord (w := w) X start₀
local notation "T" => packedIncidence space w old₀ (DemandRAM.oldCount X)
local notation "side₀" => SelectedFinish.chosen B X sel
local notation "sh" => levelShape (b := b i) X
local notation "Pkt" => SourceOnline.Packet prog w
local notation "heads₀" => PortRefresh.TraversalHeaders.HeadBank space old₀ (DemandRAM.oldCount X)
local notation "heads₁" => PortRefresh.TraversalHeaders.HeadBank space next₀ (actualCount sh)

/-- Certifies the twelve resident visits of a selected shrink branch. Their final memory
contains both per-site directories and their six header pointers, while preserving the data
needed by the following slice scans. -/
structure Residents (cap : ℕ) (mem : Memory w) (ps : List Pkt) : Prop where
  group : Group prog space base cap ((prog).initial.length+round*(prog).block.length+(BlockIndex.earlier B i).length+36)
    (directoryRows space) mem ps
  indices : ps.map (fun p => p.stage.phase) = (ShrinkResidentPackets.window B i).indices
  length : ps.length = 12
  tapes : ps.flatMap (fun p => p.stage.choices) = List.replicate (ShrinkResidentLayout.layout X (tab (5 : Fin 6))).calls []
  cost : RAMBuckets.cost Report.probes (ps.flatMap SourceWalk.Packet.reports) =
    (ShrinkResidentLayout.layout X (tab (5 : Fin 6))).charge
  published : ∀ j : Fin 6, post mem ps (head₀+(30+j.val)) =
    (ShrinkResidentsPlan.headValues (ShrinkResidentLayout.layout X (tab (5 : Fin 6))) j : Word w)
  preserved : ∀ x, ¬ ShrinkResidentPackets.Mutable (ShrinkResidentPackets.values (ShrinkResidentPackets.plan B i)
    X (tab (5 : Fin 6)) head₀ abs₀ (ShrinkResidentPackets.roleWord X start₀) side₀) x → post mem ps x = mem x
  directories : ∀ maps : Bool, ShrinkHistoryRows.Directory (ShrinkResidentDirectory.oldOrder X maps)
    (ShrinkHistoryRows.packedOrder X) (ShrinkResidentDirectory.place X maps side₀)
    (outputBank X (tab (5 : Fin 6)) maps) (post mem ps)
  rows : post mem ps (pt).rows.val = (directoryRows space : Word w)
  pitch : post mem ps ((pt).directory-1).val = (levelWords space : Word w)
  header : ShrinkHeaderReads.Header i X T start₀ space first₀ (post mem ps)
  oldHeads : heads₀ (post mem ps)
  nextHeads : heads₁ (post mem ps)
  tables : ShrinkOutput.Resident B i X sel term 10 abs₀ T start₀ (tab (2 : Fin 6)) (post mem ps)

end CompressorRecords.ScheduledShrink

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSurvivingPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The four surviving-width packets in a shrinking block

Each role's native worker reads the chosen bit at the common score address,
the absolute arc ID and the two term words. It writes the balanced subdivision
width and its interval references in table two. The four chronological packets
retain the original reports and start in the memory produced by the AB scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SurvivingPackets

open BurstRAM Compression PhaseRecipe BlockPlanner DescriptorSpace Schedule SourceTransport
open ShrinkSliceSweep ShrinkBlockInputs SurvivingNative
open scoped Fin.CommRing

variable {w n A : ℕ} {L : Layout} {D : ℕ → Prop} {pub : Fin 5 → Word w} {st : Word w}

section Physical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (inc : IncidenceDirectory w)
variable (base : Word w) (positions blocks round : ℕ)

local notation "scr" => BlockProgram.script B
local notation "geom" => BlockProgram.geometry B
local notation "V" => BlockSlices.surviving B geom i (BlockProgram.arena B i.val 0) (BlockProgram.arena B i.val 2)

/-- The four surviving-width visits for the supply roles, placed in the script immediately
after the AB intersection scans. -/
abbrev window : Window scr V := BlockGroups.shrink B i 7

end Physical
end CompressorRecords.SurvivingPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four post-selection groups of a physical shrinking substep

On each admitted branch the hidden/map directory visits precede the AB
intervals, the four surviving-role scans and the ordered-slot/copy visits.
The AB and surviving packets use the actual reports of the same three-table
construction. The final memory carries the new canonical incidence directory
and all old-level data read by the backward traversal.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScheduledShrink

open BurstRAM Compression ShrinkBlockInputs DescriptorSpace SourceOnline BlockPlanner ShrinkOutput
open SlotLevel ShrinkSlots ShrinkSliceSweep
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (base : Word w) (positions blocks round : ℕ)
local notation "prog" => BlockProgram.script B
local notation "space" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (Schedule.arity (Script.catalog prog)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first₀" => Script.levelsPerBlock prog * round
local notation "old₀" => first₀+i.val
local notation "next₀" => old₀+1
local notation "tab" => (fun j : Fin 6 => tableBase space old₀ j)
local notation "st₀" => (levelStart space first₀ : Word w)
local notation "term" => ShrinkInput.termHead (w := w) X (tab 0)
local notation "abs₀" => ShrinkResidentPackets.absoluteWord (w := w) X (tab 0)
local notation "T" => packedIncidence space w old₀ (DemandRAM.oldCount X)
local notation "sh" => levelShape (b := b i) X
local notation "Pkt" => SourceOnline.Packet prog w
local notation "I" => BlockSlices.abInputs i (BlockProgram.arena B i.val 0) (BlockProgram.arena B i.val 1)
local notation "part₅" => ShrinkResidentPackets.window B i
local notation "part₆" => BlockSlices.abWindow B i
local notation "part₇" => SurvivingPackets.window B i
local notation "part₈" => BlockGroups.shrink B i 8
local notation "h" => ShrinkOutput.heads sh (SelectedArena.roleBase X term (10 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (tab 3)
local notation "Y" => X.shrinkNext B.shrink (S.shrink i) sel
local notation "dst" => packedIncidence space w next₀ (actualCount sh)

/-- A consecutive trace and the native reports consumed by its calendar windows. -/
structure Output (cap : ℕ) (input : Memory w) (ps₅ ps₆ ps₇ ps₈ : List Pkt) (r : TablesRun w) : Prop where
  residents : Residents B i X sel base positions blocks round cap input ps₅
  tables : CompleteTables B i X (S.shrink i) sel term 10 abs₀ (tab 0) I pub st₀ (post input ps₅)
    (tab 1) (tab 2) (tab 3) cap (post input ps₅) r
  abReports : ps₆.flatMap SourceWalk.Packet.reports = r.intersections
  widthReports : ps₇.flatMap SourceWalk.Packet.reports = r.remainder.widthRows.flatten
  slotReports : ps₈.flatMap SourceWalk.Packet.reports = r.remainder.slots.all ++
    CopyIncidence.reports Y (directory sh h w) dst CopyIncidence.allColumns
      (after r.remainder.postWidths (eventLog r.remainder.slots.all))
  group : Group prog space base cap ((prog).initial.length+round*(prog).block.length+(BlockIndex.earlier B i).length+36)
    (directoryRows space) input (((ps₅++ps₆)++ps₇)++ps₈)
  indices : (((ps₅++ps₆)++ps₇)++ps₈).map (fun p => p.stage.phase) =
    (((part₅).indices++(part₆).indices)++(part₇).indices)++(part₈).indices
  postWidth : post input ((ps₅++ps₆)++ps₇) = r.remainder.postWidths
  readbacks : ScheduledReadbacks B i X sel base positions blocks round T (post input (((ps₅++ps₆)++ps₇)++ps₈))

end CompressorRecords.ScheduledShrink

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_DemandCoordinates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four demand endpoints of the selected six-party input -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication VPVNP Compression Compression.ShrinkMotif NetworkKernel PairSimulation
open LocalHistory MapResidentRows MotifEntry
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkCallDemandCells (input_bits)
open scoped Classical
noncomputable section

variable {a g : ℕ} (X : State a (packingLaneBits a g)) (layout : Bool) (m : X.packingData.Motif)
local notation "P" => X.packingData

set_option maxHeartbeats 900000 in
/-- The old-demand gather yields the binary coordinates passed to the
selected local map at each incident source and target. -/
theorem demand_coordinates (j : Fin 6) (v : Site X) (loc : (P).shrinkPartySite layout m j = v)
    (old : Placed ((P).shrinkPlace layout) ((P).oldWireNetwork X.packingWidth).Half v)
    (bits : Bool → Bool → Bits.Word)
    (ab : ∀ dir (h : v = packedSiteEquiv (ShrinkOldHalves.abSite X m dir)),
      bits dir false = List.ofFn (ShrinkAB.operand (P) X.shrinkNumber X.shrinkOrder X.packingWidth ⟨m,rfl⟩
        (State.two_le_packingColors _) (Nat.two_pow_pos _) (ShrinkOldHalves.abData X layout m dir
          ((P).shrinkPlacedHalf X.packingWidth layout _ h old))))
    (c : ∀ h : v = packedSiteEquiv ((P).placement layout ((P).C m)), bits false true =
      List.ofFn ((P).localCWord X.packingWidth layout m ((P).shrinkPlacedHalf X.packingWidth layout _ h old)))
    (d : ∀ h : v = packedSiteEquiv ((P).roleD layout m), bits true true =
      List.ofFn ((P).localDWord X.packingWidth layout m ((P).shrinkPlacedHalf X.packingWidth layout _ h old))) :
    let arg := (P).shrinkLocalDemandArg (State.two_le_packingColors _) (Nat.two_pow_pos _)
      X.shrinkNumber X.shrinkOrder X.packingWidth layout m j (loc.symm ▸ old)
    (∀ e (h : j = demandSource e), bits false e = List.ofFn (inputBits (arg.1 e h))) ∧
      (∀ e (h : j = demandTarget e), bits true e = List.ofFn (inputBits (arg.2 e h))) := by
  subst v
  constructor
  · intro e h
    subst j
    cases e with
    | false =>
      change bits false false = List.ofFn (inputBits ((RAMSerialization.wordBits _).symm _))
      erw [input_word]
      exact ab false rfl
    | true =>
      change bits false true = List.ofFn (inputBits ((RAMSerialization.wordBits _).symm _))
      erw [input_word]
      exact c ((P).shrinkPartySite_C layout m)
  · intro e h
    subst j
    cases e with
    | false =>
      change bits true false = List.ofFn (inputBits ((RAMSerialization.wordBits _).symm _))
      erw [input_word]
      exact ab true rfl
    | true =>
      change bits true true = List.ofFn (inputBits ((RAMSerialization.wordBits _).symm _))
      erw [input_word]
      exact d rfl

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end


