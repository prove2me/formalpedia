-- Prove2me | Definitions.hex_61.hex_fe.Def_OAIQ684E009
-- name    : OAIQ684E009
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:30:20.709278+00:00
-- url     : https://prove2.me/theorems/61fea8ed-c504-5719-811a-b3b0dbdc306e
-- title:
--   Definitions bundle OAIQ684E009 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 46 declarations of OpenAI's Lean: 29 definitions and 17 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory.finalParsers`, `OAI.Computability.MultitapeWeakETH.NativeGrid.assign`, `OAI.Computability.MultitapeWeakETH.NativeGrid.cap`, `OAI.Computability.MultitapeWeakETH.NativeGrid.count`, `OAI.Computability.MultitapeWeakETH.NativeGrid.data`, `OAI.Computability.MultitapeWeakETH.NativeGrid.historyHeader`, `OAI.Computability.MultitapeWeakETH.NativeGrid.historyQuery`, `OAI.Computability.MultitapeWeakETH.NativeGrid.jobRoom`, `OAI.Computability.MultitapeWeakETH.NativeGrid.lastDirectory`, `OAI.Computability.MultitapeWeakETH.NativeGrid.packetLimit`, `OAI.Computability.MultitapeWeakETH.NativeGrid.siteEval`, `OAI.Computability.MultitapeWeakETH.NativeGrid.sites`, `OAI.Computability.MultitapeWeakETH.NativeGrid.visitFuel`, `OAI.Computability.MultitapeWeakETH.NativeGrid.visitRoom`, `OAI.Computability.MultitapeWeakETH.ShrinkHidden.limit`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.SiteArguments.Row`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.SiteArguments.input`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.recordBounds`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.records`, `OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedureRecords`, `OAI.Computability.VPVNP.CompressorRecords.GreedyVisit.project`, `OAI.Computability.VPVNP.PairSimulation.LocalHistory.selectedParsers`, `OAI.Computability.VPVNP.PairSimulation.MapResidentRows.order`, `OAI.Computability.VPVNP.PairSimulation.ShrinkHiddenGuess.Args.width`, `OAI.Computability.VPVNP.PairSimulation.ShrinkHiddenGuess.ValidAt`, `OAI.Computability.VPVNP.PairSimulation.ShrinkHiddenGuess.ValidRows`, `OAI.Computability.VPVNP.PairSimulation.ShrinkRole.MapWitness.rowEquiv`, `OAI.Computability.VPVNP.PairSimulation.ShrinkVertexImage.hiddenStride`, `OAI.Computability.VPVNP.PairSimulation.ShrinkVertexImage.oldExponent`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_EntryProgram`, `MultitapeWeakETH_ExternalMemoryProgram`, `MultitapeWeakETH_GuardedHistory`, `MultitapeWeakETH_HistoryCutoffs`, `MultitapeWeakETH_HistoryEvaluator`, `MultitapeWeakETH_HistoryLayout`, `MultitapeWeakETH_HistoryVisitBounds`, `MultitapeWeakETH_ResidentForest`, `MultitapeWeakETH_ResidentHistory`, `MultitapeWeakETH_ShrinkHiddenCapacity`, `MultitapeWeakETH_ShrinkKernelReader`, `MultitapeWeakETH_ShrinkSiteArguments`, `MultitapeWeakETH_TerminalLayout`, `VPVNP_CompressorExecutionCalendar`, `VPVNP_CompressorGreedyVisitWalk`, `VPVNP_CompressorPrefixLevelScale`, `VPVNP_CompressorRecordsLevelFields`, `VPVNP_CompressorShrinkOutputAllocation`, `VPVNP_CompressorShrinkResidentLayout`, `VPVNP_CompressorShrinkSliceSweep`, `VPVNP_IteratedCompression`, `VPVNP_PairShrinkHiddenStep`, `VPVNP_PairShrinkRoleMapLabels`, `VPVNP_PairShrinkVertexLinks`, `VPVNP_PairSimulationAssemblyBounds`, `VPVNP_PairSimulationMapResidentRows`, `VPVNP_ShrinkFieldBounds`, `VPVNP_ShrinkHistory`, `VPVNP_ShrinkProcedureHistory`, `VPVNP_ShrinkStateHistory`.
--
--   **Imports.** It imports the bundles `OAIQ684E007` and `OAIQ684E031` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E016`, `OAIQ684E032`, `OAIQ684E034` and `OAIQ684E035`; the statements `OAI.Computability.MultitapeWeakETH.DyadicBudget.enumeration_bits`, `OAI.Computability.MultitapeWeakETH.FactorizedCompression.selected_degree`, `OAI.Computability.MultitapeWeakETH.NativeGrid.guarded_visitor`, `OAI.Computability.MultitapeWeakETH.NativeGrid.private_enumeration`, `OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_branches`, `OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_size`, `OAI.Computability.VPVNP.CompressorRecords.CanonicalWorker.shrink_tapes`, `OAI.Computability.VPVNP.CompressorRecords.DetailedResident.transfer` and `OAI.Computability.VPVNP.PairSimulation.LocalHistory.selectedSite_length_le`; the proofs of `OAI.Computability.MultitapeWeakETH.DyadicBudget.enumeration_bits`, `OAI.Computability.MultitapeWeakETH.FactorizedCompression.selected_degree`, `OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_size`, `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.directory_rows` and `OAI.Computability.VPVNP.CompressorRecords.CanonicalWorker.shrink_tapes`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra at commit 3344da5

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
import Definitions.hex_67.hex_ad.Def_OAIQ684E007
import Definitions.hex_65.hex_79.Def_OAIQ684E031

section
-- module Solutions.OAIQ684.VPVNP_ShrinkFieldBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Widths and local map descriptions in the shrinking step

With a fixed six-party conversion block, every supply width (including its
selectors), outer coordinate, and matrix-entry degree is linear in the
maximum old width plus one. At each packed site each of the six parties has
exactly `dQ` resident maps and each of the four absorbed types has `dQ`
resident fields. The resulting local bounds depend only on the block and
degree, allowing different widths and different selections on every lane.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open WireTensor MotifGrid MotifBlocks MotifConversion MotifSelector MotifDemandPadding
open SurvivingSlots

namespace PackingData

open ShrinkMotif

variable {V H Tag L : Type} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c) (hc : 2 ≤ c) (hd : 0 < d)
variable (number : P.BundleNumbering) (w : Arc V H Tag L d c → ℕ) {W : ℕ}
variable (hw : ∀ a, w a ≤ W)

include hc hd hw

variable {k : Type*} [Field k] {H' : ℝ}
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) H')

omit hc hd hw

include hc hd hw

/-- The bound holds on the actual slots, including the dummy arcs, for any
list of admitted motif terms and either layout. -/
theorem shrinkSlotWidth_le (sel : ∀ m, P.ShrinkChoice number w B m)
    (l : Bool) (subdiv : Fin 4 → ℕ) {pad d' : ℕ}
    (outgoing : PaddedId (V × Tag) (Id P.BaseMotif subdiv) pad ≃ (V × Tag) × Fin d')
    (a : ((V × Tag) × Fin d') × L) :
    P.shrinkSlotWidth l subdiv (fun m t ↦ P.shrinkSupplyWidths number w B m (sel m) (l,t))
      outgoing a ≤ fieldFactor B * (W + 1) := by
  unfold shrinkSlotWidth
  cases (P.shrinkArcEquiv l subdiv outgoing).symm ((a.1.1,a.2),a.1.2) with
  | inl i =>
    exact (splitWidth_le_width ..).trans
      ((P.shrinkTerm_bounds hc hd number w hw B i.2.1 (sel i.2.1)).2 (l,i.1)).2
  | inr _ => exact Nat.zero_le _

end PackingData

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resident map and field occurrences for shrinking histories

At a new site of §7.2 the four absorbed types contribute shared local
fields. The six-party maps resident there have their own incident demand
and supply words. Each map's degree is bounded by its number of base
copies. These records accompany the old and new actual slots of the
substep in the recursive histories of Theorem 7.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open NetworkKernel WireTensor MotifGrid MotifBlocks MotifConversion ShrinkMotif
open SurvivingSlots

variable {V H Tag L : Type} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c) (number : P.BundleNumbering) (w : Arc V H Tag L d c → ℕ)
variable {k : Type*} [Field k] {H' : ℝ}
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) H')
variable (sel : ∀ m, P.ShrinkChoice number w B m) (l : Bool) (s : (V × Tag) × L)

set_option maxHeartbeats 400000 in
-- The two maxima unfold the dependent field and map types of the selected record.
/-- Every local wire word and every individual map degree obey the same
linear envelope, independent of the particular selections and site. -/
theorem shrinkSiteRecords_largest_le (hc : 2 ≤ c) (hd : 0 < d) {W : ℕ} (hw : ∀ a, w a ≤ W) :
    (P.shrinkSiteRecords number w B sel l s).largest ≤ max 1 (fieldFactor B) * (W + 1) := by
  let K := max 1 (fieldFactor B) * (W + 1)
  have hf : fieldFactor B * (W + 1) ≤ K := Nat.mul_le_mul_right _ (le_max_right ..)
  have hW : W ≤ K := (Nat.le_succ W).trans
    (by simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (W + 1) (le_max_left 1 (fieldFactor B)))
  change max (Finset.univ.sup (P.shrinkSiteRecords number w B sel l s).width)
    (Finset.univ.sup (fun z : P.ResidentMap l s ↦
      repetitions B (P.shrinkDemandWidths number w z.1.1))) ≤ K
  apply max_le <;> apply Finset.sup_le <;> intro z _
  · rcases z with e | z
    · exact ((P.shrinkTerm_bounds hc hd number w hw B e.1.1 (sel e.1.1)).2 (!l,e.1.2)).2.trans hf
    · rcases z with ⟨⟨m,e | e⟩,he⟩
      · exact (P.shrinkDemandWidths_le hc hd number w hw m.1.1 e).trans hW
      · exact ((P.shrinkTerm_bounds hc hd number w hw B m.1.1 (sel m.1.1)).2 e).2.trans hf
  · exact (P.shrinkTerm_bounds hc hd number w hw B z.1.1 (sel z.1.1)).1.trans hf

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkStateHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# History bounds for the actual dyadic shrinking pass

For each admissible selection the records contain its resident maps,
absorbed fields and map arguments together with all old and new half-wire
fields. The bound for this substep depends only on the two degree exponents
and the fixed conversion block. It applies uniformly at every packed site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.State

open NetworkKernel MotifBlocks MotifGrid MotifConversion PackingData ShrinkMotif ShrinkEnergy

variable {a b g : ℕ} {δ factor : ℝ} (X : State a (packingLaneBits a g))
variable {k : Type*} [Field k]
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable {R : Type*} [CommRing R] (κ : (parameterData B).Entry → R)
variable (hκ : (parameterData B).IsSolution κ)
variable (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ)

/-- The exact state pass has the bounded local histories used in Theorem 7.1. -/
theorem shrinkStatePass_bounded :
    (X.shrinkStatePass B κ hκ ready).Bounded
      ((X.shrinkStatePass B κ hκ ready).slotRecords (X.shrinkExtraRecords B κ hκ ready))
      (shrinkHistoryFactor B a b) := by
  classical
  let P := X.packingData
  let d := 2 ^ a
  let c := 2 * d + 1
  let r := d * pieceCount d c
  have hc := two_le_packingColors a
  have hd := Nat.two_pow_pos a
  have hw (x) : X.packingWidth x ≤ X.maxWireWidth := X.width_le_maxWireWidth _
  apply StatePass.slotRecords_bounded _ _ (2 ^ c * d)
    (1 + 6 * r + 4 * r + (6 * r) * 10) (max 1 (fieldFactor B)) (le_max_left ..)
  · intro i v
    have h := P.card_reindexed_shrinkPlace (P.shrinkTermLayout B X.shrinkNumber X.packingWidth i)
      v (packingInputSites X.Base a g) (by omega)
    rw [← Nat.card_eq_fintype_card]
    exact h.le
  · intro i v
    exact P.shrinkSiteRecords_count_le X.shrinkNumber X.packingWidth B i _ v hc
  · intro i v
    exact P.shrinkSiteRecords_largest_le X.shrinkNumber X.packingWidth B i _ v hc hd hw
  · intro i e
    let l := P.shrinkTermLayout B X.shrinkNumber X.packingWidth i
    exact (P.shrinkSlotWidth_le hc hd X.shrinkNumber X.packingWidth hw B i l
      (subdivisions d c (2 ^ b)) (X.shrinkStateIndex ready l).outgoing e).trans
        (Nat.mul_le_mul_right _ (le_max_right ..))

end Compression.State

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkProcedureHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local record bounds for a scheduled shrinking procedure

A scheduled shrinking step has the same fixed six-party template at every
remaining lane count. Transporting the lane length to the format of the
dyadic state pass preserves its chosen records and their bounds. Thus the
one-step history factor can be fixed before selecting the coefficient ring
or any solution of the template equations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.BlockSchedule.Templates

variable {k : Type*} [Field k] {S : BlockSchedule k}
variable (B : S.Templates) {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable (i : Fin S.steps)

theorem boundedAt {g n : ℕ} (h : n = packingLaneBits (S.degreeExponent i.castSucc) g)
    (X : State (S.degreeExponent i.castSucc) n) :
    (B.shrinkPassAt f hf i h X).Bounded (B.recordsAt f hf i h X)
      (State.shrinkHistoryFactor B.shrink (S.degreeExponent i.castSucc)
        (S.degreeExponent i.succ)) := by
  subst n
  exact X.shrinkStatePass_bounded B.shrink (f ∘ Sum.inl) ((B.solution_iff f).mp hf).1 (S.shrink i)

/-- Every branch of the scheduled shrinking procedure has one substep and
satisfies the fixed history factor for its two degree exponents. -/
noncomputable def shrinkProcedureRecords :
    (B.shrinkProcedure f hf i).RecordBounds
      (State.shrinkHistoryFactor B.shrink (S.degreeExponent i.castSucc)
        (S.degreeExponent i.succ)) 1 :=
  Procedure.RecordBounds.ofPass _ _ _ _ _ _
    (fun g X ↦ B.recordsAt f hf i (packingLaneBits_add _ g) X)
    (fun g X ↦ B.boundedAt f hf i (packingLaneBits_add _ g) X)

end Compression.BlockSchedule.Templates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_IteratedCompression
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterated compression with a fixed system of wire identities

Theorem 7.1 of *VP and VNP differ over every field*. The expansion here uses
the packed six-party substeps and the port refresh on the actual lifted
slots. Its finite templates, degree schedule, number of lane coordinates
per block, energy allowance, and per-vertex history bound are fixed before
choosing a network or the number of blocks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

namespace BlockSchedule.Templates

open MotifConversion

variable {k : Type*} [Field k] {S : BlockSchedule k} (B : S.Templates)
variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)

/-- Local records are those of the constructed wire identities at each chosen site. -/
noncomputable def recordBounds : (B.procedure f hf).RecordBounds B.recordLimit (S.steps + 1) :=
  (S.assembleBlockRecords _ _ (B.shrinkProcedureRecords f hf) (B.refreshProcedureRecords f hf)).mono
    (le_max_right 1 _) le_rfl

/-- The complete history of actual records on every branch of `execute`. -/
noncomputable def records {n : ℕ} (T : ℕ) (h : T * S.laneBits ≤ n)
    (X : State (S.degreeExponent 0) n) :
    (B.execute f hf T h X).Records :=
  Procedure.repeatRecords (B.recordBounds f hf) _ T n (Nat.add_sub_of_le h).symm X

end BlockSchedule.Templates

open SpectralGeometry

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

theorem tight_rows (L : DescriptorSpace.Layout) (rows : ℕ) : (directoryRows
    (tightDirectory L rows)) = rows := by
  simp [tightDirectory, directoryRows, passesPerLevel]

end CompressorRecords.LevelFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationAssemblyBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Per-vertex bit bounds on the actual repeated compressor

The field records of Theorem 7.1 cover each choice read below a selected
vertex. Joining two procedures and repeating a block preserve this
coverage at every selected term. This bounds the private binary string
at each final site, including independent old half-arc guesses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression NetworkKernel CompressorRecords
open scoped Classical

variable {R : Type*} [CommRing R] {L : Type} [Fintype L] {κ : L → R}

variable {a b l d C m : ℕ} {μ : ℝ}

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (prefixReaders)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixRecordBounds)

variable {k : Type*} [Field k] (S : BlockSchedule k)

section Concrete

open MotifConversion Refresh
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates (recordsAt)

variable {S} (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)

/-- On a complete choice of terms, use the concrete readers and records
of the compressor to expand one final vertex. -/
noncomputable def selectedParsers {n : ℕ} (T : ℕ) (h : T * S.laneBits ≤ n) (X : State (S.degreeExponent 0) n)
    (z : (B.execute f hf T h X).Choices) :
    ChainParsers f ((B.execute f hf T h X).termChain (B.records f hf T h X) z) :=
  branchParsers _ _ (repeatReaders (blockReaders B f hf) _ T n (Nat.add_sub_of_le h).symm X) _ z

end Concrete

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSliceSweep
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning the shrinking supply rows

Each dense term contributes four surviving rows. The width cells use the
absolute old CD arc number. The interval frames use the dense term number.
The total cell immediately precedes each row's private interval workspace.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression SliceSchedule ShrinkSliceArrays

variable {w : ℕ}

variable {ι : Type*}


variable {n A : ℕ}

namespace Allocation

variable (D : Allocation w n A)

theorem term_stop (h : D.Fits) (i : Fin n) : D.termStart i+10 ≤ D.widthBase := by
  have hcap := Nat.mul_le_mul_right D.termStride i.isLt
  rw [Nat.succ_mul] at hcap
  have := h.termStride
  have := h.terms
  dsimp [termStart]; omega

end Allocation

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Allocation of a selected shrinking pass

Place the surviving width rectangle beyond the current role table, term
rows and retained directories. Dense interval records follow that rectangle.
The slot constructor then uses fresh consecutive heads for roles, cyclic
successors, subdivision counts and the ordered-slot workspace.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion SlotLevel ShrinkSlots
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM ShrinkSliceSweep

variable {a b g w : ℕ} (X : State a (packingLaneBits a g))

variable {k : Type*} [_root_.Field k] {factor δ : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (sel : X.ShrinkSelection F) (term : Word w) (stride role retained : ℕ)

theorem slots_le_stop :
    (slotHeads (b := b) X term.val stride role retained).role ≤ stop (b := b) X term.val stride role retained := by
  let s := levelShape (b := b) X
  let h := slotHeads (b := b) X term.val stride role retained
  have he : h.scratch = h.role+8+sites s+4 := rfl
  exact (by omega : h.role ≤ h.scratch).trans (scratch_le_finish s h)

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Workspace for the shrinking history's two resident directories

The absorbed-field records start after the chosen placement's child rows.
The map records follow them. Each stores one owner word and one ordered
row word per occurrence, and one counter per packed site.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentLayout

open BurstRAM Compression Compression.PackingData PrimedStackRAM
open PairSimulation.LocalHistory ShrinkHistoryRows
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

theorem size_eq_rows (first : ℕ) (maps : Bool) :
    (layout X first).size maps = (layout X first).sites * rowCapacity a maps := by
  have h := Fintype.card_congr (ShrinkMotifOrder.stateNumber X)
  rw [Fintype.card_fin] at h
  change Fintype.card X.packingData.Motif * radix maps = ShrinkPreimages.newCount X * _
  rw [h]
  unfold rowCapacity
  ring

end CompressorRecords.ShrinkResidentLayout

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorExecutionCalendar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The block calendar of the actual mathematical compression execution

The initial cursor network undergoes shrinking at indices zero through
the last shrinking index, followed by one refresh, on every completed block.
Dependent bind and the intermediate degree casts preserve the chronological
order. The schedule also identifies the active pass before choosing a term,
which matters when that selector has no admitted term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ExecutionCalendar
open Compression
open _root_.OAI.Computability.VPVNP.CompressorRecords (bindOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (idOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.seq)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.reindex)
open _root_.OAI.Computability.VPVNP.CompressorRecords (shrinkOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (refreshOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (prefixOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (blockOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (repeatOrigins)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

variable {a b l d : ℕ} {μ : ℝ}

theorem seq {c l' d' : ℕ} {ν : ℝ} {P : Procedure R a b l d μ} {Q : Procedure R b c l' d' ν}
    {p : ProcedureOrigins B f hf P} {q : ProcedureOrigins B f hf Q} {ss ts : List Phase}
    (first : ProcedureFollows p ss) (next : ProcedureFollows q ts) :
    ProcedureFollows (ProcedureOrigins.seq B f hf p q) (ss++ts) := by
  intro g n h X
  exact bind _ _ _ _ _ _ (first _ _ _ X) (fun z => next _ _ _ _)

theorem shrinking (i : Fin S.steps) : ProcedureFollows (shrinkOrigins B f hf i) [.shrink i.val] := by
  intro g n h X
  subst n
  exact ⟨rfl,fun _ => rfl⟩

theorem prefix_order (j : ℕ) (hj : j ≤ S.steps) :
    ProcedureFollows (prefixOrigins B f hf j hj) ((List.range j).map Phase.shrink) := by
  induction j with
  | zero =>
    simp only [prefixOrigins,BlockSchedule.shrinkPrefix,List.range_zero,List.map_nil]
    exact reindex (id _)
  | succ j ih =>
    simp only [prefixOrigins,BlockSchedule.shrinkPrefix,List.range_succ,List.map_append,List.map_singleton]
    exact reindex (seq (ih (Nat.le_of_succ_le hj)) (reindex (shrinking ⟨j,hj⟩)))

end CompressorRecords.ExecutionCalendar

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

abbrev project := projectionWords T z (n (X := X)) a g

end CompressorRecords.GreedyVisit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPrefixLevelScale
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform size bounds along partial descriptor runs

The next graph is determined by the current selected term. Its width bound
holds as soon as that term has been chosen, even when a later selector has
no admissible terms. The remaining calendar length pays for the growth of
the field widths at every such boundary.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PrefixLevelScale

open Compression CursorBounds CursorNetwork Filter

variable {R : Type*} [CommRing R] {a g b l : ℕ} {X : State a g}

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {f : B.Entry → R} {hf : B.IsSolution f}

theorem of_calendar (E : StateExecution R b l X) (o : PassOrigins B f hf E)
    (rec : E.Records) {C P M : ℕ} (hC : 0 < C) (bounded : E.Bounded C rec)
    (phases : List ExecutionCalendar.Phase) (follows : ExecutionCalendar.Follows E o phases)
    (positions : X.positions ≤ P) (width : C ^ phases.length * (X.maxWireWidth + 1) ≤ M) :
    Within P M E := by
  induction E generalizing phases with
  | done X =>
    have cur := Nat.le_mul_of_pos_left (X.maxWireWidth + 1) (Nat.pow_pos (n := phases.length) hC)
    exact ⟨positions, (Nat.le_succ _).trans (cur.trans width)⟩
  | @more _ _ _ _ graph p next ih =>
    cases phases with
    | nil => exact follows.elim
    | cons phase rest =>
      have cur := Nat.le_mul_of_pos_left (n := C ^ (rest.length + 1))
        (graph.maxWireWidth + 1) (Nat.pow_pos hC)
      have current := cur.trans width
      refine ⟨positions, (Nat.le_succ _).trans current, fun i ↦ ?_⟩
      apply ih i (o.2 i) (rec.2 i) (bounded.2 i) rest (follows.2 i)
        ((o.1.next_positions_le i).trans positions)
      have nxt := Nat.succ_le_succ (bounded.1 i).2.2
      have stepBound := nxt.trans (bounded.1 i).2.1
      simpa only [List.length_cons, pow_succ, Nat.mul_assoc] using
        (Nat.mul_le_mul_left (C ^ rest.length) stepBound).trans
          (by simpa only [List.length_cons, pow_succ, Nat.mul_assoc] using width)

end CompressorRecords.PrefixLevelScale

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_EntryProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical initialization of the formula scheduler on a binary address -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords DescriptorSpace BurstRAM CursorBounds DyadicBudget
open IntegerMultiplication Code Carry Staff Strip CNFNetwork.InitialIncidence
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (schedulerMemory)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence (chooseEq)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (source_shape)
open scoped Classical Fin.CommRing
noncomputable section

theorem bank_values (ar w : ℕ) (c : Fin 6) :
    Workspace.bank ar (0 : BurstRAM.Word w) c = CursorRAM.encode w (bankNumber ar c) := by
  fin_cases c <;> simp [Workspace.bank,LiveStageLink.publicData,Schedule.Ports.data,Workspace.ports,bankNumber,
    Fin.snoc] <;> rfl

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ExternalMemoryProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Latest-write lookup over the initialized descriptor memory -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM
open NearSquareRoot.InterchangeAffineMask
open _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask (eq_poly)
noncomputable section

theorem lookup_spec {w : ℕ} (base : Memory w) (log : List (_root_.OAI.Computability.VPVNP.BurstRAM.Word w × _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (a : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) :
    lookup ((wordBits a,writes log),wordBits (base a.val)) = wordBits (memory base log a.val) := by
  induction log with
  | nil => rfl
  | cons p log ih =>
    obtain ⟨k,v⟩ := p
    by_cases same : a=k
    · subst k
      simp [lookup,hits,firstOr,writes,memory,writeMemory,cond_eq_if]
    · simpa [lookup,hits,firstOr,writes,memory,writeMemory,value_native,Fin.val_ne_of_ne same,cond_eq_if] using ih

theorem resize_native {w : ℕ} (bs : Bits.Word) (a : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (v : Bits.value bs = a.val) :
    Bits.resize (tally w,bs) = wordBits a := by
  change Bits.sized w bs = _
  apply Bits.word_inject
  · simp
  · rw [Bits.sized_low,v,Nat.mod_eq_of_lt a.isLt,value_native]

attribute [local irreducible] entryMemory scale

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The terminal directory on the sparse-volume grid -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Carry Staff Strip VPVNP Compression CompressorRecords
open BurstRAM CursorBounds DyadicBudget DescriptorSpace PairSimulation
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (source_shape)
open scoped Fin.CommRing
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

/-- Branches have the same terminal position count; their permutations
and widths will be read from their individual memories. -/
def sites (s : ℕ) := (source B s).positions / S.positionFactor^s

def count (s : ℕ) := sites B s * 2^S.degreeExponent 0

def lastDirectory (s w : ℕ) := packedIncidence (BlockProgram.layout B 0 (source B s).positions s)
  w (s*(S.steps+1)) (count B s)

/-- From a unary volume compute the grid index, number of terminal arcs,
and the two native column heads as words at the scheduler's actual width. -/
def data (volume : Tally) : DirectoryData :=
  let s := index (4*stepSize B) volume.length
  let T := lastDirectory B s (CursorBounds.wordBits 1 (scale B s))
  ((tally s,tally (count B s)),BurstRAM.wordBits T.width,BurstRAM.wordBits T.actualIn)

attribute [local irreducible] BlockProgram.script source scale

theorem encoded_short (w x : ℕ) : BurstRAM.wordBits (CursorRAM.encode w x) = Bits.short w x := by
  apply Bits.word_inject
  · simp only [length_wordBits,Bits.short_length]
  · rw [value_native,Bits.value_short]
    rfl

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing addresses in any selected chronological pass -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Carry Staff Strip VPVNP Compression CompressorRecords
open DyadicBudget BurstRAM DescriptorSpace
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (encoded_short)
open scoped Fin.CommRing
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

def historyHeader (q : Tally × Tally) : Bits.Word :=
  let s := index (4*stepSize B) q.1.length
  let w := CursorBounds.wordBits 1 (scale B s)
  BurstRAM.wordBits ((levelStart (gridLayout B q.1) q.2.length : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale

/-- Common physical lookup context of a selected pass at a particular chronological level. -/
def historyQuery (q : (LogQuery × Tally) × Tally) : ChildScan.Query LogQuery :=
  let volume := q.1.1.1
  let s := index (4*stepSize B) volume.length
  ((((tally s,q.1.1.2),historyHeader B (volume,q.1.2)),tally (endAddress (gridLayout B volume))),q.2)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenStep
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading and guessing one stored absorbed-field row

The width reader follows the dense ID to the selected term's repetition and
role payload cells. The private destination is computed from that same ID.
The finite guess loop consumes precisely the indicated number of bits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkHiddenGuess

open BurstRAM PrivateRAM CompressorRecords ShrinkSliceArrays NodeArguments.ChildScan
open scoped Fin.CommRing

variable {W p r k : ℕ}

/-- Width word for the given dense hidden ID, obtained from the opposite-layout role's payload
plus the term repetition count times the selector width. -/
def Args.width (g : Args W) (m : Memory W) (id : Word W) :=
  supplyValue (supplyData (ShrinkHiddenWidth.coordinate (g.layout.toNat : Word W) id) g.selectorBits 0)
    (ShrinkHiddenWidth.rowBase g.termBase g.termStride id) m

/-- The external directory entry matches the field's dense ID, the term gives exactly its bit
length, and its private slot's exclusive bit end fits in a machine word. -/
def ValidAt (g : Args W) (m : Memory W) (ptr : ℕ) (e : Row) : Prop :=
  let id := m ((ptr : Word W).val)
  id.val = e.1 ∧ (g.width m id).val = e.2.length ∧ g.slot e.1+e.2.length < 2^W

/-- Each field in the list satisfies the ID, width, and slot-end checks at its successive
position in the owner's external row. -/
def ValidRows (g : Args W) (m : Memory W) (es : List Row) : Prop :=
  ∀ i : Fin es.length, ValidAt g m (g.row+i.val) es[i.val]

end PairSimulation.ShrinkHiddenGuess

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkVertexLinks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installed component rows of the actual shrinking image

The address and register maps below are computed from the single hosted segment.
They recover the hidden-field code and gathered map code after the child scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkVertexImage

open BurstRAM BurstRAM.PrivateRAM Compression CompressorRecords
open NodeArguments

variable {K : Type} [_root_.Field K] {S : BlockSchedule K} (B : S.Templates)
    {t : ℕ} (ord : B.Entry → Fin t) (i : Fin S.steps)

/-- Input degree exponent at this elementary step of the block schedule. -/
abbrev oldExponent := S.degreeExponent i.castSucc
/-- Maximum number of hidden-field IDs reserved for a site's directory row at this old degree. -/
abbrev hiddenStride := ShrinkResidentLayout.rowCapacity (oldExponent i) false

end PairSimulation.ShrinkVertexImage

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationMapResidentRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading a shrinking map occurrence and its demand-grid point

The count and ID arrays published in the old level's header at offsets 34
and 35 are indexed by packed site. Each ID has the dense motif ordinal
as its quotient by six and the party as its remainder. The quotient indexes
the term table published at offsets 36 and 37, whose first word selects
the demand-grid point for that occurrence.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.MapResidentRows

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData CompressorRecords LocalHistory
open MotifGrid MotifBlocks MotifConversion ShrinkMotif
open scoped Classical Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

/-- The restriction of dense motif-and-party order to one packed site. -/
abbrev order (layout : Bool) (site : Site X) :=
  ShrinkHistoryRows.residents (ShrinkHistoryRows.mapOrder X)
    (fun e => X.packingData.shrinkPartySite layout e.1 e.2) site

end PairSimulation.MapResidentRows

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkHiddenCapacity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Capacity of the shrinking hidden-field directory on the sparse grid -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkHidden

open VPVNP Compression Compression.ShrinkMotif CompressorRecords DescriptorSpace
open PairSimulation ShrinkRole ShrinkHistoryRows ShrinkBlockInputs BurstRAM Filter
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (shrinkMotif_count)
noncomputable section

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

def limit (n : ℕ) :=
  ShrinkCallABI.hiddenBase regions n + 4 * (n * slotDegree S) * (n*n)

end
end OAI.Computability.MultitapeWeakETH.ShrinkHidden
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkRoleMapLabels
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Histogram exponents of a scheduled shrinking kernel

Every resident occurrence contributes its whole sequence of returned labels,
including repetitions. Counting these sequences in physical row order gives
the exponent of the corresponding entry in the common parameter alphabet.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkRole.MapWitness

open Compression Compression.PackingData Compression.ShrinkMotif NetworkKernel LocalHistory
open MotifGrid MotifBlocks MotifConversion CompressorRecords
open CompressorRecords.ShrinkSlots MapResidentRows
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkRole.MapWitness (names_eq)

variable {a g : ℕ} in
/-- The physical directory order and the resident subtype use opposite
orientations of the same site equality. -/
noncomputable def rowEquiv (Z : State a (packingLaneBits a g)) (side : Bool) (site : Site Z) :
    Fin (order Z side site).length ≃ Z.packingData.ResidentMap side site :=
  (order Z side site).entries.trans (Equiv.subtypeEquivRight fun _ => eq_comm)

end PairSimulation.ShrinkRole.MapWitness

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkSiteArguments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A selected resident's physical operand banks and typed local arguments -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NodeArguments NativeGrid CompressorRecords
open DescriptorSpace PhaseRecipe ShrinkBlockInputs MapResidentRows
open scoped Classical Fin.CommRing
noncomputable section

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

variable {B i} {g : ℕ} (z : SiteArguments B i g)

abbrev SiteArguments.Row := Fin (order z.state (SelectedFinish.chosen B z.state z.choice) z.owner).length

noncomputable def SiteArguments.input (j : z.Row) : EntryInput B.shrink :=
  ShrinkRole.MapWitness.input B i z.state z.choice z.owner z.old z.parent z.hidden
    (ShrinkRole.MapWitness.rowEquiv z.state (SelectedFinish.chosen B z.state z.choice) z.owner j)

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkKernelReader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the private kernel choice of a selected shrinking site -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif PairSimulation LocalHistory
open NetworkKernel CompressorRecords ShrinkBlockInputs ShrinkMap MotifConversion
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical Fin.CommRing
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
  {i : Fin S.steps} {g : ℕ} (z : SiteArguments B i g)

def assign (h : HiddenAt z) : SiteArguments B i g := {z with hidden := h}

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ResidentHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A retained branch of the sparse formula's native descriptor computation -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM Compression CompressorRecords DescriptorSpace
open PairSimulation LocalHistory TraversalRows TraversalRoles NetworkKernel DyadicBudget
open scoped Classical Fin.CommRing
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)

set_option allowUnsafeReducibility true in
attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels
  BlockSchedule.Templates.execute CompiledResident.resident
set_option maxHeartbeats 1000000

variable {B f hf} (H : ResidentHistory B f hf)

theorem ResidentHistory.stored : Recorded B f hf H.volume H.path H.log := H.2.2.property

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryVisitBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform branching and packet bounds on the chronological visitor -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation NetworkKernel
open LocalHistory NodeArguments TraversalRows WitnessWalk DyadicBudget
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
  {f : B.Entry → R} {hf : B.IsSolution f}

def packetLimit (N : ℕ) :=
  let n := (2^(4*stepSize B)*N)^4
  2*((S.steps+1)*n + n + 2*n*n)+5

def jobRoom (N : ℕ) := (packetLimit B N + 1)*(B.recordLimit+1)+5

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ResidentForest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The private words accepted on a complete chronological branch -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords NetworkKernel PairSimulation LocalHistory
open WitnessWalk DyadicBudget NodeArguments
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
    {hist : ℕ} (order : B.Entry ≃ Fin hist) {f : B.Entry → R} {hf : B.IsSolution f}

abbrev ResidentHistory.finalParsers (H : ResidentHistory B f hf)
    (P : SiteParsers f (source B (gridIndex B H.volume)).network) :=
  let s := gridIndex B H.volume
  let X := source B s
  LocalHistory.finalParsers ((gridExecution B f hf H.volume).termChain (B.records f hf s (lanes_fit B s) X) H.path)
    (selectedParsers B f hf s (lanes_fit B s) X H.path) P

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_GuardedHistory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preserving all valid private codes under a uniform local size cutoff -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation NetworkKernel
open LocalHistory NodeArguments TraversalRows WitnessWalk DyadicBudget
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
    {hist : ℕ} (order : B.Entry ≃ Fin hist) {f : B.Entry → R} {hf : B.IsSolution f}

def visitRoom (B : S.Templates) (ctx : VisitContext) := tally (jobRoom B ctx.1.1.length)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryCutoffs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Clock and storage constants for the witness walk at the sparse volume -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory
open NodeArguments WitnessWalk DyadicBudget

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
  {f : B.Entry → R} {hf : B.IsSolution f}

noncomputable def visitFuel (N : ℕ) := (2^(4*stepSize B)*N)^((B.recordLimit+1)*(S.steps+1))

end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryEvaluator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing the full private site reader on bit tapes -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory
open NodeArguments WitnessWalk DyadicBudget NetworkKernel
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates) (hist : ℕ)

def cap (ctx : VisitContext) (bits : Bits.Word) : ℕ :=
  ((visitRoom B ctx).length+1)*visitFuel B ctx.1.1.length + 2*bits.length + (2*hist+2)*ctx.1.1.length + 5

def siteEval (visit : Visit VisitContext) (q : PrivateQuery) : Option (Bits.Word × List Tally) :=
  let ctx := q.1.1
  evaluate visit (tally (visitFuel B ctx.1.1.length),(ctx,tally (cap B hist ctx q.2)),some (([q.1.2],q.2),[]))

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end


