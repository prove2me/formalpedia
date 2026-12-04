-- Prove2me | Definitions.hex_65.hex_79.Def_OAIQ684E031
-- name    : OAIQ684E031
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:25:21.211732+00:00
-- url     : https://prove2.me/theorems/6579b193-1374-5764-8814-a72bbffa6aaa
-- title:
--   Definitions bundle OAIQ684E031 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 95 declarations of OpenAI's Lean: 75 definitions, 13 inductive types or structures and 7 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan.packetWidths`, `OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan.packets`, `OAI.Computability.MultitapeWeakETH.NativeGrid.HiddenAt`, `OAI.Computability.MultitapeWeakETH.NativeGrid.LayerStep`, `OAI.Computability.MultitapeWeakETH.NativeGrid.LayerSteps`, `OAI.Computability.MultitapeWeakETH.NativeGrid.LevelKernelSpec`, `OAI.Computability.MultitapeWeakETH.NativeGrid.Recorded`, `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory`, `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory.Children`, `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory.log`, `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory.passes`, `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory.path`, `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory.point`, `OAI.Computability.MultitapeWeakETH.NativeGrid.ResidentHistory.volume`, `OAI.Computability.MultitapeWeakETH.NativeGrid.childOrder`, `OAI.Computability.MultitapeWeakETH.NativeGrid.gridExecution`, `OAI.Computability.MultitapeWeakETH.NativeGrid.gridIndex`, `OAI.Computability.MultitapeWeakETH.NativeGrid.gridLayout`, `OAI.Computability.MultitapeWeakETH.NativeGrid.gridWidth`, `OAI.Computability.MultitapeWeakETH.NativeGrid.inputJob`, `OAI.Computability.MultitapeWeakETH.NativeGrid.outputJob`, `OAI.Computability.MultitapeWeakETH.NativeGrid.outputOrder`, `OAI.Computability.MultitapeWeakETH.NativeGrid.outputSite`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.SiteArguments`, `OAI.Computability.VPVNP.CompressorRecords.BlockClock.fixedClock`, `OAI.Computability.VPVNP.CompressorRecords.BlockClock.fixedFuel`, `OAI.Computability.VPVNP.CompressorRecords.BlockClock.refreshHeaders`, `OAI.Computability.VPVNP.CompressorRecords.BlockClock.small`, `OAI.Computability.VPVNP.CompressorRecords.BlockClock.workerFuel`, `OAI.Computability.VPVNP.CompressorRecords.BlockIndex.earlier`, `OAI.Computability.VPVNP.CompressorRecords.BlockIndex.later`, `OAI.Computability.VPVNP.CompressorRecords.CompiledResident.RefreshPayload`, `OAI.Computability.VPVNP.CompressorRecords.CompiledResident.ShrinkPayload`, `OAI.Computability.VPVNP.CompressorRecords.CompiledResident.payload`, `OAI.Computability.VPVNP.CompressorRecords.CompiledResident.refreshing`, `OAI.Computability.VPVNP.CompressorRecords.CompiledResident.resident`, `OAI.Computability.VPVNP.CompressorRecords.CompiledResident.shrinking`, `OAI.Computability.VPVNP.CompressorRecords.CurrentResident.resident`, `OAI.Computability.VPVNP.CompressorRecords.DetailedResident.resident`, `OAI.Computability.VPVNP.CompressorRecords.PortRefresh.Build.Stored` and 48 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_HistoryChildren`, `MultitapeWeakETH_HistoryForest`, `MultitapeWeakETH_HistoryKernelLevel`, `MultitapeWeakETH_HistoryLayout`, `MultitapeWeakETH_HistoryVisitChildren`, `MultitapeWeakETH_PacketSpan`, `MultitapeWeakETH_PlacedPackets`, `MultitapeWeakETH_ResidentHistory`, `MultitapeWeakETH_ShrinkKernelReader`, `MultitapeWeakETH_ShrinkSiteArguments`, `MultitapeWeakETH_TerminalColumns`, `VPVNP_CompressorBlockClock`, `VPVNP_CompressorBlockIndex`, `VPVNP_CompressorBlockShrinkPrefixFits`, `VPVNP_CompressorCompiledResident`, `VPVNP_CompressorCurrentResident`, `VPVNP_CompressorDetailedResident`, `VPVNP_CompressorRecordRefreshBuild`, `VPVNP_CompressorRecordsSelectedArena`, `VPVNP_CompressorRecordsSelectedPreimages`, `VPVNP_CompressorRecordsSelectedScore`, `VPVNP_CompressorRefreshPayloadHistory`, `VPVNP_CompressorScheduledTraceData`, `VPVNP_CompressorSelectedChildDirectory`, `VPVNP_CompressorSelectedDirectoryHistory`, `VPVNP_CompressorSelectedPayloadReadback`, `VPVNP_CompressorSelectedTermWorker`, `VPVNP_CompressorSelectedTerms`, `VPVNP_CompressorShrinkAllocatedTables`, `VPVNP_CompressorShrinkBundlePackets`, `VPVNP_CompressorShrinkBundlePlan`, `VPVNP_CompressorShrinkBundleWalk`, `VPVNP_CompressorShrinkDemandGatherCall`, `VPVNP_CompressorShrinkHeaderGreedyPackets`, `VPVNP_CompressorShrinkHeaderGreedyWindow`, `VPVNP_CompressorShrinkHeaderVisitWalk`, `VPVNP_CompressorShrinkReadbackTransfer`, `VPVNP_CompressorShrinkResidentLayout`, `VPVNP_CompressorShrinkResidentRun`, `VPVNP_CompressorShrinkTermSelection`, `VPVNP_CompressorSourceScanned`, `VPVNP_PairShrinkPhysicalSourceBounds`, `VPVNP_PairShrinkPublishedSupplyWords`, `VPVNP_PairShrinkResidentHeaderWords`, `VPVNP_PairShrinkResidentSources`, `VPVNP_ShrinkFieldBounds`.
--
--   **Imports.** It imports the bundle `OAIQ684E030` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ684E009`; the statements `OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch.selected_geometry_fit`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.group` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.header_walk`; the proof of `OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.header_walk`.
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
import Definitions.hex_12.hex_af.Def_OAIQ684E030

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

/-- For each admitted term, bound the number of base entries in a map, its
outer coordinates and all eight supply fields with one block constant. -/
theorem shrinkTerm_bounds (m : P.Motif) (i : P.ShrinkChoice number w B m) :
    repetitions B (P.shrinkDemandWidths number w m) ≤ fieldFactor B * (W + 1) ∧
      ∀ e, i.val e ≤ fieldFactor B * (W + 1) ∧
        P.shrinkSupplyWidths number w B m i e ≤ fieldFactor B * (W + 1) := by
  have h := linear_field_bounds B W _ (P.shrinkDemandWidths_le hc hd number w hw m)
  exact ⟨h.1, h.2 _ i.property⟩

end PackingData

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedTerms
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native term rows for the selected shrinking and refresh levels

Both kinds of level run a fixed demand/supply grid. The finite row family
below uses the original pass's choice at the actual motif or port block.
Consequently a successful scan writes the demand grid point, repetition
count and supply coordinates for that same branch. Its charged probes
depend on the number of motifs and fixed grid, while the local arithmetic
also depends on the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

open scoped Classical

namespace CompressorRecords.SelectedTerms

open Compression PairSimulation.LocalHistory MotifGrid MotifBlocks MotifSelector MotifConversion BurstRAM

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

variable {a g b n : ℕ} {X : State a g} {p : StatePass R X b n}

namespace Grid

variable (G : Grid k)

/-- Grid-dependent coefficient in the event bound for one row as a function of word width and
log demand width. -/
def stepConstant : ℕ :=
  6*G.d + (11*G.d+4)*G.block.grid.demands.toList.length + 8 +
    6*G.d + 7*(∑ i, MotifAdmission.weight G.p i).size + 10 + 8 +
    12*G.e + 2*(G.block.scale*G.block.radius.num.natAbs).size +
    4*(MotifAdmission.denominator G.q).size + 20 + 14 + 4*G.e

end Grid

/-- Common coefficient in the per-row event bound for the shrinking and refresh grids. -/
def stepConstant (B : S.Templates) : ℕ := max (shrinkGrid B).stepConstant (refreshGrid B).stepConstant

end CompressorRecords.SelectedTerms

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedScore
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Layout scores from the selected term records

For each motif the row stores its common repetition count and the payload
width of each of its eight supply coordinates. Adding selector bits recovers
the widths entering the two competing layout energies. Reindexing the sum by
the physical motif scan order proves that a strict comparison of the two
integer totals selects exactly the compressor's common layout.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedScore

open Compression ShrinkMotif ShrinkEnergy MotifConversion BurstRAM PairSimulation.LocalHistory
open scoped Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

/-- The physical scan order of motifs used to index the selected term records. -/
abbrev motifOrder : Order X.packingData.Motif := ⟨Fintype.card X.packingData.Motif, ShrinkMotifOrder.entries X⟩

end CompressorRecords.SelectedScore

end

end VPVNP
end Computability
end OAI
end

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

/-- Number of selected motif term rows, counted in the physical motif order used by the score
pass. -/
abbrev motifs := (SelectedScore.motifOrder X).length

variable (termBase stride : Word w)

/-- Address immediately after the fixed-stride motif term rows, where the first layout score is
stored. -/
def origin := termBase.val + motifs X*stride.val
/-- Start of the placement columns, three words past the score origin to allow for two scores
and the chosen-layout bit. -/
def placementBase := origin X termBase stride + 3
/-- Start of the demand-role records after the four placement columns of one word per old
position. -/
def roleBase := placementBase X termBase stride + 4*positions X
/-- Exclusive end of the selected arena, after four role words for each absolute old arc. -/
def endAddr := roleBase X termBase stride + 4*DemandRAM.absoluteCount X

end CompressorRecords.SelectedArena

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native construction of a complete degree-refresh level

The sole data input is a represented old incidence directory. On each legal branch, the
program prepares both segment endpoints, reads the block demands, chooses admitted terms,
installs their supply widths and builds the next six incidence columns. All arrays use
the packed allocation, with a single end-address bound. The same final memory retains the
individual demands, selected grid rows, repetition counts and payload coordinates used by
the local history tests.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Build

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry MotifConversion
open NewSlots RefreshRAM Allocation

variable {bits a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (choice : DyadicRefreshChoice X E hdH conn F)
  (ties : Fin t ≃ Tie (2^a)) (T : IncidenceDirectory bits) (start stride : ℕ)

local notation "P" => plan X a₀ dH t stride start
local notation "Q" => Plan.scratch P bits
local notation "N" => Fintype.card X.Base * 2^a * 2^g
local notation "S" => N*2^a
local notation "sourceBase" => word (bits := bits) (Plan.demand P)
local notation "termBase" => word (bits := bits) (Plan.term P)
local notation "demand" => blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X)

/-- All local input fields that the subsequent history traversal can read from this level. -/
structure Stored (fit : S ≤ 2^bits) (m : Memory bits) : Prop where
  segments : SegmentFields X Q fit m
  demands : ∀ s, DemandPreparation.demandAt ties (DemandScan.rowBase X t sourceBase s) m = demand s
  terms : SupplyScan.TermFields X E hdH conn F choice termBase stride m
  readback : ∀ s, TermRecordScan.Fields F finProdFinEquiv.symm (fun _ => zero_lt_one)
    (demand s) (choice s).val (SupplyScan.recordBase X termBase stride s) m

end CompressorRecords.PortRefresh.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkDemandGatherCall
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gathering the two demand widths of a shrinking motif

Each visit copies a pair of words from two strided source arrays into adjacent
cells of the demand array. The cursor enumerates rows and columns in row-major
order. The visit reads both widths before writing the pair, so its memory
formula holds even when source and destination addresses coincide.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkDemandGather

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Number of native operations for one demand-width pair, including the two reads, two writes
and cursor increment. -/
def cost : ℕ := ops.length

end CompressorRecords.ShrinkDemandGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense shrinking visits between greedy preparation and term selection

The preliminary placement uses layout zero. Classification, append, gather
and rank work in the dyadic rank arena. After ranking, its gathered-key
rectangle becomes the absolute motif ID rectangle. Sorted widths, the two
prefixes and AB pieces occupy the consecutive width arena. The resulting
heads are the inputs to the motif demand and term planners.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData PhaseRecipe BlockPlanner
open scoped Fin.CommRing

variable (step a : ℕ) (origin : Expr)

variable (shape : DescriptorSpace.Shape)

theorem visits_length : (visits shape step a origin).length = 11 := rfl

end CompressorRecords.ShrinkBundlePlan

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

/-- The first address after the selected role records, reserved for the new sites' preimage
counts. -/
def countStart := endAddr X term stride
/-- The address immediately after the count column where the directory stores the old site
identifiers. -/
def rowStart := countStart X term stride + ShrinkPreimages.newCount X
/-- The exclusive upper bound of the preimage directory, after space for every old site
identifier. -/
def stop := rowStart X term stride + ShrinkPreimages.oldCount X

end CompressorRecords.SelectedFinish

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermSelection
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shrinking choices from the physical balanced and original wire widths

The gather and the fused term verifier run on successive memory states.
Their successful streams biject with the actual six-party terms at the
packed CD motifs. Grid, repetition and payload words remain available at
the same dense ordinal for scoring and interval subdivision.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermSelection

open Compression Compression.PackingData MotifGrid MotifBlocks MotifConversion ShrinkMotif BurstRAM
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {factor : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

local notation "N" => ShrinkTermInputs.motifCount X
local notation "roles" => ShrinkSliceArrays.supplyRoles
local notation "demand" => ShrinkTermInputs.demand X

/-- Supply tapes and term rows both use the physical bundle/rank ordinal. -/
noncomputable def tapes (s : X.ShrinkSelection F) (w : ℕ) (j : Fin N) : List Bool :=
  TermRecordScan.tape F roles (demand j) w (s (ShrinkMotifOrder.entries X j)).val

/-- The native shrinking term verifier instantiated with the two demand roles and the dense
demand and term addresses. -/
noncomputable abbrev termProgram (dense term : BurstRAM.Word w) (stride : ℕ) :=
  TermWorker.program F finTwoEquiv roles (addr dense term stride)

/-- The physical term scan runs on the tapes of the given selection, stores each motif's
selected fields, and has the stated cursor, frame, report count and resource bounds. -/
structure Written (dense term : BurstRAM.Word w) (stride cap : ℕ) (s : X.ShrinkSelection F)
    (before : Memory w) (rs : List (Report w)) : Prop where
  run : runSegment (termProgram F dense term stride) cap (some 0) before (List.ofFn (tapes F X s w)) = some rs
  fields : ∀ m, TermRecordScan.Fields F roles demandMass_pos
    (X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth m) (s m).val
    (rowBase X term stride m) (after before (eventLog rs))
  frame : ∀ x, x < term.val ∨ term.val + N*stride ≤ x → after before (eventLog rs) x = before x
  cursor : endState (some (0 : BurstRAM.Word w)) rs = some (N : BurstRAM.Word w)
  count : rs.length = N
  branches : branchPaths rs = List.ofFn (tapes F X s w)
  probes : countProbes (eventLog rs) ≤ N * TermRecordScan.probesPerRow F 2 8
  steps : (eventLog rs).length ≤ N * TermWorker.budget F 2 8 w X.maxWireWidth

end CompressorRecords.ShrinkTermSelection

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Instantiate the resident workspace at `first` using the actual number of packed sites and
the motif order of the shrinking state. -/
def layout (first : ℕ) : Layout := ⟨ShrinkPreimages.newCount X,(shrinkMotifOrder X).length,first⟩

end CompressorRecords.ShrinkResidentLayout

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockIndex
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selector visits in the fixed chronological block

A shrinking selector follows its header, greedy, bundle and dense demand
passes. A refresh selector follows its header, three segment scans and all
tie demands. The ordinal formulas below locate the same native worker in
every repeated block and identify its compiled calendar phase.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockIndex

open PhaseRecipe BlockPlanner Compression

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

/-- All shrinking visits in the block strictly before step `i`. -/
def earlier (i : Fin S.steps) : List Visit :=
  ((List.finRange S.steps).take i.val).flatMap (BlockProgram.shrink B)

/-- The shrinking visits strictly after step `i`, followed by the block's refresh. -/
def later (i : Fin S.steps) : List Visit :=
  ((List.finRange S.steps).drop (i.val+1)).flatMap (BlockProgram.shrink B) ++ BlockProgram.refresh B

theorem split_block (i : Fin S.steps) :
    BlockProgram.block B = earlier B i ++ BlockProgram.shrink B i ++ later B i := by
  let ls := List.finRange S.steps
  have hi : i.val < ls.length := by simp [ls]
  have elem : ls[i.val] = i := by simp [ls]
  have split : ls = ls.take i.val ++ i :: ls.drop (i.val+1) := by
    conv_lhs => rw [← List.take_append_drop i.val ls, List.drop_eq_getElem_cons hi, elem]
  change ls.flatMap (BlockProgram.shrink B) ++ _ = _
  conv_lhs => rw [split]
  simp only [earlier,later,ls,List.flatMap_append,List.flatMap_cons,List.append_assoc]

end CompressorRecords.BlockIndex

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledTraceData
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The application-specific stored graph and the records of all previously
selected levels. The controller fields are tracked separately. -/
abbrev Resident (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) (w : ℕ) :=
  List (SelectedLevel B f hf) → {a g : ℕ} → State a g → Memory w → Prop

end CompressorRecords.ScheduledTrace

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedDirectoryHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The directory arrays and their native header words in one memory.
The upper bound for each array is the next level, even though the common
traversal limit is the start of the DFS arena. -/
structure Past (initial : TaggedLayer) (L : Layout) (base : ℕ) (past : List (SelectedLevel B f hf))
    (raw : Memory w) where
  /-- Placement directory of each previously selected level, as represented in the current raw
  memory. -/
  dirs : (i : Fin past.length) → LevelDirectory past[i] raw base
  within : ∀ i : Fin past.length, ((dirs i).pub 5).val + ((dirs i).pub 2).val*((dirs i).pub 4).val ≤
    levelStart L (i.val+1)
  lower : ∀ i : Fin past.length, levelsBase L ≤ ((dirs i).pub 1).val
  current : ∀ j ≤ past.length, raw (levelStart L j+14) = (layerBase B.recordLimit base (layers B f hf initial past) j : Word w)
  role : ∀ j : Fin (layers B f hf initial past).length, raw (levelStart L j.val+27) = ((layers B f hf initial past)[j].role.code : Word w)
  old : ∀ i : Fin past.length, raw (levelStart L i.val+21) = (dirs i).pub 0
  directory : ∀ i : Fin past.length, raw (levelStart L i.val+22) = (dirs i).pub 2 ∧
    raw (levelStart L i.val+24) = (dirs i).pub 3 ∧ raw (levelStart L i.val+25) = (dirs i).pub 5 ∧
    raw (levelStart L i.val+26) = (dirs i).pub 4

/-- Past portion of the scheduled branch boundary. -/
def Prefix (initial : TaggedLayer) (L : Layout) (base : ℕ) (past : List (SelectedLevel B f hf))
    {a g : ℕ} (Y : State a g) (raw : Memory w) : Prop :=
  Nonempty (Past B f hf initial L base past raw) ∧ currentCount B f hf initial past = Y.positions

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

/-- The current level index is the number of previously selected passes. -/
def resident (initial : TaggedLayer) (L : Layout) (base n : ℕ) (initialFrame : Fin 8 → Word w) :
    ScheduledTrace.Resident B f hf w :=
  fun past {_ _} X m =>
    SelectedDirectoryHistory.Prefix B f hf initial L base past X m ∧
    CurrentGraph.Current L past.length X n m ∧ Frame.data (header w L 0 + 6) m = initialFrame

end CompressorRecords.CurrentResident

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDetailedResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selected payloads at a compressor boundary

The current incidence graph and placement directories share their memory
with the parser data produced by earlier passes. Appending a selected pass
retains its post-memory as the new snapshot. For older snapshots, only the
completed levels and the current graph's pointer and incidence bank need
to agree with the previous boundary.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DetailedResident

open BurstRAM Compression DescriptorSpace PairSimulation.LocalHistory PairSimulation.TraversalRows
open PairSimulation.TraversalRoles
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) {w : ℕ}

/-- Readable current graph, placement directories and selected parser snapshots. -/
def resident (initial : TaggedLayer) (L : Layout) (base n : ℕ) (initialFrame : Fin 8 → Word w)
    (data : SelectedPayloadHistory.Data (w := w) B f hf) : ScheduledTrace.Resident B f hf w :=
  fun past {_ _} X m =>
    CurrentResident.resident B f hf initial L base n initialFrame past X m ∧
    SelectedPayloadHistory.Past B f hf L data past m

end CompressorRecords.DetailedResident

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPayloadHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native refresh records retained by the selected history

A refresh reads its selected demands and terms from its own level. The
successor contributes six incidence pointers and the packed graph itself.
The old header supplies the traversal arena and its frame stride.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshPayloadHistory

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh DescriptorSpace
open PortRefresh PortRefresh.Allocation SourceTransport
set_option maxHeartbeats 1600000

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w g : ℕ} (L : Layout) (i n : ℕ) (X : State S.portExponent (S.portExponent+g))
local notation "hE" => Nat.two_pow_pos S.expanderExponent
local notation "hC" => And.left (S.port_bound.connected_and_pos S.port_order)
variable (choice : DyadicRefreshChoice (a₀ := S.degreeExponent 0) (g := g) X S.graph
  (Nat.two_pow_pos S.expanderExponent) (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
local notation "Y" => dyadicRefreshNext X S.graph hE hC B.refresh S.port_order (And.right S.degree_bounds) choice
local notation "s" => RefreshBlockPlan.shape B
local notation "start" => arrayBase L i
local notation "P" => plan X (S.degreeExponent 0) (LevelRecipe.Shape.dH s) (LevelRecipe.Shape.ties s) (LevelRecipe.Shape.stride s) start
local notation "oldDir" => packedIncidence L w i (X.positions*2^S.portExponent)
local notation "newDir" => packedIncidence L w (i+1) (State.positions Y*2^(S.degreeExponent 0))

/-- The selected refresh's native term, old and new graphs, and DFS arena. -/
structure Data (m : Memory w) : Prop where
  fits : (P).segments ≤ 2^w
  stored : Build.Stored X S.graph hE hC B.refresh choice (RefreshBlockPlan.order B) start (s).stride fits m
  old : (oldDir).Represents X m
  new : (newDir).Represents Y m
  geometry : TraversalHeaders.Geometry (Fintype.card X.Base) g (levelStart L i) (levelStart L (i+1)) start
    ⟨n,PairSimulation.NodeArguments.frameStride (slotDegree S) n⟩ oldDir newDir m

end CompressorRecords.RefreshPayloadHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceScanned
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The planner part is fixed with the program text. Only the bound for the
native worker calls may depend on the live word width. -/
def scanCap (A : Script) (maxFuel : ℕ) : ℕ :=
  max (Finset.univ.sup fun i ↦ (A.plan.recipes i).2.code.length+1+2*Online.N A.size A.size+5)
    (maxFuel+3+4*(Schedule.arity A.catalog+1)+2*Online.N A.size A.size+5)

end SourceOnline
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native sources for dense shrinking visits

Each stage indexes its worker in the block planner. The first ten stages
replay the placement, rank and width reports from the physical shrinking
run, starting in the memory left by the two greedy assignments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan.Scheduled

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe BlockPlanner
open scoped Fin.CommRing

variable (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr)

/-- Select the planned catalog visit corresponding to a bundle stage at the specified level and
arena. -/
def Stage.visit (j : Stage) : Visit :=
  (visits shape step a origin)[j.index.val]'(by rw [visits_length]; exact j.index.isLt)

end CompressorRecords.ShrinkBundlePlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedChildDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The seven child-scan operands at a selected level

The child decoder reads its old-level directory in one contiguous block
at scalar 14. The following six scalar words come from the pass metadata
packet. Its first word is the carried DFS base, supplied at traversal by
the chronological directory history.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedChildDirectory

open BurstRAM Compression DescriptorSpace PairSimulation.NodeArguments PairSimulation.NodeArguments.ChildScan
open BlockPlanner Schedule
open scoped Fin.CommRing

variable {w a g : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (L : Layout) (i n : ℕ) (X : State a g) (m : Memory w)

local notation "head" => levelStart L i
local notation "T" => packedIncidence L w i (X.positions*2^a)
local notation "arena" => Arena.mk n (frameStride (slotDegree S) n)

/-- All seven words at the actual header pointer. The first word may be
given as any natural representative of the stored DFS row base. -/
structure Stored : Prop where
  room : head+20 < 2^w
  wide : 20 < levelWords L
  bank : ∀ older : ℕ, m (head+14) = (older : Word w) →
    (directory a older B.recordLimit arena T).Stored m ((head : Word w)+14)

end CompressorRecords.SelectedChildDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedPayloadReadback
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading selected role-specific payloads and successor pitches

The actual scheduled pass determines the type of its selected term.
A shrinking stage always has a successor pass, whose metadata publisher
writes the pitch needed to decode the new-state party operands.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedPayloadHistory

open BurstRAM Compression DescriptorSpace PairSimulation.LocalHistory
open scoped Fin.CommRing

variable {w : ℕ} {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)

/-- Type of predicates relating a selected shrinking term, its tape, and memory at a specified
history level. -/
abbrev Shrinking :=
  ∀ (_level : ℕ) (i : Fin S.steps) {g n : ℕ} (h : n = packingLaneBits (S.degreeExponent i.castSucc) g)
    (X : State (S.degreeExponent i.castSucc) n),
    (B.shrinkPassAt f hf i h X).step.Choice → List Bool → Memory w → Prop

/-- Type of predicates relating a selected dyadic refresh term, its tape, and memory at a
specified history level. -/
abbrev Refreshing :=
  ∀ (_level : ℕ) {g : ℕ} (X : State S.portExponent (S.portExponent+g)),
    Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
      (S.port_bound.connected_and_pos S.port_order).1 B.refresh → List Bool → Memory w → Prop

variable {B f hf}

def atOrigin (shrink : Shrinking (w := w) B f hf) (refresh : Refreshing (w := w) B)
    (j : ℕ) {a g b n : ℕ} {X : State a g} {p : StatePass R X b n} :
    PassOrigin B f hf p → p.step.Choice → List Bool → Memory w → Prop
  | .shrink i h Y => shrink j i h Y
  | .refresh Y => refresh j Y

/-- Dispatch the payload predicate on the pass's typed origin. The
constructor exposes the native choice and input state to the producer. -/
def byOrigin (shrink : Shrinking (w := w) B f hf) (refresh : Refreshing (w := w) B) :
    Data (w := w) B f hf :=
  fun j v => atOrigin shrink refresh j v.origin v.term v.selector

end CompressorRecords.SelectedPayloadHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkAllocatedTables
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

local notation "ns" => ShrinkBundlePlan.thickCount (a i)
local notation "nt" => ShrinkBundlePlan.cap (a i)
local notation "sitesOrd" => Shrink.packedIndex (a := a i) (g := g) X.baseIndex

variable {F : DescriptorSpace.Shape} {origin abArena : Expr} {pub : Fin 5 → Word w} {state : Word w} {ref : Memory w}

/-- Every assigned bundle's final bank stores the intersections between its old thick fields
and new AB pieces in the prescribed orders. -/
abbrev ABFields (first : ℕ) (out : Memory w) :=
  ∀ bundle, IndexedStarts.Stored (ShrinkABSliceTable.bank first ns nt (BundleLists.portIndex sitesOrd bundle).val)
    (ShrinkSliceArrays.thickWidths X.packingData X.shrinkOrder X.packingWidth bundle)
    (ShrinkSliceArrays.abWidths X.packingData X.shrinkNumber X.packingWidth bundle) out

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkPhysicalSourceBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical extents of a shrinking level's resident sources

Both the input and successor incidence banks fit the descriptor's slot
capacity. The selected term rows end before the AB table. The surviving
and ordered slot tables, and both resident directories, lie before the next
level header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkResidentSources

open BurstRAM Compression CompressorRecords CompressorRecords.DescriptorSpace
open CompressorRecords.ShrinkBlockInputs ShrinkSlots
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (base : Word w) (positions blocks cur : ℕ)

local notation "lay" => BlockProgram.layout B base.val positions blocks
local notation "cut" => tableBase lay cur (0 : Fin 6)
local notation "first" => tableBase lay cur (1 : Fin 6)
local notation "width" => tableBase lay cur (2 : Fin 6)
local notation "slots" => tableBase lay cur (3 : Fin 6)
local notation "resident" => tableBase lay cur (5 : Fin 6)
local notation "term" => ShrinkInput.termHead (w := w) X cut
local notation "step" => (10 : Word w)
local notation "role" => SelectedArena.roleBase X term step
local notation "shape" => levelShape (b := b i) X
local notation "heads" => ShrinkOutput.heads shape role slots
local notation "ns" => ShrinkBundlePlan.thickCount (a i)
local notation "nt" => ShrinkBundlePlan.cap (a i)

/-- Address bounds for one physical source level and its copied successor. -/
structure Bounds : Prop where
  nextLive : cur + 1 < (lay).levels
  room : endAddress lay < 2 ^ w
  oldCapacity : IncidenceDirectory.slotCount X ≤ slotCapacity lay
  nextCapacity : actualCount shape ≤ slotCapacity lay
  termBefore : ShrinkInput.termEnd X cut 10 ≤ first
  termRoom : ShrinkInput.termEnd X cut 10 < 2 ^ w
  selectedBefore : SelectedFinish.stop X term step ≤ first
  fresh : ShrinkInput.stop X cut ≤ first
  widthAfter : first + (ShrinkInput.plan X cut).B * IndexedStarts.capacity ns nt ≤ width
  slotAfter : ShrinkOutput.slotsBase X (ShrinkOutput.widthBase X (term).val (step).val role width)
    shape ≤ slots
  packedRoom : ShrinkOutput.stop (b := b i) X (term).val (step).val role width < 2 ^ w
  slotRoom : finish shape heads < 2 ^ w
  residentEnd : (ShrinkResidentLayout.layout X resident).endAddr ≤ levelStart lay (cur + 1)
  slotEnd : finish shape heads ≤ levelStart lay (cur + 1)

end PairSimulation.ShrinkResidentSources

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkPublishedSupplyWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The four published addresses used to read surviving shrink operands

The absolute motif directory is the last word of the term publication.
The next level, inverse-slot table and interval bank are the first three
words of the following data publication. The latter reads the memory
left by the term publisher.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkPublishedSupplyWords

open BurstRAM Compression CompressorRecords CompressorRecords.DescriptorSpace
open CompressorRecords.BlockPlanner CompressorRecords.PhaseRecipe CompressorRecords.Schedule
open CompressorRecords.ShrinkBlockInputs CompressorRecords.SourceOnline
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (base : Word w) (positions blocks t : ℕ)

local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "sh" => ShrinkSlots.levelShape (b := b i) X

section Words

variable (level : ℕ)
local notation "levelTab" => (fun j : Fin 6 ↦ tableBase L level j)
local notation "levelTerm" => ShrinkInput.termHead (w := w) X (levelTab 0)
local notation "levelHeads" => ShrinkOutput.heads sh (SelectedArena.roleBase X levelTerm 10)
  (levelTab 3)
local notation "levelAlloc" => ShrinkSliceSweep.selectedAllocation B.shrink X sel levelTerm 10
  (levelTab 2) (SlotLevel.Shape.subdivisions sh)

/-- Supply pointers in an absolute chronological level header. -/
structure Stored (mem : Memory w) : Prop where
  absolute : mem (levelStart L level + 39) =
    ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X (levelTab 0)) w
  successor : mem (levelStart L level + 40) = (levelStart L (level + 1) : Word w)
  inverse : mem (levelStart L level + 41) = (SlotLevel.inverseHead sh levelHeads : Word w)
  interval : mem (levelStart L level + 42) = ((levelAlloc).widthEnd : Word w)

end Words

end PairSimulation.ShrinkPublishedSupplyWords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkReadbackTransfer
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shrinking slice readbacks after later memory writes

The AB endpoint lists, surviving interval descriptors and sparse subdivision
widths lie below the ordered-slot workspace. A subsequent pass that preserves those addresses can read them in its own
terminal memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open BurstRAM Compression Compression.PackingData ShrinkBlockInputs ShrinkSliceSweep SlotLevel ShrinkSlots
open Compression.ShrinkMotif MotifBlocks MotifGrid
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (term stride : Word w)

local notation "sh" => levelShape (b := b i) X
local notation "role" => SelectedArena.roleBase X term stride
local notation "bankAt" => splitBank (b := b i) X B.shrink sel term stride.val role
local notation "sitesOrd" => Shrink.packedIndex (a := a i) (g := g) X.baseIndex

/-- The AB and surviving CD tables of a single selected block, as read from
one physical memory. -/
structure SliceReadbacks (first width : ℕ) (post : Memory w) : Prop where
  abFields : ABFields i X first post
  intervals : ∀ j, Image ((bankAt width).row j)
    (selected X.packingData X.shrinkNumber sitesOrd (bankAt width) B.shrink X.packingWidth sel j) post
  sparseWidths : SlotWidthScan.SplitRows X.packingData (sh).subdivisions X.baseIndex
    (bitWordFinEquiv (Shrink.J (a i))) (bitWordFinEquiv g) (branchWidth X B.shrink sel)
    (widthBase X term.val stride.val role width) post

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native construction of both local resident tables in chronological memory -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentRun

open Compression BurstRAM PrimedStackRAM PairSimulation.LocalHistory
open ShrinkResidentLayout
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (first : ℕ)
variable (absolute roleHead : Word w) (side : Bool)

/-- The preimage collector takes six words for the chosen resident kind, giving its size and
owner base, the packed-site count and counter base, the row capacity, and the ID row base. -/
def outputBank (maps : Bool) := (layout X first).params a maps w

end CompressorRecords.ShrinkResidentRun

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkResidentHeaderWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Chronological retention of a shrinking level's resident header -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkResidentHeaders

open BurstRAM Compression CompressorRecords DescriptorSpace BlockPlanner SourceOnline ShrinkSlots
open SourceTransport ShrinkBlockInputs Schedule
open scoped Fin.CommRing

variable {K : Type*} [_root_.Field K] {S : BlockSchedule K} (B : S.Templates)
variable (i : Fin S.steps) {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (sel : SelectedScore.Selection B X) (base : Word w) (positions blocks cur n : ℕ)
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "here" => levelStart L cur
local notation "next" => levelStart L (cur + 1)
local notation "tab" => (fun j : Fin 6 ↦ tableBase L cur j)
local notation "T" => packedIncidence L w cur (DemandRAM.oldCount X)
local notation "sh" => levelShape (b := b i) X
local notation "H" => ShrinkResidentLayout.layout X (tab 5)

private noncomputable local instance instDecidableEqBase_r40d7c0_1 : DecidableEq X.Base := Classical.decEq _
/-- Header values retained in the selected pass history. The successor's layer base
and descriptor pitch come from the DFS directory history and the next pass. -/
structure Words (mem : Memory w) : Prop where
  level : ShrinkCallHeader.Level X B.shrink sel (here : Word w) mem T (tab 0)
    (mem (here + 14)).val (B.recordLimit + 2) (tab 1)
  length : mem (here + 17) = (n : Word w)
  residentHeads : ∀ j : Fin 6, mem (here + (30 + j.val)) =
    (ShrinkResidentsPlan.headValues H j : Word w)
  supply : ShrinkPublishedSupplyWords.Stored B i X sel base positions blocks cur mem
  successor : PortRefresh.TraversalHeaders.HeadBank L (cur + 1) (actualCount sh) mem
  oldRoom : here + 65 < 2 ^ w
  nextRoom : next + 65 < 2 ^ w

end PairSimulation.ShrinkResidentHeaders

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkResidentSources
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Source records of a selected shrinking level

The input incidence, old-port lists, sorted ranks, dense demand pairs, term
words, resident directories, slice banks and ordered-slot rectangles occupy
the producing level. The copied successor incidence occupies its own
canonical bank. All components here describe one selected branch at one
chronological level and one memory snapshot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkResidentSources

open BurstRAM Compression CompressorRecords CompressorRecords.DescriptorSpace
open CompressorRecords.ShrinkBlockInputs Compression.ShrinkMotif ShrinkSlots
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} {δ : ℝ} (X : State (a i) (packingLaneBits (a i) g))
variable (ready : Ready (2 ^ a i) (Shrink.colors (a i)) (2 ^ b i) δ)
variable (sel : SelectedScore.Selection B X) (base : Word w) (positions blocks cur : ℕ)

noncomputable local instance instDecidableEqBase : DecidableEq X.Base := Classical.decEq _

local notation "lay" => BlockProgram.layout B base.val positions blocks
local notation "cut" => tableBase lay cur (0 : Fin 6)
local notation "first" => tableBase lay cur (1 : Fin 6)
local notation "width" => tableBase lay cur (2 : Fin 6)
local notation "slots" => tableBase lay cur (3 : Fin 6)
local notation "resident" => tableBase lay cur (5 : Fin 6)
local notation "term" => ShrinkInput.termHead (w := w) X cut
local notation "dense" => ShrinkInput.demandHead (w := w) X cut
local notation "absHead" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X cut) w
local notation "side" => SelectedFinish.chosen B X sel
local notation "shape" => levelShape (b := b i) X
local notation "heads" => ShrinkOutput.heads shape (SelectedArena.roleBase X term 10) slots
local notation "sourceInc" => packedIncidence lay w cur (DemandRAM.oldCount X)
local notation "nextInc" => packedIncidence lay w (cur + 1) (actualCount shape)

/-- Typed data consumed by resident-party handlers after the native
shrinking pass and its successor-incidence copy. -/
structure Data (mem : Memory w) : Prop where
  old : ShrinkCallHeader.OldTables X mem sourceInc cut
  pairs : ShrinkTermInputs.statePairs X dense mem
  terms : ∀ m, TermRecordScan.Fields B.shrink ShrinkSliceArrays.supplyRoles
    demandMass_pos
    (X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth m) (sel m).val
    (ShrinkTermSelection.rowBase X term 10 m) mem
  residents : ∀ maps, ShrinkHistoryRows.Directory (ShrinkResidentDirectory.oldOrder X maps)
    (ShrinkHistoryRows.packedOrder X) (ShrinkResidentDirectory.place X maps side)
    (ShrinkResidentRun.outputBank X resident maps) mem
  absolute : MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber absHead mem
  slices : ShrinkOutput.SliceReadbacks B i X sel term 10 first width mem
  sorted : Build.OrderedTables X ready side heads mem
  successor : (nextInc).ActualColumns (X.shrinkNext B.shrink ready sel) mem

end PairSimulation.ShrinkResidentSources

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCompiledResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resident data from the two compiled compressor passes

The selected origin fixes the input state and the type of its choice.
A shrink stores its term, ranking and slot tables together with the
published party header words. A refresh stores its demand and term records,
input and output incidence, and traversal geometry. The chronological
level gives the addresses at which later site workers read these records.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.CompiledResident

open BurstRAM Compression DescriptorSpace PairSimulation PairSimulation.LocalHistory
open SelectedPayloadHistory
open scoped Fin.CommRing

variable {w : ℕ} {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)
variable (workspace : Word w) (positions blocks n : ℕ)
local notation "L" => BlockProgram.layout B workspace.val positions blocks

/-- The selected shrinking sources, address bounds and published headers. -/
structure ShrinkPayload (cur : ℕ) (i : Fin S.steps) {g : ℕ}
    (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
    (sel : SelectedScore.Selection B X) (m : Memory w) : Prop where
  bounds : ShrinkResidentSources.Bounds B i X workspace positions blocks cur
  sources : ShrinkResidentSources.Data B i X (S.shrink i) sel workspace positions blocks cur m
  words : ShrinkResidentHeaders.Words B i X sel workspace positions blocks cur n m
  child : SelectedChildDirectory.Stored B L cur n X m
  termRun : ∃ (dense : Word w) (fuel : ℕ) (before : Memory w) (reports : List (Report w)),
    ShrinkTermSelection.Written B.shrink X dense
    (ShrinkInput.termHead X (tableBase L cur (0 : Fin 6))) 10 fuel sel before reports

/-- The selected refresh sources and their readback bounds. The placement
publisher also records the DFS row stride for this chronological level. -/
structure RefreshPayload (cur : ℕ) {g : ℕ} (X : State S.portExponent (S.portExponent+g))
    (choice : Refresh.DyadicRefreshChoice (a₀ := S.degreeExponent 0) (g := g) X S.graph (Nat.two_pow_pos _)
      (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (m : Memory w) : Prop where
  live : cur+1 < (L).levels
  size : X.positions ≤ positions
  fit : endAddress L < 2^w
  sources : RefreshPayloadHistory.Data B L cur n X choice m
  child : SelectedChildDirectory.Stored B L cur n X m

def shrinking : Shrinking (w := w) B f hf := by
  intro cur i g lanes h X sel _ m
  subst lanes
  exact ShrinkPayload B workspace positions blocks n cur i X sel m

def refreshing : Refreshing (w := w) B :=
  fun cur {_} X choice _ m => RefreshPayload B workspace positions blocks n cur X choice m

/-- Select the native payload corresponding to the pass that was actually
executed and the term that its branch selected. -/
def payload : Data (w := w) B f hf :=
  byOrigin (shrinking B f hf workspace positions blocks n) (refreshing B workspace positions blocks n)

/-- The concrete boundary predicate for the compiled calendar. -/
abbrev resident (initial : TraversalRoles.TaggedLayer) (initialFrame : Fin 8 → Word w) :
    ScheduledTrace.Resident B f hf w :=
  DetailedResident.resident B f hf initial L (endAddress L) n initialFrame
    (payload B f hf workspace positions blocks n)

end CompressorRecords.CompiledResident

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockShrinkPrefixFits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word and instruction bounds for the shrinking prefix

The six current incidence columns end before the first scratch table. The
fixed block's table geometry holds the ten-word term array at every selected
degree. A single eventual threshold handles the capacity of the sorted
bundle totals and the arithmetic performed by the nondeterministic term
worker. Its clock is quartic in the binary input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkBranch

open Compression BurstRAM CursorBounds DescriptorSpace Filter
open scoped Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

/-- A common clock for the deterministic gather and every admitted shrinking
term worker, including its private opcode dispatch. -/
def prefixClock (b n : ℕ) :=
  ((SelectedTerms.shrinkGrid B).stepConstant*((b+10)^4+2)+7+ShrinkDemandGather.cost+1)*(n.log2+1)^4

end CompressorRecords.ShrinkBranch

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedTermWorker
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform costs for the selected ordinal-native motif passes

Only the shrink and refresh grids enter the constants. They are independent
of the width data, branch choices, compression level and number of levels.
Every reset uses the same private-work cap. Calls and probes are charged
against the original physical slots of their level.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedTermWorker

open BurstRAM Compression SelectedTerms PairSimulation.LocalHistory

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {A : Type*} [CommRing A] {f : B.Entry → A} {hf : B.IsSolution f}

/-- Private instruction budget shared by the selected motif visits at word width `w`. -/
def clock (B : S.Templates) (w : ℕ) := (SelectedTerms.stepConstant B + 7) * (2*w+1)

end CompressorRecords.SelectedTermWorker

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense shrinking packets at their global block-program ordinals

The window starts after the three header visits and six greedy visits of
the selected shrinking substep. Each packet uses the corresponding worker
table, physical bank and number of empty choice tapes from the native run.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkBundlePackets

open BurstRAM BlockPlanner Compression ShrinkBundlePlan SourceOnline DescriptorSpace
open ShrinkBundlePlan.Scheduled (Stage)
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

/-- The fixed block-program geometry used to locate the shrinking bundle's level headers and
operand tables. -/
abbrev shape := BlockProgram.geometry B
/-- The scratch-table-zero address expression used as the origin of bundle preparation in this
substep. -/
abbrev origin := BlockProgram.arena B i.val 0
/-- The input degree exponent selecting the dimensions of this substep's bundle workers. -/
abbrev exponent := ShrinkBlockInputs.a i

variable {g w : ℕ} (X : State (exponent i) (packingLaneBits (exponent i) g)) (T : IncidenceDirectory w) (start : ℕ)
local notation "worker" => Stage.visit (shape B) i.val (exponent i) (origin B i)

/-- A finite worker-fuel cap for this substep, independent of input length. -/
def maxFuel : ℕ := Finset.univ.sup fun j : Fin stages.length ↦ (worker stages[j.val]).worker.pcs-1

end CompressorRecords.ShrinkBundlePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkHeaderGreedyWindow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The nine initial visits in each shrinking substep

The three header workers and six greedy workers occupy a contiguous window
of the full native block. The static phase and the repeated calendar ordinal
are recovered from the lengths of the actual preceding substeps.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkHeaderGreedyPackets

open Compression BlockPlanner DescriptorSpace

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

/-- The three scheduled visits that publish the shrinking substep's input scalars, output
scalars and directory heads. -/
def headers := BlockHeaderPlan.substep (BlockProgram.geometry B) i.val
  (Scalars.Pass.shrink (ShrinkBlockInputs.a i) (ShrinkBlockInputs.b i))

/-- The six greedy visits for this substep, using its old degree exponent and the first scratch
arena of its level. -/
def greedy := GreedyLevelPlan.visits (BlockProgram.geometry B) i.val (ShrinkBlockInputs.a i)
  (BlockProgram.arena B i.val 0)

/-- The first nine visits of the shrinking substep, with the three header publications
preceding the six greedy visits. -/
def visits := headers B i ++ greedy B i

theorem remaining : ∃ tail, BlockProgram.shrink B i = visits B i ++ tail := by
  unfold BlockProgram.shrink ShrinkBlockInputs.beforeSlices visits headers greedy
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

/-- Locate the nine header and greedy visits as a consecutive segment of the full block script
at shrinking index `i`. -/
def window : Window (BlockProgram.script B) (visits B i) where
  before := BlockIndex.earlier B i
  after := (remaining B i).choose ++ BlockIndex.later B i
  block := by
    let tail := (remaining B i).choose
    have sub : BlockProgram.shrink B i = visits B i ++ tail := (remaining B i).choose_spec
    exact (BlockIndex.split_block B i).trans ((congrArg
      (fun xs => BlockIndex.earlier B i ++ xs ++ BlockIndex.later B i) sub).trans
      (by simp only [List.append_assoc,tail]))

end CompressorRecords.ShrinkHeaderGreedyPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkHeaderVisitWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Three chronological header packets for an actual shrinking level -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkHeaderGreedyPackets

open BurstRAM Compression BlockPlanner DescriptorSpace BlockHeaderRun
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
  (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps) {g : ℕ}
  (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
  (sel : SelectedScore.Selection B X) (tape : List Bool)
variable {w : ℕ} (base : Word w) (positions blocks t : ℕ)

/-- Private-fuel bound for any of the three header calls, obtained from the lengths of both
scalar-row recipes and the descriptor-head publisher. -/
def headerClock := (Scalars.advanceRow (.terminal (ShrinkBlockInputs.a i))
    (.shrink (ShrinkBlockInputs.a i) (ShrinkBlockInputs.b i))).recipe.code.length +
  (Scalars.advanceRow (.shrink (ShrinkBlockInputs.a i) (ShrinkBlockInputs.b i))
    (.terminal (ShrinkBlockInputs.b i))).recipe.code.length +
  (DescriptorHeads.publisher (BlockProgram.geometry B)).recipe.code.length + 1

end CompressorRecords.ShrinkHeaderGreedyPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkHeaderGreedyPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Online source packets for the shrinking header and greedy assignment

The global calendar first relabels the old level, publishes the next header
and its pointers, then executes the six greedy kernels. All nine visits use
their computed operands and actual source traces. The post-memory is the
typed greedy result used by the subsequent placement and rank scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkHeaderGreedyPackets

open BurstRAM Compression BlockPlanner DescriptorSpace BlockHeaderRun SourceTransport
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
  (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps) {g : ℕ}
  (X : GreedyArena.ShrinkingState (ShrinkBlockInputs.a i) g)
  (sel : SelectedScore.Selection B X) (tape : List Bool)
local notation "script₀" => BlockProgram.script B
variable {w : ℕ} (base : Word w) (positions blocks t : ℕ)
local notation "W" => window B i

/-- Common private-fuel bound for a single header or greedy worker call in this shrinking
substep. -/
def fuelBound := max (headerClock B i) (GreedyVisit.maxFuel (ShrinkBlockInputs.a i))

/-- A single clock suffices for all inputs and all block repetitions. Its
finite sum is over the actual nine catalog positions of this substep. -/
def clock :=
  (((W).indices).map (fun j => ((script₀).plan.recipes j).2.code.length+1+2*Schedule.Online.N (script₀).size (script₀).size+5 +
    (fuelBound B i+3+4*(((script₀).catalog j).params+1)+2*Schedule.Online.N (script₀).size (script₀).size+5))).sum

end CompressorRecords.ShrinkHeaderGreedyPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockClock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Fuel bound for the header publishers of the degree-refresh pass. -/
def refreshHeaders := ScheduledRates.headerCap (BlockProgram.geometry B)
  (.refresh S.portExponent (S.degreeExponent 0) S.expanderExponent)

/-- Length-independent fuel allowance covering the deterministic workers, including surviving
slices, refresh headers and shrinking bundle scans. -/
def fixedFuel :=
  95 + (1 + SurvivingNative.ops.length) + refreshHeaders B +
    Finset.univ.sup (ShrinkBundlePackets.maxFuel B)

/-- Length-independent controller allowance for startup, shrinking headers, greedy scans and
online dispatch. -/
def fixedClock :=
  InitialScriptPackets.budget (A) (BlockProgram.layout B 0 0 0) (S.degreeExponent 0) +
    Finset.univ.sup (ShrinkHeaderGreedyPackets.clock B) +
    (30 + 2 * (A).size + 2 * (D) + 5) +
    (20 + 6 * (arity (A).catalog + 1) + 2 * (D) + 5)

/-- Worker fuel at input length `n`, including shrinking prefix preparation and term selection
at the chosen word width. -/
def workerFuel (b n : ℕ) := fixedFuel B + ShrinkBranch.prefixClock B b n +
  SelectedTermWorker.clock B (wordBits b n)

/-- Common online clock obtained by adding the fixed controller allowance to the scan budget at
the current worker fuel. -/
def small (b n : ℕ) := fixedClock B + scanCap (A) (workerFuel B b n)

end CompressorRecords.BlockClock

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalColumns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scanning the two terminal incidence columns on binary tapes -/

namespace OAI.Computability.MultitapeWeakETH.TerminalWords

open IntegerMultiplication Code Carry Staff Strip VPVNP BurstRAM Compression CompressorRecords PairSimulation
open NativeGrid LocalHistory
open scoped Fin.CommRing
noncomputable section

theorem address_eq {w : ℕ} (h : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (i : ℕ) :
    address (wordBits h,tally i) = wordBits (h + (i : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) := by
  apply Bits.word_inject
  · simp [address]
  · simp [address,value_native,Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]

end
end OAI.Computability.MultitapeWeakETH.TerminalWords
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
open scoped Fin.CommRing
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

def gridLayout (volume : Tally) : Layout :=
  let s := index (4*stepSize B) volume.length
  BlockProgram.layout B 0 (source B s).positions s

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PlacedPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The joint old half-wire argument at a selected output site -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan

open IntegerMultiplication Code VPVNP Compression NetworkKernel PairSimulation LocalHistory NodeArguments
noncomputable section

variable {a g : ℕ} (X : State a g) {R : Type} (t : Term R X.network) (v : t.output.Site)
  (o : Order (t.Preimage v))

def packetWidths := List.ofFn fun j => tally (RefreshHalfDecoder.width X (o.entries j).val)

def packets (h : Placed t.place X.network.Half v) :=
  List.ofFn fun j => packed X (o.entries j).val (h _ (o.entries j).prop)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid.ChildScan
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryChildren
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The joint child argument reader on an actual sparse execution history -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords BurstRAM DyadicBudget
open DescriptorSpace PairSimulation LocalHistory TraversalRows TraversalRoles NetworkKernel
open _root_.OAI.Computability.VPVNP.PairSimulation.TraversalRows (placementLayer)
open scoped Fin.CommRing Classical
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
  {f : B.Entry → R} {hf : B.IsSolution f}

def outputOrder (V : SelectedLevel B f hf) : Order (V.pass.step.term V.term).output.Site :=
  (V.pass.output_eq V.term).symm ▸ siteOrder (V.pass.next V.term)

def outputSite (V : SelectedLevel B f hf) (j : Fin (levelLayer B f hf V).count) :=
  (outputOrder V).entries j

def childOrder (V : SelectedLevel B f hf) (j : Fin (levelLayer B f hf V).count) :=
  (siteOrder V.input).restrict (fun u => outputSite V j = (V.pass.step.term V.term).place u)

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels levelLayer BlockSchedule.Templates.execute

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PacketSpan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bit ranges from an addressable bank of placed packets -/

namespace OAI.Computability.MultitapeWeakETH.NamedPackets

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NodeArguments NativeGrid TerminalWords CompressorRecords
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_poly)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_eq)
open scoped Classical Fin.CommRing
noncomputable section

variable {D : Type} [Codec D] (read : D × Bits.Word → Bool)

omit [Codec D] in
theorem range_eq {w l : ℕ} (wide : 0 < w) (ctx : D) (start : ℕ) (v : Fin l → Bool)
    (data : ∀ i : Fin l,
      PrivateFields.bitValue w (read (ctx,wordBits ((start+i.val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))) =
      PrivateFields.bitValue w (v i)) :
    range read ((ctx,wordBits (start : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)),tally l) = List.ofFn v := by
  simp only [range,Iter.lined,List.map_ofFn,Function.comp_def,address_eq]
  apply congrArg List.ofFn
  funext i
  have h := data i
  simp only [Nat.cast_add] at h
  have one : (1 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) ≠ 0 := fun eq => by
    have clash := congrArg Fin.val eq
    simp at clash
    omega
  cases hr : read (ctx,wordBits ((start : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)+(i.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))) <;> cases hb : v i <;>
    simp_all [PrivateFields.bitValue]

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  {g w : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
  (sel : SelectedScore.Selection B X)
local notation "side" => SelectedFinish.chosen B X sel
local notation "place" => X.packingData.shrinkPlace side ∘ X.packingInputIso.site.symm

set_option maxHeartbeats 1800000 in
/-- The packing isomorphism transports stored native packets to precisely
the placed halves read by each resident at its six-party site. -/
theorem placed_readback (site : Compression.Site X.Base (BitWord (packingTagBits (2^ShrinkBlockInputs.a i))) (BitWord g))
    (v : (X.Base × BitWord (packingTagBits (2^ShrinkBlockInputs.a i))) × BitWord g)
    (hv : v = packedSiteEquiv site) (x : Placed (place) X.network.Half v)
    (A : Arena) (priv : _root_.OAI.Computability.VPVNP.BurstRAM.Word w → _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
    (packets : ∀ u (hu : v = (place) u),
      let P := Packet.mk ((siteOrder X).entries.symm u).val (packed X u (x u hu))
      P.Fits A w 0 ∧ P.Stored A (DFS.scratch 0 priv)) :
    ShrinkOldHalves.PlacedPackets X side A (PortRefresh.ArgumentAddress.siteOrdinal X) priv site
      (X.packingData.shrinkPlacedHalf X.packingWidth side site hv (ShrinkRole.MapWitness.placedOld B i X sel v x)) 0 := by
  intro u hu
  let actual := X.packingInputIso.site u
  have atChild : v = (place) actual := by
    change v = packedSiteEquiv (X.packingData.placement side (X.packingInputIso.site.symm (X.packingInputIso.site u)))
    rw [Equiv.symm_apply_apply,← hu,hv]
  let z := (X.packingHalfEquiv u).symm (X.packingHalfEquiv u (x actual atChild))
  change (Packet.mk _ (packed X actual z)).Fits _ _ _ ∧ (Packet.mk _ (packed X actual z)).Stored _ _
  have ord : ((siteOrder X).entries.symm actual).val = PortRefresh.ArgumentAddress.siteOrdinal X actual := by
    let lanes := packingLaneBits (ShrinkBlockInputs.a i) g
    let lane := ((bitWordFinEquiv lanes) actual.2).val
    let base := (X.baseIndex actual.1).val
    change lane + 2^lanes * base = base * 2^lanes + lane
    ring
  have h := packets actual atChild
  dsimp only at h
  rw [ord] at h
  simpa only [z,Equiv.symm_apply_apply] using h

end
end OAI.Computability.MultitapeWeakETH.NamedPackets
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

/-- A single mathematical realization of the independent parent, child and internal
fields used by all the resident calls at a selected site. -/
structure SiteArguments (g : ℕ) where
  state : State (a i) (packingLaneBits (a i) g)
  choice : SelectedScore.Selection B state
  owner : MapResidentRows.Site state
  children : Order {u // owner = (state.packingData.shrinkPlace (SelectedFinish.chosen B state choice) ∘
    state.packingInputIso.site.symm) u}
  old : Placed (state.packingData.shrinkPlace (SelectedFinish.chosen B state choice) ∘ state.packingInputIso.site.symm)
    state.network.Half owner
  parent : (state.shrinkNext B.shrink (S.shrink i) choice).network.Half owner
  hidden : Placed (state.packingData.shrinkInternalOwner (SelectedFinish.chosen B state choice))
    (internalLabel (ShrinkPreparedCall.width B.shrink state choice) (SelectedFinish.chosen B state choice)) owner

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

abbrev HiddenAt := Placed (z.state.packingData.shrinkInternalOwner (SelectedFinish.chosen B z.state z.choice))
  (internalLabel (ShrinkPreparedCall.width B.shrink z.state z.choice) (SelectedFinish.chosen B z.state z.choice)) z.owner

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryVisitChildren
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

def inputJob {a g : ℕ} (X : State a g) (level : ℕ) (u : X.network.Site) (old : X.network.Half u) : Job :=
  ((tally level,tally ((siteOrder X).entries.symm u).val),packed X u old)

def outputJob (V : SelectedLevel B f hf) (level : ℕ) (v : (V.pass.step.term V.term).output.Site)
    (new : (V.pass.step.term V.term).output.Half v) : Job :=
  ((tally (level+1),tally ((outputOrder V).entries.symm v).val),
    pullBits (V.pass.output_eq V.term) (packed (V.pass.next V.term)) v new)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryForest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Following a chronological branch through the factor expansion -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords NetworkKernel PairSimulation LocalHistory
open NodeArguments TreeDecode WitnessWalk
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (castParsers)
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
    {hist : ℕ} (order : B.Entry ≃ Fin hist) {f : B.Entry → R} {hf : B.IsSolution f}
    (visit : Visit VisitContext) (ctx : VisitContext)

def LayerStep (first : ℕ) (V : SelectedLevel B f hf) :=
  NodeSpec order visit ctx (originReader B f hf V.origin V.term) (inputJob V.input first) (outputJob V first)

def LayerSteps : ℕ → List (SelectedLevel B f hf) → Prop
  | _, [] => True
  | first,V::vs => LayerStep order visit ctx first V ∧ LayerSteps (first+1) vs

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryKernelLevel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Typed operands of a chronological kernel call -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif CompressorRecords NetworkKernel
open Compression.DegreeRefresh Compression.Refresh PairSimulation LocalHistory NodeArguments TraversalRows
open PortRefresh ShrinkBlockInputs ShrinkMap TreeDecode
open scoped Classical Fin.CommRing
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
    {hist : ℕ} (order : B.Entry ≃ Fin hist) (f : B.Entry → R) (hf : B.IsSolution f)

/-- The physical row, keyed old packets and parent packet all refer to the
same occurrence in the chronological term. The kernel's code and exponents
come directly from the reader of the selected origin. -/
def LevelKernelSpec (V : SelectedLevel B f hf) (w : ℕ) (point : ℕ → HistorySite) (run : Kernel) : Prop :=
  let t := V.pass.step.term V.term
  let r := originReader B f hf V.origin V.term
  ∀ (u : t.output.Site) (old : Placed t.place V.input.network.Half u) (new : t.output.Half u),
    let o := (siteOrder V.input).restrict (fun p => u = t.place p)
    let bank := NamedPackets.placedBank V.input _ u o old w
    let packet := pullBits (V.pass.output_eq V.term) (packed (V.pass.next V.term)) u new
    let row := ((outputOrder V).entries.symm u).val
    KernelSpec order (r.read u old new).encode (r.witness u old new).exponents
      (fun bits => run ((point row,bank,packet),bits))

set_option allowUnsafeReducibility true in
attribute [local reducible] PackingData.shrinkTermLayout
set_option allowUnsafeReducibility true in
attribute [local irreducible] ShrinkEnergy.chosenLayout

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

abbrev gridIndex (volume : Tally) := index (4*stepSize B) volume.length
abbrev gridWidth (volume : Tally) := CursorBounds.wordBits 1 (scale B (gridIndex B volume))
abbrev gridExecution (volume : Tally) := B.execute f hf (gridIndex B volume) (lanes_fit B _) (source B (gridIndex B volume))

set_option allowUnsafeReducibility true in
attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels
  BlockSchedule.Templates.execute CompiledResident.resident
set_option maxHeartbeats 1000000

def Recorded (volume : Tally) (path : (gridExecution B f hf volume).Choices) (log : CallProgram.Stores (gridWidth B volume)) : Prop :=
    let s := gridIndex B volume
    let X := source B s
    let w := gridWidth B volume
    let u := stepSize B*s
    let initial : TaggedLayer := ⟨leafLayer (siteOrder X),.cursor⟩
    let base := entryMemory B (3*u) u (scale B s) s w
    let past := executeLevels B f hf s (lanes_fit B s) X path
    CompiledResident.resident B f hf 0 X.positions s (scale B s) initial
      (Frame.data (k:=8) (BlockHeaderRun.header w (gridLayout B volume) 0+6) base) past
      ((gridExecution B f hf volume).finalState path) (memory base log)

/-- The branch and its chronological writes use the same initial grid memory. -/
def ResidentHistory := (v : Tally) × (p : (gridExecution B f hf v).Choices) ×
  {log : CallProgram.Stores (gridWidth B v) // Recorded B f hf v p log}

variable {B f hf} (H : ResidentHistory B f hf)

abbrev ResidentHistory.volume : Tally := H.1
abbrev ResidentHistory.path : (gridExecution B f hf H.volume).Choices := H.2.1
abbrev ResidentHistory.log : CallProgram.Stores (gridWidth B H.volume) := H.2.2.val

def ResidentHistory.passes := executeLevels B f hf (gridIndex B H.volume) (lanes_fit B _)
  (source B (gridIndex B H.volume)) H.path

def ResidentHistory.point (i j : ℕ) : HistorySite := (((H.volume,writes H.log),tally i),tally j)

def ResidentHistory.Children (children : HistorySite × Bits.Word → Option ChildResult) : Prop :=
  ∀ i : Fin H.passes.length, let V := H.passes[i.val]
    ∀ (j : Fin (levelLayer B f hf V).count) bits ids bank tail,
      children (H.point i.val j.val,bits) = some ((ids,bank),tail) ↔
        ∃ h : Placed (V.pass.step.term V.term).place V.input.network.Half (outputSite V j),
          ids = ((levelLayer B f hf V).ids j).map tally ∧
          bank = NamedPackets.placedBank V.input _ _ (childOrder V j) h (gridWidth B H.volume) ∧ bits = bank.2.flatten ++ tail

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end


