-- Prove2me | Definitions.hex_bb.hex_ed.Def_OAIQ684E010
-- name    : OAIQ684E010
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:23:56.9305+00:00
-- url     : https://prove2.me/theorems/bbed2067-76c7-5ce5-8da1-031da8f889b9
-- title:
--   Definitions bundle OAIQ684E010 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 171 declarations of OpenAI's Lean: 39 definitions, 6 inductive types or structures and 126 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.NativeGrid.atNode`, `OAI.Computability.MultitapeWeakETH.ShrinkHidden.parse`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.Buffers`, `OAI.Computability.NearSquareRoot.Benes.rawStages`, `OAI.Computability.VPVNP.CompressorRecords.BlockLevelFit.Endpoint`, `OAI.Computability.VPVNP.CompressorRecords.BlockLevelFit.tableStart`, `OAI.Computability.VPVNP.CompressorRecords.BundleLists.arcList`, `OAI.Computability.VPVNP.CompressorRecords.BundleLists.memberEquiv`, `OAI.Computability.VPVNP.CompressorRecords.BundleLists.ordinalEquiv`, `OAI.Computability.VPVNP.CompressorRecords.PortRefresh.ArgumentAddress.Represents`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceTable.Image`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.cdBank`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.pairBank`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.piecesBank`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.thickBank`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkRankSpace.Shape.Values`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkRankSpace.Shape.classifyBank`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkSliceSweep.Row.Outside`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkSliceSweep.Terms`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkWidthArena.abBank`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkWidthArena.abBase`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkWidthArena.prefixBank`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkWidthArena.prefixBase`, `OAI.Computability.VPVNP.PairSimulation.MapResidentRows.Directory`, `OAI.Computability.VPVNP.PairSimulation.MapResidentRows.siteIndex`, `OAI.Computability.VPVNP.PairSimulation.NodeArguments.WidthRead.value`, `OAI.Computability.VPVNP.PairSimulation.PrivateFields.storeBits`, `OAI.Computability.VPVNP.PairSimulation.ResidentColumn.Row.reads`, `OAI.Computability.VPVNP.PairSimulation.ResidentColumn.Row.write`, `OAI.Computability.VPVNP.PairSimulation.ResidentColumn.writes`, `OAI.Computability.VPVNP.PairSimulation.ShrinkAB.copyBits`, `OAI.Computability.VPVNP.PairSimulation.ShrinkAB.fill`, `OAI.Computability.VPVNP.PairSimulation.ShrinkAB.frame`, `OAI.Computability.VPVNP.PairSimulation.ShrinkAB.operand`, `OAI.Computability.VPVNP.PairSimulation.ShrinkCallFields.Stored`, `OAI.Computability.VPVNP.PairSimulation.ShrinkCallFields.values`, `OAI.Computability.VPVNP.PairSimulation.ShrinkCallHeader.Geometry`, `OAI.Computability.VPVNP.PairSimulation.ShrinkHiddenRows.TermAllocation`, `OAI.Computability.VPVNP.PairSimulation.ShrinkHiddenRows.args`, `OAI.Computability.VPVNP.PairSimulation.ShrinkHiddenRows.widths` and 5 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_HistoryVisit`, `MultitapeWeakETH_ResidentResults`, `MultitapeWeakETH_ShrinkHiddenPackets`, `MultitapeWeakETH_ShrinkHiddenRecipe`, `MultitapeWeakETH_ShrinkSiteArguments`, `MultitapeWeakETH_SliceColumn`, `MultitapeWeakETH_WordExpression`, `NearSquareRoot_CRTControlledBenesRun`, `VPVNP_CompressorBlockABSliceRun`, `VPVNP_CompressorBlockCapacity`, `VPVNP_CompressorBlockLevelFit`, `VPVNP_CompressorCurrentGraph`, `VPVNP_CompressorDescriptorSpace`, `VPVNP_CompressorDescriptorTableFits`, `VPVNP_CompressorExecutionCalendar`, `VPVNP_CompressorPrefixLevelScale`, `VPVNP_CompressorRecordIncidenceLayout`, `VPVNP_CompressorRecordRefreshArgumentAddress`, `VPVNP_CompressorRecordRefreshDemandScan`, `VPVNP_CompressorRecordRefreshPrepare`, `VPVNP_CompressorRecordRefreshPrepareAllocation`, `VPVNP_CompressorRecordsBundleInputs`, `VPVNP_CompressorRecordsBundleKeys`, `VPVNP_CompressorRecordsBundleLists`, `VPVNP_CompressorRecordsBundleWidthScatter`, `VPVNP_CompressorRecordsShrink`, `VPVNP_CompressorRecordsShrinkFrame`, `VPVNP_CompressorRecordsShrinkHistory`, `VPVNP_CompressorRecordsShrinkInput`, `VPVNP_CompressorRecordsShrinkPlacement`, `VPVNP_CompressorRecordsShrinkRankSpace`, `VPVNP_CompressorRecordsShrinkWidthArena`, `VPVNP_CompressorRefreshPayloadHistory`, `VPVNP_CompressorRefreshTraversalHeaders`, `VPVNP_CompressorSelectedPayloadHistory`, `VPVNP_CompressorShrinkABSliceTable`, `VPVNP_CompressorShrinkHistoryDirectory`, `VPVNP_CompressorShrinkInputTerms`, `VPVNP_CompressorShrinkKernelSlices`, `VPVNP_CompressorShrinkOutputAllocation`, `VPVNP_CompressorShrinkResidentFinal`, `VPVNP_CompressorShrinkResidentLayout`, `VPVNP_CompressorShrinkSliceInterval`, `VPVNP_CompressorShrinkSliceSweep`, `VPVNP_CompressorShrinkSliceTable`, `VPVNP_CompressorShrinkTermPhases`, `VPVNP_CompressorSliceIndexedStarts`, `VPVNP_CompressorSlotAddresses`, `VPVNP_CompressorSlotNetwork`, `VPVNP_CompressorSlotWidth`, `VPVNP_PairNodeArguments`, `VPVNP_PairNodeChildPublishedDirectory`, `VPVNP_PairResidentFrameColumn`, `VPVNP_PairShrinkABBuffers`, `VPVNP_PairShrinkABNative`, `VPVNP_PairShrinkCDFieldAddress`, `VPVNP_PairShrinkCallFields`, `VPVNP_PairShrinkCallHeader`, `VPVNP_PairShrinkHiddenParser`, `VPVNP_PairShrinkHiddenRows`, `VPVNP_PairShrinkHiddenSeedBudget`, `VPVNP_PairShrinkHiddenSlots`, `VPVNP_PairShrinkHiddenTypedDecode`, `VPVNP_PairShrinkHiddenWidth`, `VPVNP_PairShrinkOldHalfAddresses`, `VPVNP_PairShrinkOldTableTransfer`, `VPVNP_PairShrinkResidentSources`, `VPVNP_PairShrinkResidentTermCapture`, `VPVNP_PairShrinkSurvivingFrames`, `VPVNP_PairSimulationHistory`, `VPVNP_PairSimulationMapResidentRows`, `VPVNP_PairSimulationPrivateFields`.
--
--   **Imports.** It imports the bundles `OAIQ684E005`, `OAIQ684E006` and `OAIQ684E007` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E016`, `OAIQ684E032`, `OAIQ684E034` and `OAIQ684E035`; the statements `OAI.Computability.VPVNP.CompressorRecords.BlockSlices.ab_run`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.group` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.header_walk`; the proof of `OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.header_walk`.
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
import Definitions.hex_ec.hex_0f.Def_OAIQ684E005
import Definitions.hex_4d.hex_a3.Def_OAIQ684E006
import Definitions.hex_67.hex_ad.Def_OAIQ684E007

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the switch decisions produced by the charged table compiler

The first column is consumed from the root to the leaves. The second is consumed
in the opposite order. At each layer the row is indexed by the current address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open IntegerMultiplication.Code

def rawStages (t : RawTable) := runDepths (applyRawStage t)

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordIncidenceLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem basePort_number (X : State a l) (e : X.Base × Fin (2^a)) :
    basePort (w := w) X e = encode w (baseOrder X e).val := by rw [baseOrder_val]; rfl

theorem actualPort_number (X : State a l) (e : (X.Base × BitWord l) × Fin (2^a)) :
    actualPort (w := w) X e = encode w (actualOrder X e).val := by rw [actualOrder_val]; rfl

end CompressorRecords.IncidenceDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDescriptorSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descriptor addresses across compressor levels

Appendix E uses a fixed number of words per slot and position. We allocate
the controller header, its active frame and its directory first. Each level
then has a persistent header, six packed incidence columns, and rectangular
tables of fixed-width slot records. The old levels remain addressable
after the next level has been written. The initial column addresses agree
with the native cursor scan. Both exclusive cursors and addresses fit a
machine word throughout the logarithmic block schedule.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DescriptorSpace

open BurstRAM CursorBounds Filter
open scoped Fin.CommRing

variable (L : Layout)

theorem tableEnd_le_nextLevel (level : ℕ) (a : Fin L.shape.tables) :
    tableBase L level a + tableWords L ≤ levelStart L (level+1) := by
  have hmul := Nat.mul_le_mul_right (tableWords L) a.isLt
  rw [Nat.succ_mul] at hmul
  simp only [tableBase, arrayBase, incidenceStart, levelStart, Nat.succ_mul, levelWords]
  omega

/-- The exclusive upper end and every intermediate level start fit under
one common bound. -/
theorem level_room {w : ℕ} (fit : endAddress L < 2^w) (i : Fin L.levels) :
    levelStart L (i.val + 1) < 2^w :=
  (levelStart_mono L i.isLt).trans_lt fit

theorem packed_incidence_room {w : ℕ} (fit : endAddress L < 2^w) (i : Fin L.levels)
    {rows : ℕ} (hr : rows ≤ slotCapacity L) :
    incidenceStart L i + 6 * rows < 2^w := by
  apply lt_of_le_of_lt _ (level_room L fit i)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 6 hr) _).trans (incidence_end_le L i)

theorem packed_column (w level rows : ℕ) (c : Fin 6) :
    (packedIncidence L w level rows).column c = CursorRAM.encode w (incidenceBase L level rows c) := by
  fin_cases c <;> rfl

end CompressorRecords.DescriptorSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrink
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {V : Type} {n a g : ℕ}

theorem packingFields_number (x : BitWord (packingLaneBits a g)) :
    (bitWordFinEquiv _ x).val = join (J a+g)
      (join a (bitWordFinEquiv (colors a) (packingFields a g x).1).val
        (bitWordFinEquiv a (packingFields a g x).2.1).val) (lowNumber (packingFields a g x).2.2) := by
  let y := (splitBitWord (colors a) (a+(J a+g)) x).2
  let z := (splitBitWord a (J a+g) y).2
  rw [splitBitWord_number (colors a) (a+(J a+g)) x,
    show (splitBitWord (colors a) (a+(J a+g)) x).2 = y from rfl, splitBitWord_number a (J a+g) y,
    show (splitBitWord a (J a+g) y).2 = z from rfl, splitBitWord_number (J a) g z]
  change _ = ((bitWordFinEquiv (colors a) ((splitBitWord _ _ x).1)).val * 2^a +
    (bitWordFinEquiv a ((splitBitWord _ _ y).1)).val) * 2^(J a+g) +
    ((bitWordFinEquiv (J a) ((splitBitWord _ _ z).1)).val * 2^g +
      (bitWordFinEquiv g ((splitBitWord _ _ z).2)).val)
  rw [pow_add 2 a]
  ring

/-- The full old site scan follows the order of the original compression state. -/
theorem oldNumber_original (order : V ≃ Fin n) (x : Old V a g) :
    oldNumber order x = (order x.1.1).val * 2^(packingLaneBits a g) +
      (bitWordFinEquiv _ ((packingInputSites V a g x).2)).val := by
  let l := (packingFields a g).symm (x.2.1,x.2.2,x.1.2)
  change _ = _ + (bitWordFinEquiv _ l).val
  rw [packingFields_number, show packingFields a g l = (x.2.1,x.2.2,x.1.2) from
    (packingFields a g).apply_symm_apply _]
  simp only [oldNumber, join, packingLaneBits, pow_add]
  ring

theorem oldIndex_val (order : V ≃ Fin n) (x : Old V a g) :
    (oldIndex order x).val = oldNumber order x := by
  rw [oldNumber_original]
  change _ + _ * _ = _ * _ + _
  ac_rfl

end CompressorRecords.Shrink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleKeys
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem oldArcOrder_val (e : OldArc V a g) :
    (oldArcOrder order e).val = oldNumber order (sourcePosition e)*2^a+e.1.2.val := by
  change e.1.2.val + 2^a*(oldIndex order (sourcePosition e)).val = _
  rw [oldIndex_val]; ac_rfl

end CompressorRecords.BundleKeys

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

/-- Dividing a physical port number by the degree recovers its shrinking site index. -/
theorem site_quotient (X : State a (packingLaneBits a g)) (degree : Word w)
    (hd : degree.val = 2^a) (e : BundleKeys.OldArc X.Base a g) (v : Word w)
    (hv : v.val = (BundleKeys.oldArcOrder X.baseIndex e).val) :
    ShrinkRAM.div v degree = ShrinkRAM.word w (Shrink.oldNumber X.baseIndex (sourcePosition e)) := by
  change ShrinkRAM.word w (v.val / degree.val) = _
  rw [hd, hv, BundleKeys.oldArcOrder_val, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt e.1.2.isLt, Nat.add_zero]

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retaining the old incidence and placement directories across shrink passes

Both directories precede the temporary width and ordering arrays. A frame
theorem below the new arena therefore retains their typed readbacks even
when the following pass starts with arbitrary contents in its own region.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Compression

variable {w a l : ℕ}

namespace IncidenceDirectory

theorem basePort_lt (X : State a l) (e : X.Base × Fin (2^a)) : (basePort (w := w) X e).val < slotCount X := by
  rw [basePort_number, Fin.val_ofNat]
  exact ((Nat.mod_le ..).trans_lt (baseOrder X e).isLt).trans_le
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l)))

theorem actualPort_lt (X : State a l) (e : (X.Base × BitWord l) × Fin (2^a)) :
    (actualPort (w := w) X e).val < slotCount X := by
  rw [actualPort_number,Fin.val_ofNat]; exact (Nat.mod_le ..).trans_lt (actualOrder X e).isLt

end IncidenceDirectory

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleLists
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.C_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.D_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.assignedBundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_coe _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.bundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.motifLaneEquiv_symm_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.placement_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleA_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleB_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleD_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.sourceLane_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.thick_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_add _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_zero _root_.OAI.Computability.VPVNP.Compression.sourcePosition_translate _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.translateArc_add _root_.OAI.Computability.VPVNP.Compression.translateArc_zero _root_.OAI.Computability.VPVNP.Compression.translateSite_add _root_.OAI.Computability.VPVNP.Compression.translateSite_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Slots.incidentBaseEquiv_val _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)

/-- The ordered list of original arc identifiers for a classified row. -/
def arcList (b : Bucket V Tag L d) : List (Word w) :=
  preimagePrefix (wordOwner P arcs site) (Fin.ofNat _ (bucketIndex site b).val) A

theorem wordOwner_at (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w) (a : Arc V H Tag L d c) :
    wordOwner P arcs site (Fin.ofNat (2^w) (arcs a).val) =
      Fin.ofNat _ (bucketIndex site (bucketOf P a)).val := by
  apply Fin.ext
  rw [wordOwner, encodedPlacement_eq arcs (bucketIndex site) (bucketOf P) hA hn,
    Equiv.symm_apply_apply, Fin.val_ofNat, Nat.mod_eq_of_lt ((bucketIndex site _).isLt.trans_le hn)]

/-- Physical row membership of an original wire in either summand. -/
theorem mem_arcList_iff (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w) (a : Arc V H Tag L d c)
    (b : Bucket V Tag L d) :
    Fin.ofNat (2^w) (arcs a).val ∈ arcList P arcs site b ↔ bucketOf P a = b := by
  rw [arcList, mem_preimagePrefix_iff _ _ _ _ hA, wordOwner_at P arcs site hA hn a]
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ((arcs a).isLt.trans_le hA), (arcs a).isLt,
    true_and, Fin.ext_iff, Nat.mod_eq_of_lt ((bucketIndex site _).isLt.trans_le hn)]
  exact Fin.val_injective.eq_iff.trans (bucketIndex site).injective.eq_iff

theorem arcList_nodup (hA : A ≤ 2^w) (b : Bucket V Tag L d) :
    (arcList (w := w) P arcs site b).Nodup :=
  (preimagePrefix_pairwise _ _ _ hA).imp fun h ↦ h.ne

/-- Decode a stored arc ID to the corresponding member of the typed fiber. -/
def memberEquiv (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w) (b : Bucket V Tag L d) :
    {i // i ∈ arcList (w := w) P arcs site b} ≃ {a // bucketOf P a = b} where
  toFun i := by
    have hi := ((mem_preimagePrefix_iff _ _ _ _ hA).mp i.prop).1
    let a := arcs.symm ⟨i.val.val,hi⟩
    have eqn : Fin.ofNat (2^w) (arcs a).val = i.val := by
      rw [show arcs a = _ from arcs.apply_symm_apply _]; exact Fin.ext (Nat.mod_eq_of_lt i.val.isLt)
    exact ⟨a,(mem_arcList_iff P arcs site hA hn a b).mp (eqn ▸ i.prop)⟩
  invFun a := ⟨Fin.ofNat _ (arcs a.val).val,(mem_arcList_iff P arcs site hA hn _ b).mpr a.prop⟩
  left_inv i := by apply Subtype.ext; simp
  right_inv a := by
    apply Subtype.ext
    apply arcs.injective
    simpa only [Equiv.apply_symm_apply, Fin.ext_iff, Fin.val_ofNat] using Nat.mod_eq_of_lt ((arcs a.val).isLt.trans_le hA)

/-- Scan-order numbering of the complete fiber. Reading a cell at this
ordinal and decoding its original arc identifier implements this equivalence. -/
def ordinalEquiv (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w) (b : Bucket V Tag L d) :
    Fin (arcList (w := w) P arcs site b).length ≃ {a // bucketOf P a = b} :=
  (List.Nodup.getEquiv _ (arcList_nodup P arcs site hA b)).trans (memberEquiv P arcs site hA hn b)

theorem ordinalEquiv_id (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w) (b : Bucket V Tag L d)
    (i : Fin (arcList (w := w) P arcs site b).length) :
    (arcList P arcs site b).get i = Fin.ofNat (2^w) (arcs (ordinalEquiv P arcs site hA hn b i).val).val :=
  (congrArg Subtype.val ((memberEquiv P arcs site hA hn b).symm_apply_apply
    ((List.Nodup.getEquiv _ (arcList_nodup P arcs site hA b)) i))).symm

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

theorem fiber_card (hc : 2 ≤ c) (b : Bucket V Tag L d) :
    Fintype.card {a // bucketOf P a = b} = rowLength (c := c) b := by
  cases b with
  | inl b => exact (Fintype.card_congr (thickEquiv P b)).trans (P.card_thick_fiber hc b)
  | inr b => exact (Fintype.card_congr (motifEquiv P b)).trans (P.card_motifs_bundle hc b)

theorem arcList_length (hc : 2 ≤ c) (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w)
    (b : Bucket V Tag L d) :
    (arcList (w := w) P arcs site b).length = rowLength (c := c) b :=
  (encodedPlacement_rowLength arcs (bucketIndex site) (bucketOf P) hA hn b).trans
    (fiber_card P hc b)

end CompressorRecords.BundleLists

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary paths through a local compression history

Section 13 reads the old half-indices of each child once, then uses the same
arguments in the local map tests and the child's expansion. An absorbed
supply field is owned by one site and has just one code even if several map
arguments read it. These readers operate on a shared suffix of a binary
stream, so the encoding of a site can be followed immediately by its siblings.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open CompressorRecords NetworkKernel
open scoped Classical

theorem half_length (N : Network) (v : N.Site) (src : Order {e // v = N.src e})
    (dst : Order {e // v = N.dst e}) (payload : ∀ e, ChoiceReader (N.Payload e)) (a : N.Half v) :
    ((half N v src dst payload).encode a).length =
      (∑ e : {e // v = N.src e}, ((payload e.val).encode (a.1 e.val e.prop)).length) +
      (∑ e : {e // v = N.dst e}, ((payload e.val).encode (a.2 e.val e.prop)).length) := by
  simp only [half, pair_length, fiber_length]

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotAddresses
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning the address space for surviving slot records

The absolute arc record uses a mixed-radix word. Every address can be decoded
locally into an old arc, a role edge, a subdivision, and an absolute lane,
or into a dummy site and dummy number. Only thick–thick old arcs and subdivision
numbers outside their type's range leave holes in this space.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Slots

open Compression Compression.PackingData Compression.SurvivingSlots

variable {V H Tag L : Type*} {d c N J nL : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL) (pad : ℕ)

/-- The high-order component of a genuine arc address is the relative key,
and the low-order component is the absolute lane of its original CD arc. -/
theorem address_genuine_val (i : Id P.Motif subdiv) :
    (arcAddress P subdiv vertices tags lanes pad (.inl i)).val =
      (lanes (P.sourceLane i.2.1)).val + nL * (relativeKey P subdiv vertices tags i).val := rfl

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotNetwork
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The selected shrinking layout in the RAM slot directory

Both ends of an actual arc have adjacent field identifiers. The low bit is
zero for the outgoing end and one for the incoming end. The real owner array
uses the same convention on absolute sites. The native row and inverse scans
therefore leave two direct tables from which the next substep can query its
incoming site and slot using its outgoing site and slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotSchedule

open Compression Compression.PackingData Compression.SurvivingSlots Slots BurstRAM

variable {V H Tag L : Type*} {d c N J nL pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

theorem field_lt (i j : ActualId P subdiv pad) (side : Fin 2) :
    endpointAddress (arcAddress P subdiv vertices tags lanes pad) (i,side) <
        endpointAddress (arcAddress P subdiv vertices tags lanes pad) (j,side) ↔
      arcAddress P subdiv vertices tags lanes pad i < arcAddress P subdiv vertices tags lanes pad j := by
  change side.val + 2 * (arcAddress _ _ _ _ _ _ i).val < side.val + 2 * (arcAddress _ _ _ _ _ _ j).val ↔ _
  rw [Fin.lt_def]; omega

open BurstRAM.PrivateRAM PrimedStackRAM

end CompressorRecords.SlotSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationPrivateFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Private bit fields in a final-site call

A guess writes each consumed branch bit to one private word. A copy uses the
same storage order and takes each bit from an existing private slice. The two
fragments accept arbitrary program labels and leave the external memory and
the registers of the enclosing traversal available to their continuation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.PrivateFields

open BurstRAM BurstRAM.PrivateRAM PrimedCounter.GuessWord
open scoped Fin.CommRing

variable {w p r k : ℕ}

theorem val_word {n : ℕ} (hn : n < 2^w) : (word w n).val = n := Nat.mod_eq_of_lt hn

/-- A private-memory slice in increasing physical-address order. -/
def storeBits (dst : ℕ) : List Bool → (Word w → Word w) → Word w → Word w
  | [], old => old
  | b :: bs, old => storeBits (dst+1) bs (Function.update old (word w dst) (bitValue w b))

theorem storeBits_outside (dst : ℕ) (bs : List Bool) (old : Word w → Word w) (a : Word w)
    (fit : dst+bs.length ≤ 2^w) (outside : a.val < dst ∨ dst+bs.length ≤ a.val) :
    storeBits dst bs old a = old a := by
  induction bs generalizing dst old with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at fit outside
    rw [storeBits, ih _ _ (by omega) (by omega)]
    apply Function.update_of_ne
    intro he
    have h := congrArg Fin.val he
    rw [val_word (by omega : dst < 2^w)] at h
    omega

theorem storeBits_read (dst : ℕ) (bs : List Bool) (old : Word w → Word w)
    (fit : dst+bs.length ≤ 2^w) (i : Fin bs.length) :
    storeBits dst bs old (word w (dst+i.val)) = bitValue w bs[i.val] := by
  induction bs generalizing dst old with
  | nil => exact i.elim0
  | cons b bs ih =>
    have hfit : dst+bs.length+1 ≤ 2^w := by simpa [Nat.add_assoc] using fit
    induction i using Fin.cases with
    | zero =>
      change storeBits (dst+1) bs (Function.update old (word w dst) (bitValue w b)) (word w dst) = _
      rw [storeBits_outside _ _ _ _ (by omega) (.inl (by rw [val_word (by omega)]; omega))]
      exact Function.update_self ..
    | succ i =>
      simpa [storeBits, Nat.add_assoc, Nat.add_comm 1] using ih (dst+1) _ (by omega) i

end PairSimulation.PrivateFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeArguments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The private argument buffer for a descriptor node

One contiguous interval per node holds its outgoing half-wire bits followed
by its incoming half-wire bits. An incoming slot looks up the width of the
matched outgoing arc. The two half-wires are independent in a child guess,
including when the graph has parallel arcs or loops. A child later reads
exactly the private words that its parent filled.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments

open BurstRAM BurstRAM.PrivateRAM Compression LocalHistory CompressorRecords
open scoped Fin.CommRing

variable {a g : ℕ} (X : State a g) (u : X.network.Site)

/-- The concrete RAM byte order agrees with the abstract traversal's old-half parser. -/
theorem packed_eq_encode (h : X.network.Half u) : packed X u h =
    ((half X.network u (outgoingOrder X u) (incomingOrder X u) (statePayload X)).encode h) := by
  change _ = _ ++ _
  rw [fiber_encode, fiber_encode]
  unfold packed fields
  congr 2 <;> congr 1 <;> funext j <;> exact (PrivateFields.bitField_encode _).symm

theorem fields_offset (h : X.network.Half u) (dir : Bool) (j : Fin (2 ^ a)) :
    ((fields X u h dir).take j.val).flatten.length =
      ((List.ofFn (X.halfWidth u dir)).take j.val).sum := by
  simp [fields, Function.comp_def]

theorem fields_size (h : X.network.Half u) (dir : Bool) :
    (fields X u h dir).flatten.length = ∑ j, X.halfWidth u dir j := by
  simp [fields, List.length_flatten, List.sum_ofFn]

/-- Each endpoint's declared slot is precisely its slice of the private buffer. -/
theorem packed_member (h : X.network.Half u) (dir : Bool) (j : Fin (2 ^ a)) :
    ∃ before after : List Bool, packed X u h = before ++
      List.ofFn (fieldBits X u h dir j) ++ after ∧
      before.length = offset X u dir j := by
  let rows := fields X u h dir
  let start := (rows.take j.val).flatten
  let stop := (rows.drop (j.val+1)).flatten
  have hj : j.val < rows.length := by simp [rows,fields]
  have hr : rows.flatten = start ++ List.ofFn (fieldBits X u h dir j) ++ stop := by
    have he := (List.take_append_drop j.val rows).symm
    rw [List.drop_eq_getElem_cons hj] at he
    have hf := congrArg List.flatten he
    simpa [rows, fields, start, stop, List.append_assoc] using hf
  cases dir with
  | false =>
    exact ⟨start, stop ++ (fields X u h true).flatten, by
      change _ ++ _ = _; rw [hr]; simp [List.append_assoc], by
      simpa [offset,start,rows] using fields_offset X u h false j⟩
  | true =>
    exact ⟨(fields X u h false).flatten ++ start, stop, by
      change _ ++ _ = _; rw [hr]; simp [List.append_assoc], by
      rw [List.length_append, fields_size, show start.length = _ from fields_offset X u h true j]
      simp [offset]⟩

namespace WidthRead

/-- External address of the selected width. Incoming fields use the inverse slot
column before addressing the old width array. -/
def value {w : ℕ} (T : IncidenceDirectory w) (m : Memory w) (dir : Bool) (port : Word w) :=
  let id := if dir then m (T.actualIn + port).val else port
  m (T.width + id).val

/-- A concrete field header reads the old forward width or the width at the
original source of the incoming half, retaining all slot multiplicities. -/
theorem value_actual {w : ℕ} (T : IncidenceDirectory w) (mem : Memory w)
    (rep : T.ActualColumns X mem) (dir : Bool) (j : Fin (2 ^ a)) :
    value T mem dir (IncidenceDirectory.actualPort X (u,j)) =
      CursorRAM.encode w (X.halfWidth u dir j) := by
  cases dir with
  | false => exact rep.width _
  | true => simp only [value, ite_true, if_true, rep.actualIn]; exact rep.width _

end WidthRead
end PairSimulation.NodeArguments

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshDemandScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense demand vectors for the degree-refresh term reader

For each ordered tie, one native pass visits the old base vertex and residual
lane of every block. The selected segment column supplies the outgoing or
incoming width at that tie's local half-slot. The resulting contiguous array
is the input used by the motif term verifier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.DemandScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM NewSlots
open Compression Compression.Refresh Compression.DegreeRefresh

variable {w N t : ℕ}

variable (p : Fin t → Params w) (ref : Memory w)

section Graph

variable {a g : ℕ} (X : State a (a+g)) (ties : Fin t ≃ Tie (2^a))
  (q : Fin 8 → W w) (out : W w)

local notation "B" => (Fintype.card X.Base * 2^g)

theorem rowBase_fits (room : out.val+B*t ≤ 2^w) (s : X.Base × BitWord g) :
    (rowBase X t out s).val + t ≤ 2^w := by
  have h : ((blocks X s).val+1)*t ≤ B*t := Nat.mul_le_mul_right _ (blocks X s).isLt
  rw [Nat.succ_mul] at h
  rw [rowBase,Fin.val_add]
  change (out.val + ((blocks X s).val*t) % 2^w) % 2^w + t ≤ _
  have := Nat.mod_le ((blocks X s).val*t) (2^w)
  have := Nat.mod_le (out.val + ((blocks X s).val*t) % 2^w) (2^w)
  omega

end Graph

end CompressorRecords.PortRefresh.DemandScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshPrepare
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the external fields and internal demands of a refresh

The initial state is the shared six-column incidence directory. The three external passes
produce both ends of every segment. The fixed ordered ties then copy the appropriate
outgoing or incoming width into a contiguous demand record at each port block. No term
selection or payload assignment precedes this construction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh RefreshRAM NewSlots

variable {a g bits t : ℕ} (X : State a (a+g)) (T : IncidenceDirectory bits)
  (q : Fin 8 → BurstRAM.Word bits) (out : BurstRAM.Word bits) (ties : Fin t ≃ Tie (2^a))

local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)
local notation "V" => Fintype.card X.Base
local notation "N" => V * 2^a * 2^g
local notation "S" => N * 2^a

/-- Preserve the segment data across writes in other level arrays. -/
theorem SegmentFields.transfer {fit : S ≤ 2^bits} {m m' : Memory bits} (data : SegmentFields X q fit m)
    (frame : ∀ c : Fin 8, c ≠ 0 → ∀ i : BurstRAM.Word bits, i.val < S → cell q m' c i = cell q m c i) :
    SegmentFields X q fit m' := by
  have bn (b : (X.Base × BitWord g) × Fin (2^a)) : (bundleWord O fit b).val < S :=
    (O b).isLt.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a))
  constructor
  · intro b; rw [frame 2 (by decide) _ (bn b)]; exact data.target b
  · intro b; rw [frame 4 (by decide) _ (bn b)]; exact data.total b
  · intro e
    dsimp only
    have h (c : Fin 8) (hc : c ≠ 0) (a) := frame c hc (idWord O fit a) (numbered O a).isLt
    simp only [h 1 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
    exact data.segments e

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshPrepareAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing a refresh in its packed allocation

The six old incidence columns end before the seven new scratch columns. The gather reads
a permutation of the old actual slots and the directory reads the two old base columns.
The demand table and every strided term record begin after the last scratch column.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Allocation

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh
open NewSlots

variable {bits a g : ℕ}

theorem Plan.scratch_interval (P : Plan) (room : P.demand ≤ 2^bits) (c : Fin 8) (hc : c ≠ 0)
    (j : W bits) (hj : j.val < P.segments) : P.start ≤ (P.scratch bits c+j).val ∧ (P.scratch bits c+j).val < P.demand := by
  have h := Nat.mul_le_mul_right P.segments (show (c.val-1)+1 ≤ 7 by have := c.isLt; omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  change P.start+7*P.segments ≤ 2^bits at room
  have baseFits : P.start+(c.val-1)*P.segments < 2^bits := by omega
  have cellFits : P.start+(c.val-1)*P.segments+j.val < 2^bits := by omega
  rw [Plan.scratch,ite_eq_right hc,Fin.val_add,
    show (word (bits := bits) (P.start+(c.val-1)*P.segments)).val = _ from Nat.mod_eq_of_lt baseFits,
    Nat.mod_eq_of_lt cellFits]
  change P.start ≤ _ ∧ _ < P.start+7*P.segments
  constructor <;> omega

end CompressorRecords.PortRefresh.Allocation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshArgumentAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiled addresses of a node's independent slot arguments

An argument buffer stores all outgoing fields followed by all incoming
fields. At an incoming port, the inverse incidence record identifies the
outgoing arc whose width must be counted. Static and runtime slot numbers
use the same ordering and the same width columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.ArgumentAddress

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe
open PairSimulation.NodeArguments

variable {a g w d : ℕ}

variable (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)
variable (I : Input) (X : State a g) (u : X.network.Site) (T : IncidenceDirectory w)
  (A : Arena) (node : ℕ)

/-- The published values and the node's own runtime ordinals. -/
structure Represents : Prop where
  arena : I.arenaBase.eval pub state mem = CursorRAM.encode w A.start
  stride : I.stride.eval pub state mem = CursorRAM.encode w A.stride
  node : I.node.eval pub state mem = CursorRAM.encode w node
  site : I.siteOrd.eval pub state mem = CursorRAM.encode w (siteOrdinal X u)
  actualIn : I.actualIn.eval pub state mem = T.actualIn
  width : I.width.eval pub state mem = T.width

variable {pub state mem I X u T A node}

theorem eval_nodeBase (h : Represents pub state mem I X u T A node) :
    I.nodeBase.eval pub state mem = CursorRAM.encode w (A.base node) := by
  change I.arenaBase.eval pub state mem + I.node.eval pub state mem * I.stride.eval pub state mem = _
  rw [h.arena,h.node,h.stride,encode_mul,encode_add]
  rfl

theorem eval_port (h : Represents pub state mem I X u T A node) (j : Fin (2^a)) :
    (I.port j).eval pub state mem = IncidenceDirectory.actualPort X (u,j) := by
  change I.siteOrd.eval pub state mem * CursorRAM.encode w (2^a) + CursorRAM.encode w j.val = _
  rw [h.site,encode_mul,encode_add]
  rfl

theorem eval_half (h : Represents pub state mem I X u T A node) (cols : T.ActualColumns X mem)
    (dir : Bool) (j : Fin (2^a)) : (I.half dir j).eval pub state mem = CursorRAM.encode w (X.halfWidth u dir j) := by
  apply Eq.trans _ (WidthRead.value_actual X u T mem cols dir j)
  cases dir with
  | false =>
    change mem (I.width.eval pub state mem + (I.port j).eval pub state mem).val = _
    rw [h.width,eval_port h]
    rfl
  | true =>
    change mem (I.width.eval pub state mem + mem (I.actualIn.eval pub state mem + (I.port j).eval pub state mem).val).val = _
    rw [h.width,h.actualIn,eval_port h]
    rfl

theorem eval_outgoing (h : Represents pub state mem I X u T A node) (cols : T.ActualColumns X mem)
    (dir : Bool) : (outgoing (2^a) I dir).eval pub state mem =
      CursorRAM.encode w (if dir then ∑ i, X.halfWidth u false i else 0) := by
  cases dir with
  | false => rfl
  | true =>
    change (sum ((List.finRange _).map (I.half false))).eval pub state mem = CursorRAM.encode w (∑ i, _)
    rw [eval_sum _ _ _ (eval_half h cols false),sum_range]

theorem eval_field (h : Represents pub state mem I X u T A node) (cols : T.ActualColumns X mem)
    (dir : Bool) (slot : Expr) (j : Fin (2^a)) (fits : 2^a < 2^w)
    (hj : slot.eval pub state mem = CursorRAM.encode w j.val) :
    (field (2^a) I dir slot).eval pub state mem = CursorRAM.encode w (A.fieldAddress X u node dir j) := by
  let f := X.halfWidth u dir
  have vals (i : Fin (2^a)) : ((before slot i).mul (I.half dir i)).eval pub state mem =
      CursorRAM.encode w (if i.val<j.val then f i else 0) := by
    change (before slot i).eval pub state mem * (I.half dir i).eval pub state mem = _
    rw [eval_before i j slot fits hj,eval_half h cols]
    split <;> simp [f]
  change I.nodeBase.eval pub state mem + ((outgoing (2^a) I dir).eval pub state mem +
    (sum ((List.finRange _).map _)).eval pub state mem) = _
  rw [eval_nodeBase h,eval_outgoing h cols,eval_sum _ _ _ vals,sum_range,encode_add,encode_add]
  unfold Arena.fieldAddress offset
  rw [List.sum_take_ofFn,Finset.sum_filter]

end CompressorRecords.PortRefresh.ArgumentAddress

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshTraversalHeaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Refresh operands at a completed DFS node

The persistent state names the input level header. Public operands zero, one and two
name the owner site, popped parent node, and current level header. The sole child is
read through the parent row pointer. The parent node uses the canonical inverse-slot
and width columns named by the current header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.TraversalHeaders

open BurstRAM PhaseRecipe Compression Compression.Refresh Compression.DegreeRefresh NewSlots
open OperandInputs RefreshMapOperands PairSimulation PairSimulation.NodeArguments DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

variable (s : LevelRecipe.Shape) {g : ℕ} (X : State s.a (s.a + g))
  (p : (X.Base × BitWord g) × Fin (2 ^ s.a)) (P : SlotGraph (Fin (2 ^ s.a)) s.dH)
  (hD : 1 < 2 ^ s.a) (hd : s.dH + 1 ≤ 2 ^ s.a₀)
  (internal : X.Base × BitWord g → Fin (2 ^ s.a) × Fin s.dH → ℕ)
  (A : Arena) (T U : IncidenceDirectory w) (C : LevelRecipe.Context w)

theorem HeadBank.keep_pointers {L : Layout} {i rows : ℕ} {m m' : Memory w}
    (data : HeadBank L i rows m)
    (same : ∀ n, L.shape.scalarFields ≤ n → n < levelHeaderWords L →
      m' (levelStart L i + n) = m (levelStart L i + n)) : HeadBank L i rows m' := by
  constructor
  · intro c
    rw [incidenceHead, Nat.add_assoc, same _ (by omega)
      (by unfold levelHeaderWords; have := c.isLt; omega)]
    simpa only [incidenceHead, Nat.add_assoc] using data.incidence c
  · intro c
    change m' (levelStart L i + L.shape.scalarFields + 6 + c.val) = _
    rw [Nat.add_assoc, Nat.add_assoc, same _ (by omega)
      (by unfold levelHeaderWords; have := c.isLt; omega)]
    simpa only [tableHead, Nat.add_assoc] using data.tables c

end CompressorRecords.PortRefresh.TraversalHeaders

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCurrentGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The current graph at a selected compression boundary

A boundary carries the actual terminal scalars and the packed incidence
columns of its current state. The initial position count is retained at
level zero. Publishing the next header preserves the current graph's old
incidence columns, even at the first shrinking substep.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CurrentGraph

open BurstRAM Compression DescriptorSpace BlockHeaderRun PortRefresh.TraversalHeaders SourceTransport
open scoped Fin.CommRing

variable {w a g : ℕ}

open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace (incidence_end_le)

/-- Every occupied column word lies between the end of this level's header
and the beginning of its scratch arrays. -/
theorem column_range (L : Layout) (i : Fin L.levels) (rows : ℕ) (size : rows ≤ slotCapacity L)
    (fit : endAddress L < 2^w) (c : Fin 6) (j : Word w) (hj : j.val < rows) :
    let x := ((packedIncidence L w i rows).column c+j).val
    incidenceStart L i ≤ x ∧ x < arrayBase L i := by
  have room := packed_incidence_room L fit i size
  have mul := Nat.mul_le_mul_right rows c.isLt
  rw [Nat.succ_mul] at mul
  have pos : incidenceBase L i rows c+j.val < incidenceStart L i+6*rows := by
    dsimp only [incidenceBase]; omega
  rw [packed_column,Fin.val_add,show (CursorRAM.encode w (incidenceBase L i rows c)).val=incidenceBase L i rows c
    from Nat.mod_eq_of_lt ((Nat.le_add_right ..).trans_lt (pos.trans room)),Nat.mod_eq_of_lt (pos.trans room)]
  exact ⟨(Nat.le_add_right ..).trans (Nat.le_add_right ..),pos.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left 6 size) _)⟩

theorem incidence_keep (L : Layout) (i : Fin L.levels) (X : State a g) {m out : Memory w}
    (fit : endAddress L < 2^w) (size : IncidenceDirectory.slotCount X ≤ slotCapacity L)
    (rep : (packedIncidence L w i (IncidenceDirectory.slotCount X)).Represents X m)
    (keep : ∀ x, incidenceStart L i ≤ x → x < arrayBase L i → out x = m x) :
    (packedIncidence L w i (IncidenceDirectory.slotCount X)).Represents X out := by
  let T := packedIncidence L w i (IncidenceDirectory.slotCount X)
  have atCell (c : Fin 6) (j : Word w) (hj : j.val < IncidenceDirectory.slotCount X) :
      out (T.column c+j).val=m (T.column c+j).val := by
    have h := column_range L i _ size fit c j hj
    exact keep _ h.1 h.2
  have hb (c : Fin 6) (e : X.Base × Fin (2^a)) := atCell c _ (IncidenceDirectory.basePort_lt X e)
  have ha (c : Fin 6) (e : (X.Base × BitWord g) × Fin (2^a)) := atCell c _ (IncidenceDirectory.actualPort_lt X e)
  exact ⟨fun e => (hb 0 e).trans (rep.baseOut e),fun e => (hb 1 e).trans (rep.baseIn e),
    fun e => (hb 2 e).trans (rep.shift e),fun e => (ha 3 e).trans (rep.actualOut e),
    fun e => (ha 4 e).trans (rep.actualIn e),fun e => (ha 5 e).trans (rep.width e)⟩

end CompressorRecords.CurrentGraph

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleWidthScatter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {V H Tag L : Type} {d c n A : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (cd : P.BundleNumbering) (dd : P.ThickNumbering)

theorem rank_at {a : Arc V H Tag L d c} {b} (ha : bucketOf P a = b) :
    rankOf P cd dd a = (fiberNumber P cd dd b ⟨a,ha⟩).val := by subst b; rfl

theorem rank_thick {b : _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.Port V Tag L d} (x : P.ThickFiber b) :
    rankOf P cd dd x.1.1 = (dd b x).val := by
  rw [rank_at P cd dd ((bucketOf_thick P x.1).trans (congrArg Sum.inl x.2))]
  rfl

theorem rank_motif {b : _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.Port V Tag L d} (x : P.MotifFiber b) :
    rankOf P cd dd x.1.1 = (cd b x).val := by
  rw [rank_at P cd dd ((bucketOf_motif P x.1).trans (congrArg Sum.inr x.2))]
  rfl

end CompressorRecords.BundleWidthScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkKernelSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical slice records of the six-party shrinking kernel

AB reads use the two bundle numberings at both endpoints. Surviving wires
use the selected payload-plus-selector width and the fixed subdivision count
of their role edge. The live frame stores the source offset, target offset
and length used by the local kernel.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceArrays

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData
open SliceSchedule

variable {w : ℕ}

section Bundle

variable {V H Tag L : Type} {d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c)
variable (number : P.BundleNumbering) (order : P.ThickNumbering) (width : Arc V H Tag L d c → ℕ)
variable (b : Site V Tag L × Fin d)

/-- The frame selected by the rank pair is the typed AB copy slice. -/
theorem ab_sliceAt (a : P.ThickFiber b) (m : P.MotifFiber b) :
    sliceAt (thickWidths P order width b) (abWidths P number width b)
      ((order b a).val * pieceCount d c + (number b m).val) = P.demandSlice number order width b a m := by
  let old := thickWidths P order width b
  let new := abWidths P number width b
  have hn : new.length = pieceCount d c := List.length_ofFn
  change sliceAt old new _ = _
  rw [congrArg (fun k => (order b a).val*k+(number b m).val) hn.symm]
  have pair := sliceAt_pair old new (order b a).val ⟨(number b m).val,lt_of_lt_of_eq (number b m).isLt hn.symm⟩
  rw [pair]
  simp only [old,new,thickWidths,abWidths,fieldAt_ordered,numberedField,demandSlice]

end Bundle


end CompressorRecords.ShrinkSliceArrays

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceIndexedStarts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interval frames from precomputed field starts

The sorted shrinking-bundle tables already contain field starts. Read them
directly during the pair scan, then index each positive frame at both ends.
A row occupies consecutive count cells, frames and endpoint-reference cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.IndexedStarts

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SliceRAM SliceSchedule

variable {w : ℕ}

theorem adj_vals {input : Fin 4 → Word w} {B : Word w} {m n : ℕ}
    (h : Space input B m n) :
    let p := adj B m n
    (p 0).val = n ∧ (p 1).val = m ∧ (p 2).val = B.val+m+n ∧ p 3 = B ∧
      (p 4).val = B.val+m+n+3*(m*n) ∧ (p 5).val = B.val+m ∧ (p 6).val = B.val+m+n+4*(m*n) := by
  have hf := h.fits
  unfold capacity at hf
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),rfl,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩

/-- All reads used by the interval record and both endpoint lists lie in the
row's allocated bank. Thus a subsequent disjoint row preserves the entire
stored interpretation. -/
theorem Stored.transfer {input : Fin 4 → Word w} {B : Word w} {old new : List ℕ} {s t : Memory w}
    (space : Space input B old.length new.length) (h : Stored B old new s)
    (same : ∀ x, B.val ≤ x → x < B.val+capacity old.length new.length → t x = s x) :
    Stored B old new t := by
  let q := adj B old.length new.length
  obtain ⟨hn,hm,hf,hc,hr,hc',hr'⟩ := adj_vals space
  have fit := space.fits
  dsimp [capacity] at fit
  have fitOld : (oldBank q).Fits := by
    constructor <;> simp only [oldBank,q,AdjBank.stop,hn,hm,hc,hr] <;> omega
  have fitNew : (newBank q).Fits := by
    constructor <;> simp only [newBank,q,AdjBank.stop,hn,hm,hc',hr',Nat.mul_comm new.length old.length] <;> omega
  constructor
  · intro k hk
    rw [same _ (by omega) (by unfold capacity; omega)]
    exact h.lengths k hk
  · intro k hk hpos
    rw [same _ (by omega) (by unfold capacity; omega),same _ (by omega) (by unfold capacity; omega)]
    exact h.offsets k hk hpos
  · apply AdjBank.represents_congr fitOld h.oldRows
    · intro v _
      change _ ≤ (adj B old.length new.length 0).val
      rw [hn]; exact adjPrefix_old_le _ le_rfl
    · intro x hx
      simp only [oldBank,q,AdjBank.Inside,AdjBank.stop,hn,hm,hc,hr] at hx
      exact same x (by omega) (by unfold capacity; omega)
  · apply AdjBank.represents_congr fitNew h.newRows
    · intro v _
      change _ ≤ (adj B old.length new.length 1).val
      rw [hm]; exact adjPrefix_new_le _ le_rfl
    · intro x hx
      simp only [newBank,q,AdjBank.Inside,AdjBank.stop,hn,hm,hc',hr',Nat.mul_comm new.length old.length] at hx
      exact same x (by omega) (by unfold capacity; omega)

end CompressorRecords.IndexedStarts

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# All AB copy slices in the shrinking graph

Each assigned bundle receives a contiguous bank. The three native scans
clear the endpoint counts, read both existing prefix columns to write
interval frames, and link positive frames into the two endpoint directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceTable

open BurstRAM Compression Compression.PackingData BundleLists ShrinkSliceArrays
open IndexedStarts

variable {w : ℕ}

variable {thick ab : Fin 5 → Word w} {rows m n first : ℕ}
variable (L : Layout thick ab rows m n first)

include L

theorem bank_val (i : Fin rows) : (bank (w := w) first m n i.val).val = first+i.val*capacity m n := by
  have := mul_step (stride := capacity m n) i.isLt
  exact Nat.mod_eq_of_lt (by have := L.fits; omega)

theorem space (i : Fin rows) :
    Space (columns thick ab i.val) (bank first m n i.val) m n := by
  have := mul_step (stride := capacity m n) i.isLt
  have h := bank_val L i
  constructor
  · rw [h]; have := L.fits; omega
  · intro t; exact (before L i t).trans (by omega)

omit L

/-- Row data in the final table. Only the cells of this row's bank are
consulted when following either endpoint directory. -/
def Image (B : Word w) (old new : List ℕ) (out : Memory w) : Prop :=
  ∃ staged, IndexedStarts.Stored B old new staged ∧
    ∀ x, B.val ≤ x → x < B.val+capacity old.length new.length → out x = staged x

theorem Image.stored {B : Word w} {old new : List ℕ} {out : Memory w} {input : Fin 4 → Word w}
    (space : Space input B old.length new.length) (img : Image B old new out) :
    IndexedStarts.Stored B old new out := by
  obtain ⟨staged,stored,same⟩ := img
  exact stored.transfer space same

end CompressorRecords.ShrinkABSliceTable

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

/-- Public words for classifying each old port, including the packing radices, incidence and
placement columns, and the destinations for its bucket and sort key. -/
def classifyBank (T : IncidenceDirectory w) (shr : Fin 14 → Word w) : Fin 11 → Word w :=
  ![Fin.ofNat _ (degree s.degreeBits), Fin.ofNat _ (2^s.residualBits),
    Fin.ofNat _ (2^(Shrink.J s.degreeBits)), Fin.ofNat _ (2^(Shrink.colors s.degreeBits)), Fin.ofNat _ s.B,
    T.actualOut, shr 11, shr 10, shr 12, Fin.ofNat _ s.owner, Fin.ofNat _ s.key]

theorem cap_le_slots (hv : 0 < s.vertices) : s.Q ≤ s.A := by
  let a := s.degreeBits
  let g := s.residualBits
  let n := s.vertices
  have h : 2^(Shrink.colors a)*2^a ≤ n*2^(packingLaneBits a g)*2^a := by
    apply Nat.mul_le_mul_right
    apply (Nat.pow_le_pow_right Nat.zero_lt_two (show Shrink.colors a ≤ packingLaneBits a g by
      unfold packingLaneBits Shrink.colors; omega)).trans
    exact Nat.le_mul_of_pos_left _ hv
  change 3*(2^(Shrink.colors a)*2^a)/4 ≤ n*2^(packingLaneBits a g)*2^a
  omega

theorem scalarFits (hv : 0 < s.vertices) (room : s.stop < 2^w) :
    s.A < 2^w ∧ 2*s.B < 2^w ∧ s.Q < 2^w ∧ degree s.degreeBits < 2^w ∧
    2^s.residualBits < 2^w ∧ 2^(Shrink.J s.degreeBits) < 2^w ∧ 2^(Shrink.colors s.degreeBits) < 2^w := by
  have sfit : s.A < 2^w := by unfold stop at room; omega
  have bfit : 2*s.B < 2^w := by unfold stop ranks gathered ids at room; omega
  have rfit : 2^(packingLaneBits s.degreeBits s.residualBits) ≤ s.A :=
    ((Nat.le_mul_of_pos_left _ hv).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos s.degreeBits)))
  have dfit : 2^s.degreeBits ≤ s.A := Nat.le_mul_of_pos_left _ (Nat.mul_pos hv (Nat.two_pow_pos _))
  refine ⟨sfit,bfit,(s.cap_le_slots hv).trans_lt sfit,dfit.trans_lt sfit,?_,?_,?_⟩
  all_goals
    apply (Nat.pow_le_pow_right Nat.zero_lt_two _).trans_lt (rfit.trans_lt sfit)
    simp only [packingLaneBits,Shrink.J,Shrink.colors]; omega

/-- Natural values of every newly allocated address. -/
structure Values (T : IncidenceDirectory w) (shr : Fin 14 → Word w) : Prop where
  params : BundleRAM.Params (s.classifyBank T shr) s.degreeBits (Shrink.colors s.degreeBits) (Shrink.J s.degreeBits)
    s.residualBits s.B
  owner : ((s.classifyBank T shr) 9).val = s.owner
  key : ((s.classifyBank T shr) 10).val = s.key
  count : ((s.collectBank w) 0).val = s.A
  buckets : ((s.collectBank w) 2).val = 2*s.B
  counts : ((s.collectBank w) 3).val = s.counts
  stride : ((s.collectBank w) 4).val = s.Q
  ids : ((s.collectBank w) 5).val = s.ids
  gathered : (Fin.ofNat (2^w) s.gathered).val = s.gathered
  ranks : (Fin.ofNat (2^w) s.ranks).val = s.ranks

theorem values (T : IncidenceDirectory w) (shr : Fin 14 → Word w) (hv : 0 < s.vertices)
    (room : s.stop<2^w) : s.Values T shr := by
  obtain ⟨ha,hb,hq,hd,hg,hj,hc⟩ := s.scalarFits hv room
  have hm : s.ranks < 2^w := by unfold stop at room; omega
  have hs : s.gathered < 2^w := by unfold ranks at hm; omega
  have hi : s.ids < 2^w := by unfold gathered at hs; omega
  have ht : s.counts < 2^w := by unfold ids at hi; omega
  have ho : s.owner < 2^w := by unfold owner; unfold counts at ht; omega
  have hk : s.key < 2^w := by unfold key; unfold counts at ht; omega
  exact ⟨⟨Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt hg,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hc,rfl⟩,
    Nat.mod_eq_of_lt ho,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt ht,
    Nat.mod_eq_of_lt hq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hm⟩

end Shape

end CompressorRecords.ShrinkRankSpace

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

variable (color offset : Word w) (base : ℕ) (layout : Bool)
local notation "p" => bank X T color offset base layout

theorem starts (room : stop X base < 2^w) (i : Fin 4) :
    (p (i.natAdd 10)).val = base+i.val*S := by
  have h : base+i.val*S < 2^w := by
    have hi := Nat.mul_le_mul_right S i.isLt.le
    change base+4*S < _ at room; omega
  fin_cases i <;> exact Nat.mod_eq_of_lt h

end CompressorRecords.ShrinkPlacement

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkWidthArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
local notation "D" => (2:ℕ)^a
local notation "C" => Shrink.colors a
local notation "B" => numBundles N a g
local notation "Q" => pieceCount D C

variable (T : IncidenceDirectory w) (q : Fin 6 → Word w) (dest : Word w) (start : ℕ)

/-- First address of the field-start rectangles, immediately after the two families of sorted
width rows. -/
def prefixBase := start + 2*(B*(q 4).val)
/-- First address of the AB piece-width rectangle, following both start rectangles and both
columns of bundle totals. -/
def abBase := prefixBase X q start + 2*(B*(q 4).val) + 2*B

/-- Parameters for scanning sorted widths into field starts and bundle totals. The motif flag
selects the CD rows when true and the thick-wire rows when false. -/
def prefixBank (motif : Bool) : Fin 5 → Word w :=
  BundlePrefixGraph.prefixPublic (scatterBank T q dest start) B D C (prefixBase X q start) motif

/-- Parameters for splitting each thick-wire bundle total into balanced AB pieces and storing
their widths and starting offsets. -/
def abBank : Fin 5 → Word w :=
  DemandWidths.packedPublic (prefixBank X T q dest start false 4) B Q (abBase X q start)

end CompressorRecords.ShrinkWidthArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error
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
local notation "wb" => widthBase X start

theorem range_bounds :
    start ≤ placementBase X start ∧ placementBase X start ≤ rankBase X start ∧
      rankBase X start ≤ wb ∧ wb ≤ stop X start := by
  have hg := GreedyArena.bounds start N a
  change GreedyArena.colorBase start+N ≤ _ ∧ _ at hg
  have hpre : start ≤ placementBase X start := by
    change start ≤ GreedyArena.greedyStop start N a
    unfold GreedyArena.colorBase at hg
    omega
  have hrs : rankBase X start ≤ wb := by
    dsimp [widthBase,Shape.stop,Shape.ranks,Shape.gathered,Shape.ids,Shape.counts,plan,ShrinkRankArena.shape]
    omega
  exact ⟨hpre,Nat.le_add_right ..,hrs,by unfold stop; omega⟩

end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSliceSweep
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The address is outside the row's total cell, subdivision widths and interval descriptor
bank. -/
def Row.Outside (r : Row w) (x : ℕ) : Prop :=
  x ≠ r.total.val ∧ (x < r.dst.val ∨ r.dst.val+r.count.val ≤ x) ∧
    (x < r.bank.val ∨ stop r.bank.val 1 r.count.val ≤ x)

theorem Image.keep {r : Row w} {width : ℕ} {before out : Memory w} (h : Image r width before)
    (frame : ∀ x, ¬ r.Outside x → out x = before x) : Image r width out := by
  constructor
  · rw [frame _ (fun hn => hn.1 rfl)]; exact h.total
  · intro j
    rw [frame _ (fun hn => by have := hn.2.1; have := j.isLt; omega)]
    exact h.widths j
  · obtain ⟨src,stored,hs,hv⟩ := h.descriptors
    refine ⟨src,stored,hs,fun x hl hu => ?_⟩
    exact (frame x (fun hn => by have := hn.2.2; omega)).trans (hv x hl hu)

variable {ι : Type*}


variable {n A : ℕ}

namespace Allocation

variable (D : Allocation w n A)

theorem sub_le (i : Fin 4) : D.subdiv i ≤ D.stride :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (D.subdiv j)) (Finset.mem_univ _)

theorem width_stop (i : Id n) : D.widthStart i + D.stride ≤ D.widthEnd := by
  have h := Nat.mul_le_mul_right D.stride (D.absoluteKey i).isLt
  rw [Nat.succ_mul] at h
  dsimp [widthStart,widthEnd]; omega

theorem record_stop (i : Id n) : D.recordStart i + D.recordStride ≤ D.last := by
  have h := Nat.mul_le_mul_right D.recordStride (denseKey i).isLt
  rw [Nat.succ_mul] at h
  dsimp [recordStart,last]; omega

theorem width_lt (h : D.Fits) (i : Id n) : D.widthStart i < 2^w := by
  have hstop := D.width_stop i
  have hl : D.widthEnd ≤ D.last := Nat.le_add_right ..
  exact ((Nat.le_add_right ..).trans (hstop.trans hl)).trans_lt h.room

theorem record_fit (h : D.Fits) (i : Id n) : D.recordStart i+1 < 2^w := by
  have := D.record_stop i
  have := h.room
  simp only [recordStride] at *; omega

theorem local_stop (i : Id n) : stop (D.recordStart i+1) 1 (D.subdiv i.2) ≤
    D.recordStart i+D.recordStride := by
  have := D.sub_le i.2
  simp [stop,frameHead,recordStride]; omega

end Allocation

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDescriptorTableFits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packed suballocations of the descriptor tables

Fixed fields per initial position suffice for all the subarrays of one degree refresh.
The bound includes all segment scratch columns, demands, strided terms, supplies,
expander ROM columns and the six output incidence columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DescriptorSpace

open Compression PortRefresh.Allocation

variable (L : Layout)

/-- The exclusive end of a packed suballocation is representable as a word. -/
theorem tableStop_lt {bits amount : ℕ} (level : Fin L.levels) (table : Fin L.shape.tables)
    (bound : amount ≤ tableWords L) (room : endAddress L < 2^bits) :
    tableBase L level.val table + amount < 2^bits :=
  ((Nat.add_le_add_left bound _).trans ((tableEnd_le_nextLevel L _ _).trans
    (levelStart_mono L level.isLt))).trans_lt room

/-- At a chosen refresh table base, the entire realized pass remains in that level,
and its exclusive end is a word. -/
theorem refresh_table_room {a g w : ℕ} (X : State a (a+g)) (a₀ dH t stride : ℕ)
    (level : Fin L.levels) (table : Fin L.shape.tables)
    (sites : (plan X a₀ dH t stride (tableBase L level table)).sites ≤ L.positions)
    (capacity : 7*2^a+t+stride+3*dH+6*2^a₀ ≤ L.shape.slots*L.shape.fields)
    (room : endAddress L < 2^w) :
    let P := plan X a₀ dH t stride (tableBase L level table)
    P.stop ≤ tableBase L level table + tableWords L ∧ P.stop < 2^w := by
  intro P
  have mul := Nat.mul_le_mul sites capacity
  rw [← Nat.mul_assoc] at mul
  have le := (refresh_plan_bound X a₀ dH t stride (tableBase L level table)).trans (Nat.add_le_add_left mul _)
  exact ⟨le,le.trans_lt (tableStop_lt L level table le_rfl room)⟩

end CompressorRecords.DescriptorSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermPhases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The consecutive demand-gather and term-selection segments

The first segment reads the balanced AB table and old CD table. Its final
memory is the initial memory of the second segment. The second segment
admits precisely the paper's term choices. Its final memory contains
both the selected term rows and the original widths and starts needed
by the shrinking kernel.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermSelection

open Compression Compression.PackingData MotifGrid MotifBlocks ShrinkMotif BurstRAM
open scoped Classical

variable {a g w : ℕ} {k : Type*} [_root_.Field k] {factor : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (X : State a (packingLaneBits a g))

theorem motifCount_eq : ShrinkTermInputs.motifCount X = bundles X * ranks a :=
  (Fintype.card_congr (ShrinkMotifOrder.stateNumber X)).trans (Fintype.card_fin _)

end CompressorRecords.ShrinkTermSelection

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkInputTerms
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selecting shrinking terms from a completed graph-input pass

The first free cell of the input construction is the dense demand head.
The next two cells per motif hold the AB/CD pair, followed by one strided
term descriptor per motif. The reports consume exactly the original
shrinking choices. Every cell of the completed graph-input arena survives
both scans, including its incidence directory, colors, offsets and old
field starts.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput

open BurstRAM Compression Compression.PackingData ShrinkRankSpace MotifGrid MotifBlocks ShrinkMotif
open scoped Classical

variable {w a g : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w) (start : ℕ)

local notation "Z" => plan X start
local notation "q" => Shape.collectBank (plan X start) w
local notation "dest" => ShrinkRAM.word w (Shape.ranks (plan X start))
local notation "wb" => widthBase X start
local notation "B" => ShrinkTermSelection.bundles X
local notation "Q" => ShrinkTermSelection.ranks a
local notation "N" => B*Q

/-- Prefix-scan operand bank for the thick-wire width rows in the completed shrinking input
arena. -/
abbrev thickBank := ShrinkWidthArena.prefixBank X T q dest wb false
/-- Prefix-scan operand bank for the CD width rows in the completed shrinking input arena. -/
abbrev cdBank := ShrinkWidthArena.prefixBank X T q dest wb true
/-- Operand bank for splitting each bundle's width into its ordered AB pieces in the input
arena. -/
abbrev piecesBank := ShrinkWidthArena.abBank X T q dest wb
/-- Six gather operands that pair the AB piece width with the CD width for each motif and
address the dense demand output. -/
abbrev pairBank := ShrinkTermInputs.operands (cdBank X T start) (piecesBank X T start) (demandHead (w := w) X start)

set_option maxHeartbeats 1200000 in
theorem termLayout (stride : ℕ) (room : termEnd X start stride < 2^w) :
    ShrinkDemandGather.Layout B Q (pairBank X T start) ∧
      ShrinkDemandFrame.Before B (2^(Shrink.colors a)*2^a/4) Q (thickBank X T start)
        (cdBank X T start) (piecesBank X T start) (demandHead (w := w) X start).val ∧
      (demandHead (w := w) X start).val+ShrinkTermInputs.motifCount X*2 ≤ (termHead (w := w) X start).val ∧
      (termHead (w := w) X start).val+ShrinkTermInputs.motifCount X*stride < 2^w := by
  let s := ShrinkWidthArena.scatterBank T q dest wb
  let first := ShrinkWidthArena.prefixBase X q wb
  let abStart := ShrinkWidthArena.abBase X q wb
  change stop X start+2*N+N*stride < 2^w at room
  have endSpace : stop X start = wb+6*N+2*B := rfl
  have hrank : (Z).stop < 2^w := by change wb < _; omega
  have hv := (Z).values T (placementBank X T start) Fintype.card_pos hrank
  have hs : (s 3).val = Q := hv.stride
  have hs₄ : (s 4).val = wb := Nat.mod_eq_of_lt hrank
  have hf : first = wb+2*N := by change wb+2*(B*(q 4).val) = _; rw [hv.stride]
  have ha : abStart = first+2*(B*(s 3).val)+2*B := rfl
  have hd : abStart+2*N = stop X start := by rw [ha,hf,hs,endSpace]; omega
  have hAfter : (s 4).val+2*(B*(s 3).val) ≤ first := by rw [hs₄,hs,hf]
  have hfit : first+2*(B*(s 3).val)+2*B+4*N+N*stride < 2^w := by rw [← ha]; omega
  obtain ⟨lay,early,sep,cap⟩ := ShrinkTermSelection.packed_arena s B (2^a) (Shrink.colors a) first stride
    hs.ge hAfter hfit
  let d := Fin.ofNat (2^w) (abStart+2*N)
  let t := Fin.ofNat (2^w) (abStart+2*N+2*N)
  have ed : d = demandHead (w := w) X start := congrArg (Fin.ofNat (2^w)) hd
  have et : t = termHead (w := w) X start := congrArg (fun j => Fin.ofNat (2^w) (j+2*N)) hd
  change ShrinkDemandGather.Layout B Q (ShrinkTermInputs.operands (cdBank X T start) (piecesBank X T start) d) at lay
  change ShrinkDemandFrame.Before B _ Q (thickBank X T start) (cdBank X T start) (piecesBank X T start) d.val at early
  change d.val+N*2 ≤ t.val at sep
  change t.val+N*stride < 2^w at cap
  rw [ed] at lay early
  rw [ed,et,← ShrinkTermSelection.motifCount_eq X] at sep
  rw [et,← ShrinkTermSelection.motifCount_eq X] at cap
  exact ⟨lay,early,sep,cap⟩

end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSliceTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete surviving width and slice tables of one shrinking step

The dense CD order is the assigned bundle followed by the relative-key rank.
Every role of every chosen CD term runs once. The next slot directory can
read all surviving widths from the same final external memory by absolute
arc number and subdivision.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData
open ShrinkSliceArrays Allocation SliceSchedule MotifBlocks MotifGrid MotifConversion
open MotifDemandPadding ShrinkMotif

variable {w d c n N J nL : ℕ} {V H Tag L : Type}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (cd : P.BundleNumbering) (site : Site V Tag L ≃ Fin n)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

local notation "M" => (n*d)*pieceCount d c
local notation "order" => ShrinkMotifOrder.number P cd site

variable (T : Allocation w ((n*d)*pieceCount d c) (Slots.oldBaseArcCount N J d c * nL))
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable {K : Type*} [_root_.Field K] {factor : ℝ}
variable (F : FixedBlock K demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable (old : Arc V H Tag L d c → ℕ)
variable (choice : ∀ m : P.Motif, P.ShrinkChoice cd old F m)

/-- Memory contains the chosen term fields at every dense motif record, with the motif's actual
two demand widths. -/
def Terms (mem : Memory w) : Prop :=
  ∀ i : Fin M, let m := (order).symm i
    TermRecordScan.Fields F supplyRoles demandMass_pos (P.shrinkDemandWidths cd old m)
      (choice m).val (Fin.ofNat _ (T.termStart i)) mem

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidth
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width lookup on the sorted shrinking output

The split array is indexed by original old arc (including its lane), role-edge
type, and local subdivision. The canonical outgoing array is indexed by the new
site and its local slot. The two lookups refer to the same selected motif.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotWidthScan

open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotSchedule BurstRAM PrimedStackRAM

variable {V H Tag L : Type} {d c N J nL degree pad w : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

theorem splitOffset_lt (i : Id P.Motif subdiv) :
    ((oldArcIndex P vertices tags lanes i.2.1.val).val*4+i.1.val)*(∑t,subdiv t)+i.2.2.val <
      (oldBaseArcCount N J d c*nL)*4*(∑t,subdiv t) := by
  let n := (oldArcIndex P vertices tags lanes i.2.1.val).val
  have ho := Nat.mul_le_mul_right 4 (Nat.succ_le_of_lt (oldArcIndex P vertices tags lanes i.2.1.val).isLt)
  rw [Nat.succ_mul] at ho
  have ht : n*4+i.1.val+1 ≤ (oldBaseArcCount N J d c*nL)*4 := by have := i.1.isLt; omega
  have hu := Nat.mul_le_mul_right (∑t,subdiv t) ht
  rw [Nat.succ_mul] at hu
  have hj : i.2.2.val < ∑t,subdiv t := i.2.2.isLt.trans_le
    (Finset.single_le_sum (fun t _ ↦ Nat.zero_le (subdiv t)) (Finset.mem_univ i.1))
  change (n*4+i.1.val)*(∑t,subdiv t)+i.2.2.val < _; omega

end CompressorRecords.SlotWidthScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem splitBank_last :
    (splitBank (b := b) X F sel term stride role retained).last =
      (slotHeads (b := b) X term.val stride role retained).role := rfl

theorem width_le_slots :
    widthBase X term.val stride role retained ≤ (slotHeads (b := b) X term.val stride role retained).role :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem retained_room : retained ≤ widthBase X term.val stride role retained :=
  (le_max_right ..).trans (le_max_right ..)

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordered resident hidden fields and maps of a shrinking history node

Each dense motif/type or motif/party ordinal is appended exactly once to its
packed owner. Reading the resulting row recovers the same restricted order
as the mathematical parser, including occurrences sharing a motif or owner.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkHistoryRows

open Compression Compression.PackingData BurstRAM PrimedStackRAM PairSimulation.LocalHistory PairSimulation.TraversalRows
open scoped Classical Fin.CommRing

variable {I J : Type} [Fintype I] [DecidableEq J] {w : ℕ}

open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

variable {a g : ℕ} (X : State a (packingLaneBits a g))

theorem hidden_count (layout : Bool) (site : (X.Base × BitWord (Shrink.J a)) × BitWord g) :
    Fintype.card {e : X.packingData.Motif × Fin 4 // X.packingData.shrinkInternalOwner layout e = site} =
      4*(2^a*pieceCount (2^a) (Shrink.colors a)) :=
  X.packingData.card_shrinkInternalOwner (by have := Nat.two_pow_pos a; change 2 ≤ 2 * 2^a + 1; omega) layout site

theorem map_count (layout : Bool) (site : (X.Base × BitWord (Shrink.J a)) × BitWord g) :
    Fintype.card {e : X.packingData.Motif × Fin 6 // X.packingData.shrinkPartySite layout e.1 e.2 = site} =
      6*(2^a*pieceCount (2^a) (Shrink.colors a)) :=
  X.packingData.card_shrinkPartySite (by have := Nat.two_pow_pos a; change 2 ≤ 2 * 2^a + 1; omega) layout site

end CompressorRecords.ShrinkHistoryRows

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

theorem map_id (m : X.packingData.Motif) (t : Fin 6) :
    ((mapOrder X).entries.symm (m,t)).val = (ShrinkMotifOrder.stateNumber X m).val * 6 + t.val := by
  change t.val + 6*(ShrinkMotifOrder.stateNumber X m).val = _
  omega

end CompressorRecords.ShrinkResidentLayout

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorExecutionCalendar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem refreshing : ProcedureFollows (refreshOrigins B f hf) [.refresh] := by
  intro g n h X
  subst n
  exact ⟨rfl,fun _ => rfl⟩

end CompressorRecords.ExecutionCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedPayloadHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retaining the data of each selected pass for native site reads

The completed pass owns all the tables of its input level. Its selected
output graph lives in the successor incidence bank. Later passes can
replace the successor scalars and scratch tables while preserving that
bank. Each stored occurrence keeps the memory image in which its physical
parser data was produced and an agreement on both regions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedPayloadHistory

open BurstRAM Compression DescriptorSpace SourceTransport
variable {w : ℕ} {k A : Type*} [_root_.Field k] [CommRing A] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → A) (hf : B.IsSolution f)

variable {B f hf} {L : Layout} {data : Data (w := w) B f hf} {past : List (SelectedLevel B f hf)}
variable {m m' : Memory w} {v : SelectedLevel B f hf}

/-- Recover a stable physical predicate from its producing snapshot. -/
theorem Past.atLevel (h : Past B f hf L data past m) (i : Fin past.length)
    (stable : ∀ source, data i.val past[i] source → Agree (Cells L i.val) source m → data i.val past[i] m) :
    data i.val past[i] m := by
  obtain ⟨source,p,agree⟩ := h i
  exact stable source p agree

end CompressorRecords.SelectedPayloadHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockCapacity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Capacity of the concrete online program

The dimensions used by the static phase compiler cover all of the selected
substeps. The exact chronological directory and its six tables fit within
the polynomial word bound and within the square pair workspace. Both length
thresholds are independent of the coefficient specialization and branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockProgram

open BurstRAM Compression DescriptorSpace CursorBounds CursorNetwork Filter

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

theorem slots_pos : 0 < (geometry B).slots :=
  (Nat.two_pow_pos S.portExponent).trans_le (le_max_left _ _)

theorem field_rates (base positions blocks : ℕ) :
    let L := layout B base positions blocks
    let n := L.shape.slots*L.shape.fields
    ShrinkLevelSpace.tableFactor S ≤ n ∧ refreshRate B ≤ n ∧ residentRate S ≤ n ∧ 3 ≤ n := by
  let g := geometry B
  have h := Nat.le_mul_of_pos_left g.fields (slots_pos B)
  have h₁ := le_max_left (ShrinkLevelSpace.tableFactor S) (max (refreshRate B) (residentRate S))
  have h₂ := le_max_right (ShrinkLevelSpace.tableFactor S) (max (refreshRate B) (residentRate S))
  have h₃ := le_max_left (refreshRate B) (residentRate S)
  have h₄ := le_max_right (refreshRate B) (residentRate S)
  change max _ _+3 ≤ g.slots*g.fields at h
  change _ ≤ g.slots*g.fields ∧ _ ≤ g.slots*g.fields ∧ _ ≤ g.slots*g.fields ∧ _ ≤ g.slots*g.fields
  omega

end CompressorRecords.BlockProgram

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockLevelFit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Natural address of the first word of table `j` in the given level's fixed-stride array
bank. -/
def tableStart (L : Layout) (level j : ℕ) := arrayBase L level + j*tableWords L

/-- Bounds placing an exclusive suballocation end inside its table, before the next level and
below the word modulus. -/
structure Endpoint (w : ℕ) (L : Layout) (level : ℕ) (j endAddr : ℕ) : Prop where
  within : endAddr ≤ tableStart L level j + tableWords L
  next : endAddr ≤ levelStart L (level+1)
  word : endAddr < 2^w

theorem endpoint {L : Layout} (level : Fin L.levels) {j e : ℕ} (hj : j < L.shape.tables)
    (h : e ≤ tableStart L level j + tableWords L) (fit : endAddress L < 2^w) :
    Endpoint w L level.val j e := by
  have next := h.trans (tableEnd_le_nextLevel L level ⟨j,hj⟩)
  exact ⟨h,next,next.trans_lt (level_room L fit level)⟩

variable {L : Layout} (level : Fin L.levels)
local notation "head" => tableStart L level.val

/-- Table zero holds the complete refresh scratch, term, supply and output
incidence plan. Table four holds the three physical placement columns. -/
theorem refresh (physical : L = BlockProgram.layout B base positions blocks) {g : ℕ} (X : State S.portExponent (S.portExponent+g))
    (size : X.positions ≤ positions) (fit : endAddress L < 2^w) :
    let s := RefreshBlockPlan.shape B
    let plan := PortRefresh.Allocation.plan X (S.degreeExponent 0) s.dH s.ties s.stride (head 0)
    Endpoint w L level.val 0 plan.stop ∧ Endpoint w L level.val 4 (head 4+3*X.positions) := by
  intro s plan
  have posEq : plan.sites = X.positions := by
    change Fintype.card X.Base*2^S.portExponent*2^g = Fintype.card (X.Base × BitWord (S.portExponent+g))
    rw [Fintype.card_prod,Fintype.card_congr (bitWordFinEquiv _),Fintype.card_fin,pow_add,Nat.mul_assoc]
  obtain ⟨_,refreshRate,_,placement⟩ := BlockProgram.field_rates B base positions blocks
  have count : L.positions = positions := physical ▸ rfl
  have sites : plan.sites ≤ L.positions := (posEq.le.trans size).trans_eq count.symm
  have tables : L.shape.tables = 6 := physical ▸ rfl
  let zero : Fin L.shape.tables := ⟨0,by omega⟩
  have rates : 7*2^S.portExponent+s.ties+s.stride+3*s.dH+6*2^(S.degreeExponent 0) ≤ L.shape.slots*L.shape.fields := by
    rw [physical]; exact refreshRate
  have allocated := refresh_table_room (w := w) L X (S.degreeExponent 0) s.dH s.ties s.stride level zero
    sites rates fit
  have places : 3*X.positions ≤ tableWords L := by
    rw [physical]
    unfold tableWords slotCapacity
    rw [Nat.mul_comm 3,Nat.mul_assoc]
    exact Nat.mul_le_mul size placement
  exact ⟨endpoint level (by omega) allocated.1 fit,
    endpoint level (by omega) (Nat.add_le_add_left places _) fit⟩

end CompressorRecords.BlockLevelFit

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
variable (choice : DyadicRefreshChoice (a₀ := S.degreeExponent 0) (g := g) X S.graph
  (Nat.two_pow_pos S.expanderExponent) (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)

/-- Only the successor's six pointer words occur in the refresh header readback. -/
theorem keep_geometry {V lanes oldHead newHead scratch : ℕ} {A : PairSimulation.NodeArguments.Arena}
    {T U : IncidenceDirectory w} {m out : Memory w}
    (h : TraversalHeaders.Geometry V lanes oldHead newHead scratch A T U m)
    (old : ∀ j ≤ 60, out (oldHead+j) = m (oldHead+j))
    (new : ∀ c : Fin 6, out (newHead+54+c.val) = m (newHead+54+c.val)) :
    TraversalHeaders.Geometry V lanes oldHead newHead scratch A T U out := by
  refine ⟨h.oldRoom,h.newRoom,(old 0 (by decide)).trans h.vertices,(old 3 (by decide)).trans h.residual,
    (old 17 (by decide)).trans h.arena,(old 18 (by decide)).trans h.stride,?_,
    fun c => (new c).trans (h.newIncidence c),(old 60 le_rfl).trans h.scratch⟩
  intro c
  rw [Nat.add_assoc,old _ (by have := c.isLt; omega),← Nat.add_assoc]
  exact h.oldIncidence c

/-- Transport a physical incidence directory whose row count is computed
from the state's positions, as in the native copy packet. -/
theorem keep_incidence {L : Layout} {a l : ℕ} (j : Fin L.levels) (Z : State a l)
    {m out : Memory w} (room : endAddress L < 2^w) (size : Z.positions*2^a ≤ slotCapacity L)
    (h : (packedIncidence L w j (Z.positions*2^a)).Represents Z m)
    (same : ∀ x, incidenceStart L j ≤ x → x < arrayBase L j → out x = m x) :
    (packedIncidence L w j (Z.positions*2^a)).Represents Z out := by
  have rows : Z.positions*2^a = IncidenceDirectory.slotCount Z := by
    rw [State.positions,Fintype.card_prod,Fintype.card_congr (bitWordFinEquiv l),Fintype.card_fin]
  rw [rows] at size h ⊢
  exact CurrentGraph.incidence_keep L j Z room size h same

end CompressorRecords.RefreshPayloadHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeChildPublishedDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The child decoder's directory in the published DFS level

The retained row base occupies scalar 14. The metadata writer publishes the
row stride, old degree, argument arena and stride, inverse-incidence pointer
and width pointer in scalars 15 through 20. These seven consecutive words
are the operand bank read by the native child header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments.ChildScan

open BurstRAM CompressorRecords BlockMetadata
open scoped Fin.CommRing

variable {w : ℕ}

theorem field_address (head : ℕ) (fit : head + 20 < 2 ^ w) (j : Fin 7) :
    (((head : Word w) + 14) + (j.val : Word w)).val = head + 14 + j.val := by
  have hj := j.isLt
  rw [show (14 : Word w) = ((14 : ℕ) : Word w) from rfl, ← Nat.cast_add, ← Nat.cast_add,
    Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- Later planner and traversal reports may change memory anywhere outside
these seven words while preserving the decoder's operand bank. -/
theorem directory_retain {f : ChildHeader.Fields w} {m m' : Memory w} {head : ℕ}
    (old : f.Stored m ((head : Word w) + 14)) (fit : head + 20 < 2 ^ w)
    (frame : ∀ i, head + 14 ≤ i → i ≤ head + 20 → m' i = m i) :
    f.Stored m' ((head : Word w) + 14) := by
  intro j
  have addr := field_address head fit j
  have hj := j.isLt
  exact (frame _ (by rw [addr]; omega) (by rw [addr]; omega)).trans (old j)

open DescriptorSpace TraversalRoles

end PairSimulation.NodeArguments.ChildScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockABSliceRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# AB interval scans in the block's physical address space

The level planner reads the same prefix and AB heads that the demand builder
writes. Its four input columns lie below the demand head. An AB interval bank
placed after that head needs only its own rectangular capacity, and every
thick bundle sum fits under the word bound already used to build the prefixes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockSlices

open BurstRAM Compression Compression.PackingData PhaseRecipe
open ShrinkBlockInputs
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (T : IncidenceDirectory w) (start : ℕ)

local notation "Z" => ShrinkInput.plan X start
local notation "t" => ShrinkInput.thickBank X T start
local notation "p" => ShrinkInput.piecesBank X T start
local notation "ns" => ShrinkBundlePlan.thickCount (a i)
local notation "nt" => ShrinkBundlePlan.cap (a i)

/-- The width builder's four source rectangles all precede the new slice
bank. This uses the common bound on the existing term array and one end
bound on the new interval allocation. -/
theorem ab_layout {stride first : ℕ} (termRoom : ShrinkInput.termEnd X start stride < 2^w)
    (fresh : ShrinkInput.stop X start ≤ first)
    (room : first+(Z).B*IndexedStarts.capacity ns nt < 2^w) :
    ShrinkABSliceTable.Layout t p (Z).B ns nt first := by
  have h := (ShrinkInput.termLayout X T start stride termRoom).2.1
  have le : (ShrinkInput.demandHead (w := w) X start).val ≤ first :=
    (Nat.mod_le ..).trans fresh
  exact ⟨room,h.thickRanks,h.abRanks,h.thickWidths.trans le,h.thickStarts.trans le,
    h.abWidths.trans le,h.abStarts.trans le⟩

end CompressorRecords.BlockSlices

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairResidentFrameColumn
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native copying of all intervals of a resident operand

Each fixed local interval has a read-only pointer calculation, the three-word
slice header and a private copy loop. The direction selects which of the two
stored offsets belongs to the input. The instruction table is fixed before
the widths, descriptor addresses, or branch bits are supplied.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ResidentColumn

open BurstRAM BurstRAM.PrivateRAM CompressorRecords CompressorRecords.PhaseRecipe
open scoped Fin.CommRing

/-- Store the row's payload one bit per private cell, starting at `destination + targetOffset`. -/
def Row.write {w : ℕ} (row : Row) (priv : Word w → Word w) :=
  PrivateFields.storeBits (row.destination + row.targetOffset) row.bits priv

/-- The private source cells starting at `source + sourceOffset` contain the word encodings of
the row's bits in order. -/
def Row.reads {w : ℕ} (row : Row) (priv : Word w → Word w) : Prop :=
  ∀ i : Fin row.bits.length, priv ((row.source + row.sourceOffset + i.val : ℕ) : Word w) =
    PrivateFields.bitValue w row.bits[i.val]

variable {N w p r k : ℕ}

variable (S : Fin N → Setup)

variable (inputs : Fin 6 → Fin r)

variable {S vm inputs}
  (M : Machine w p r k)
  (ret : Fin p)
/-- The actual private-memory result of a sequence of slice copies. -/
def writes (row : Fin N → Row) (is : List (Fin N)) (mem : Word w → Word w) :=
  is.foldl (fun old i ↦ (row i).write old) mem

end PairSimulation.ResidentColumn

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkABBuffers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# AB demand buffers of a resident shrinking map

The packed descriptor stores a three-word interval for each pair consisting
of a thick old arc and an assigned motif. Its source and target offsets are
relative to the old half-word and the selected AB operand. Each frame copies
a slice from one old half. Taken in old-field order these writes reconstruct
the precise row argument of the matrix at either A or B, even when the two
old halves were guessed independently.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkAB

open BurstRAM Compression Compression.PackingData CompressorRecords
open ShrinkSliceArrays SliceSchedule
open scoped Fin.CommRing

variable {V H Tag L : Type} {d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c) (number : P.BundleNumbering) (order : P.ThickNumbering)
variable (width : Arc V H Tag L d c → ℕ) {b : Site V Tag L × Fin d} (m : P.MotifFiber b)

/-- Physical start of the three words in the completed indexed-starts bank. -/
def frame {w : ℕ} (B : Word w) (a : P.ThickFiber b) : ℕ :=
  B.val + (2 ^ c * d / 4) + pieceCount d c +
    3 * ((order b a).val * pieceCount d c + (number b m).val)

/-- The physical word loads from the final AB bank yield the exact typed slice. -/
theorem frame_words {w : ℕ} {B : Word w} {mem : Memory w}
    (stored : IndexedStarts.Stored B (thickWidths P order width b) (abWidths P number width b) mem)
    (a : P.ThickFiber b) :
    let f := frame P number order m B a
    let s := P.demandSlice number order width b a m
    (mem (f+2)).val = s.length ∧
      (0 < s.length → (mem f).val = s.sourceOffset ∧ (mem (f+1)).val = s.targetOffset) := by
  intro f s
  let i := (order b a).val * pieceCount d c + (number b m).val
  have ho : (thickWidths P order width b).length = 2 ^ c * d / 4 := List.length_ofFn
  have hn : (abWidths P number width b).length = pieceCount d c := List.length_ofFn
  have hi : i < (thickWidths P order width b).length * (abWidths P number width b).length := by
    rw [ho,hn]
    calc
      _ < (order b a).val * pieceCount d c + pieceCount d c :=
        Nat.add_lt_add_left (number b m).isLt _
      _ = ((order b a).val + 1) * pieceCount d c := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (order b a).isLt
  have hs := ab_sliceAt P number order width b a m
  have len := stored.lengths i hi
  rw [ho,hn,hs] at len
  refine ⟨len, fun hp ↦ ?_⟩
  have off := stored.offsets i hi (hs ▸ hp)
  rw [ho, hn, hs] at off
  exact off

theorem source_bound (a : P.ThickFiber b) :
    let s := P.demandSlice number order width b a m
    ∀ k : Fin s.length, s.sourceOffset + k.val < width a.1.1 := by
  intro s k
  have hk := k.isLt
  dsimp [s,demandSlice,copySlice] at hk ⊢
  omega

theorem target_bound (a : P.ThickFiber b) :
    let s := P.demandSlice number order width b a m
    0 < s.length → s.targetOffset + s.length ≤ P.abWidth number width m.val := by
  intro s h
  dsimp [s,demandSlice,copySlice] at h ⊢
  omega

/-- Bits copied by a single actual AB frame at either packed endpoint. -/
def copyBits (data : (a : P.ThickFiber b) → Fin (width a.1.1) → Bool) (a : P.ThickFiber b) :
    List Bool :=
  let s := P.demandSlice number order width b a m
  List.ofFn fun k : Fin s.length ↦
    data a ⟨s.sourceOffset+k.val, source_bound P number order width m a k⟩

/-- Read the AB operand of the typed demand-bit bijection from a collection of
old half-wires. The field data can be different at the two packed endpoints. -/
def operand (hc : 2 ≤ c) (hd : 0 < d) (data : (a : P.ThickFiber b) → Fin (width a.1.1) → Bool)
    (j : Fin (P.abWidth number width m.val)) : Bool :=
  let a := P.demandBitEquiv hc hd number order width b ⟨m, j⟩
  data a.1 a.2

/-- Each copied bit already has its eventual value in the assembled AB word. -/
theorem copyBits_operand (hc : 2 ≤ c) (hd : 0 < d)
    (data : (a : P.ThickFiber b) → Fin (width a.1.1) → Bool) (a : P.ThickFiber b) :
    let s := P.demandSlice number order width b a m
    ∀ k : Fin s.length, (copyBits P number order width m data a)[k.val]? =
      some (operand P number order width m hc hd data
        ⟨s.targetOffset+k.val, lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _)
          (target_bound P number order width m a (Nat.zero_lt_of_lt k.isLt))⟩) := by
  intro s k
  let src : Fin (width a.1.1) := ⟨s.sourceOffset+k.val, source_bound P number order width m a k⟩
  let dst : Fin (P.abWidth number width m.val) := ⟨s.targetOffset+k.val,
    lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) (target_bound P number order width m a
      (Nat.zero_lt_of_lt k.isLt))⟩
  have he := (P.demandBitEquiv_eq_iff_slice number order width b hc hd a m src dst).2
    ⟨k.val,k.isLt,rfl,rfl⟩
  change _ = some (let z := P.demandBitEquiv hc hd number order width b ⟨m,dst⟩; data z.1 z.2)
  rw [he]
  simp only [copyBits, List.getElem?_ofFn, src]
  split <;> simp_all [s]

/-- Private-memory effect of the source-major copies into one AB destination. -/
def fill {w : ℕ} (base : ℕ) (data : (a : P.ThickFiber b) → Fin (width a.1.1) → Bool)
    (as : List (P.ThickFiber b)) (mem : Word w → Word w) : Word w → Word w :=
  as.foldl (fun old a ↦ PrivateFields.storeBits
    (base + (P.demandSlice number order width b a m).targetOffset)
    (copyBits P number order width m data a) old) mem

theorem store_bit {w : ℕ} (dst : ℕ) (bits : List Bool) (mem : Word w → Word w)
    (k : ℕ) (bit : Bool) (get : bits[k]? = some bit) (fit : dst + bits.length ≤ 2 ^ w) :
    PrivateFields.storeBits dst bits mem ((dst+k : ℕ) : Word w) = PrivateFields.bitValue w bit := by
  have hk : k < bits.length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at get
    contradiction
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at get
  exact (PrivateFields.storeBits_read dst bits mem fit ⟨k,hk⟩).trans (congrArg _ get)

/-- A positive slice writes its own target coordinates and leaves every other
coordinate of the AB word unchanged. Zero-length frames have no memory effect. -/
theorem store_at_target {w : ℕ} (hc : 2 ≤ c) (hd : 0 < d) (base : ℕ)
    (fit : base + P.abWidth number width m.val ≤ 2 ^ w)
    (data : (a : P.ThickFiber b) → Fin (width a.1.1) → Bool) (a : P.ThickFiber b)
    (j : Fin (P.abWidth number width m.val)) (mem : Word w → Word w) :
    let s := P.demandSlice number order width b a m
    let f := (base+j.val : ℕ)
    PrivateFields.storeBits (base+s.targetOffset) (copyBits P number order width m data a) mem
      (f : Word w) = if s.targetOffset ≤ j.val ∧ j.val < s.targetOffset+s.length then
        PrivateFields.bitValue w (operand P number order width m hc hd data j) else mem f := by
  intro s f
  let bs := copyBits P number order width m data a
  have len : bs.length = s.length := List.length_ofFn
  by_cases hz : s.length = 0
  · have nil : bs = [] := List.length_eq_zero_iff.mp (len.trans hz)
    change PrivateFields.storeBits _ bs _ _ = _
    simp [nil, hz, PrivateFields.storeBits]
  have range := target_bound P number order width m a (Nat.pos_of_ne_zero hz)
  change s.targetOffset + s.length ≤ _ at range
  have cap : base+s.targetOffset+bs.length ≤ 2 ^ w := by omega
  by_cases h : s.targetOffset ≤ j.val ∧ j.val < s.targetOffset+s.length
  · rw [ite_eq_left h]
    let k : Fin s.length := ⟨j.val-s.targetOffset, by omega⟩
    have hval : s.targetOffset+k.val = j.val := Nat.add_sub_of_le h.1
    have he := copyBits_operand P number order width m hc hd data a k
    have hdj : (⟨s.targetOffset+k.val, by omega⟩ : Fin (P.abWidth number width m.val)) = j :=
      Fin.ext hval
    rw [hdj] at he
    change PrivateFields.storeBits _ bs _ _ = _
    rw [show f = (base+s.targetOffset)+k.val by dsimp [f]; omega]
    exact store_bit _ _ _ _ _ he cap
  · rw [ite_eq_right h]
    apply PrivateFields.storeBits_outside _ _ _ _ cap
    have hf : (f : Word w).val = f := Nat.mod_eq_of_lt (by dsimp [f]; omega)
    rw [hf]
    dsimp only [f]
    omega

/-- Visiting every thick arc in the bundle reconstructs the exact AB buffer.
The physical readout works for arbitrary prior destination memory. -/
theorem fill_operand {w : ℕ} (hc : 2 ≤ c) (hd : 0 < d) (base : ℕ)
    (fit : base + P.abWidth number width m.val ≤ 2 ^ w)
    (data : (a : P.ThickFiber b) → Fin (width a.1.1) → Bool)
    (as : List (P.ThickFiber b)) (mem : Word w → Word w) (j : Fin (P.abWidth number width m.val))
    (covered : (P.demandBitEquiv hc hd number order width b ⟨m, j⟩).1 ∈ as ∨
      mem ((base + j.val : ℕ) : Word w) =
        PrivateFields.bitValue w (operand P number order width m hc hd data j)) :
    fill P number order width m base data as mem ((base + j.val : ℕ) : Word w) =
      PrivateFields.bitValue w (operand P number order width m hc hd data j) := by
  induction as generalizing mem with
  | nil => exact covered.resolve_left (by simp)
  | cons a as ih =>
    apply ih
    have hs := store_at_target P number order width m hc hd base fit data a j mem
    dsimp only at hs
    by_cases inside : (P.demandSlice number order width b a m).targetOffset ≤ j.val ∧
        j.val < (P.demandSlice number order width b a m).targetOffset +
          (P.demandSlice number order width b a m).length
    · exact Or.inr (hs.trans (ite_eq_left inside))
    · rw [ite_eq_right inside] at hs
      refine covered.elim (fun ha ↦ Or.inl ?_) (fun val ↦ Or.inr (hs.trans val))
      rw [List.mem_cons] at ha
      apply ha.resolve_left
      intro he
      cases hraw : P.demandBitEquiv hc hd number order width b ⟨m, j⟩ with
      | mk src idx =>
        rw [hraw] at he
        change src = a at he
        subst a
        obtain ⟨k,hk,_,hj⟩ :=
          (P.demandBitEquiv_eq_iff_slice number order width b hc hd src m idx j).mp hraw
        exact inside ⟨by omega, by omega⟩

end PairSimulation.ShrinkAB

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkABNative
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native AB copies from the independent old half-wire buffers

The indexed-starts scan records intersections of thick wires with AB fields in
source-major order. A resident map visits one column of the resulting bank.
The slice loop reads its length and, for a positive intersection, both offsets.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkAB

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData CompressorRecords
open ShrinkSliceArrays SliceSchedule
open scoped Fin.CommRing

variable {V H Tag L : Type} {d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c) (number : P.BundleNumbering) (order : P.ThickNumbering)
variable (width : Arc V H Tag L d c → ℕ) {b : Site V Tag L × Fin d} (m : P.MotifFiber b)
variable {w p r k : ℕ}

omit [Fintype V] [Fintype H] [Fintype Tag] [Fintype L] [DecidableEq V] [DecidableEq Tag]
  [DecidableEq L] in
theorem frame_fit (B : Word w) (a : P.ThickFiber b)
    (space : B.val + IndexedStarts.capacity (2 ^ c * d / 4) (pieceCount d c) < 2 ^ w) :
    frame P number order m B a + 2 < 2 ^ w := by
  have h : (order b a).val * pieceCount d c + (number b m).val <
      (2 ^ c * d / 4) * pieceCount d c := calc
    _ < (order b a).val * pieceCount d c + pieceCount d c := Nat.add_lt_add_left (number b m).isLt _
    _ = ((order b a).val + 1) * pieceCount d c := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (order b a).isLt
  unfold frame
  unfold IndexedStarts.capacity at space
  omega

end PairSimulation.ShrinkAB

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkOldHalfAddresses
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stored old half-wires at the four shrink demand endpoints

At A and B each demand coordinate uses the old wire and bit selected by
the common bundle ordering. At C and D it uses the original unsplit wire.
The incoming pointer is at the actual target and its incoming slot. All
four reads allow arbitrary independent child half-wire assignments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments

open BurstRAM DFS
open scoped Fin.CommRing

/-- A child packet already present in scratch supplies each of its slot fields. -/
theorem Packet.read_field {a g w endAddr : ℕ} (X : Compression.State a g) (u : X.network.Site)
    (h : X.network.Half u) (A : Arena) (node : ℕ) (priv : Word w → Word w)
    (fit : (Packet.mk node (packed X u h)).Fits A w endAddr)
    (stored : (Packet.mk node (packed X u h)).Stored A
      (scratch endAddr priv))
    (dir : Bool) (j : Fin (2 ^ a)) (i : Fin (X.halfWidth u dir j)) :
    priv ((A.fieldAddress X u node dir j + i.val : ℕ) : Word w) =
      PrivateFields.bitValue w (fieldBits X u h dir j i) := by
  obtain ⟨pre, post, he, hpre⟩ := packed_member X u h dir j
  have hi : pre.length + i.val < (packed X u h).length := by rw [he]; simp; omega
  have hb := stored ⟨pre.length + i.val, hi⟩
  change rawScratch (scratch endAddr priv) ((A.base node + (pre.length + i.val) : ℕ) : Word w) =
    PrivateFields.bitValue w (packed X u h)[pre.length + i.val] at hb
  have le : endAddr ≤ A.base node := fit.1
  have cap : A.base node + (packed X u h).length ≤ 2 ^ w := fit.2.2
  have addr : (((A.base node + (pre.length + i.val) : ℕ) : Word w)).val =
      A.base node + (pre.length + i.val) := Nat.mod_eq_of_lt (by omega)
  rw [Arena.fieldAddress, ← hpre, Nat.add_assoc]
  have valid : endAddr ≤ (((A.base node + (pre.length + i.val) : ℕ) : Word w)).val := by
    rw [addr]; omega
  rw [rawScratch, dite_eq_left valid] at hb
  simpa [scratch, he, i.isLt] using hb

end PairSimulation.NodeArguments

namespace PairSimulation.ShrinkOldHalves

open Compression Compression.PackingData LocalHistory NodeArguments BurstRAM DFS
open scoped Fin.CommRing

variable {a g w endAddr : ℕ} (X : State a (packingLaneBits a g))
local notation "P" => X.packingData
local notation "old" => X.packingData.oldWireNetwork X.packingWidth
local notation "I" => X.packingInputIso

/-- Reindexing from the old numbered state to packed coordinates reads the
actual outgoing or incoming slot of that arc. -/
theorem slot_bits (e : (old).Edge) (dir : Bool) (z : X.network.Half ((I).site (position X e dir))) :
    List.ofFn (fieldBits X _ z dir (slot X e dir)) =
      List.ofFn (halfWord X e dir (X.packingHalfEquiv _ z)) := by
  cases dir with
  | false => rfl
  | true =>
    let t := X.slots.actualGraph.target
    let u := (I).site (position X e true)
    have hdst : u = (t ((I).edge e)).1 := (I).dst e
    have he : ((incomingOrder X u).entries (slot X e true)).val = (I).edge e := by
      change t.symm (u,(t ((I).edge e)).2) = (I).edge e
      rw [hdst]
      exact t.symm_apply_apply _
    exact incoming_congr X z he _ _

/-- Native memory at the numbered pointer contains the word used by the packed
kernel at this endpoint. -/
theorem read (A : Arena) (nodes : X.network.Site → ℕ) (priv : Word w → Word w)
    (e : (old).Edge) (dir : Bool) (z : X.network.Half ((I).site (position X e dir)))
    (fit : (Packet.mk (nodes ((I).site (position X e dir))) (packed X _ z)).Fits A w endAddr)
    (stored : (Packet.mk (nodes ((I).site (position X e dir))) (packed X _ z)).Stored A
      (scratch endAddr priv))
    (i : Fin (X.packingWidth e)) :
    priv ((address X A nodes e dir + i.val : ℕ) : Word w) =
      PrivateFields.bitValue w (halfWord X e dir (X.packingHalfEquiv _ z) i) := by
  let u := (I).site (position X e dir)
  let j := slot X e dir
  let f := fieldBits X u z dir j
  let h := halfWord X e dir (X.packingHalfEquiv _ z)
  have eqs : List.ofFn f = List.ofFn h := slot_bits X e dir z
  have widths : X.halfWidth u dir j = X.packingWidth e := by
    simpa only [List.length_ofFn] using congrArg List.length eqs
  have bit {p q : ℕ} {f : Fin p → Bool} {h : Fin q → Bool} (he : p = q)
      (hs : List.ofFn f = List.ofFn h) (i : Fin q) : f (Fin.cast he.symm i) = h i := by
    subst q
    exact congrFun (List.ofFn_injective hs) i
  exact (Packet.read_field X u z A _ priv fit stored dir j (Fin.cast widths.symm i)).trans
    (congrArg _ (bit widths eqs i))


variable (layout : Bool)
local notation "Site" => Compression.Site X.Base (BitWord (packingTagBits (2 ^ a))) (BitWord g)

variable {A : Arena} {nodes : X.network.Site → ℕ} {priv : Word w → Word w}

theorem read_placed {site : Site} {x : (P).PlacedHalf X.packingWidth layout site}
    (h : PlacedPackets X layout A nodes priv site x endAddr)
    (e : (old).Edge) (dir : Bool) (atSite : site = (P).placement layout (position X e dir))
    (i : Fin (X.packingWidth e)) :
    priv ((address X A nodes e dir + i.val : ℕ) : Word w) =
      PrivateFields.bitValue w (halfWord X e dir (x _ atSite) i) := by
  let u := position X e dir
  have data := h u atSite
  have r := read X A nodes priv e dir ((X.packingHalfEquiv u).symm (x u atSite)) data.1 data.2 i
  rw [Equiv.apply_symm_apply] at r
  exact r

theorem read_ab (m : (P).Motif) (dir : Bool)
    {x : (P).PlacedHalf X.packingWidth layout (abSite X m dir)}
    (h : PlacedPackets X layout A nodes priv _ x endAddr)
    (t : (P).ThickFiber ((P).bundle m)) (i : Fin (X.packingWidth t.1.1)) :
    priv ((address X A nodes t.1.1 dir + i.val : ℕ) : Word w) =
      PrivateFields.bitValue w (abData X layout m dir x t i) :=
  read_placed X layout h t.1.1 dir (abPlaced X layout m dir t) i

namespace Physical

open CompressorRecords CompressorRecords.PhaseRecipe BurstRAM.PrivateRAM
open CompressorRecords.PortRefresh.ArgumentAddress

variable (H : Header) (T : IncidenceDirectory w) (A : Arena)
variable (layer stride : ℕ) (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)

/-- The evaluated header supplies the designated arena start and stride, old layer start and
pitch, and the actual outgoing, incoming, and width column heads. -/
structure Header.Stored : Prop where
  arenaBase : H.arenaBase.eval pub state mem = CursorRAM.encode w A.start
  arenaStride : H.arenaStride.eval pub state mem = CursorRAM.encode w A.stride
  layerBase : H.layerBase.eval pub state mem = CursorRAM.encode w layer
  layerStride : H.layerStride.eval pub state mem = CursorRAM.encode w stride
  actualOut : H.actualOut.eval pub state mem = T.actualOut
  actualIn : H.actualIn.eval pub state mem = T.actualIn
  width : H.width.eval pub state mem = T.width

theorem port_eq (stored : H.Stored T A layer stride pub state mem) (cols : T.ActualColumns X mem)
    (e : (old).Edge) (arc : Expr)
    (ha : arc.eval pub state mem = IncidenceDirectory.actualPort X ((I).edge e)) (dir : Bool) :
    (H.port arc dir).eval pub state mem =
      IncidenceDirectory.actualPort X ((I).site (position X e dir), slot X e dir) := by
  cases dir with
  | false => exact ha
  | true =>
    change mem (H.actualOut.eval pub state mem + arc.eval pub state mem).val = _
    rw [stored.actualOut, ha]
    exact (cols.actualOut ((I).edge e)).trans
      (congrArg (IncidenceDirectory.actualPort X) (target_port X e).symm)

end Physical

end PairSimulation.ShrinkOldHalves

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCDFieldAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct pointers to the two unsplit CD operands

The motif's rank is relative to its bundle. Its classified row contains old
arc IDs in append order. A fixed-size rank comparison retrieves the matching
original ID. The thickness column at its source chooses which of the two
private child halves belongs to C and which belongs to D.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkCD

open Compression Compression.PackingData CompressorRecords CompressorRecords.PhaseRecipe
open BurstRAM BurstRAM.PrivateRAM BundleLists
open scoped Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkCD.instDecidableEqBase
variable (H : Header) (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)
variable {q : Fin 6 → Word w} {s : Fin 5 → Word w} {first dest : ℕ}
variable (m : X.packingData.Motif)
variable (arcFit : Fintype.card X.Base * 2 ^ (packingLaneBits a g) * 2 ^ a ≤ 2 ^ w)
variable (bucketFit : (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a +
  (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a ≤ 2 ^ w)
variable (pieceFit : pieceCount (2 ^ a) (Shrink.colors a) < 2 ^ w)
variable (twoFits : 2 < 2 ^ w)
variable (owners : H.owners.eval pub state mem = q 2)
variable (reg : RowRegions q) (nrows : (q 2).val =
  (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a +
  (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a)
variable (cap : pieceCount (2 ^ a) (Shrink.colors a) ≤ (q 4).val)

open _root_.OAI.Computability.VPVNP.CompressorRecords (row_fits)


namespace Published

variable (old motif arenaBase arenaStride destination : Expr)
local notation "hdr" => header a old motif arenaBase arenaStride destination
variable (start : ℕ) (T : IncidenceDirectory w)
local notation "plan" => ShrinkInput.plan X start
local notation "collect" => ShrinkRankSpace.Shape.collectBank plan w
local notation "placement" => ShrinkInput.placementBank X T start

attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkCD.instDecidableEqBase
/-- Resolve both calculated heads to the values that the shrinking scan
actually published into its bucket and preliminary placement operand banks. -/
theorem geometry
    (vertices : (load old 0).eval pub state mem = (Fintype.card X.Base : Word w))
    (degree : (load old 1).eval pub state mem = ((2 ^ a : ℕ) : Word w))
    (lanes : (load old 2).eval pub state mem = ((2 ^ (packingLaneBits a g) : ℕ) : Word w))
    (owner : (load old 44).eval pub state mem = ((plan).owner : Word w))
    (ids : (load old 46).eval pub state mem = ((plan).ids : Word w)) :
    (hdr).owners.eval pub state mem = (collect) 2 ∧
      (hdr).thickness.eval pub state mem = (placement) 11 := by
  constructor
  · change (load old 46).eval pub state mem - ((load old 44).eval pub state mem +
      2 * ((load old 0).eval pub state mem * (load old 2).eval pub state mem *
        (load old 1).eval pub state mem)) = _
    rw [ids, owner, vertices, degree, lanes]
    change (((plan).owner + 2 * (plan).A + 2 * (plan).B : ℕ) : Word w) -
      ((plan).owner + 2 * ((Fintype.card X.Base : Word w) * ↑(2 ^ packingLaneBits a g : ℕ) *
        ↑(2 ^ a : ℕ))) = ↑(2 * (plan).B : ℕ)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ShrinkRankSpace.Shape.A,
      ShrinkRankSpace.slots, ShrinkInput.plan, ShrinkRankArena.shape]
    ring
  · change (load old 44).eval pub state mem - 3 *
      ((load old 0).eval pub state mem * (load old 2).eval pub state mem) = _
    rw [owner, vertices, lanes]
    change ((ShrinkInput.placementBase X start + 4 *
      (Fintype.card X.Base * 2 ^ (packingLaneBits a g)) : ℕ) : Word w) - 3 *
      ((Fintype.card X.Base : Word w) * ↑(2 ^ packingLaneBits a g : ℕ)) =
      ↑(ShrinkInput.placementBase X start + 1 * (Fintype.card X.Base *
        2 ^ packingLaneBits a g) : ℕ)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring

end Published

end PairSimulation.ShrinkCD

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCallFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The descriptor words of a resident six-party map

The selected term supplies its copy count and the eight payload widths.
The dense two-column demand array supplies AB and CD. Each absorbed role
reads its single shared private slot. The surviving roles read the buffers
assembled from subdivision frames. The CD endpoints read the stored old
half-wire directly, and AB reads its assembled bundle slice.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkCallFields

open BurstRAM BurstRAM.PrivateRAM CompressorRecords CompressorRecords.PhaseRecipe
open Compression Compression.PackingData Compression.ShrinkMotif
open MotifGrid MotifBlocks MotifConversion
open scoped Fin.CommRing

variable {w a g : ℕ} (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)
variable (X : State a (packingLaneBits a g))
variable {k : Type*} [_root_.Field k] {factor : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply
    (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable (selection : X.ShrinkSelection F) (m : X.packingData.Motif)
local notation "MIdx" => Fin.val (ShrinkMotifOrder.stateNumber X m)
local notation "BW" => X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth m
local notation "ev" => Expr.eval pub state mem

/-- Readback equations identifying the live register expressions and published header cells
with the selected motif, layout, term row and scratch allocation. -/
structure Stored (I : Inputs) (s : Scratch) (term dense : Word w) (step : ℕ)
    (layout : Bool) (cd : Bool → ℕ) : Prop where
  ordinal : ev I.ordinal = (MIdx : Word w)
  hidden : ev I.hidden = (s.hidden : Word w)
  stride : ev I.stride = (s.stride : Word w)
  motifs : ev I.motifs = (s.motifs : Word w)
  hist : ev I.hist = (s.hist : Word w)
  termBase : ev (I.loadHead 36) = term
  termStride : ev (I.loadHead 37) = (step : Word w)
  layout : ev I.layout = (layout.toNat : Word w)
  denseBase : ev (I.loadHead 47) = dense
  cd : ∀ dir, ev (I.cd dir) = (cd dir : Word w)

open scoped Classical in
/-- The descriptor word at each argument slot for a given motif and party, using the selected
payload widths and fixed block repetition count. -/
noncomputable def values (s : Scratch) (j : Fin 6) (layout : Bool) (cd : Bool → ℕ) : Arg → Word w
  | .base f => s.fieldBase MIdx j layout cd f
  | .demand e => BW e
  | .payload e => (selection m).val e
  | .copies => repetitions F BW
  | .directory => s.directory
  | .source => s.source
  | .target => s.target (repetitions F BW)
  | .hist => s.hist

variable {pub state mem X F selection m}
variable (I : Inputs) (s : Scratch) (term dense : Word w) (step : ℕ) (layout : Bool) (cd : Bool → ℕ)
variable (h : Stored pub state mem X m I s term dense step layout cd)

include h in
theorem staging_eval : ev I.staging = (s.staging : Word w) := by
  simp only [Inputs.staging, Scratch.staging, Expr.add, Expr.mul, Expr.eval, BinaryOp.eval,
    h.hidden, h.motifs, h.stride, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

include h in
theorem base_eval (j : Fin 6) (f : Endpoint) :
    ev (I.base j f) = (s.fieldBase MIdx j layout cd f : Word w) := by
  have stage := staging_eval I s term dense step layout cd h
  have shared (t : Fin 4) : ev (I.shared t) = (s.shared MIdx t : Word w) := by
    simp only [Inputs.shared, Scratch.shared, Expr.add, Expr.mul, Expr.eval, BinaryOp.eval,
      h.ordinal, h.hidden, h.stride, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have surv (dir : Bool) (t : Fin 4) : ev (I.surviving dir t) = (s.surviving dir t : Word w) := by
    change ev I.staging + ((1 + dir.toNat * 4 + t.val : ℕ) : Word w) * ev I.stride = _
    rw [stage, h.stride, ← Nat.cast_mul, ← Nat.cast_add]
    rfl
  rcases f with ⟨dir, e⟩ | ⟨dir, side, t⟩
  · by_cases party : j = demandParty dir e
    · cases e <;> simp [Inputs.base, Scratch.fieldBase, party, stage, h.cd]
    · simp [Inputs.base, Scratch.fieldBase, party, Expr.eval]
  · by_cases party : j = supplyParty dir (side, t)
    · cases side <;> cases layout <;> simp [Inputs.base, Scratch.fieldBase, party, Inputs.select,
        Expr.add, Expr.sub, Expr.mul, Expr.eval, BinaryOp.eval, h.layout, shared, surv]
    · simp [Inputs.base, Scratch.fieldBase, party, Expr.eval]

end PairSimulation.ShrinkCallFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCallHeader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the selected shrink map header

The physical level contains a term head, a ten-word row stride, the selected
layout and the dense AB/CD pair head. The number of private hidden slots
comes from the actual base and residual lane counts of this level. Reading
the classified CD row and its source-thickness flag supplies the direct
pointers at C and D, including when the independent half-words disagree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkCallHeader

open Compression Compression.PackingData Compression.ShrinkMotif CompressorRecords
open BurstRAM BurstRAM.PrivateRAM CompressorRecords.PhaseRecipe
open MotifGrid MotifBlocks MotifConversion
open scoped Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))
variable {k : Type*} [_root_.Field k] {factor : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable (sel : X.ShrinkSelection F) (m : X.packingData.Motif)
local notation "d" => 2 ^ a
local notation "c" => Shrink.colors a
local notation "Q" => pieceCount d c
local notation "arcCount" => Fintype.card X.Base * 2 ^ (packingLaneBits a g) * d
local notation "bundleCount" => (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * d

/-- Classical equality on old base vertices for interpreting the selected motif's native field
and bundle pointers. -/
noncomputable local instance instDecidableEqBase_r8cd4fe_1 : DecidableEq X.Base := Classical.decEq _
variable (pub : Fin 5 → Word w)
  (state level : Word w)
  (mem : Memory w)

variable (A : NodeArguments.Arena) (T : IncidenceDirectory w) (origin older stride bankBase : ℕ)
variable (hidden slotStride hist : ℕ)
local notation "plan" => ShrinkInput.plan X origin
local notation "q" => ShrinkRankSpace.Shape.collectBank plan w
local notation "pre" => ShrinkInput.placementBank X T origin

variable (levelData : Level X F sel level mem T origin older stride bankBase)
variable (old : OldTables X mem T origin)

/-- Representability of the ranker's old ID and bucket arrays follows from
the allocated end of the ranking stage. -/
structure Geometry : Prop where
  arcFit : arcCount ≤ 2 ^ w
  bucketFit : bundleCount + bundleCount ≤ 2 ^ w
  piecesFit : Q < 2 ^ w
  degreeFit : d < 2 ^ w
  regions : RowRegions q
  nrows : (q 2).val = bundleCount + bundleCount
  cap : Q ≤ (q 4).val

include T in
theorem geometry (space : (plan).stop < 2 ^ w) : Geometry (w := w) X origin := by
  have ⟨arcFits, bucketsFit, piecesFit, degreeFits, _⟩ := (plan).scalarFits Fintype.card_pos space
  have bounded := (plan).values T pre Fintype.card_pos space
  have rowRegions : RowRegions q := by
    have own : (q 1).val = (plan).owner := bounded.owner
    constructor
    · rw [own, bounded.count, bounded.counts]
      change (plan).origin + (plan).A ≤ (plan).origin + 2 * (plan).A
      omega
    · rw [bounded.counts, bounded.buckets, bounded.ids]
      exact le_rfl
    · rw [bounded.ids, bounded.buckets, bounded.stride]
      change (plan).gathered ≤ 2 ^ w
      exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) space.le)
  have bucketFits : bundleCount + bundleCount ≤ 2 ^ w := by
    change 2 * bundleCount < _ at bucketsFit
    omega
  have nr : (q 2).val = bundleCount + bundleCount := by
    change (2 * bundleCount) % (2 ^ w) = bundleCount + bundleCount
    rw [Nat.mod_eq_of_lt (show 2 * bundleCount < 2 ^ w from bucketsFit), two_mul]
  exact ⟨arcFits.le, bucketFits, piecesFit, degreeFits, rowRegions, nr, bounded.stride.ge⟩

end PairSimulation.ShrinkCallHeader

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkOldTableTransfer
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retaining the old tables used by shrink map calls

An old level supplies three incidence columns, four preliminary placement
columns and the classifier's lists and ranks. Agreement on these allocated
regions transports all typed readbacks into the online scheduler's memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkCallHeader

open Compression Compression.PackingData CompressorRecords BurstRAM BundleLists
open ShrinkRankSpace
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)

variable {a g w : ℕ} {X : State a (packingLaneBits a g)}
variable {mem out : Memory w} {origin : ℕ} {T : IncidenceDirectory w}
variable {D : ℕ → Prop}

local notation "Z" => ShrinkInput.plan X origin
local notation "q" => Shape.collectBank (ShrinkInput.plan X origin) w
local notation "pre" => ShrinkInput.placementBank X T origin
local notation "arcs" => BundleKeys.oldArcOrder (a := a) (g := g) X.baseIndex
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "place" => wordOwner (w := w) X.packingData arcs sites
local notation "A" => IncidenceDirectory.slotCount X
local notation "S" => Fintype.card X.Base * 2 ^ packingLaneBits a g

attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkCallHeader.instDecidableEqBase_1_p1
theorem row_capacity (geo : Geometry (w := w) X origin) (u : Word w) (hu : u < q 2) :
    (preimagePrefix place u A).length ≤ (q 4).val := by
  let j : Fin ((Z).B + (Z).B) := ⟨u.val, geo.nrows ▸ hu⟩
  obtain ⟨b, eqn⟩ := (bucketIndex sites (d := 2 ^ a)).surjective j
  have eu : Fin.ofNat (2 ^ w) (bucketIndex sites b).val = u := by
    rw [eqn]
    exact Fin.ext (Nat.mod_eq_of_lt u.isLt)
  rw [← eu]
  change (arcList X.packingData arcs sites b).length ≤ _
  rw [arcList_length X.packingData arcs sites (State.two_le_packingColors a)
    geo.arcFit geo.bucketFit]
  cases b with
  | inl b => exact (Nat.div_le_div_right (by omega :
      2 ^ (Shrink.colors a) * 2 ^ a ≤ 3 * (2 ^ (Shrink.colors a) * 2 ^ a))).trans geo.cap
  | inr b => exact geo.cap

/-- Carry the old level's typed port, rank, list and placement tables to any
memory which agrees on their physical regions. -/
theorem OldTables.transfer (h : OldTables X mem T origin)
    (room : (Z).stop < 2 ^ w)
    (oldFit : ∀ c : Fin 3, (T.column (c.natAdd 3)).val + A ≤ 2 ^ w)
    (agree : SourceTransport.Agree D mem out)
    (columns : ∀ (c : Fin 3) z, (T.column (c.natAdd 3)).val ≤ z →
      z < (T.column (c.natAdd 3)).val + A → D z)
    (classify : ∀ z, (Z).owner ≤ z → z < (Z).stop → D z)
    (preliminary : ∀ z, ShrinkInput.placementBase X origin ≤ z →
      z < ShrinkInput.rankBase X origin → D z) :
    OldTables X out T origin := by
  have geo := geometry X T origin room
  have v := (Z).values T pre Fintype.card_pos room
  have own : (q 1).val = (Z).owner := v.owner
  have ownersCounts := geo.regions.ownersBeforeCounts
  have countsRows := geo.regions.countsBeforeRows
  have rowTop : (q 5).val + (q 2).val * (q 4).val = (Z).gathered := by
    rw [v.ids, v.buckets, v.stride]
    rfl
  have gatheredRank : (Z).gathered ≤ (Z).ranks := Nat.le_add_right ..
  have rankStop : (Z).ranks + A = (Z).stop := rfl
  have ownerCells (i : Word w) (hi : i.val < A) :
      out (q 1 + i).val = mem (q 1 + i).val := by
    have size : (q 0).val = A := v.count
    refine column_agree (length := A) (by omega) hi agree ?_
    intro z lo lt
    exact classify z (own ▸ lo) (by omega)
  have column (c : Fin 3) (i : Word w) (hi : i.val < A) :
      out (T.column (c.natAdd 3) + i).val = mem (T.column (c.natAdd 3) + i).val :=
    column_agree (oldFit c) hi agree (columns c)
  constructor
  · constructor
    · intro i hi
      exact (ownerCells i ((show i.val < (q 0).val from hi).trans_eq v.count)).trans
        (h.preimages.owners i hi)
    · intro u hu
      obtain ⟨count, entries⟩ := h.preimages.rows u hu
      constructor
      · rw [(agree _ _).symm]
        · exact count
        · rw [countAt_val geo.regions hu]
          have index : u.val < (q 2).val := hu
          apply classify <;> omega
      · intro i
        rw [(agree _ _).symm]
        · exact entries i
        · rw [rowAt_val geo.regions hu]
          have hi := i.isLt.trans_le (row_capacity geo u hu)
          have next := Nat.mul_le_mul_right (q 4).val (show u.val + 1 ≤ (q 2).val from hu)
          rw [Nat.succ_mul] at next
          apply classify <;> omega
  · have index (e : BundleKeys.OldArc X.Base a g) :
        (BundleWidthScatter.arcWord (w := w) arcs e).val < A :=
      (Nat.mod_le ..).trans_lt (arcs e).isLt
    constructor
    · intro e
      exact (ownerCells _ (index e)).trans (h.ranked.owners e)
    · intro e
      apply Eq.trans _ (h.ranked.ranks e)
      refine column_agree (base := Fin.ofNat (2 ^ w) (Z).ranks) (length := A)
        (by rw [v.ranks, rankStop]; exact room.le) (index e) agree ?_
      intro z lo hi
      rw [v.ranks] at lo hi
      exact classify z (by omega) (rankStop ▸ hi)
    · intro e
      exact (congrArg Fin.val (column 2 _ (index e))).trans (h.ranked.widths e)
  · constructor
    · intro e
      exact (column 0 _ (IncidenceDirectory.actualPort_lt X e)).trans (h.incidence.actualOut e)
    · intro e
      exact (column 1 _ (IncidenceDirectory.actualPort_lt X e)).trans (h.incidence.actualIn e)
    · intro e
      exact (column 2 _ (IncidenceDirectory.actualPort_lt X e)).trans (h.incidence.width e)
  · constructor
    intro x P i
    have hi : i.val < S := by
      change (Shrink.oldNumber X.baseIndex x) % (2 ^ w) < _
      rw [← Shrink.oldIndex_val]
      exact (Nat.mod_le ..).trans_lt (Fin.isLt _)
    have rankRoom : ShrinkInput.rankBase X origin < 2 ^ w :=
      (ShrinkInput.range_bounds X origin).2.2.1.trans_lt room
    have keep (c : Fin 4) : out (ShrinkRAM.outAddr pre c i) = mem (ShrinkRAM.outAddr pre c i) := by
      have start : (pre (c.natAdd 10)).val = ShrinkInput.placementBase X origin + c.val * S :=
        ShrinkPlacement.starts X T _ _ _ false rankRoom c
      have stop : (pre (c.natAdd 10)).val + S ≤ ShrinkInput.rankBase X origin := by
        rw [start]
        change _ ≤ ShrinkInput.placementBase X origin + 4 * S
        have hc := Nat.mul_le_mul_right S c.isLt
        rw [Nat.succ_mul] at hc
        omega
      apply column_agree (length := S) (stop.trans rankRoom.le) hi agree
      intro z lo lt
      apply preliminary z _ (lt.trans_le stop)
      rw [start] at lo
      omega
    rw [keep 0, keep 1, keep 2, keep 3]
    exact h.thickness.atSite x

end PairSimulation.ShrinkCallHeader

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentFinal
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resident directories in the memory after publication of all six heads -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentRun

open BurstRAM Compression ShrinkResidentLayout ShrinkHistoryRows ShrinkResidentsPlan
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (first level : ℕ) (side : Bool)

theorem fiber_bound (maps : Bool) (v) :
    (residents (ShrinkResidentDirectory.oldOrder X maps) (ShrinkResidentDirectory.place X maps side) v).length ≤ rowCapacity a maps := by
  let f := ShrinkResidentDirectory.place X maps side
  let e : {u // v=f u} ≃ {u // f u=v} := Equiv.subtypeEquivRight fun _ => eq_comm
  apply (Fintype.card_congr e).le.trans
  cases maps with
  | false => exact (hidden_count X side v).le
  | true => exact (map_count X side v).le

end CompressorRecords.ShrinkResidentRun

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Private fields for absorbed edges in a shrinking pass

Each absorbed edge receives one slot indexed by its dense motif and role
ordinal. The local history scans the restricted list of owners. The source
and target maps at that owner use the same private field.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkHiddenSlots

open BurstRAM CompressorRecords ShrinkHistoryRows Compression LocalHistory
open scoped Classical Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

/-- The identifier carried by a row of the hidden owner directory. -/
def id (e : X.packingData.Motif × Fin 4) : ℕ := ((hiddenOrder X).entries.symm e).val

theorem id_eq (m : X.packingData.Motif) (t : Fin 4) :
    id X (m,t) = (ShrinkMotifOrder.stateNumber X m).val * 4 + t.val := by
  change t.val + 4 * (ShrinkMotifOrder.stateNumber X m).val = _
  omega

set_option maxHeartbeats 1500000 in
/-- Each entry in the native local row contains its full dense identifier. -/
theorem directory_id (layout : Bool) (p : Fin 6 → Word w) (mem : Memory w)
    (dir : Directory (hiddenOrder X) (packedOrder X) (X.packingData.shrinkInternalOwner layout) p mem)
    (v : (X.Base × BitWord (Shrink.J a)) × BitWord g)
    (j : Fin (residents (hiddenOrder X) (X.packingData.shrinkInternalOwner layout) v).length) :
    let e := ((residents (hiddenOrder X) (X.packingData.shrinkInternalOwner layout) v).entries j).val
    mem ((p 5).val + ((packedOrder X).entries.symm v).val * (p 4).val + j.val) = (id X e : Word w) :=
  dir.idAt v j

open _root_.OAI.Computability.VPVNP.Compression.PackingData (readSupplyEnd)
open _root_.OAI.Computability.VPVNP.Compression.ShrinkMotif (layoutCases_absorbed)

end PairSimulation.ShrinkHiddenSlots

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingFrames
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Copying one resident surviving interval back into its supply operand

The descriptor bank contains one source field and one target per subdivision.
The reverse copy reads the subdivision at offset zero and deposits it at the
sum of the preceding subdivision widths in the unsplit operand.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingFrames

open BurstRAM BurstRAM.PrivateRAM Compression Compression.ShrinkPayload
open CompressorRecords CompressorRecords.SliceSchedule CompressorRecords.ShrinkSliceArrays
open scoped Fin.CommRing

variable {w p r k : ℕ}

/-- Physical location of the first of the frame's three public cells. -/
def head (row : ShrinkSliceSweep.Row w) (q : ℕ) (j : Fin q) :=
  frameHead row.bank.val 1 q + 3 * j.val

theorem head_fit {row : ShrinkSliceSweep.Row w} {q : ℕ} (j : Fin q)
    (space : Workspace row.total row.dst row.bank 1 q) : head row q j + 2 < 2 ^ w := by
  apply lt_trans _ space.fits
  simp only [head, stop, one_mul]
  have := j.isLt
  omega

end PairSimulation.ShrinkSurvivingFrames

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSliceInterval
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shrinking tables survive writes to the descriptor header

The AB and CD interval lookups use cells between the first slice table and
the ordered-slot workspace. The forward and inverse slot lookups use cells
in the workspace. The two transfers only need agreement on those ranges.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open BurstRAM Compression Compression.PackingData Compression.ShrinkMotif MotifBlocks MotifGrid
open ShrinkBlockInputs ShrinkSliceSweep SlotLevel ShrinkSlots
open scoped Classical Fin.CommRing

namespace ShrinkSlots.Build

variable {a b g w : ℕ} {δ : ℝ} {X : State a (packingLaneBits a g)}
variable {ready : Ready (2^a) (2*2^a+1) (2^b) δ} {side : Bool} {role slotStart : ℕ}

local notation "sh" => levelShape (b := b) X
local notation "h" => ShrinkOutput.heads sh role slotStart

/-- The sorted endpoint and inverse-field tables use addresses inside the
ordered-slot workspace. -/
theorem OrderedTables.transfer_interval {before post : Memory w} (sorted : OrderedTables X ready side h before)
    (frame : ∀ x, slotStart ≤ x → x < finish sh h → post x = before x) : OrderedTables X ready side h post := by
  let tags := bitWordFinEquiv (packingTagBits (2^a))
  let lanes := bitWordFinEquiv g
  let D := SlotSchedule.slotDirectory X.packingData (sh).subdivisions X.baseIndex tags lanes side (pad := pad sh)
  let degree := fun v ↦ (SlotSchedule.slotDirectory_degree X.packingData (sh).subdivisions X.baseIndex tags lanes
    (State.two_le_packingColors a) side v).trans (Nat.add_sub_of_le ready.degree_budget)
  have low : slotStart ≤ rowsHead sh h := by unfold rowsHead ShrinkOutput.heads; dsimp only; omega
  have rect : rowsHead sh h+owners sh*(sh).newDegree ≤ inverseHead sh h :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
  have extent : inverseHead sh h+fields sh = targetsHead sh h := rfl
  have high : targetsHead sh h ≤ finish sh h := by
    unfold finish widthHead inHead outHead inverseBaseHead stopAddress shiftsHead; omega
  constructor
  · intro e
    have hi : (SlotSchedule.sortedFields D (2^b) degree e).val < owners sh*(sh).newDegree :=
      (SlotSchedule.sortedFields D (2^b) degree e).isLt
    exact (frame (rowsHead sh h+(SlotSchedule.sortedFields D (2^b) degree e).val) (by omega) (by omega)).trans (sorted.bySlot e)
  · intro e
    have hi : (D.address e).val < fields sh := (D.address e).isLt
    exact (frame (inverseHead sh h+(D.address e).val) (by omega) (by omega)).trans (sorted.byField e)

end ShrinkSlots.Build
end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkResidentTermCapture
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selected demand pairs and term rows in the final shrinking memory

The paired gather writes one AB and one CD width per motif. The term worker
writes each admitted term at the same motif ordinal in a second table. The
selected geometry, resident directories and subsequent slice tables preserve
both sets of cells for the six local map calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermInputs

open BurstRAM Compression Compression.ShrinkMotif

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w a g : ℕ} (X : State a (packingLaneBits a g)) (start stride : ℕ)
variable {sel : SelectedScore.Selection B X} {before out : Memory w}

local notation "dense" => ShrinkInput.demandHead (w := w) X start
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "stop" => ShrinkInput.termEnd X start stride

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkTermInputs.captureBaseDecidable
/-- Exact exclusive ends of the paired gather and the term worker. -/
theorem capture_ends (room : stop < 2 ^ w) :
    (dense).val + 2 * motifCount X = (term).val ∧ (term).val + motifCount X * stride = stop := by
  let n := ShrinkTermSelection.bundles X * ShrinkTermSelection.ranks a
  change ShrinkInput.stop X start + 2*n + n*stride < 2 ^ w at room
  rw [ShrinkTermSelection.motifCount_eq]
  change ShrinkInput.stop X start % (2 ^ w) + 2*n = (ShrinkInput.stop X start + 2*n) % (2^w) ∧
    (ShrinkInput.stop X start + 2*n) % (2^w) + n*stride = ShrinkInput.stop X start + 2*n + n*stride
  rw [Nat.mod_eq_of_lt (by omega : ShrinkInput.stop X start < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : ShrinkInput.stop X start + 2*n < 2 ^ w)]
  exact ⟨rfl, rfl⟩

/-- Transfer exactly the two cells per motif lying before the term table. -/
theorem pairs_transfer (room : stop < 2 ^ w) (pairs : statePairs X dense before)
    (keep : ∀ x, (dense).val ≤ x → x < (term).val → out x = before x) :
    statePairs X dense out := by
  have endPairs := (capture_ends X start stride room).1
  intro u
  let j := (ShrinkMotifOrder.stateNumber X u).val
  have hj : j < motifCount X := ((ShrinkMotifOrder.entries X).symm u).isLt
  change (out ((dense).val + 2*j)).val = _ ∧ (out ((dense).val + 2*j + 1)).val = _
  rw [keep _ (by omega) (by omega), keep _ (by omega) (by omega)]
  exact pairs u

/-- Reading the two demand cells and the ten selected term cells is stable
under later writes outside the actual dense-through-term interval. -/
theorem capture_transfer (room : stop < 2 ^ w) (wide : 10 ≤ stride)
    (pairs : statePairs X dense before)
    (fields : ∀ u, TermRecordScan.Fields B.shrink ShrinkSliceArrays.supplyRoles demandMass_pos
      (X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth u) (sel u).val
      (ShrinkTermSelection.rowBase X term stride u) before)
    (keep : ∀ x, (dense).val ≤ x → x < stop → out x = before x) :
    statePairs X dense out ∧ ∀ u, TermRecordScan.Fields B.shrink
      ShrinkSliceArrays.supplyRoles demandMass_pos
      (X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth u) (sel u).val
      (ShrinkTermSelection.rowBase X term stride u) out := by
  obtain ⟨endPairs, endTerms⟩ := capture_ends X start stride room
  refine ⟨pairs_transfer X start stride room pairs (fun x lo hi ↦ keep x lo (by omega)), ?_⟩
  intro u
  let row := ShrinkTermSelection.rowBase X term stride u
  let j := (ShrinkMotifOrder.stateNumber X u).val
  have hj : j < motifCount X := ((ShrinkMotifOrder.entries X).symm u).isLt
  have last := Nat.mul_le_mul_right stride hj
  rw [Nat.succ_mul] at last
  have addr : row.val = (term).val + j * stride := Nat.mod_eq_of_lt (by
    change (term).val + j * stride < 2 ^ w
    omega)
  have same (n : ℕ) (hn : n < 10) : out (row.val + n) = before (row.val + n) := by
    apply keep <;> rw [addr] <;> omega
  obtain ⟨grid, copies, payload⟩ := fields u
  change TermRecordScan.Fields _ _ _ _ _ row out
  refine ⟨?_, ?_, ?_⟩
  · rw [show out row.val = _ from by simpa only [Nat.add_zero] using same 0 (by decide)]
    exact grid
  · rw [same 1 (by decide)]
    exact copies
  · intro e
    have he : 2 + e.val < 10 := by have := e.isLt; omega
    rw [Nat.add_assoc, same _ he, ← Nat.add_assoc]
    exact payload e

end CompressorRecords.ShrinkTermInputs

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkResidentSources
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {B i X ready sel base positions blocks cur}
variable {before out : Memory w}

private noncomputable local instance instDecidableEqBase_r8cd4fe_2 : DecidableEq X.Base := Classical.decEq _
theorem table_range (L : Layout) (level : ℕ) (t : Fin L.shape.tables) :
    levelStart L level ≤ tableBase L level t ∧ tableBase L level t ≤ levelStart L (level + 1) :=
  ⟨((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..),
    (Nat.le_add_right ..).trans (tableEnd_le_nextLevel L level t)⟩

end PairSimulation.ShrinkResidentSources

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPrefixLevelScale
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem Within.current {P M : ℕ} {E : StateExecution R b l X} (h : Within P M E) :
    X.positions ≤ P ∧ X.maxWireWidth ≤ M := by
  cases E with
  | done => exact h
  | more => exact ⟨h.1, h.2.1⟩

end CompressorRecords.PrefixLevelScale

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkHistoryDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The completed shrinking scan as a level of the actual DFS history

The selected pass, its term, and both site orders come from the compressor
execution. Later native calls can retain this directory by preserving its
three physical regions. They may change other cells, including the scheduler
header below the raw tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open BurstRAM CompressorRecords NetworkKernel LocalHistory Compression

variable {A : Type*} [CommRing A] {N : Network} {t : Term A N} {w limit : ℕ}
variable {old : Order N.Site} {next : Order t.output.Site} {m m' : Memory w}

open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (f : B.Entry → A) (hf : B.IsSolution f)
variable (i : Fin S.steps) {g : ℕ} (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g))
variable (term stride selectors : Word w) (p₀ : Fin 14 → Word w) (s : SelectedScore.Selection B X)
variable (mem : Memory w) (p : SelectedStage.Passes w) (q : SelectedFinish.Passes w)

/-- Any selector bit string indexing this selected pass yields the same
DFS directory for its native placement rows. -/
noncomputable def shrinkLevel (selector : List Bool) : SelectedLevel B f hf :=
  ⟨_,_,_,_,X,B.shrinkPassAt f hf i rfl X,.shrink i rfl X,s,selector⟩

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WordExpression
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interpreting descriptor address expressions directly on bit tapes -/

namespace OAI.Computability.MultitapeWeakETH.WordExpression

open IntegerMultiplication Code Carry Staff Strip VPVNP RAMTape BurstRAM PrivateRAM
open StackInterpreter CompressorRecords PhaseRecipe
noncomputable section

theorem literal (n : ℕ) : Poly (fun bs : Bits.Word => Bits.short bs.length n) := by
  have w : Realizes (regime Bits.Word) List.length := by
    change Poly (fun bs : Bits.Word => tally bs.length)
    convert (Easy.ruler (Easy.identity (X:=Bits.Word))).poly using 1
    all_goals try with_reducible_and_instances rfl
    funext bs
    rw [← ruler_length bs,recover_tally]
    rfl
  exact (Figure.natural n).write w

end
end OAI.Computability.MultitapeWeakETH.WordExpression
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenWidth
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the width of a hidden shrinking field

A dense field identifier encodes a motif ordinal and one of four roles.
The reader looks up the motif's repetition count and the role's payload in
the layout opposite the surviving one. The resulting bit width is their
payload plus the selector bits for all repetitions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkHiddenWidth

open BurstRAM PrivateRAM CompressorRecords ShrinkSliceArrays NodeArguments.ChildScan
open scoped Fin.CommRing

variable {w p r k : ℕ}

variable {M : Machine w p r k} {pc : Fin 18 → Fin p} {reg : Fin 10 ↪ Fin r} {done : Fin p}

/-- Numeric readback of the native width register for an arbitrary fitted
row. Both the payload and the repetition factor are read from memory. -/
theorem value_eq (m : Memory w) (id selectors : Word w) (termBase stride ordinal : ℕ) (layout : Bool)
    (t : Fin 4) (width : ℕ) (hid : id.val = ordinal*4+t.val)
    (room : termBase+ordinal*stride+10 ≤ 2^w)
    (read : (m (termBase+ordinal*stride+2+((!layout).toNat*4+t.val))).val +
      (m (termBase+ordinal*stride+1)).val * selectors.val = width) (fit : width < 2^w) :
    (supplyValue (supplyData (coordinate (layout.toNat : Word w) id) selectors 0)
      (rowBase (termBase : Word w) (stride : Word w) id) m).val = width := by
  let base := termBase+ordinal*stride
  let index := (!layout).toNat*4+t.val
  have h4 : 4 < 2^w := by omega
  have hi : index < 8 := by
    have h := Bool.toNat_le (!layout)
    have ht := t.isLt
    dsimp only [index]
    omega
  rw [rowBase_eq _ _ _ _ _ hid h4, coordinate_eq _ _ _ _ hid h4]
  have hb : (base : Word w).val = base := Fin.val_cast_of_lt (by dsimp [base]; omega)
  have hc : (index : Word w).val = index := Fin.val_cast_of_lt (by omega)
  apply supplyValue_eq _ _ _ _ _ fit
  · change (base : Word w).val+2+(index : Word w).val < 2^w
    rw [hb, hc]
    dsimp [base]
    omega
  · change (m ((base : Word w).val+2+(index : Word w).val)).val +
      (m ((base : Word w).val+1)).val * selectors.val = _
    rwa [hb, hc]

end PairSimulation.ShrinkHiddenWidth

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkHiddenRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the ID and bit width of an absorbed shrinking field -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkHidden

open IntegerMultiplication Code Carry Staff Strip VPVNP BurstRAM BurstRAM.PrivateRAM CompressorRecords
open PairSimulation ShrinkHiddenGuess PhaseRecipe NativeGrid
open scoped Fin.CommRing
noncomputable section

theorem ordinalWord_poly : Poly ordinalWord := by
  let ρ := regime (Bits.Word × Tally)
  have w : Realizes ρ (fun q => q.1.length) := by
    change Poly (fun q : Bits.Word × Tally => tally q.1.length)
    convert (Easy.ruler (Easy.fst (X:=Bits.Word) (Y:=Tally))).poly using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    rw [← ruler_length q.1,recover_tally]
  have val : Realizes ρ (fun q => q.2.length) := by
    change Poly (fun q : Bits.Word × Tally => tally q.2.length)
    simpa only [recover_tally] using (Easy.snd (X:=Bits.Word) (Y:=Tally)).poly
  exact (Figure.of_spoken val).write w

end
end OAI.Computability.MultitapeWeakETH.ShrinkHidden
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenParser
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The private hidden rows consumed by the selected shrinking kernel

At each site the hidden rows occur in the order of the native directory.
Their concatenated bit fields are the entire branch string consumed by the
kernel. The subsequent resident matrix checks contribute no choice bits.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkHiddenSlots

open Compression Compression.ShrinkMotif CompressorRecords ShrinkHistoryRows LocalHistory NetworkKernel
open scoped Classical

variable {a g : ℕ} (X : State a (packingLaneBits a g))

/-- Dense identifiers and little-endian bit fields in the site's scan order. -/
def rows (layout : Bool) (widths : X.packingData.Motif → Bool × Fin 4 → ℕ)
    (v : (X.Base × BitWord (Shrink.J a)) × BitWord g)
    (h : Placed (X.packingData.shrinkInternalOwner layout) (internalLabel widths layout) v) :
    List (ℕ × List Bool) :=
  let o := residents (hiddenOrder X) (X.packingData.shrinkInternalOwner layout) v
  List.ofFn fun j =>
    let e := o.entries j
    (id X e.val, List.ofFn (RAMSerialization.wordBits _ (h e.val e.prop)))

open _root_.OAI.Computability.VPVNP.PairSimulation.NodeArguments (fiber_encode)

end PairSimulation.ShrinkHiddenSlots

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenTypedDecode
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Typed assignments for arbitrary hidden-field streams

Splitting a complete raw stream at the recorded widths gives exactly one
assignment to the absorbed edges resident at the site. The native decoder
produces those fields with the original IDs and the exact remaining suffix.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkHiddenSlots

open BurstRAM Compression Compression.ShrinkMotif CompressorRecords ShrinkHistoryRows
open LocalHistory NetworkKernel ShrinkHiddenGuess
open scoped Classical

variable {a g : ℕ} (X : State a (packingLaneBits a g)) (layout : Bool)
variable (widths : X.packingData.Motif → Bool × Fin 4 → ℕ)
variable (v : (X.Base × BitWord (Shrink.J a)) × BitWord g)
local notation "owner" => X.packingData.shrinkInternalOwner layout
local notation "Labels" => internalLabel widths layout

set_option maxHeartbeats 2500000 in
/-- The native decoder can start with any placeholders of the right widths.
Its output is precisely the rows of a typed local assignment. -/
theorem decode_rows (placeholder : Placed owner Labels v) (bs : List Bool)
    (enough : (stream (rows X layout widths v placeholder)).length ≤ bs.length) :
    ∃ h : Placed owner Labels v,
      decode (rows X layout widths v placeholder) bs =
        (rows X layout widths v h, bs.drop (stream (rows X layout widths v placeholder)).length) ∧
      bs = stream (rows X layout widths v h) ++ bs.drop (stream (rows X layout widths v placeholder)).length := by
  let o := residents (hiddenOrder X) owner v
  let width := fun e : {e // v = owner e} => widths e.val.1 (!layout,e.val.2)
  obtain ⟨z,decoded,part⟩ := decode_order o (fun e => id X e.val) width
    (fun e => placeholder e.val e.prop) bs enough
  exact ⟨fun e he => z ⟨e,he⟩, decoded, part⟩

end PairSimulation.ShrinkHiddenSlots

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkHiddenPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the typed absorbed edges from their private bit prefix -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkHidden

open IntegerMultiplication Code VPVNP Compression Compression.ShrinkMotif NetworkKernel
open CompressorRecords PairSimulation ShrinkHiddenGuess ShrinkHiddenSlots NativeGrid
open scoped Fin.CommRing
noncomputable section

/-- Keep IDs in a parallel list for the two incidences that share each hidden field. -/
def parse (q : Metadata × Bits.Word) : Parsed :=
  (q.1.map Prod.fst,ChildScan.splitPackets (q.1.map Prod.snd,q.2))

theorem parse_poly : Poly parse := by
  exact (Easy.fst.poly.compose (Poly.maps _ Easy.fst.poly)).pair
    (((Easy.fst.poly.compose (Poly.maps _ Easy.snd.poly)).pair Easy.snd.poly).compose ChildScan.splitPackets_poly)

end
end OAI.Computability.MultitapeWeakETH.ShrinkHidden
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The native absorbed-field loop on a shrinking history

The owner's external count and ID row enumerate its hidden fields in the
kernel reader's order. Each ID addresses the actual chosen motif term and
the private interval reserved for that field. The loop consumes the bits
of each hidden word in little-endian order.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkHiddenRows

open BurstRAM Compression Compression.PackingData Compression.ShrinkMotif
open CompressorRecords ShrinkHistoryRows ShrinkSliceSweep LocalHistory NetworkKernel
open MotifBlocks MotifGrid MotifConversion
open scoped Classical Fin.CommRing

variable {a l W n A : ℕ} (X : State a (packingLaneBits a l))

/-- Stage inputs read from the physical term allocation and preimage directory. -/
def args (T : Allocation W n A) (p : Fin 6 → Word W) (v : (X.Base × BitWord (Shrink.J a)) × BitWord l)
    (scratchBase slotStride : ℕ) : ShrinkHiddenGuess.Args W where
  termBase := (T.termBase : Word W)
  termStride := (T.termStride : Word W)
  layout := T.layout
  selectorBits := T.selectors
  scratchBase := scratchBase
  slotStride := slotStride
  countBase := (p 3).val
  owner := ((packedOrder X).entries.symm v).val
  rowBase := (p 5).val
  rowStride := (p 4).val

/-- The stored count is the number of complete word fields in this row. -/
theorem count (T : Allocation W n A) (p : Fin 6 → Word W) (m : Memory W)
    (dir : Directory (hiddenOrder X) (packedOrder X) (X.packingData.shrinkInternalOwner T.layout) p m)
    (widths : X.packingData.Motif → Bool × Fin 4 → ℕ) (v : (X.Base × BitWord (Shrink.J a)) × BitWord l)
    (h : Placed (X.packingData.shrinkInternalOwner T.layout) (internalLabel widths T.layout) v)
    (scratchBase slotStride : ℕ) :
    let g := args X T p v scratchBase slotStride
    (m (g.countBase+g.owner)).val = (ShrinkHiddenSlots.rows X T.layout widths v h).length := by
  simpa only [args, ShrinkHiddenSlots.rows, List.length_ofFn] using dir.count v

section Term

set_option maxHeartbeats 2000000

variable {K : Type*} [_root_.Field K] {factor : ℝ}
variable (F : FixedBlock K demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (sel : X.ShrinkSelection F)

/-- The physical row uses the supply widths of the chosen motif terms. -/
abbrev widths (motif : X.packingData.Motif) :=
  X.packingData.shrinkSupplyWidths X.shrinkNumber X.packingWidth F motif (sel motif)

/-- The shrinking slice-table allocation specialized to the state's dense motif count and
absolute old-arc count, including the selected term records used for width lookup. -/
abbrev TermAllocation :=
  Allocation W (((Fintype.card X.Base*(2^(Shrink.J a)*2^l))*2^a)*pieceCount (2^a) (Shrink.colors a))
    (Slots.oldBaseArcCount (Fintype.card X.Base) (2^(Shrink.J a)) (2^a) (Shrink.colors a)*2^l)

end Term

end PairSimulation.ShrinkHiddenRows

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenSeedBudget
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sizes of the selected shrinking hidden rows

The native guess stream concatenates one little-endian word for each absorbed
edge at its owner. Its length is the sum of the selected field widths there.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkHiddenRows

open Compression Compression.ShrinkMotif CompressorRecords ShrinkHistoryRows NetworkKernel
open MotifBlocks MotifGrid MotifConversion

variable {a g : ℕ} (X : State a (packingLaneBits a g)) (side : Bool)
  (ws : X.packingData.Motif → Bool × Fin 4 → ℕ)
  (v : (X.Base × BitWord (Shrink.J a)) × BitWord g)
  (h : Placed (X.packingData.shrinkInternalOwner side) (internalLabel ws side) v)

/-- The physical row contains exactly four absorbed roles per resident motif count. -/
theorem rows_length :
    (ShrinkHiddenSlots.rows X side ws v h).length = ShrinkResidentLayout.rowCapacity a false := by
  classical
  rw [ShrinkHiddenSlots.rows, List.length_ofFn]
  change Fintype.card {e : X.packingData.Motif × Fin 4 //
    v = X.packingData.shrinkInternalOwner side e} = _
  exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => eq_comm))).trans
    (hidden_count X side v)

end PairSimulation.ShrinkHiddenRows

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

/-- The site numeral used by the count and ID arrays. -/
abbrev siteIndex (site : Site X) := (ShrinkHistoryRows.packedOrder X).entries.symm site

/-- The compressor’s map directory specialized to the selected layout. -/
abbrev Directory (layout : Bool) (p : Fin 6 → Word w) (mem : Memory w) :=
  ShrinkHistoryRows.Directory (ShrinkHistoryRows.mapOrder X) (ShrinkHistoryRows.packedOrder X)
    (fun e => X.packingData.shrinkPartySite layout e.1 e.2) p mem

end PairSimulation.MapResidentRows

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SliceColumn
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Evaluating the recorded slice frames of one shrinking column -/

namespace OAI.Computability.MultitapeWeakETH.SliceLookup

open IntegerMultiplication Code VPVNP BurstRAM BurstRAM.PrivateRAM PairSimulation NativeGrid
open CompressorRecords PhaseRecipe ResidentColumn
open scoped Fin.CommRing
noncomputable section

variable {D : Type} [Codec D] (eval : Expr → D → Bits.Word) (ep : ∀ e, Poly (eval e))
  (read prior : D × Bits.Word → Bool)

include ep in
theorem overlay_poly (hr : Poly read) (hp : Poly prior) (s : Setup) : Poly (overlay eval read prior s) := by
  have h : Poly (hit eval s) :=
    ((Easy.fst.poly.compose (((ep (startExpr s)).pair (ep (targetExpr s))).pair (ep (frameWord s 2)))).pair
      Easy.snd.poly).compose locate_poly
  let has := h.compose (NearSquareRoot.PhaseTable.easyOption false (fun _ => true) (Easy.const true)).poly
  let ptr := h.compose (NearSquareRoot.PhaseTable.easyOption [] id Easy.identity).poly
  convert Poly.choose has ((Easy.fst.poly.pair ptr).compose hr) hp using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  unfold overlay
  cases hit eval s q <;> rfl

variable {w : ℕ}
  (ctx : D)
  (p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  (state : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  (m : Memory w)
variable (ev : ∀ e, eval e ctx = wordBits (e.eval p state m))

include ep in
theorem column_poly (hr : Poly read) (hp : Poly prior) {N : ℕ} (setups : Fin N → Setup) (indices : List (Fin N)) :
    Poly (column eval read prior setups indices) := by
  induction indices generalizing prior with
  | nil => exact hp
  | cons j js ih => exact ih _ (overlay_poly eval ep read prior hr hp (setups j))

end
end OAI.Computability.MultitapeWeakETH.SliceLookup
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkSiteArguments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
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

/-- External read context, keyed old packets, new packet and keyed hidden fields. -/
abbrev Buffers (D : Type) := ((D × NamedPackets.Bank) × Bits.Word) × NamedPackets.Bank

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ResidentResults
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Acceptance and labels of the ordered list of resident map results -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP Compression Compression.ShrinkMotif PairSimulation
open LocalHistory CompressorRecords ShrinkBlockInputs MapResidentRows MotifGrid MotifBlocks MotifConversion
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] Compression.PackingData.shrinkTermLayout
set_option allowUnsafeReducibility true in
attribute [local irreducible] Compression.ShrinkEnergy.chosenLayout ShrinkRole.MapWitness.names ShrinkRole.MapWitness.input

theorem checked_poly : Poly checked := by
  let isNone := (NearSquareRoot.PhaseTable.easyOption true (fun _ : List Tally => false) (Easy.const false)).poly
  have bad : Poly (fun xs : List (Option (List Tally)) => xs.any Option.isNone) := by
    apply CNFNetwork.SiteCheck.any_poly
    convert isNone using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    cases x <;> rfl
  have values : Poly (fun x : Option (List Tally) => x.getD []) := by
    convert (NearSquareRoot.PhaseTable.easyOption ([] : List Tally) id Easy.identity).poly using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    cases x <;> rfl
  exact Poly.choose bad (Code.Poly.const none) (((Poly.maps _ values).compose Easy.flatten.poly).compose Easy.some.poly)

theorem checked_pass (rows : List (Option (List Tally))) :
    (checked rows).isSome = true ↔ ∀ r ∈ rows, r.isSome = true := by
  cases bad : rows.any Option.isNone
  · simp only [checked,bad,Bool.cond_false,Option.isSome_some,true_iff]
    intro r hr
    have := List.any_eq_false.mp bad r hr
    cases r <;> simp_all
  · simp only [checked,bad,Bool.cond_true,Option.isSome_none,Bool.false_eq_true,false_iff]
    obtain ⟨r,hr,fail⟩ := List.any_eq_true.mp bad
    intro all
    have := all r hr
    cases r <;> contradiction

theorem all_rows {A L : Type} {n : ℕ} (order : Fin n ≃ A)
    (cell : A → Option (List L)) (encode : L → Tally) :
    (checked (List.ofFn fun j => (cell (order j)).map (List.map encode))).isSome = true ↔
      ∀ a, (cell a).isSome = true := by
  rw [checked_pass]
  constructor
  · intro all a
    obtain ⟨j,rfl⟩ := order.surjective a
    have mem : (cell (order j)).map (List.map encode) ∈ List.ofFn (fun i => (cell (order i)).map (List.map encode)) :=
      List.mem_ofFn.mpr ⟨j,rfl⟩
    exact Option.isSome_map.symm.trans (all _ mem)
  · intro all r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    exact Option.isSome_map.trans (all (order j))

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryVisit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A tape visitor for the three chronological witness roles -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code WitnessWalk CNFNetwork.SwitchFactor
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)

def atNode (kernel : Kernel) (q : NodeQuery × ChildResult) : Option Answer :=
  let jobs := childJobs (q.1.1.1.1.2,q.2.1.1,q.2.1.2.2)
  (kernel ((q.1.1.1,q.2.1.2,q.1.1.2),q.2.2)).bind fun a => some ((jobs,a.2),a.1)

end OAI.Computability.MultitapeWeakETH.NativeGrid
end


