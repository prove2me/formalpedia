-- Prove2me | Definitions.hex_a1.hex_c9.Def_OAIQ684E016
-- name    : OAIQ684E016
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:31:41.468816+00:00
-- url     : https://prove2.me/theorems/a1c945bc-481e-571e-a475-537ec745980d
-- title:
--   Definitions bundle OAIQ684E016 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 104 declarations of OpenAI's Lean: 63 definitions, 15 inductive types or structures and 26 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.CallProgram.acceptLog`, `OAI.Computability.MultitapeWeakETH.CallProgram.native`, `OAI.Computability.MultitapeWeakETH.CallProgram.prepareRow`, `OAI.Computability.MultitapeWeakETH.NativeGrid.Paths`, `OAI.Computability.MultitapeWeakETH.NativeGrid.admit`, `OAI.Computability.MultitapeWeakETH.NativeGrid.pathLogs`, `OAI.Computability.MultitapeWeakETH.NativeGrid.tagChildren`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.children`, `OAI.Computability.VPVNP.CompressorRecords.FlatRows.mapAction`, `OAI.Computability.VPVNP.CompressorRecords.PortRankRAM.exactEvents`, `OAI.Computability.VPVNP.CompressorRecords.PortRefresh.AllSlots.columnNumber`, `OAI.Computability.VPVNP.CompressorRecords.SelectedArena.Fits`, `OAI.Computability.VPVNP.CompressorRecords.SelectedArena.OldInputs`, `OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Past.transport`, `OAI.Computability.VPVNP.CompressorRecords.SelectedScore.score`, `OAI.Computability.VPVNP.CompressorRecords.SelectedScore.widthAt`, `OAI.Computability.VPVNP.CompressorRecords.SelectedTailPackets.Source`, `OAI.Computability.VPVNP.CompressorRecords.SelectedTailPackets.selectedCalls`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch.Prefix`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch.Prefix.beforeTerm`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch.Prefix.reports`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch.PrefixFits`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePackets.earlier`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePackets.entries`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePackets.localIndex`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePlan.AbsoluteRun`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePlan.Scheduled.Certified`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePlan.Scheduled.Source`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePlan.Scheduled.Stage.bank`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePlan.Scheduled.preparationReports`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkCurrentBranch.beforeLevel`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkCurrentBranch.defaultTerm`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkCurrentBranch.origin`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkCurrentBranch.selectorWord`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkDemandGather.Gathered`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkDemandGather.SiteCost`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkForward.first`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkGreedyHeaderValues.Header`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.Retained`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.Run` and 38 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_ChainClock`, `MultitapeWeakETH_ChainExecution`, `MultitapeWeakETH_HistoryChildBank`, `MultitapeWeakETH_Replay`, `MultitapeWeakETH_ReplayProgram`, `MultitapeWeakETH_SparseNode`, `VPVNP_CompressorBundleRankFootprint`, `VPVNP_CompressorFlatRowWorker`, `VPVNP_CompressorRecordRefreshAllSlots`, `VPVNP_CompressorRecordsSelectedArena`, `VPVNP_CompressorRecordsSelectedScore`, `VPVNP_CompressorRecordsShrinkBranch`, `VPVNP_CompressorRecordsShrinkFrame`, `VPVNP_CompressorRecordsShrinkInput`, `VPVNP_CompressorRecordsShrinkPreimages`, `VPVNP_CompressorRecordsShrinkRankArena`, `VPVNP_CompressorRecordsShrinkRankSpace`, `VPVNP_CompressorRecordsShrinkWidthArena`, `VPVNP_CompressorResidentGeometry`, `VPVNP_CompressorResidentPacketGroup`, `VPVNP_CompressorSelectedDirectoryHistory`, `VPVNP_CompressorShrinkBundleAbsolute`, `VPVNP_CompressorShrinkBundleCertificates`, `VPVNP_CompressorShrinkBundleFrame`, `VPVNP_CompressorShrinkBundlePackets`, `VPVNP_CompressorShrinkBundleWalk`, `VPVNP_CompressorShrinkCurrentBranch`, `VPVNP_CompressorShrinkCurrentResident`, `VPVNP_CompressorShrinkDemandGather`, `VPVNP_CompressorShrinkDemandGatherCall`, `VPVNP_CompressorShrinkForward`, `VPVNP_CompressorShrinkGreedyHeaderValues`, `VPVNP_CompressorShrinkPrefixCharge`, `VPVNP_CompressorShrinkResidentRun`, `VPVNP_CompressorShrinkScheduledCharges`, `VPVNP_CompressorShrinkScheduledRun`, `VPVNP_CompressorShrinkScheduledTail`, `VPVNP_CompressorShrinkSelectedGroup`, `VPVNP_CompressorShrinkSelectedTailPackets`, `VPVNP_CompressorShrinkSlotPackets`, `VPVNP_CompressorShrinkSlotScheduledRuns`, `VPVNP_CompressorShrinkSlotWindow`, `VPVNP_CompressorShrinkSurvivingPackets`, `VPVNP_CompressorShrinkTermInputs`, `VPVNP_CompressorShrinkTermOnline`, `VPVNP_CompressorShrinkTermPackets`, `VPVNP_CompressorShrinkTermPhases`, `VPVNP_CompressorSlotOwnerAgreement`, `VPVNP_CompressorSlotOwnerDecode`, `VPVNP_PairRefreshDiagonalArguments`, `VPVNP_PairSimulationSelectorRow`, `VPVNP_PairTraversalRows`.
--
--   **Imports.** It imports the bundles `OAIQ684E009`, `OAIQ684E010`, `OAIQ684E011` and `OAIQ684E012` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E020` and `OAIQ684E037`; the statements `OAI.Computability.VPVNP.CompressorRecords.ChosenGeometry.build`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkCurrentBranch.header_eq`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.Run.classify_access`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.Run.placement_access`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.Run.preparation_footprints`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.build`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkRankArena.build`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.physical_group` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPackets.checked_source`; the proofs of `OAI.Computability.MultitapeWeakETH.NativeGrid.shared_program`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.split_program`, `OAI.Computability.VPVNP.CompressorRecords.BlockSlices.ab_run`, `OAI.Computability.VPVNP.CompressorRecords.DetailedResident.transfer`, `OAI.Computability.VPVNP.CompressorRecords.RefreshEmit.build`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledRates.scheduledABCounts`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.Output.rate`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.Output.tapes`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe.guarded_walk`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe.walk_unique`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkCurrentBranch.header_eq`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.Run.classify_access`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.Run.placement_access`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.Run.preparation_footprints`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.build`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkRankArena.build` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPackets.checked_source`.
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
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Induction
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
import Definitions.hex_61.hex_fe.Def_OAIQ684E009
import Definitions.hex_bb.hex_ed.Def_OAIQ684E010
import Definitions.hex_12.hex_2a.Def_OAIQ684E011
import Definitions.hex_81.hex_88.Def_OAIQ684E012

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

namespace ShrinkRAM

variable {V : Type} {g n : ℕ} {G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))}
variable {order : V ≃ Fin n} {p : Fin 14 → Word w} {layout : Bool} {m m' : Memory w}

theorem PlacementColumns.retain (old : PlacementColumns G order p layout m) {limit : ℕ}
    (before : ∀ t : Fin 4, (p (t.natAdd 10)).val+PositionCount n a g ≤ limit)
    (frame : ∀ addr < limit, m' addr = m addr) : PlacementColumns G order p layout m' := by
  constructor
  intro x P i
  have hsite : i.val < PositionCount n a g := by
    change (Shrink.oldNumber order x) % (2^w) < _
    rw [← Shrink.oldIndex_val]; exact (Nat.mod_le ..).trans_lt (Fin.isLt _)
  have keep (t : Fin 4) : m' (outAddr p t i) = m (outAddr p t i) := by
    apply frame
    rw [outAddr,Fin.val_add]
    exact ((Nat.mod_le ..).trans_lt (Nat.add_lt_add_left hsite _)).trans_le (before t)
  rw [keep 0,keep 1,keep 2,keep 3]; exact old.atSite x

end ShrinkRAM

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerDecode
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numeric decoding of shrinking endpoint owners

The old CD arc, role-edge type, subdivision and absolute lane are recovered
by quotient and remainder before any endpoint lookup. This identifies which
entries of the two rectangular owner tables are real and which are holes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Slots

open Compression Compression.PackingData Compression.SurvivingSlots

variable {V H Tag L : Type*} {d c N J nL pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

def digitId (x : GenuineDigits N J nL d c subdiv) : Option (Id P.Motif subdiv) :=
  let a := digitArc P subdiv vertices tags lanes x
  if hj : x.1.2.val < subdiv x.1.1.1 then
    if hm : isCD P a then some ⟨x.1.1.1, ⟨a,hm⟩, ⟨x.1.2.val,hj⟩⟩ else none
  else none

open SlotSchedule

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerAgreement
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The physical endpoint owner stream for a selected layout

A dense original arc record stores the selected layout's three packed sites and
its CD indicator. With these input records and the four subdivision counts, the
native genuine and dummy workers compute the exact owner of every absolute
field in the shrinking directory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners

open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotSchedule BurstRAM

variable {V H Tag L : Type*} {d c N J nL pad w : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- The layout parameters and physical input columns for the genuine worker.
Every original arc has a CD indicator. Its site words are used only on CD arcs. -/
structure GenuineTables (layout : Bool) (p : Fin 8 → Word w) (m : Memory w) : Prop where
  laneCount : (p 0).val = nL
  subdivCount : (p 1).val = ∑ t, subdiv t
  baseCount : (p 2).val = oldBaseArcCount N J d c
  realCount : (p 6).val = (N*(J*nL))*2
  arcFits : (p 3).val + 4 * (oldBaseArcCount N J d c * nL) ≤ 2^w
  rolesFit : (p 4).val + 8 ≤ 2^w
  subdivFits : (p 5).val + 4 ≤ 2^w
  role : ∀ (t : Fin 4) (s : Fin 2),
    (m ((p 4).val + (2*t.val+s.val))).val = roleOffset (endRole layout (decide (s=1)) t)
  count : ∀ (t : Fin 4), (m ((p 5).val+t.val)).val = subdiv t
  cd : ∀ a : Arc V H Tag L d c,
    (m ((p 3).val + 4*(oldArcIndex P vertices tags lanes a).val + 3)).val = if isCD P a then 1 else 0
  packed : ∀ (a : P.Motif) (r : PackedRole),
    (m ((p 3).val + 4*(oldArcIndex P vertices tags lanes a.val).val + roleOffset r)).val =
      (siteIndex vertices tags lanes (P.survivingRole layout r a)).val

end CompressorRecords.SlotOwners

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

/-- Read a selected coordinate's payload width and add the selector bits contributed by each
repetition in its motif row. -/
def widthAt (base : Fin (motifOrder X).length → Word w) (mem : Memory w)
    (i : Fin (motifOrder X).length) (l : Bool) (t : Fin 4) : ℕ :=
  (mem ((base i).val+2+(coordinate l t).val)).val + (mem ((base i).val+1)).val * B.shrink.selectorBits

/-- The weighted sum of squared selected widths over all motifs and four supply coordinates on
one layout side. -/
def score (base : Fin (motifOrder X).length → Word w) (mem : Memory w) (l : Bool) : ℕ :=
  ∑ t : Fin 4, ∑ i : Fin (motifOrder X).length, MotifAdmission.weight relativeMass t *
    widthAt B X base mem i l t ^ 2

end CompressorRecords.SelectedScore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The exclusive end of the score, placement and role arena lies strictly below the
machine-word modulus. -/
abbrev Fits := endAddr X termBase stride < 2^w

theorem order : origin X termBase stride + 3 = placementBase X termBase stride ∧
    placementBase X termBase stride + 4*positions X = roleBase X termBase stride ∧
    roleBase X termBase stride ≤ endAddr X termBase stride := ⟨rfl,rfl,Nat.le_add_right ..⟩

/-- The old color, offset, mate, displacement and outgoing incidence arrays all end at or
before the score origin, separating them from the new output columns. -/
structure OldInputs (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w) : Prop where
  color : (p₀ 6).val + Fintype.card X.Base ≤ origin X termBase stride
  offset : (p₀ 7).val + Fintype.card X.Base ≤ origin X termBase stride
  mate : (p₀ 8).val + Fintype.card X.Base*2^a ≤ origin X termBase stride
  displacement : (p₀ 9).val + Fintype.card X.Base*2^a ≤ origin X termBase stride
  actualOut : T.actualOut.val + DemandRAM.oldCount X ≤ origin X termBase stride

end CompressorRecords.SelectedArena

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAllSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# All actual incidence columns of a degree refresh

In increasing local-slot order, each native table visits all the new sites.
The scans share external memory. The incoming link is indexed by the target
half-slot, which can have a different local number on an expander arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.AllSlots

open BurstRAM PrimedStackRAM NewSlots
open Compression Compression.Refresh Compression.DegreeRefresh

variable {bits d N : ℕ}

def columnNumber : Column → Fin 6
  | .outgoing => 3
  | .incoming => 4
  | .width => 5

end CompressorRecords.PortRefresh.AllSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Storing placement-fiber rows for the depth-first traversal

In Section 13 and Appendix E of *VP and VNP differ over every field*, each
position has a bounded row listing its immediate old positions. Here the
first two words of a row store its child-list address and count. The remaining
cells hold the actual older descriptor addresses in the reader's order.
Successive layers occupy disjoint intervals, and every row fits in the same
fixed stride, regardless of the wire widths or the chosen branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open BurstRAM BurstRAM.PrivateRAM NetworkKernel LocalHistory Compression
open scoped Fin.CommRing

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}
variable {N Y : Network}

variable {w : ℕ}

section Selected

variable {k : Type*} [Field k] {S : BlockSchedule k} (B : S.Templates) (f : B.Entry → A)
variable (hf : B.IsSolution f) {lanes : ℕ} (T : ℕ) (hT : T * S.laneBits ≤ lanes)
variable (X : State (S.degreeExponent 0) lanes) (z : (B.execute f hf T hT X).Choices)

/-- Exact row counts and old IDs determined by an admissible branch of the
actual compressor. The site numbers of every intermediate state are used. -/
noncomputable def selectedLayers : List Layer :=
  let E := B.execute f hf T hT X
  let data := B.records f hf T hT X
  chainLayers (E.termChain data z) (selectedParsers B f hf T hT X z) (branchOrders E data z)
    (siteOrder X)

end Selected

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the preimage directory of the chosen shrinking layout

Appendix E's third scan uses the owner column of the selected placement. The count
array starts with a native clear. The subsequent calls append each old position once,
leaving every packed site's immediate children in increasing old-site order. An
ordinal read uses the count address and the rectangular row address in the resulting
memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkPreimages

open BurstRAM Compression PrimedStackRAM
open PairSimulation.LocalHistory PairSimulation.TraversalRows
open scoped Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

variable {X} {shrink : Fin 14 → Word w} {counts rows : Word w}

theorem Areas.dimensions (h : Areas X shrink counts rows) :
    let p := params X shrink counts rows
    (p 0).val = oldCount X ∧ (p 2).val = newCount X ∧ (p 4).val = capacity a :=
  ⟨Nat.mod_eq_of_lt h.sizes.1, Nat.mod_eq_of_lt h.sizes.2.1, Nat.mod_eq_of_lt h.sizes.2.2⟩

theorem Areas.regions (h : Areas X shrink counts rows) : RowRegions (params X shrink counts rows) := by
  let p := params X shrink counts rows
  obtain ⟨hA, hB, hC⟩ := h.dimensions
  exact ⟨by simpa only [hA] using (show (p 1).val + oldCount X ≤ (p 3).val from h.ownerEnd),
    by simpa only [hB] using (show (p 3).val + newCount X ≤ (p 5).val from h.countEnd),
    by simpa only [hB, hC] using (show (p 5).val + newCount X*capacity a ≤ 2^w from h.rowEnd)⟩

variable (X)

open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

section Selected

open NetworkKernel MotifBlocks MotifGrid MotifConversion ShrinkMotif SurvivingSlots

variable {k R : Type*} [_root_.Field k] [CommRing R] {δ factor : ℝ} {b : ℕ}
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (κ : (parameterData B).Entry → R) (hκ : (parameterData B).IsSolution κ)
variable (ready : Ready (2^a) (Shrink.colors a) (2^b) δ) (s : X.ShrinkSelection B)

local notation "Y" => X.shrinkNext B ready s
local notation "selected" => selectedTerm X B κ hκ ready s
local notation "side" => X.packingData.shrinkTermLayout B X.shrinkNumber X.packingWidth s

/-- The physical owner map agrees on every word with the placement of the selected
shrinking term in the actual input and output state orders. -/
theorem selected_placement :
    encodedPlacement (w := w) (siteOrder X).entries.symm (siteOrder Y).entries.symm (selected).place =
      place X side := by
  funext i
  change (if h : i.val < oldCount X then _ else 0) = (if h : i.val < oldCount X then _ else 0)
  split
  · rename_i h
    let j : Fin (oldCount X) := ⟨i.val,h⟩
    let x := (Shrink.oldIndex X.baseIndex).symm j
    change Fin.ofNat (2^w) ((siteOrder Y).entries.symm ((selected).place ((siteOrder X).entries j))).val =
      Fin.ofNat (2^w) ((Shrink.packedIndex X.baseIndex) (X.packingData.placement side x)).val
    have oldSite : (siteOrder X).entries j = packingInputSites X.Base a g x := by
      apply (siteOrder X).entries.symm.injective
      erw [Equiv.symm_apply_apply]
      change j = (Shrink.oldIndex X.baseIndex) x
      exact (Equiv.apply_symm_apply _ _).symm
    rw [oldSite]
    change Fin.ofNat (2^w) ((siteOrder Y).entries.symm
      (packedSiteEquiv (X.packingData.placement side
        ((packingInputSites X.Base a g).symm (packingInputSites X.Base a g x))))).val = _
    rw [Equiv.symm_apply_apply, next_number]
  · rfl

/-- The concrete raw directory can be passed directly to the DFS layer compiler for
this selected term. Both site orders are those used by the branch's kernel readers. -/
noncomputable def selectedDirectory (areas : Areas X shrink counts rows) (m : Memory w)
    (collected : PreimagesAt (params X shrink counts rows) (place X side) m (oldCount X))
    (limit : ℕ) (before : rows.val + newCount X * capacity a ≤ limit) :
    PairSimulation.TraversalRows.Directory selected (siteOrder X) (siteOrder Y) m limit := by
  let p := params X shrink counts rows
  obtain ⟨hA,hB,hC⟩ := areas.dimensions
  have hB' : (p 2).val = newCount X := hB
  have hC' : (p 4).val = capacity a := hC
  refine ⟨p, hA, hB.trans (next_length X B ready s).symm, areas.regions, ?_, ?_, ?_⟩
  · change rows.val+(p 2).val*(p 4).val ≤ limit
    rwa [hB', hC']
  · erw [selected_placement (w := w) X B κ hκ ready s]
    exact collected
  · intro v hv
    erw [selected_placement (w := w) X B κ hκ ready s]
    let idx : Fin (newCount X) := ⟨v.val, hB' ▸ hv⟩
    let owner := (Shrink.packedIndex X.baseIndex).symm idx
    have he : Fin.ofNat (2^w) ((Shrink.packedIndex X.baseIndex) owner).val = v := by
      rw [show Shrink.packedIndex X.baseIndex owner = idx from Equiv.apply_symm_apply _ _]
      exact Fin.ext (Nat.mod_eq_of_lt v.isLt)
    change (preimagePrefix (encodedPlacement (Shrink.oldIndex X.baseIndex) (Shrink.packedIndex X.baseIndex)
      (X.packingData.placement side)) v (oldCount X)).length ≤ (p 4).val
    rw [← he, encodedPlacement_rowLength _ _ _ areas.sizes.1.le areas.sizes.2.1.le,
      X.packingData.card_placement (by omega), hC']

end Selected

end CompressorRecords.ShrinkPreimages

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlatRowWorker
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def mapAction {C D : Type*} (s : Word w) (f : C → D) : CallAction w C → CallAction w D
  | .localStep c => .localStep (f c)
  | .branch g => .branch (f ∘ g)
  | .read a g => .read a (f ∘ g)
  | .write a v c => .write a v (f c)
  | .finish v => .finish (v.map (fun _ => s+1))
  | .reject => .reject

end CompressorRecords.FlatRows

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

/-- Describe the dyadic gather table that looks up each collected port's absolute key and
writes it to the matching bucket slot. The descriptor also identifies the old width column. -/
abbrev gatheredTable (w : ℕ) (T : IncidenceDirectory w) :=
  KeyTable.dyadic ((s.collectBank w) 5) (Fin.ofNat _ s.key) (Fin.ofNat _ s.gathered)
    T.width ((s.collectBank w) 4).val s.vertices s.degreeBits s.residualBits

end Shape

end CompressorRecords.ShrinkRankSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkRankArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
local notation "O" => oldArcOrder (a := a) (g := g) X.baseIndex
local notation "P" => X.packingData
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex

variable (T : IncidenceDirectory w) (shr : Fin 14 → Word w) (origin : ℕ)
local notation "Z" => shape X origin
local notation "p" => Shape.classifyBank (shape X origin) T shr
local notation "q" => Shape.collectBank (shape X origin) w
local notation "keys" => Fin.ofNat (2^w) (Shape.gathered (shape X origin))
local notation "dest" => Fin.ofNat (2^w) (Shape.ranks (shape X origin))

/-- Actual stored ranks, keys, and old port widths. -/
structure Run (m : Memory w) (z cs ls gs rs : List (Report w)) : Prop where
  clear : runSegment ((template SliceRAM.clearOps 0).instantiate w (fun _ ↦ q 3)).program 8
    (some 0) m (List.replicate (2*(Z).B) []) = some z
  ranked : BundleRAM.RankedDirectoryRun X T p q keys dest (after m (eventLog z)) cs ls gs rs
  below : ∀ addr < origin, finalMemory m z cs ls gs rs addr = m addr
  motifs : ∀ b (x : (P).MotifFiber b), finalMemory m z cs ls gs rs ((dest).val+(O x.val.val).val) =
    Fin.ofNat _ (X.shrinkNumber b x).val
  thick : ∀ b (x : (P).ThickFiber b), finalMemory m z cs ls gs rs ((dest).val+(O x.val.val).val) =
    Fin.ofNat _ (X.shrinkOrder b x).val
  widths : ∀ e : OldArc X.Base a g, finalMemory m z cs ls gs rs (T.width.val+(O e).val) = Fin.ofNat _ (X.packingWidth e)
  owners : ∀ e : OldArc X.Base a g, finalMemory m z cs ls gs rs ((q 1).val+(O e).val) =
    Fin.ofNat _ (BundleLists.bucketIndex sites (BundleLists.bucketOf P e)).val
  clearCharge : RAMBuckets.cost Report.probes z = 4*(Z).B

end CompressorRecords.ShrinkRankArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkWidthArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
local notation "A" => N * 2^(packingLaneBits a g) * 2^a
local notation "D" => (2:ℕ)^a
local notation "C" => Shrink.colors a
local notation "B" => numBundles N a g
local notation "Q" => pieceCount D C
local notation "P" => X.packingData
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex

variable (T : IncidenceDirectory w) (q : Fin 6 → Word w) (dest : Word w) (start : ℕ)

/-- First free address after the dense AB piece-width and field-start rectangles. -/
def stop := abBase X q start + 2*(B*Q)

local notation "s" => scatterBank T q dest start
local notation "t" => prefixBank X T q dest start false
local notation "u" => prefixBank X T q dest start true
local notation "p" => abBank X T q dest start

/-- Four native executions, readbacks at their joint endpoint, and their cost. -/
structure Run (m : Memory w) (ws ts us rs : List (Report w)) : Prop where
  scatter : runSegment ((template BundleWidthScatter.visit 0).instantiate w s).program 19 (some 0) m
    (List.replicate A []) = some ws
  prefixes : BundlePrefixGraph.Completed P sites X.packingWidth X.shrinkOrder X.shrinkNumber t u
    (after m (eventLog ws)) ts us
  ab : runSegment ((template ABWidths.visit 0).instantiate w p).program 30 (some (Fin.ofNat _ 0))
    (prefixedMemory m ws ts us) (List.replicate (B*Q) []) = some rs
  stored : DemandWidths.Stored P sites X.packingWidth X.shrinkOrder X.shrinkNumber t u p (finalMemory m ws ts us rs)
  frame : ∀ addr < start, finalMemory m ws ts us rs addr = m addr
  cost : RAMBuckets.cost Report.probes ws + RAMBuckets.cost Report.probes ts +
    RAMBuckets.cost Report.probes us + RAMBuckets.cost Report.probes rs = 10*A + 4*(B*Q)

end CompressorRecords.ShrinkWidthArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
local notation "S" => N*2^(packingLaneBits a g)
local notation "sh" => placementBank X T start
local notation "q" => Shape.collectBank (plan X start) w
local notation "dest" => ShrinkRAM.word w (Shape.ranks (plan X start))
local notation "wb" => widthBase X start

/-- Chronological execution of the deterministic, pre-selection part of a
shrinking level. Each component exposes its actual instruction tables. -/
structure Run (m : Memory w) where
  /-- The color and offset assignments supplying the preliminary placement pass. -/
  greedy : GreedyArena.Run X T start m
  /-- Reports of placing all old sites under the preliminary layout. -/
  sites : List (Report w)
  positions : runSegment ((template ShrinkRAM.visit 0).instantiate w sh).program 65 (some (ShrinkRAM.word w 0))
    greedy.post (List.replicate S []) = some sites
  siteWork : ShrinkRAM.ScanResult sh S 0 S greedy.post sites
  preliminary : ShrinkRAM.PlacementColumns X.slots X.baseIndex sh false (after greedy.post (eventLog sites))
  siteFrame : ∀ addr < placementBase X start, after greedy.post (eventLog sites) addr = greedy.post addr
  /-- Reports of clearing the thick-wire and CD row counts before appending any old ports. -/
  clear : List (Report w)
  /-- Reports of computing the bucket and sorting key for every old outgoing port. -/
  classify : List (Report w)
  /-- Reports of appending each old port identifier to its classified bundle row. -/
  append : List (Report w)
  /-- Reports of reading each row's identifiers to gather the corresponding old-port sorting
  keys. -/
  gather : List (Report w)
  /-- Reports of calculating each old port's rank in its classified row from the gathered keys. -/
  rank : List (Report w)
  ranking : ShrinkRankArena.Run X T sh (rankBase X start) (after greedy.post (eventLog sites))
    clear classify append gather rank
  /-- Reports of scattering old arc widths into their bundle rows at the computed ranks. -/
  scatter : List (Report w)
  /-- Reports of computing starts and totals of sorted thick-wire payloads in each bundle. -/
  thickPrefixes : List (Report w)
  /-- Reports of computing starts and totals of sorted CD motif payloads in each bundle. -/
  cdPrefixes : List (Report w)
  /-- Reports of splitting each thick payload total into AB piece widths and prefix offsets. -/
  abPieces : List (Report w)
  widths : ShrinkWidthArena.Run X T q dest wb
    (ShrinkRankArena.finalMemory (after greedy.post (eventLog sites)) clear classify append gather rank)
    scatter thickPrefixes cdPrefixes abPieces

theorem pre_starts (room : stop X start < 2^w) (t : Fin 4) :
    (sh (t.natAdd 10)).val + S ≤ rankBase X start := by
  obtain ⟨_,_,hr,hw⟩ := range_bounds X start
  have fit := hr.trans_lt (hw.trans_lt room)
  rw [show (sh (t.natAdd 10)).val = placementBase X start+t.val*S from
    ShrinkPlacement.starts X T _ _ _ false fit t]
  change _ ≤ placementBase X start+4*S
  have hh := Nat.mul_le_mul_right S t.isLt
  rw [Nat.succ_mul] at hh; omega

namespace Run

variable {X T start} {m : Memory w} (r : Run X T start m)

/-- The memory after preliminary site placement and all bucket, append, key-gathering, and
ranking passes. -/
def rankPost := ShrinkRankArena.finalMemory (after r.greedy.post (eventLog r.sites))
  r.clear r.classify r.append r.gather r.rank

/-- The final shrinking-input memory containing the ranked widths, prefix tables, and split AB
piece data. -/
def post := ShrinkWidthArena.finalMemory r.rankPost r.scatter r.thickPrefixes r.cdPrefixes r.abPieces

theorem afterRank (addr : ℕ) (h : addr < widthBase X start) : r.post addr = r.rankPost addr :=
  r.widths.frame addr h

theorem afterSites (addr : ℕ) (h : addr < rankBase X start) :
    r.post addr = after r.greedy.post (eventLog r.sites) addr :=
  (r.afterRank addr (h.trans_le (range_bounds X start).2.2.1)).trans (r.ranking.below addr h)

theorem afterGreedy (addr : ℕ) (h : addr < placementBase X start) : r.post addr = r.greedy.post addr :=
  (r.afterSites addr (h.trans_le (range_bounds X start).2.1)).trans (r.siteFrame addr h)

theorem below (addr : ℕ) (h : addr < start) : r.post addr = m addr :=
  (r.afterGreedy addr (h.trans_le (range_bounds X start).1)).trans (r.greedy.below addr h)

theorem placement (room : stop X start < 2^w) :
    ShrinkRAM.PlacementColumns X.slots X.baseIndex sh false r.post :=
  r.preliminary.retain (pre_starts X T start room) r.afterSites

include r in
/-- The extents of the old color, offset, mate and shift columns in the
preliminary and selected-layout scans. -/
theorem inputBounds :
    (sh 6).val+N ≤ placementBase X start ∧ (sh 7).val+N ≤ placementBase X start ∧
    (sh 8).val+N*2^a ≤ placementBase X start ∧ (sh 9).val+N*2^a ≤ placementBase X start := by
  have hb := GreedyArena.bounds start N a
  have h₆ : (sh 6).val+N ≤ placementBase X start := by
    have hc : GreedyArena.colorBase start < 2^w := by have := r.greedy.room; omega
    change GreedyArena.colorBase start % (2^w)+N ≤ GreedyArena.greedyStop start N a
    rw [Nat.mod_eq_of_lt hc]; omega
  have h₇ : (sh 7).val+N ≤ placementBase X start := by
    have hc : GreedyArena.offsetBase start N a < 2^w := by have := r.greedy.room; omega
    change GreedyArena.offsetBase start N a % (2^w)+N ≤ GreedyArena.greedyStop start N a
    rw [Nat.mod_eq_of_lt hc]; omega
  have hs := Nat.mul_le_mul_right (2^a) (Nat.le_mul_of_pos_right N (Nat.two_pow_pos (packingLaneBits a g)))
  refine ⟨h₆,h₇,(Nat.add_le_add_left hs _).trans ((r.greedy.old 0).trans (range_bounds X start).1),
    (Nat.add_le_add_left hs _).trans ((r.greedy.old 2).trans (range_bounds X start).1)⟩

open scoped Classical in
/-- The actual sorted width and prefix arrays in the final memory. -/
theorem stored :
    DemandWidths.Stored X.packingData (Shrink.packedIndex X.baseIndex) X.packingWidth
      X.shrinkOrder X.shrinkNumber (ShrinkWidthArena.prefixBank X T q dest wb false)
        (ShrinkWidthArena.prefixBank X T q dest wb true) (ShrinkWidthArena.abBank X T q dest wb) r.post :=
  r.widths.stored

/-- Replay the reports of every native substep in their execution order. -/
def reports : List (Report w) :=
  r.greedy.reports ++ r.sites ++ r.clear ++ r.classify ++ r.append ++ r.gather ++ r.rank ++
    r.scatter ++ r.thickPrefixes ++ r.cdPrefixes ++ r.abPieces

end Run

end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkDemandGatherCall
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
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

theorem visit_cost (p : Fin 6 → Word w) (i : Word w) (m : Memory w) :
    (visits p i m).events.length = cost ∧ countProbes (visits p i m).events = 4 ∧
      choiceBits (visits p i m).events = [] := ⟨rfl, rfl, rfl⟩

/-- Every cap allowing the 24 instructions and their return produces the stated
report at the normal entry point of the scheduler's finite worker table. -/
theorem visit_run (p : Fin 6 → Word w) (i : Word w) (m : Memory w) {cap : ℕ}
    (hcap : cost < cap) :
    execute (program p) cap ((program p).start i) m [] = some (visits p i m) := by
  have run : execute (program p) (1 + cost) ((program p).start i) m [] = some (visits p i m) := by
    obtain ⟨rs, m', ht, hr⟩ := visit_trace p i m
    let M := (template ops 0).instantiate w p
    change execute M.program (1 + ops.length) ⟨M.entry, i, fun _ ↦ 0, fun _ ↦ 0⟩ m [] = _
    rw [execute_template, run_eq_trace, ht]
    simp [hr, visits]
  have h := execute_extend run (cap - (1 + cost))
  simpa only [show 1 + cost + (cap - (1 + cost)) = cap by omega] using h

end CompressorRecords.ShrinkDemandGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkDemandGather
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gathering the two rectangular shrink demands in motif order

The AB and CD rectangles may use different strides. Each visit reads one
cell of each rectangle and writes both values into the next dense demand
row. The output is disjoint from both sources. Source padding is never read.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkDemandGather

open BurstRAM BurstRAM.PrivateRAM

variable {w B Q : ℕ} {p : Fin 6 → Word w}

def SiteCost (r : Report w) : Prop :=
  r.events.length = cost ∧ countProbes r.events = 4 ∧ choiceBits r.events = [] ∧ r.events.count .tick = 20

theorem segment (L : Layout B Q p) {ref mem : Memory w} {i cap : ℕ}
    (hcap : cost < cap) (old : Prefix p Q i ref mem) (steps : ℕ) (bound : i+steps ≤ B*Q) :
    ∃ rs, runSegment (program p) cap (some (word i)) mem (List.replicate steps []) = some rs ∧
      endState (some (word i)) rs = some (word (i+steps)) ∧
      Prefix p Q (i+steps) ref (after mem (eventLog rs)) ∧ rs.length = steps ∧ ∀ r ∈ rs, SiteCost r := by
  induction steps generalizing i mem with
  | zero => exact ⟨[], rfl, rfl, old, rfl, by simp⟩
  | succ s ih =>
    let r := visits p (word i) mem
    have hn : word (w := w) i+1 = word (i+1) := by
      apply Fin.ext
      simp [word, Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod]
    have hr : r.result = some (word (i+1)) := by rw [show r.result = _ from visits_result p (word i) mem, hn]
    have hs : i+1+s = i+(s+1) := by omega
    obtain ⟨rs, run, stop, state, len, costs⟩ := ih (step L (by omega) old) (by omega)
    refine ⟨r::rs, ?_, ?_, ?_, by simp [len], ?_⟩
    · rw [List.replicate_succ, runSegment, visit_run p (word i) mem hcap]
      change (runSegment _ _ r.result (after mem r.events) _).map _ = _
      rw [hr, run]; rfl
    · change endState r.result rs = _
      rw [hr, stop, hs]
    · change Prefix p Q _ ref ((r.events ++ eventLog rs).foldl BurstRAM.update mem)
      rw [List.foldl_append, ← hs]; exact state
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · obtain ⟨e, pr, bs⟩ := visit_cost p (word i) mem
        exact ⟨e, pr, bs, visit_ticks p (word i) mem⟩
      · exact costs z h

/-- Exact execution, dense row contents, frame, and costs of one shrink gather pass. -/
structure Gathered (B Q : ℕ) (p : Fin 6 → Word w) (cap : ℕ) (ref : Memory w) (rs : List (Report w)) : Prop where
  run : runSegment (program p) cap (some 0) ref (List.replicate (B*Q) []) = some rs
  endCursor : endState (some 0) rs = some (Fin.ofNat (2^w) (B*Q))
  readAB : ∀ b < B, ∀ r < Q, after ref (eventLog rs) ((p 5).val+2*(b*Q+r)) =
    ref ((p 3).val+b*(p 1).val+r)
  readCD : ∀ b < B, ∀ r < Q, after ref (eventLog rs) ((p 5).val+2*(b*Q+r)+1) =
    ref ((p 4).val+b*(p 2).val+r)
  frame : ∀ a, a < (p 5).val ∨ (p 5).val+2*(B*Q) ≤ a → after ref (eventLog rs) a = ref a
  count : rs.length = B*Q
  perCall : ∀ r ∈ rs, r.events.length = cost ∧ countProbes r.events = 4 ∧
    choiceBits r.events = [] ∧ r.events.count .tick = 20
  events : (eventLog rs).length = cost*(B*Q)
  probes : countProbes (eventLog rs) = 4*(B*Q)
  ticks : (eventLog rs).count .tick = 20*(B*Q)

theorem total (rs : List (Report w)) (h : ∀ r ∈ rs, SiteCost r) :
    (eventLog rs).length = cost*rs.length ∧ countProbes (eventLog rs) = 4*rs.length ∧
      (eventLog rs).count .tick = 20*rs.length := by
  induction rs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨le, pr, _, ticks⟩ := h r List.mem_cons_self
    obtain ⟨ls, ps, ts⟩ := ih fun z hz => h z (List.mem_cons_of_mem r hz)
    change (r.events ++ eventLog rs).length = _ ∧ countProbes (r.events ++ eventLog rs) = _ ∧
      (r.events ++ eventLog rs).count .tick = _
    rw [List.length_append, Greedy.probes_append, List.count_append, le, pr, ticks, ls, ps, ts,
      List.length_cons]
    simp only [Nat.mul_add, Nat.mul_one]
    omega

/-- The scan reads the original source cell at every bundle and rank, even
when earlier rows have already been written to dense memory. -/
theorem gather (L : Layout B Q p) (ref : Memory w) {cap : ℕ} (hcap : cost < cap) :
    ∃ rs, Gathered B Q p cap ref rs := by
  have start : Prefix p Q 0 ref ref := ⟨fun _ h => by omega, fun _ _ => rfl⟩
  obtain ⟨rs, run, stop, state, len, costs⟩ := segment L hcap start (B*Q) (by omega)
  simp only [Nat.zero_add] at stop state
  have row {b r : ℕ} (hb : b<B) (hr : r<Q) := state.rows _ (packed_lt hb hr)
  have decode {b r : ℕ} (hr : r<Q) (s a : Fin 6) : sourceCell p Q (b*Q+r) s a = (p a).val+b*(p s).val+r := by
    have hdiv : (b*Q+r)/Q = b := by rw [Nat.mul_comm b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
    rw [sourceCell, hdiv, Nat.mul_add_mod_of_lt hr]
  obtain ⟨le, pr, ticks⟩ := total rs costs
  rw [len] at le pr ticks
  refine ⟨rs, run, stop, ?_, ?_, state.frame, len, costs, le, pr, ticks⟩
  · intro b hb r hr
    simpa only [decode hr] using (row hb hr).1
  · intro b hb r hr
    simpa only [decode hr] using (row hb hr).2

end CompressorRecords.ShrinkDemandGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical AB/CD demand inputs of a shrinking pass

The balanced AB pieces and the original CD widths are stored in distinct
rectangles. The paired gather visits their common bundle and rank. Its
two output cells form the exact input to the six-party term reader.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermInputs

open Compression Compression.PackingData BurstRAM

variable {w : ℕ}

section Packed

variable {V H T L : Type} {n d c : ℕ}
variable [AddCommGroup H] [AddCommGroup T] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype T] [Fintype L]
variable [DecidableEq V] [DecidableEq T] [DecidableEq L]
variable (P : PackingData V H T L d c) (site : Site V T L ≃ Fin n) (old : Arc V H T L d c → ℕ)
variable (cd : P.BundleNumbering)

theorem gather (dd : P.ThickNumbering) (thick cdRows ab : Fin 5 → BurstRAM.Word w)
    (dense : BurstRAM.Word w) (mem : Memory w)
    (stored : DemandWidths.Stored P site old dd cd thick cdRows ab mem)
    (layout : ShrinkDemandGather.Layout (n*d) (pieceCount d c) (operands cdRows ab dense))
    {cap : ℕ} (hcap : ShrinkDemandGather.cost < cap) :
    ∃ rs, ShrinkDemandGather.Gathered (n*d) (pieceCount d c) (operands cdRows ab dense) cap mem rs ∧
      Pairs P site old cd dense (after mem (eventLog rs)) := by
  obtain ⟨rs,h⟩ := ShrinkDemandGather.gather layout mem hcap
  refine ⟨rs,h,fun m => ?_⟩
  let b := P.bundle m
  let x : P.MotifFiber b := ⟨m,rfl⟩
  let r := cd b x
  let j := BundleLists.portIndex site b
  have he := (cd b).symm_apply_apply x
  have hab := (congrArg Fin.val (h.readAB j.val j.isLt r.val r.isLt)).trans (stored.ab.widths b r)
  have hcd := (congrArg Fin.val (h.readCD j.val j.isLt r.val r.isLt)).trans (stored.cdWidths b r)
  change (after mem (eventLog rs) (dense.val+2*(ShrinkMotifOrder.number P cd site m).val)).val = _ ∧
    (after mem (eventLog rs) (dense.val+2*(ShrinkMotifOrder.number P cd site m).val+1)).val = _
  rw [ShrinkMotifOrder.number_val]
  rw [show (cd b).symm r = x from he] at hab hcd
  exact ⟨hab,hcd⟩

end Packed

section State

variable {a g : ℕ} (X : State a (packingLaneBits a g))
open scoped Classical

/-- Term records have two headers and eight supply coordinates. A larger
stride leaves the padding available to the surrounding record directory. -/
def termRows (dense term : BurstRAM.Word w) (stride : ℕ) (wide : 10 ≤ stride)
    (sep : dense.val+motifCount X*2 ≤ term.val) (room : term.val+motifCount X*stride < 2^w) :=
  TermRecordScan.strided (motifCount X) 2 8 w dense.val term.val 2 stride le_rfl wide sep room

end State

end CompressorRecords.ShrinkTermInputs

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermPhases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Readback of the thick and CD width rows and AB pieces in their physical per-bundle orders. -/
noncomputable abbrev oldRows (thick cdRows ab : Fin 5 → BurstRAM.Word w) (mem : Memory w) :=
  DemandWidths.Stored X.packingData (Shrink.packedIndex X.baseIndex) X.packingWidth
    X.shrinkOrder X.shrinkNumber thick cdRows ab mem

end CompressorRecords.ShrinkTermSelection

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

variable {B f hf} {L : Layout} {base : ℕ} {raw raw' : Memory w}

/-- The terminal prefix may write its own table and header after the
completed directory region. Only the first 28 words of the final level are
needed to retain the selected DFS headers. -/
noncomputable def Past.transport {initial : TaggedLayer} {past : List (SelectedLevel B f hf)}
    (D : Past B f hf initial L base past raw)
    (agree : ∀ x, levelsBase L ≤ x → x < levelStart L past.length + 28 → raw' x = raw x) :
    Past B f hf initial L base past raw' := by
  let ds (i : Fin past.length) := (D.dirs i).transport (m' := raw') (by
    intro x hx
    have ⟨hc,hr,_⟩ := (D.dirs i).regions
    have lower := D.lower i
    have upper := (D.within i).trans (levelStart_mono L i.isLt)
    rcases hx with hx|hx|hx <;> exact (agree x (by omega) (by omega)).symm)
  have read (j o : ℕ) (hj : j ≤ past.length) (ho : o < 28) :
      raw' (levelStart L j+o) = raw (levelStart L j+o) := by
    have lo : levelsBase L ≤ levelStart L j := Nat.le_add_right ..
    have hi := levelStart_mono L hj
    exact agree _ (by omega) (by omega)
  refine ⟨ds,D.within,D.lower,fun j hj => (read j 14 hj (by decide)).trans (D.current j hj),?_,
    fun i => (read i.val 21 i.isLt.le (by decide)).trans (D.old i),?_⟩
  · intro j
    have bound : j.val ≤ past.length := by
      simpa only [layers,List.length_cons,List.length_map,Nat.lt_succ_iff] using j.isLt
    exact (read j.val 27 bound (by decide)).trans (D.role j)
  · intro i
    obtain ⟨hn,hc,hr,hk⟩ := D.directory i
    exact ⟨(read i.val 22 i.isLt.le (by decide)).trans hn,(read i.val 24 i.isLt.le (by decide)).trans hc,
      (read i.val 25 i.isLt.le (by decide)).trans hr,(read i.val 26 i.isLt.le (by decide)).trans hk⟩


open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

end CompressorRecords.SelectedDirectoryHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkForward
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joining the scheduled shrinking visit windows

The concrete script breaks a shrinking substep into twelve chronological groups.
The live ordinal of each group's first visit includes the initial startup rows, all
completed compression blocks, all preceding shrinking substeps, and all earlier
groups of this substep. Source runs, clock and memory checks, and operand readback
are transported across these offsets by concatenating the true packet lists.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkForward

open BurstRAM Compression BlockPlanner DescriptorSpace SourceOnline

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {w : ℕ} (L : Layout) (base : Word w) (cap total round : ℕ)
local notation "A" => BlockProgram.script B

/-- Ordinal of the first call in the substep, including all earlier iterations. -/
noncomputable def first := (A).initial.length + round*(A).block.length + (BlockIndex.earlier B i).length

end CompressorRecords.ShrinkForward

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledTail
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three terminal DFS publication windows of a shrink

Starting at the actual memory after the slot construction, the metadata
writer emits its twelve old-header operands and two successor words. The
term and data writers then fill eighteen old-header words. Each report is
from the installed phase at its chronological ordinal.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledTail

open BurstRAM DescriptorSpace BlockPlanner PhaseRecipe Schedule Compression SourceOnline SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t cap : ℕ) (i : Fin S.steps)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) base
local notation "pub" => Ports.data pt
local notation "first" => Script.levelsPerBlock prog * t
local notation "st" => (levelStart L (first) : Word w)
local notation "oldHead" => levelStart L (first+i.val)
local notation "termVec" => BlockHeadStability.shrinkTerms B i
local notation "headVec" => PublishedHeads.dataValues B i

variable {g : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g)) (m : Memory w)

/-- Memory after writing the term base, term stride, selected layout bit, and absolute motif
table base to offsets 36 through 39 of the old level header. -/
def termImage (mem : Memory w) := PublishedHeads.image pub st mem (oldHead+36) termVec

/-- Memory after writing the fourteen data pointers used by the shrinking node reader to
offsets 40 through 53 of the old level header. -/
def dataImage (mem : Memory w) := PublishedHeads.image pub st mem (oldHead+40) headVec

end CompressorRecords.ShrinkScheduledTail

end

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

theorem Stage.params (j : Stage) : (j.visit shape step a origin).worker.params = j.arity := by
  cases j <;> rfl

variable {a} {w g : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w) (start : ℕ)

local notation "Z" => ShrinkInput.plan X start
local notation "q" => ShrinkRankSpace.Shape.collectBank (ShrinkInput.plan X start) w
local notation "sh" => ShrinkInput.placementBank X T start
local notation "rankWord" => (Fin.ofNat (2^w) (ShrinkRankSpace.Shape.ranks (ShrinkInput.plan X start)))
local notation "W" => ShrinkInput.widthBase X start

/-- The stage-specific public operand words assembled from the input incidence directory,
preliminary placement and rank and width arenas. -/
def Stage.bank : (j : Stage) → Fin j.arity → Word w
  | .positions => sh
  | .clear => fun _ ↦ q 3
  | .classify => (Z).classifyBank T sh
  | .collect => q
  | .gather => BundleGather.Fixed.parameters ((Z).gatheredTable w T)
  | .rank => BundleGather.rankPublic q (Fin.ofNat _ (Z).key) (Fin.ofNat _ (Z).gathered) rankWord
  | .scatter => ShrinkWidthArena.scatterBank T q rankWord W
  | .thickPrefix => ShrinkWidthArena.prefixBank X T q rankWord W false
  | .motifPrefix => ShrinkWidthArena.prefixBank X T q rankWord W true
  | .ab => ShrinkWidthArena.abBank X T q rankWord W
  | .absolute => absoluteBank Z w

/-- The checked segment for a worker from the planner, with its physical bank
and one empty choice tape per cursor value. -/
def Source (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w) (start : ℕ)
    (shape : DescriptorSpace.Shape) (step : ℕ) (origin : Expr) (j : Stage)
    (mem : Memory w) (rs : List (Report w)) : Prop :=
  let v := j.visit shape step a origin
  let bank := j.bank X T start ∘ Fin.cast (j.params shape step a origin)
  runSegment (v.worker.table.instantiate w bank).program (v.worker.pcs-1) (some 0) mem
    (List.replicate (j.limit X start) []) = some rs

variable {m : Memory w}

/-- Concatenate the physical reports of the first ten preparation scans in their execution
order through AB piece construction. -/
def preparationReports (r : ShrinkInput.Run X T start m) : List (Report w) :=
  r.sites ++ r.clear ++ r.classify ++ r.append ++ r.gather ++ r.rank ++
    r.scatter ++ r.thickPrefixes ++ r.cdPrefixes ++ r.abPieces

end CompressorRecords.ShrinkBundlePlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotScheduledRuns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Source runs of the shrinking slot program

The slot builder's reports follow the same sequence of workers as the
descriptor planner. The first sixteen phases prepare and fill the physical
directory. The last six copy it into the next level's canonical arrays.
Each worker starts at zero in the actual memory left by the preceding phase.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPlan.Scheduled

open BurstRAM PhaseRecipe BlockPlanner ShrinkSlots SlotLevel
open scoped Fin.CommRing

variable {w : ℕ}

/-- Instantiate the stage's physical operands from the slot shape and table heads, chosen
layout, split widths and destination directory. -/
def Stage.bank (s : Shape) (h : Heads) (chosen : Bool) (splitHead : ℕ) (dest : IncidenceDirectory w) :
    (j : Stage) → Fin j.arity → Word w
  | .subdivision i => Preparation.publishBank h.subdivisions s.subdivisions w i
  | .roles => Preparation.roleBank h chosen w
  | .cyclic => Preparation.cyclicBank s h w
  | .clear => fun _ ↦ Fin.ofNat _ (h.scratch+fields s)
  | .core p => SlotLevel.bank s h w p
  | .output p => ShrinkSlots.Recipe.bank s h splitHead w p
  | .copy c => CopyIncidence.copyPublic ((directory s h w).column c) (dest.column c)

/-- The visit's straight-line program has one unreachable reject instruction.
All preceding instructions, including the return, form its checked fuel bound. -/
def Source (P : Plan) (s : Shape) (h : Heads) (chosen : Bool) (splitHead : ℕ)
    (dest : IncidenceDirectory w) (j : Stage) (m : Memory w) (rs : List (Report w)) : Prop :=
  let v := j.visit P
  let bank := (j.bank s h chosen splitHead dest) ∘ Fin.cast (j.params P)
  let M := (v.worker.table.instantiate w bank).program
  runSegment M (v.worker.pcs-1) (some 0) m (List.replicate (j.limit s) []) = some rs

end CompressorRecords.ShrinkSlotPlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedTailPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four chronological placement, role and child-directory packets -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedTailPackets

open BurstRAM Compression BlockPlanner PhaseRecipe SourceTransport DescriptorSpace SelectedArena
open ShrinkHistoryTrace
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (I : SelectedPlan.Inputs) (X : State a (packingLaneBits a g))
  (term : Word w) (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w)

variable (D : ℕ → Prop) (pub : Fin 5 → Word w) (st : Word w)

variable (L : DescriptorSpace.Layout)

/-- A source run of the visit with instruction fuel at most 65, whose header operand
expressions read only from `D` at entry. -/
def Source (v : BlockPlanner.Visit) (m : Memory w) (rs : List (Report w)) :=
  ∃ fuel bits, fuel≤65 ∧ HeaderPacket.Run L pub st v m rs fuel bits ∧ HeaderOperands.Supported D pub st m v

end CompressorRecords.SelectedTailPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleAbsolute
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing absolute motif identifiers after the width and AB scans

The old gathered-key rectangle is available after ranking. The final scan
reads the retained classifier keys, owners and ranks, and replaces the two
halves of this rectangle with the thick auxiliary words and dense CD arc IDs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan

open BurstRAM PrimedStackRAM Compression Compression.PackingData BundleKeys BundleWidthScatter
open scoped Classical Fin.CommRing

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : ShrinkInput.Run X T start m)

local notation "Z" => ShrinkInput.plan X start
local notation "A" => ShrinkRankSpace.Shape.A (ShrinkInput.plan X start)
local notation "p" => absoluteBank Z w

/-- Native absolute-ID scan, its exact charge, and the interval containing all writes. -/
structure AbsoluteRun (rs : List (Report w)) : Prop where
  native : runSegment ((template MotifAbsolute.visit 0).instantiate w p).program 25 (some 0) r.post
    (List.replicate A []) = some rs
  cursor : endState (some 0) rs = some (Fin.ofNat _ A)
  count : rs.length = A
  work : ∀ z ∈ rs, z.events.length = 24 ∧ z.probes = 4
  charge : RAMBuckets.cost Report.probes rs = 5*A
  directory : MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber (absoluteHead Z w)
    (after r.post (eventLog rs))
  frame : ∀ j, j < (Z).gathered ∨ (Z).ranks ≤ j → after r.post (eventLog rs) j = r.post j

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reusing the gathered-key rectangle

After ranking, the sorted widths and their starts are above the gathered-key
rectangle. The old incidence, greedy assignments and preliminary placements
are below it. All these tables survive when the absolute motif directory
replaces the gathered keys.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput

open BurstRAM Compression ShrinkRankSpace
open scoped Classical

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}

/-- Physical readbacks still required after the absolute motif directory is written. -/
structure Retained (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w) (start : ℕ) (out : Memory w) : Prop where
  incidence : T.Represents X out
  placement : ShrinkRAM.PlacementColumns X.slots X.baseIndex (placementBank X T start) false out
  directory : Shrink.Directory X.slots X.baseIndex
    (ShrinkRAM.column (placementBank X T start) out 6) (ShrinkRAM.column (placementBank X T start) out 7)
    (ShrinkRAM.column (placementBank X T start) out 8) (ShrinkRAM.column (placementBank X T start) out 9)
  stored : ShrinkTermSelection.oldRows X (thickBank X T start) (cdBank X T start) (piecesBank X T start) out

end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkBranch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The ordered shrinking branch through the selected geometry

Starting from an old represented wire graph and unused workspace, generate the
greedy geometry, sort and split the demand bundles, and transpose their old arc IDs.
The deterministic prefix is independent of the forthcoming term stream. At the
following worker the legal tapes are in bijection with the original shrinking
choices. On each such choice, use its output words to build the selected role and
preimage directories while retaining the dense absolute-ID table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBranch

open Compression BurstRAM ShrinkMotif
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w)
variable (start : ℕ) (stride selectors : Word w) (cap : ℕ)

local notation "Z" => ShrinkInput.plan X start

/-- Numerical bounds of the deterministic input scans and the admitted-term worker. -/
structure PrefixFits : Prop where
  before : ∀ c : Fin 6, (T.column c).val+DemandRAM.oldCount X ≤ start
  wide : 10 ≤ stride.val
  termRoom : ShrinkInput.termEnd X start stride.val < 2^w
  widthRoom : (Z).Q*X.maxWireWidth < 2^w
  termWords : ShrinkTermSelection.fitConstant B.shrink+4*Nat.clog 2 (X.maxWireWidth+1) ≤ w
  gatherClock : ShrinkDemandGather.cost < cap
  termClock : TermWorker.budget B.shrink 2 8 w X.maxWireWidth ≤ cap

/-- Actual chronological reports before the first nondeterministic shrinking call. -/
structure Prefix (m : Memory w) where
  /-- The deterministic shrinking-input run that produces the sorted AB and CD width data. -/
  input : ShrinkInput.Run X T start m
  /-- Reports of writing the absolute old arc identifiers into the bundle directory before term
  selection. -/
  absolute : List (Report w)
  /-- Reports of gathering the demand data into dense motif rows for the term chooser. -/
  gather : List (Report w)
  absoluteRun : ShrinkBundlePlan.AbsoluteRun input absolute
  gatherRun : ShrinkDemandGather.Gathered (ShrinkTermSelection.bundles X) (ShrinkTermSelection.ranks a)
    (ShrinkInput.pairBank X T start) cap (after input.post (eventLog absolute)) gather

namespace Prefix

variable {X T start cap} {m : Memory w}

/-- The memory at entry to the term chooser, after input construction, absolute arc indexing,
and demand gathering. -/
def beforeTerm (p : Prefix X T start cap m) := after (after p.input.post (eventLog p.absolute)) (eventLog p.gather)
/-- All reports before the first term choice, in the order of input preparation, absolute arc
indexing, and demand gathering. -/
def reports (p : Prefix X T start cap m) := (p.input.reports++p.absolute)++p.gather

end Prefix

end CompressorRecords.ShrinkBranch

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The owner scan takes four words in order, the dense-to-absolute motif table base, the role
table base, the selected side bit, and the output base for hidden or map owners. -/
def ownerBank (maps : Bool) : Fin 4 → Word w :=
  ![absolute,roleHead,(side.toNat : Word w),((layout X first).owner maps : Word w)]

/-- The resident arena and both input tables fit the address space, each input table lies
outside the arena, and six is representable as a word. -/
structure Areas : Prop where
  fit : (layout X first).endAddr < 2^w
  absoluteRoom : absolute.val+(shrinkMotifOrder X).length ≤ 2^w
  roleRoom : roleHead.val+4*DemandRAM.absoluteCount X ≤ 2^w
  absoluteApart : absolute.val+(shrinkMotifOrder X).length ≤ first ∨ (layout X first).endAddr ≤ absolute.val
  roleApart : roleHead.val+4*DemandRAM.absoluteCount X ≤ first ∨ (layout X first).endAddr ≤ roleHead.val
  tagFit : 6 < 2^w

variable {X first absolute roleHead} (space : Areas X first absolute roleHead)

variable (X first absolute roleHead) (maps : Bool)

/-- Certifies the three native scans, their ordered per-site resident directory, and
preservation outside the resident tables. The total charge is nine per resident and two per
packed site. -/
structure Built (m : Memory w) (p : Passes w) : Prop where
  owners : ShrinkResidentDirectory.Written X maps (ownerBank X first absolute roleHead side maps) side m p.owners
  clear : runSegment ((template SliceRAM.clearOps 0).instantiate w (fun _ => outputBank X first maps 3)).program 8
    (some 0) (p.mid m) (List.replicate (layout X first).sites []) = some p.clear
  collect : runSegment ((template collectPreimage 3).instantiate w (outputBank X first maps)).program 23
    (some 0) (p.cleared m) (List.replicate ((layout X first).size maps) []) = some p.collect
  directory : ShrinkHistoryRows.Directory (ShrinkResidentDirectory.oldOrder X maps) (ShrinkHistoryRows.packedOrder X)
    (ShrinkResidentDirectory.place X maps side) (outputBank X first maps) (p.final m)
  frame (x : ℕ) (hx : x < (layout X first).owner maps ∨ (layout X first).rows maps+(layout X first).size maps ≤ x) :
    p.final m x = m x
  charge : RAMBuckets.cost Report.probes p.all = 9*(layout X first).size maps + 2*(layout X first).sites

end CompressorRecords.ShrinkResidentRun

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ChainExecution
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Successive descriptor calls on one external write log -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM NativeGrid StackInterpreter
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (live)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (finish)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (fail)
noncomputable section

variable {w p r k : ℕ} (T : Template p r k)

def native (base : Memory w) (fuel : ℕ)
    : Option (Option (_root_.OAI.Computability.VPVNP.BurstRAM.Word w) × Stores w) → Bits.Word → Option (Option (_root_.OAI.Computability.VPVNP.BurstRAM.Word w) × Stores w)
  | some (some v,log), bits =>
    let P := (T.instantiate w (publicZero k w)).program
    (execute P fuel (P.start v) (memory base log) bits).map fun rep => (rep.result,storeEvents log rep.events)
  | _, _ => none

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ChainClock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial tape time for deterministic replay of a full candidate history -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM NativeGrid
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (publicZero)
noncomputable section

variable {p r k : ℕ}

def prepareRow (T : Template p r k) (q : RowInput p) :=
  ((q.2.2,q.2.1.1,feedBytes T (q.1,q.2.1.2)),q.2.2)

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleRankFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Probe addresses of the absolute-port rank scan

A ranking call reads the owner and pivot, reads the owner's count and then
scans the whole fixed-stride row, including its padding. Its only write is
the rank indexed by the visiting old port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRankRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRankRAM (preEvents)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRankRAM (walkEvents)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRankRAM (finalEvents)

variable {w : ℕ}

def exactEvents (p : Fin 6 → Word w) (cap : ℕ) (m : Memory w) (i : Word w) :=
  preEvents p m i ++ (walkEvents m (start p m i) cap ++ finalEvents p i (result p m i cap))

end CompressorRecords.PortRankRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleCertificates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native shrinking source packets with their cursor and data certificates -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan.Scheduled

open BurstRAM Compression PhaseRecipe ShrinkWidthFootprints

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : ShrinkInput.Run X T start m)

/-- The scheduled bundle stage has the stated source run and cursor limit, and its external
reads and writes stay within the respective shrinking regions. -/
def Certified (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w) (start lo : ℕ)
    (shape : DescriptorSpace.Shape) (step : ℕ) (origin : Expr) (j : Stage) (mem : Memory w)
    (rs : List (Report w)) : Prop :=
  Source X T start shape step origin j mem rs ∧ Checked (j.limit X start)
    (fun x ↦ lo ≤ x ∧ x < ShrinkInput.stop X start) (fun x ↦ start ≤ x ∧ x < ShrinkInput.stop X start) rs

end CompressorRecords.ShrinkBundlePlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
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

/-- The planned catalog visits for the eleven dense bundle stages at this shrinking substep. -/
abbrev entries := ShrinkBundlePlan.Scheduled.order.map (Stage.visit (shape B) i.val (exponent i) (origin B i))
abbrev earlier := BlockHeaderPlan.substep (shape B) i.val (.shrink (exponent i) (ShrinkBlockInputs.b i)) ++
  GreedyLevelPlan.visits (shape B) i.val (exponent i) (origin B i)

/-- Reindex a stage's position in the bundle order as a position in the matching visit list. -/
abbrev localIndex (j : Fin stages.length) : Fin (entries B i).length := Fin.cast (by simp [entries,stages]) j

end CompressorRecords.ShrinkBundlePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkGreedyHeaderValues
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The greedy workers' physical input header after a shrinking substep

The three header calls publish the selected input scalars, initialize_ the
next level and publish its array heads. The old incidence heads, table-zero
pointer and pitch lie outside those writes. All fields used by the shrinking
planner lie strictly below its first scratch address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkGreedyHeaderValues

open BurstRAM Compression DescriptorSpace BlockHeaderRun ShrinkBlockInputs
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
  (B : S.Templates) (i : Fin S.steps) {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g))
  (T : IncidenceDirectory w)

/-- The memory certificate can be transported through every native greedy
visit using only the write bound at the start of the scratch allocation. -/
structure Header (L : Layout) (first start : ℕ) (pub : Fin 5 → Word w) (st : Word w) (m : Memory w) : Prop where
  raw : ShrinkHeaderReads.Header i X T start L first m
  entry : LevelFields.Entry L first pub st m
  fieldsBelow : levelStart L (first+i.val)+60 < start
  pitchBelow : (pub 1-1).val < start
  strideFits : levelWords L < 2^w

end CompressorRecords.ShrinkGreedyHeaderValues

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two term-selection packets in the shrinking block calendar

The ordered packets correspond to the actual gather and selection visits
of the block planner. Each packet records the source program, complete
branch tapes, successor ordinals, and external read and write bounds.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermPackets

open BurstRAM BlockPlanner Compression ShrinkBlockInputs ShrinkInput PhaseRecipe SourceTransport
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps) (origin : Expr)

variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (s : X.ShrinkSelection B.shrink)
local notation "N" => ShrinkTermInputs.motifCount X
local notation "H" => ShrinkTermSelection.bundles X
local notation "Q" => ShrinkTermSelection.ranks (a i)
local notation "src" => demandHead (w := w) X start
local notation "dst" => termHead (w := w) X start

/-- The public operands of the demand gather or motif selector, using the actual pair bank or
the dense demand and term-table heads. -/
noncomputable def bank : (j : Stage) → Fin (visit B i origin j).worker.params → Word w
  | .gather => pairBank X T start
  | .select => TermWorker.motifData B.shrink finTwoEquiv SelectedScore.supplyOrder.entries w
      (ShrinkTermSelection.addr src dst 10)

/-- An empty tape per gather row, or the encoded selected term's tape per dense motif for the
selector. -/
noncomputable def choices : Stage → List (List Bool)
  | .gather => List.replicate (H*Q) []
  | .select => List.ofFn (ShrinkTermSelection.tapes B.shrink X s w)

/-- Running the selected worker with its physical bank from cursor zero on the given tapes
yields the indicated reports. -/
noncomputable def source (cap : ℕ) (j : Stage) (mem : Memory w) (bs : List (List Bool)) (rs : List (Report w)) : Prop :=
  let P := ((visit B i origin j).worker.table.instantiate w (bank B i origin X T start j)).program
  runSegment P cap (some 0) mem bs = some rs

/-- The allowed external read region for gathering demands or reading the dense demands and
selected term records. -/
def readable : Stage → ℕ → Prop
  | .gather => ShrinkDemandGather.ReadRegion H (pairBank X T start)
  | .select => fun x => (src).val ≤ x ∧ x < (dst).val+N*10

/-- The gather's output pair region or the selector's ten-word term rows, according to the
phase. -/
def writable : Stage → ℕ → Prop
  | .gather => ShrinkDemandGather.WriteRegion H Q (pairBank X T start)
  | .select => fun x => (dst).val ≤ x ∧ x < (dst).val+N*10

/-- The physical gather or selection run with its tapes, cursor sequence, motif report count,
memory footprint and probe bound. -/
structure PacketRun (cap : ℕ) (j : Stage) (mem : Memory w) (rs : List (Report w)) : Prop where
  run : source B i origin X T start cap j mem (choices (w := w) B i X s j) rs
  reads : Reads (readable i X T start j) (eventLog rs)
  writes : Writes (writable i X T start j) (eventLog rs)
  cursors : rs.map Report.result = (List.range' 1 N).map (fun k : ℕ => some (k : Word w))
  branches : branchPaths rs = choices (w := w) B i X s j
  count : rs.length = N
  probes : countProbes (eventLog rs) ≤ N * probeRate B j

end CompressorRecords.ShrinkTermPackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two shrinking term packets in the repeated online block

The gather occupies ordinal 20 of its shrinking substep, and the fused
term selector occupies ordinal 21. The stage occurrences retain the
original resetting instruction programs, physical operands, bit streams
and reports when placed into the global script.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkTermOnline

open BurstRAM BlockPlanner Compression Schedule DescriptorSpace ShrinkBlockInputs ShrinkTermPackets
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
local notation "A" => BlockProgram.script B

/-- The chronological phase ordinal of a term visit at a given block repetition, after the
initial sequence and earlier substeps. -/
def ordinal (iteration : ℕ) (j : Stage) :=
  (A).initial.length+iteration*(A).block.length+(BlockIndex.earlier B i).length+20+(localIndex B i j).val

end CompressorRecords.ShrinkTermOnline

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationSelectorRow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Inverting the term selector of a valid physical online row

Each successful burst advances the term worker by one ordinal, including
bursts recovered from an arbitrary accepting path. The directory guard
therefore forces the exact motif count. The admitted term and its entire
list of burst choices are then recovered from the actual source execution.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords CompressorRecords.SelectedTerms NetworkKernel BurstRAM
open CompressorRecords.Schedule CompressorRecords.Schedule.Online
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.Schedule.Online (exact_length)

variable {k : Type*} [Field k] {S : BlockSchedule k} {B : S.Templates}
  {A : Type*} [CommRing A] {f : B.Entry → A} {hf : B.IsSolution f}
  {a g b n w : ℕ} {X : State a g} {pass : StatePass A X b n} {o : PassOrigin B f hf pass}

variable {d initial phases : ℕ} {C : Catalog d} {plan : Config C initial phases} {ports : Ports w}

/-- Identify the installed source using just the selected catalog row
and its public operand words. -/
theorem WorkerInput.installed_of_words (I : WorkerInput o w) (r : Directory.Row d w)
    (code : C r.worker = TermWorker.motifPass (grid o).block (grid o).demandOrder.entries (grid o).e)
    (words : ∀ j, Directory.words C ports r.worker r.input j =
      TermWorker.motifData (grid o).block (grid o).demandOrder.entries (grid o).supplyOrder.entries w I.addr
        (Fin.cast (congrArg Schedule.Pass.params code) j)) : sourceTable C ports r = I.table :=
  same_table _ _ code words

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkCurrentBranch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The common physical prefix at a shrinking boundary

All terms have identical header reports, so the current packed graph
starts one deterministic prefix before any term is read. The branch at
its endpoint accepts precisely the typed shrinking terms and runs the
selected score and geometry construction for each one.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkCurrentBranch

open BurstRAM Compression Compression.ShrinkMotif BlockHeaderRun DescriptorSpace CurrentGraph
open PairSimulation.LocalHistory PairSimulation.TraversalRows PortRefresh.TraversalHeaders CursorBounds Filter
open scoped Classical Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps)
variable {g w : ℕ} (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g))

/-- The shrinking pass occurrence at the given substep and input state. -/
abbrev origin : PassOrigin B f hf (B.shrinkPassAt f hf i rfl X) := .shrink i rfl X
/-- The default selected term of this shrinking occurrence, used to describe the header shared
by every choice. -/
abbrev defaultTerm := defaultSelection (origin B f hf i X)
/-- The selected level with the default term and an empty choice stream, used for the common
header before branching. -/
abbrev beforeLevel := shrinkLevel B f hf i X (defaultTerm B f hf i X) []

variable (base positions blocks : ℕ)
local notation "L" => BlockProgram.layout B base positions blocks
variable (old new : Fin (BlockProgram.layout B base positions blocks).levels) (m : Memory w)
/-- The shrinking template's selector-bit count encoded at the host word width. -/
abbrev selectorWord (w : ℕ) : Word w := (B.shrink.selectorBits : Word w)

theorem scalarFit : 6 ≤ (L).shape.scalarFields := by change 6 ≤ 54; decide

attribute [local irreducible] BlockProgram.script BlockProgram.layout BlockHeaderRun.finalMemory
  PairSimulation.LocalHistory.defaultSelection

end CompressorRecords.ShrinkCurrentBranch

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorResidentGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical table capacity for the shrinking resident group

The old absolute and role arrays are bounded by table zero and the two
resident directories are bounded by table five. A fitted block workspace
therefore supplies the required disjoint ranges and represents the selected
score cell without word truncation.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM BlockPlanner PhaseRecipe DescriptorSpace
open ShrinkResidentRun ShrinkResidentLayout
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  {g w : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
variable (base : Word w) (positions blocks : ℕ)

/-- Natural address of the selected layout score cell at offset two in the shrinking term
arena. -/
abbrev scoreAddr {a g w : ℕ} (Y : State a (packingLaneBits a g)) (start : ℕ) :=
  SelectedArena.origin Y (ShrinkInput.termHead (w := w) Y start) (10 : Word w)+2

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotWindow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected slot program's exact ordinal interval in the full block -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkSlotCalendar

open BlockPlanner Compression ShrinkSlotPlan.Scheduled

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

/-- The slot interval follows the resident and slice phases of this exact
substep. The following metadata and pointer publishers are outside it. -/
def window : Window (BlockProgram.script B) (order.map (Stage.visit (plan B i))) where
  before := BlockIndex.earlier B i ++ ShrinkBlockInputs.beforeSlices B (space B) i (origin B i) ++
    ShrinkResidentsPlan.visits (selected B i) (BlockProgram.arena B i.val 5) (LevelFields.atLevel i.val)
      (ShrinkBundlePlan.absoluteCD i.val (ShrinkBlockInputs.a i) (origin B i)) (ShrinkBlockInputs.a i) ++
    BlockSlices.visits B (space B) i (origin B i) (BlockProgram.arena B i.val 1) (BlockProgram.arena B i.val 2)
  after := BlockMetadata.visits (space B) i.val B.recordLimit (slotDegree S) .shrink
      (.shrink (ShrinkBlockInputs.a i) (selected B i)) ++
    BlockProgram.termPointers i.val (selected B i).termBase (.lit (selected B i).termStride)
      (SelectedPlan.layout (selected B i)) (ShrinkBundlePlan.absoluteCD i.val (ShrinkBlockInputs.a i) (origin B i)) ++
    BlockDataHeads.visits B (space B) i (origin B i) (BlockProgram.arena B i.val 1)
      (BlockProgram.arena B i.val 2) (BlockProgram.arena B i.val 3) ++ BlockIndex.later B i
  block := by
    change BlockProgram.block B = _
    rw [BlockIndex.split_block B i,order_visits]
    simp only [BlockProgram.shrink,ShrinkBlockInputs.slots,plan,space,origin,selected,List.append_assoc]

end CompressorRecords.ShrinkSlotCalendar

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorResidentPacketGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Launching the resident directory group in the repeated block

The planner rereads its size, address and layout inputs before every native
stage. The current group writes only the fresh table and the six designated
header cells. The inputs therefore keep their physical values through all
twelve stages, even though each stage sees the preceding report log.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM BlockPlanner PhaseRecipe SourceTransport SourceOnline DescriptorSpace
open ShrinkResidentRun ShrinkResidentLayout
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  {g w : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
variable (base : Word w) (positions blocks t : ℕ)

/-- Uniform clock bound for resident packet scans obtained from the block script with worker
fuel 40. -/
def clock := scanCap (BlockProgram.script B) 40

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Checked online packets for a shrinking slot window

The twenty-two source scans retain their global catalog indices, public
banks, tapes and reports. Each report advances its cursor to the next
ordinal and all exclusive stops fit the allocated word. The fixed worker
instruction bound is 49 before adding the online dispatch overhead.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPackets

open BurstRAM BlockPlanner DescriptorSpace Schedule SlotLevel ShrinkSlots ShrinkSlotPlan.Scheduled
open scoped Fin.CommRing

variable {A : Script} (P : Plan) (W : Window A (order.map (Stage.visit P)))

theorem index_visit (i : Fin order.length) : A.visit (index P W i) = order[i.val].visit P := by
  simpa only [index,List.getElem_map,Fin.val_cast] using W.visit (Fin.cast (List.length_map (Stage.visit P)).symm i)

theorem index_worker (i : Fin order.length) : A.catalog (index P W i) = (order[i.val].visit P).worker :=
  congrArg BlockPlanner.Visit.worker (index_visit P W i)

variable {w : ℕ} (s : SlotLevel.Shape) (h : Heads) (chosen : Bool) (splitHead : ℕ) (dest : IncidenceDirectory w)

/-- The online packet for a slot worker, with its global index, physical bank, exclusive stop
and an empty choice stream at each cursor ordinal. -/
def packetVisit (i : Fin order.length) : SourceOnline.Visit A w :=
  let j := order[i.val]
  let v := j.visit P
  SourceOnline.Visit.ofWorker (index P W i) v.worker (index_worker P W i) (v.worker.pcs-1)
    0 (j.limit s : Word w) (j.bank s h chosen splitHead dest ∘ Fin.cast (j.params P))
    (List.replicate (j.limit s) [])

end CompressorRecords.ShrinkSlotPackets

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

/-- The public recipe for each role has the same operands as the physical
allocation. All planner loads consult the reference header below table zero. -/
def Evaluated (heads : Heads) (T : Allocation w n A) (abs layout : Word w) (cut : ℕ) (ref : Memory w)
    (D : ℕ → Prop) (pub : Fin 5 → Word w) (st : Word w) : Prop :=
  ∀ t, let v := SurvivingNative.visits T.subdiv heads t
    (v.initial.eval pub st ref = 0 ∧ v.stop.eval pub st ref = ((n*T.subdiv t : ℕ) : Word w) ∧
      (fun i ↦ (v.params i).eval pub st ref) = params T t abs layout) ∧
      HeaderOperands.Supported (fun x ↦ D x ∧ x < cut) pub st ref v

end CompressorRecords.SurvivingPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkCurrentResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
variable {ms ps : List (Packet (BlockProgram.script B) w)}

theorem room_between : head + 66 ≤ nxt := by
  have size : levelHeaderWords L = 66 := rfl
  simp only [levelStart, Nat.succ_mul, levelWords, size]
  omega

end CompressorRecords.ShrinkScheduledTail

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourteen selected-geometry visits on each admitted shrinking branch -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedTailPackets

open BurstRAM Compression ShrinkBlockInputs BlockPlanner DescriptorSpace Schedule SourceTransport
open scoped Fin.CommRing Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (base : Word w) (positions blocks t : ℕ)

/-- Total source calls for the selected geometry, including two one-shot score calls, eight
score calls per motif, and the four scans for placement, roles, and the child directory. -/
def selectedCalls {a g : ℕ} (X : State a (packingLaneBits a g)) :=
  (8*SelectedArena.motifs X+2)+(SelectedArena.positions X+(DemandRAM.oldCount X+
    (ShrinkPreimages.newCount X+ShrinkPreimages.oldCount X)))


end CompressorRecords.SelectedTailPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkPrefixCharge
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Traffic of the first thirty-six scheduled shrinking rows

The three header reports have a fixed charge. The greedy, placement,
bundle, term, and chosen-geometry workers use a bounded number of calls
and probes per old position. For the installed geometry group the two
score cursor conventions give the same events and number of calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledPrefix

open BurstRAM DescriptorSpace BlockPlanner PhaseRecipe Schedule SourceOnline Compression
open BlockHeaderRun ShrinkBlockInputs ScheduledRates ScheduledTrace
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps) {g w : ℕ}
variable (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X) (tape : List Bool)
variable (base : Word w) (positions blocks : ℕ) (old new : ℕ) (raw : Memory w)

/-- Total calls and probes for the three header publications of this shrinking substep. -/
def fixedHeaderRate := headerRate (BlockProgram.geometry B) (.shrink (a i) (b i))
/-- Per-old-position traffic coefficient for the first 36 shrinking visits, combining header
publication with the selected graph, term and geometry scans. -/
def prefixRate := fixedHeaderRate B i + selectedRate B (a i)

end CompressorRecords.ShrinkScheduledPrefix

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledCharges
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tapes and traffic of the three shrinking output windows

The native AB, surviving-width, ordered-slot and canonical-copy reports all
consume empty tapes. We count the calls of each scan and include the actual
copy reports in the bound per incoming wire position. The same statements
hold for the packet choices whenever the packets replay these reports.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledCharges

open BurstRAM Compression ShrinkBlockInputs ShrinkOutput ShrinkSliceSweep
open SlotLevel ShrinkSlots ShrinkSlotPlan.Scheduled
open scoped Classical Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (motif_le)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (packed_le)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} {δ : ℝ} (X : State (a i) (packingLaneBits (a i) g))
variable (ready : ShrinkMotif.Ready (2^(a i)) (Shrink.colors (a i)) (2^(b i)) δ) (sel : SelectedScore.Selection B X)
variable (term stride abs : Word w) (start : ℕ) {I : ShrinkABSliceRecipe.Inputs}
variable {pub : Fin 5 → Word w} {st : Word w} {ref m : Memory w} {first cap : ℕ} (width slotStart : ℕ)
variable (dst : IncidenceDirectory w) (r : TablesRun w)

local notation "sh" => levelShape (b := b i) X
local notation "role" => SelectedArena.roleBase X term stride
local notation "bank" => splitBank (b := b i) X B.shrink sel term (Fin.val stride) role width
local notation "slotHead" => heads sh role slotStart
local notation "Y" => X.shrinkNext B.shrink ready sel
local notation "src" => directory sh slotHead w
local notation "native" => r.remainder.slots
local notation "raw" => r.remainder.postWidths
local notation "copies" => CopyIncidence.reports Y src dst CopyIncidence.allColumns (after raw (eventLog (Build.Construction.all native)))
local notation "bs" => ShrinkRankSpace.Shape.B (ShrinkInput.plan X start)
local notation "ns" => ShrinkBundlePlan.thickCount (a i)
local notation "nt" => ShrinkBundlePlan.cap (a i)
local notation "nAB" => bs*(ns+nt+2*(ns*nt))
local notation "nWidth" => motifCount X*Allocation.stride bank
local notation "nSlot" => List.sum (List.map (Stage.limit sh) constructionOrder)
local notation "nCopy" => 3*(Fintype.card (State.Base Y)*2^(b i))+3*(State.positions Y*2^(b i))
local notation "allLogs" => r.reports++copies

/-- Counts, costs and choice tapes for the four report lists in Parts 6–8. -/
structure Accounted : Prop where
  abCount : r.intersections.length = nAB
  widthCount : r.remainder.widthRows.flatten.length = nWidth
  slotCount : (native).all.length = nSlot
  copyCount : (copies).length = nCopy
  abTapes : branchPaths r.intersections = List.replicate nAB []
  widthTapes : branchPaths r.remainder.widthRows.flatten = List.replicate nWidth []
  slotTapes : branchPaths (native).all = List.replicate nSlot []
  copyTapes : branchPaths copies = List.replicate nCopy []
  abCost : RAMBuckets.cost Report.probes r.intersections ≤ bs*(2*(ns+nt)+16*(ns*nt))
  widthCost : RAMBuckets.cost Report.probes r.remainder.widthRows.flatten = 18*nWidth
  slotCost : RAMBuckets.cost Report.probes (native).all = slotProbes sh
  copyCost : RAMBuckets.cost Report.probes copies = 9*(Fintype.card (State.Base Y)*2^(b i))+9*(State.positions Y*2^(b i))
  linear : RAMBuckets.cost Report.probes allLogs ≤ X.positions*rate (a i) (b i)

end CompressorRecords.ShrinkScheduledCharges

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running every shrinking visit from the common native selection state

At each reachable level the deterministic prefix leads to one fixed term
input memory. For any admitted selection the following native packet and all
of its deterministic continuations build and publish the actual output graph.
The full suffix has exactly the length prescribed by this script's window.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledRun

open BurstRAM Compression ShrinkBlockInputs BlockPlanner DescriptorSpace SourceOnline
open ShrinkOutput
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable (start positions blocks round : ℕ) (live : round < blocks)

/-- The destination level of shrink step `i` in a live block round, one level past its source. -/
def next : Fin (BlockProgram.layout B start positions blocks).levels :=
  ⟨(S.steps+1)*round+i.val+1,by
    change (S.steps+1)*round+i.val+1 < 1+(S.steps+1)*blocks
    have mul := Nat.mul_le_mul_left (S.steps+1) live
    rw [Nat.mul_succ] at mul
    have hi := i.isLt
    omega⟩

/-- The source level of shrink step `i` in a live block round, at offset `i.val` from the
round's first level. -/
def old : Fin (BlockProgram.layout B start positions blocks).levels :=
  ⟨(S.steps+1)*round+i.val,Nat.lt_of_succ_lt ((next B i start positions blocks round live).isLt)⟩

end CompressorRecords.ShrinkScheduledRun

end

end VPVNP
end Computability
end OAI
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

abbrev Paths := LiveProgram.PathsFrom P fuel st m (fun _ => True)

def admit (tapes : List (List Bool)) : Option (Paths P fuel st m) :=
  if h : ∃ logs, runSegment P fuel st m tapes = some logs ∧ endState st logs = none ∧ True
    then some ⟨tapes,h⟩ else none

theorem admit_iff (bs : List (List Bool)) (path : Paths P fuel st m) :
    admit P fuel st m bs = some path ↔ bs = path.val := by
  constructor
  · unfold admit
    split <;> simp
    exact fun h => congrArg Subtype.val h
  · rintro rfl
    rw [admit,dite_eq_left path.property]

def pathLogs (p : Paths P fuel st m) := Classical.choose p.property

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ReplayProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the full deterministic descriptor interpreter on binary inputs -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM NativeGrid StackInterpreter
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (publicZero)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (finish)
noncomputable section

variable {p r k : ℕ}

def acceptLog {w : ℕ} (x : Option (_root_.OAI.Computability.VPVNP.BurstRAM.Word w) × Stores w) : Option WriteBytes :=
  if x.1.isNone then some (_root_.OAI.Computability.MultitapeWeakETH.NativeGrid.writes x.2) else none

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryChildBank
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading keyed private child packets from the native chronological row -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression BurstRAM CompressorRecords DescriptorSpace PairSimulation LocalHistory
open TraversalRows TraversalRoles NetworkKernel DyadicBudget NodeArguments.ChildScan
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical Fin.CommRing
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

/-- The job list retains its unary ordinals while the operand reader receives the
same identifiers encoded at the native word width. -/
def tagChildren (children : HistorySite → List Tally) (q : (HistorySite × Bits.Word) × (List Bits.Word × Bits.Word)) :
    Option ChildResult :=
  let site := q.1.1
  let ids := children site
  let head := historyHeader B (site.1.1.1,site.1.2)
  some ((ids,NamedPackets.keys (head,ids),q.2.1),q.2.2)

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels levelLayer

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparseNode
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A polynomial tape call identifying a sparse leaf or producing both disjoint children -/

namespace OAI.Computability.MultitapeWeakETH.SparsePreparation

open IntegerMultiplication Code Bits Strip Staff Carry StackInterpreter BitInterpreter
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSProgram SparseDFSRefinement SparsePriorityProgram
open _root_.OAI.Computability.MultitapeWeakETH.LeafSyntax (records)
open scoped Classical
noncomputable section

attribute [local irreducible] StructuredCalls.compiled SparseDFSProgram.selectCurrent SparseDFSProgram.branch Selector.selectorCoefficient

def children (C D : ℕ) (q : Request) : Option (List _root_.OAI.Computability.IntegerMultiplication.Bits.Word) :=
  let after := selected C q
  bif after.1.val 23 then some (records (get (257 : Fin 1220) (call branch 256 (branchFuelAt D q,after)).2))
  else none

end
end OAI.Computability.MultitapeWeakETH.SparsePreparation
end

section
-- module Solutions.OAIQ684.VPVNP_PairRefreshDiagonalArguments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The refresh diagonal checker on the actual node buffers

For each direction the child contributes its original slot at the promoted
port. The parent contributes the segment at the recorded offset in its
external slot. The checked bits are exactly the diagonal arguments of the
degree-refresh local kernel. Independent parent and child arguments suffice.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.RefreshDiagonal

open Compression Compression.Refresh Compression.DegreeRefresh CompressorRecords
open NodeArguments RefreshMapOperands NetworkKernel
open BurstRAM.PrivateRAM PrimedCounter.GuessWord
open scoped Fin.CommRing

variable {a b l dH w pcs regs params : ℕ}
variable (X : State a (a+l)) (v : (X.Base × BitWord l) × Fin (2^a))
variable (P : SlotGraph (Fin (2^a)) dH) (hD : 1 < 2^a) (hd : dH+1 ≤ 2^b)
variable (internal : X.Base × BitWord l → Fin (2^a) × Fin dH → ℕ)

local notation "G" => splitSlots X
local notation "Y" => newState X P hD hd internal

/-- Natural operand addresses reduced to native private RAM words. The
incoming segment uses the offset of its actual source in the old bundle. -/
noncomputable def argumentPointers (A : Arena) (child parent : ℕ) : Pointers w where
  oldOut := (A.fieldAddress X (oldSite X v) child false v.2 : ℕ)
  externalOut := (A.fieldAddress Y (promotedSites v) parent false (refreshSlots hd (.inl 0)) +
    (PortRefresh.outgoingRecord G (bitWordFinEquiv a) (splitWidths X) (v,v.2)).offset : ℕ)
  oldIn := (A.fieldAddress X (oldSite X v) child true v.2 : ℕ)
  externalIn := (A.fieldAddress Y (promotedSites v) parent true (refreshSlots hd (.inl 0)) +
    (PortRefresh.incomingRecord G (bitWordFinEquiv a) (splitWidths X) (v,v.2)).offset : ℕ)

end PairSimulation.RefreshDiagonal

end VPVNP
end Computability
end OAI
end


