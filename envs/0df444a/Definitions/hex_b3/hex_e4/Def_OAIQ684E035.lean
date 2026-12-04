-- Prove2me | Definitions.hex_b3.hex_e4.Def_OAIQ684E035
-- name    : OAIQ684E035
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:32:25.447273+00:00
-- url     : https://prove2.me/theorems/b3e40a3d-97a1-5531-ba8f-9b9da480a3ae
-- title:
--   Definitions bundle OAIQ684E035 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 144 declarations of OpenAI's Lean: 67 definitions, 26 inductive types or structures and 51 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.NativeGrid.headerBits`, `OAI.Computability.MultitapeWeakETH.NativeGrid.refreshContext`, `OAI.Computability.MultitapeWeakETH.NativeGrid.refreshQuery`, `OAI.Computability.MultitapeWeakETH.NativeGrid.sharedHalf`, `OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.shrinkPlacement`, `OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Cut.PrefixFrame`, `OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Cut.afterChoice`, `OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Cut.before`, `OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.Framed`, `OAI.Computability.VPVNP.CompressorRecords.BundleGather.KeyRows`, `OAI.Computability.VPVNP.CompressorRecords.BundleGather.Stored`, `OAI.Computability.VPVNP.CompressorRecords.BundleGather.motifRow`, `OAI.Computability.VPVNP.CompressorRecords.BundleGather.thickRow`, `OAI.Computability.VPVNP.CompressorRecords.GreedyVisit.packetInput`, `OAI.Computability.VPVNP.CompressorRecords.GreedyVisit.packetReports`, `OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.intervalSegment`, `OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.terminalCore`, `OAI.Computability.VPVNP.CompressorRecords.PortRefresh.OperandInputs.Describes`, `OAI.Computability.VPVNP.CompressorRecords.PortRefresh.TraversalPlan.emitted`, `OAI.Computability.VPVNP.CompressorRecords.RefreshBefore.Before`, `OAI.Computability.VPVNP.CompressorRecords.RefreshCopyPackets.Copied`, `OAI.Computability.VPVNP.CompressorRecords.RefreshCopyPackets.CopyResult`, `OAI.Computability.VPVNP.CompressorRecords.RefreshCore.Built`, `OAI.Computability.VPVNP.CompressorRecords.RefreshCore.EntryState`, `OAI.Computability.VPVNP.CompressorRecords.RefreshCore.SelectedSplit`, `OAI.Computability.VPVNP.CompressorRecords.RefreshCore.StageRun`, `OAI.Computability.VPVNP.CompressorRecords.RefreshCore.finishWindow`, `OAI.Computability.VPVNP.CompressorRecords.RefreshCore.lists`, `OAI.Computability.VPVNP.CompressorRecords.RefreshCore.selectWindow`, `OAI.Computability.VPVNP.CompressorRecords.RefreshEmit.After`, `OAI.Computability.VPVNP.CompressorRecords.RefreshEmit.rawRate`, `OAI.Computability.VPVNP.CompressorRecords.RefreshHookRetained.LevelData`, `OAI.Computability.VPVNP.CompressorRecords.RefreshMapOperands.externalOffset`, `OAI.Computability.VPVNP.CompressorRecords.RefreshMapOperands.operandBase`, `OAI.Computability.VPVNP.CompressorRecords.RefreshPlacement.MetadataResult`, `OAI.Computability.VPVNP.CompressorRecords.RefreshPlacement.TailResult`, `OAI.Computability.VPVNP.CompressorRecords.RefreshPlacement.directory`, `OAI.Computability.VPVNP.CompressorRecords.RefreshPlacement.window`, `OAI.Computability.VPVNP.CompressorRecords.RefreshPrepare.Prepared`, `OAI.Computability.VPVNP.CompressorRecords.RefreshPrepare.window` and 53 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_HistoryRefreshQuery`, `MultitapeWeakETH_TerminalContraction`, `VPVNP_CompressorBlockMetadataShrinkReadback`, `VPVNP_CompressorBranchSegments`, `VPVNP_CompressorBundleTableReadback`, `VPVNP_CompressorDeterministicGroup`, `VPVNP_CompressorGreedyVisitWalk`, `VPVNP_CompressorNativePassRates`, `VPVNP_CompressorOnlineBranchCut`, `VPVNP_CompressorOnlineFootprint`, `VPVNP_CompressorPassIntervalData`, `VPVNP_CompressorPassRunIntervals`, `VPVNP_CompressorPrefixFrames`, `VPVNP_CompressorRecordGreedyInit`, `VPVNP_CompressorRecordRefreshAdmitted`, `VPVNP_CompressorRecordRefreshPrepareAllocation`, `VPVNP_CompressorRecordsBundleGather`, `VPVNP_CompressorRecordsController`, `VPVNP_CompressorRecordsDirectory`, `VPVNP_CompressorRecordsOnline`, `VPVNP_CompressorRecordsSelectedArena`, `VPVNP_CompressorRecordsSelectedScore`, `VPVNP_CompressorRecordsSelectedScoreRun`, `VPVNP_CompressorRecordsShrinkFrame`, `VPVNP_CompressorRecordsShrinkGreedy`, `VPVNP_CompressorRecordsShrinkGreedyLayout`, `VPVNP_CompressorRecordsShrinkOutputBuild`, `VPVNP_CompressorRefreshBeforeGroup`, `VPVNP_CompressorRefreshCopyGroup`, `VPVNP_CompressorRefreshCoreBuild`, `VPVNP_CompressorRefreshEmitAfter`, `VPVNP_CompressorRefreshEmitCost`, `VPVNP_CompressorRefreshGroupSplit`, `VPVNP_CompressorRefreshHookRetained`, `VPVNP_CompressorRefreshLevelDirectory`, `VPVNP_CompressorRefreshMapOperands`, `VPVNP_CompressorRefreshOperandInputs`, `VPVNP_CompressorRefreshPlacementPacket`, `VPVNP_CompressorRefreshPlacementResults`, `VPVNP_CompressorRefreshPrepareGroup`, `VPVNP_CompressorRefreshSelectorInput`, `VPVNP_CompressorRefreshSelectorPacket`, `VPVNP_CompressorRefreshSplitWindows`, `VPVNP_CompressorRefreshWindowRun`, `VPVNP_CompressorResidentGeometry`, `VPVNP_CompressorResidentNativeWalk`, `VPVNP_CompressorScheduledExecution`, `VPVNP_CompressorScheduledTraceData`, `VPVNP_CompressorSelectedTermWorker`, `VPVNP_CompressorSelectedTerms`, `VPVNP_CompressorSelectorSitePacket`, `VPVNP_CompressorShrinkBundlePlan`, `VPVNP_CompressorShrinkBundleWalk`, `VPVNP_CompressorShrinkForward`, `VPVNP_CompressorShrinkGeometryCharge`, `VPVNP_CompressorShrinkHeaderReads`, `VPVNP_CompressorShrinkOutputCharges`, `VPVNP_CompressorShrinkOutputHeaders`, `VPVNP_CompressorShrinkOutputRate`, `VPVNP_CompressorShrinkResidentPackets`, `VPVNP_CompressorShrinkScheduledRetention`, `VPVNP_CompressorShrinkScoreBounds`, `VPVNP_CompressorShrinkScoreOperands`, `VPVNP_CompressorShrinkScoreWalk`, `VPVNP_CompressorShrinkSelectedOutput`, `VPVNP_CompressorShrinkSelectedPlan`, `VPVNP_CompressorShrinkTablesPhysical`, `VPVNP_CompressorShrinkTermOnline`, `VPVNP_CompressorSlotCopyLayout`, `VPVNP_CompressorSourceGroups`, `VPVNP_CompressorSourceLaunch`, `VPVNP_CompressorSurvivingPass`, `VPVNP_CompressorSurvivingVisit`, `VPVNP_CompressorTermRowStart`, `VPVNP_CompressorTermWorkerDispatch`, `VPVNP_CompressorTermWorkerScan`, `VPVNP_CompressorWindowPackets`, `VPVNP_CompressorWorkspaceCore`, `VPVNP_CompressorWorkspaceIntervals`, `VPVNP_PairRefreshTraversalMapBody`, `VPVNP_PairShrinkHiddenParser`, `VPVNP_PairSimulationWorkspacePrefix`, `VPVNP_PairSimulationWorkspaceSelectorInterval`, `VPVNP_PairSimulationWorkspaceSelectorPost`, `VPVNP_PairSimulationWorkspaceWorkerCut`, `VPVNP_PairTraversalScanDirectory`.
--
--   **Imports.** It imports the bundles `OAIQ684E009`, `OAIQ684E010`, `OAIQ684E011` and `OAIQ684E012` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ684E015`; the statements `OAI.Computability.VPVNP.CompressorRecords.RefreshEmit.after_core`, `OAI.Computability.VPVNP.CompressorRecords.RefreshPlacement.install_metadata` and `OAI.Computability.VPVNP.CompressorRecords.RefreshSelector.mountBefore`; the proofs of `OAI.Computability.VPVNP.CompressorRecords.BlockSlices.ab_run`, `OAI.Computability.VPVNP.CompressorRecords.CurrentGraph.Current.publish`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.Run.classify_access`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.Run.preparation_footprints`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.build` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkRankArena.build`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra at commit 3344da5

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.ZMod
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
import Mathlib.NumberTheory.NumberField.Ideal.Basic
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
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Norm.Basic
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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyInit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Emitting greedy operand rows from the level's slot tables

Outgoing and incoming mate arrays are indexed by `vertex * degree + port`.
Each cell contains the packed vertex and port at the opposite incidence.
Displacements use the outgoing slot index. Labels use the vertex index.
The row initializer reads exactly one mate, obtains the neighbor by division,
and writes the one or four operand addresses used by the greedy visitor.

Registers 0–7 carry the vertex index, destination cursor, degree, outgoing
and incoming table bases, displacement base, assignment base and zero cell.
The finite public table holds the local slot numbers and is common to all
vertices and all compression levels of the same degree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.SlotGraph

variable {V : Type*} {N w d : ℕ}

theorem writeRow_stores (m : Memory w) (dest : Word w) (xs : List (Word w))
    (fit : dest.val + xs.length ≤ 2 ^ w) : Stores (writeRow m dest xs) dest xs := by
  induction xs generalizing m dest with
  | nil => trivial
  | cons v vs ih =>
    cases vs with
    | nil => simp [writeRow, Stores, writeMemory]
    | cons u us =>
      have hd : (dest + 1).val = dest.val + 1 :=
        next_val dest (by simp only [List.length_cons] at fit; omega)
      have hf : (dest + 1).val + (u :: us).length ≤ 2 ^ w := by
        simp only [hd, List.length_cons] at *; omega
      constructor
      · rw [writeRow, writeRow_outside _ _ _ _ hf (.inl (by omega))]
        simp [writeMemory]
      · exact ih _ _ hf

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsController
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native controller for the compressor's directory of stages

Each directory row contains a worker tag, initial and exclusive final cursors,
and a padded bank of public operands. The controller snapshots the row before
writing the active frame. Its five public words are the frame base, directory
base, ordinal cell, row-count cell, and dispatch-tag cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Controller

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w : ℕ}

theorem after_row_tag (g : ℕ) (pub : Fin 5 → Word w) (m : Memory w) :
    after m (rowReport g pub m).events (pub 4).val = m (rowBase g pub m).val := by
  rw [after_row]; simp [writeMemory]

theorem after_row_ordinal (g : ℕ) (pub : Fin 5 → Word w) (m : Memory w)
    (h : pub 2 ≠ pub 4) :
    after m (rowReport g pub m).events (pub 2).val = m (pub 2).val + 1 := by
  rw [after_row]; simp [writeMemory, Fin.val_ne_of_ne h]

theorem writes_at (dst : Word w) (v : ℕ → Word w) (m : Memory w) (k i n : ℕ)
    (lo : i ≤ k) (hi : k < i+n) (fit : i+n ≤ 2^w) :
    after m (writeEvents dst v i n) (dst+(k : Word w)).val = v k := by
  induction n generalizing m i with
  | zero => omega
  | succ n ih =>
    change after (writeMemory m (dst+(i : Word w)) (v i)) (writeEvents dst v (i+1) n) _ = _
    by_cases eqn : k = i
    · subst k
      rw [writes_outside]
      · simp [writeMemory]
      · intro t h₁ h₂ he
        have hx : (i : Word w) = (t : Word w) := add_left_cancel (Fin.ext he)
        have hv := congrArg Fin.val hx
        simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show i < 2^w by omega),
          Nat.mod_eq_of_lt (show t < 2^w by omega)] at hv
        omega
    · exact ih _ (i+1) (by omega) (by omega) (by omega)

/-- The first frame word is the exclusive stop. The remaining words are the
worker's padded parameter bank. All field values refer to the entry memory. -/
theorem after_row_frame (g : ℕ) (pub : Fin 5 → Word w) (m : Memory w) (i : Fin (g+1))
    (fit : g+1 ≤ 2^w) (ho : pub 0 + (i.val : Word w) ≠ pub 2)
    (ht : pub 0 + (i.val : Word w) ≠ pub 4) :
    after m (rowReport g pub m).events (pub 0 + (i.val : Word w)).val =
      field (rowBase g pub m + 2) m i.val := by
  rw [after_row]
  simp only [writeMemory, Fin.val_ne_of_ne ho, Fin.val_ne_of_ne ht, ↓reduceIte, frameMemory]
  exact writes_at _ _ _ _ 0 (g+1) (by omega) (by have := i.isLt; omega) (by omega)

/-- When a row is present, advancing its ordinal never wraps around. -/
theorem after_row_ordinal_val (g : ℕ) (pub : Fin 5 → Word w) (m : Memory w)
    (h : pub 2 ≠ pub 4) (active : m (pub 2).val < m (pub 3).val) :
    (after m (rowReport g pub m).events (pub 2).val).val = (m (pub 2).val).val+1 := by
  have ht := (m (pub 3).val).isLt
  have hl := Fin.lt_def.mp active
  rw [after_row_ordinal g pub m h, Fin.val_add, Fin.val_one',
    Nat.mod_eq_of_lt (show 1 < 2^w by omega), Nat.mod_eq_of_lt (by omega)]

end CompressorRecords.Controller

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native execution of a level-major descriptor directory

Every row supplies a worker tag, a starting cursor, an exclusive stop, and
a fixed-pitch parameter bank. The dispatcher executes the controller, then
the chosen worker for all its data calls, and then returns to the controller.
The row theorem composes an actual verified source run with any remaining
directory. Its cost is linear in the source calls plus probes and the row
count, with constants fixed by the catalog.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Directory

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {d w : ℕ} (C : Catalog d) (ports : Ports w)

theorem ready (m : Memory w) (i : Fin d) (fits : FrameFits C ports)
    (rowTag : m (rowBase C ports m).val = LiveStageLink.tagWord w i.succ) :
    Ready C i ports (words C ports i m) (bound C ports m) (prepared C ports m) := by
  have h (j : Fin (arity C+1)) : prepared C ports m (ports.activeFrame+(j.val : Word w)).val =
      Controller.field (rowBase C ports m+2) m j.val :=
    Controller.after_row_frame (arity C) ports.data m j fits.1 (fits.2 j).1 (fits.2 j).2
  refine ⟨(Controller.after_row_tag (arity C) ports.data m).trans rowTag, ?_, ?_⟩
  · simpa [stopWord, bound, Controller.field] using h 0
  · funext j
    exact h ⟨j.val+1, Nat.succ_lt_succ (j.isLt.trans_le (params_le_arity C i))⟩

end CompressorRecords.Schedule.Directory

end VPVNP
end Computability
end OAI
end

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

namespace IncidenceDirectory

theorem Represents.retain {T : IncidenceDirectory w} {X : State a l} {m m' : Memory w}
    (old : T.Represents X m) {limit : ℕ} (before : ∀ c, (T.column c).val+slotCount X ≤ limit)
    (frame : ∀ addr < limit, m' addr = m addr) : T.Represents X m' := by
  have atBase (c : Fin 6) (e : X.Base × Fin (2^a)) :
      m' (T.column c + basePort X e).val = m (T.column c + basePort X e).val := by
    apply frame; rw [Fin.val_add]; exact ((Nat.mod_le ..).trans_lt
      (Nat.add_lt_add_left (basePort_lt X e) _)).trans_le (before c)
  have atActual (c : Fin 6) (e : (X.Base × BitWord l) × Fin (2^a)) :
      m' (T.column c + actualPort X e).val = m (T.column c + actualPort X e).val := by
    apply frame; rw [Fin.val_add]; exact ((Nat.mod_le ..).trans_lt
      (Nat.add_lt_add_left (actualPort_lt X e) _)).trans_le (before c)
  exact ⟨fun e ↦ (atBase 0 e).trans (old.baseOut e), fun e ↦ (atBase 1 e).trans (old.baseIn e),
    fun e ↦ (atBase 2 e).trans (old.shift e),fun e ↦ (atActual 3 e).trans (old.actualOut e),
    fun e ↦ (atActual 4 e).trans (old.actualIn e),fun e ↦ (atActual 5 e).trans (old.width e)⟩

end IncidenceDirectory

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native online descriptor program

Stage zero launches the freshly constructed row. The data workers come
next, followed by the calendar and the row recipes. A data worker's
closing call returns to the calendar. A recipe's accepting call returns
to stage zero, which snapshots its actual output row. The calendar is the
only accepting terminal stage of the scheduled path.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {d initial phases w : ℕ} {C : Catalog d}

variable (plan : Config C initial phases)

local notation "q₀" => initial+phases

/-- From a recipe's actual destination and field values, the launcher
installs the computed start, stop and parameters. Address separation
protects the row and the two controller counters through the tag transfer. -/
theorem computed_ready (ports : Ports w) (m : Memory w) (j : Fin q₀) (i : Fin d)
    (st stop : Word w) (params : Fin (arity C) → Word w) (frame : Directory.FrameFits C ports)
    (ordTag : ports.ordinal ≠ ports.tag) (totalTag : ports.rows ≠ ports.tag)
    (dest : let pre := calendarMemory (d := d) ports m j
      (plan.recipes j).2.address ports.data (LevelCalendar.header (calendar plan) ports.data m) pre =
        Directory.rowBase C ports pre)
    (fields : let pre := calendarMemory (d := d) ports m j
      (plan.recipes j).2.words ports.data (LevelCalendar.header (calendar plan) ports.data m) pre =
        LiveStageLink.tagWord w i.succ :: st :: stop :: List.ofFn params)
    (room : (Directory.rowBase C ports m).val + (arity C+3) ≤ 2^w)
    (away : ∀ addr ∈ [ports.tag,ports.ordinal,ports.rows], addr.val < (Directory.rowBase C ports m).val ∨
      (Directory.rowBase C ports m).val + (arity C+3) ≤ addr.val) :
    let input := rowInput plan ports m j
    input ports.ordinal.val = m ports.ordinal.val ∧ input ports.rows.val = m ports.rows.val ∧
    Directory.start C ports input = st ∧
    Ready C i ports (fun u ↦ params (Fin.castLE (params_le_arity C i) u)) stop (Directory.prepared C ports input) := by
  let base := Directory.rowBase C ports m
  let pre := calendarMemory (d := d) ports m j
  let xs := LiveStageLink.tagWord w i.succ :: st :: stop :: List.ofFn params
  let data := Greedy.writeRow pre base xs
  let input := rowInput plan ports m j
  have hord : pre ports.ordinal.val = m ports.ordinal.val := by
    simp [pre,calendarMemory,writeMemory,Fin.val_ne_of_ne ordTag]
  have hcount : pre ports.rows.val = m ports.rows.val := by
    simp [pre,calendarMemory,writeMemory,Fin.val_ne_of_ne totalTag]
  have same {mem : Memory w} (he : mem ports.ordinal.val = m ports.ordinal.val) :
      Directory.rowBase C ports mem = base := by
    change ports.directory + mem ports.ordinal.val * _ = ports.directory + m ports.ordinal.val * _
    rw [he]
  have hd : input = writeMemory data ports.tag 0 := by
    dsimp only [input,rowInput,data,pre,xs]
    rw [dest,fields,same hord]
  have hlen : xs.length = arity C+3 := by simp [xs]
  have fit : base.val + xs.length ≤ 2^w := hlen ▸ room
  have keep (a : Word w) (ha : a ∈ [ports.tag,ports.ordinal,ports.rows]) :
      data a.val = pre a.val :=
    Greedy.writeRow_outside pre base xs a.val fit (hlen ▸ away a ha)
  have hiord : input ports.ordinal.val = m ports.ordinal.val := by
    rw [hd,writeMemory,ite_eq_right (Fin.val_ne_of_ne ordTag),keep _ (by simp),hord]
  have hitot : input ports.rows.val = m ports.rows.val := by
    rw [hd,writeMemory,ite_eq_right (Fin.val_ne_of_ne totalTag),keep _ (by simp),hcount]
  have stores : Greedy.Stores data base xs := Greedy.writeRow_stores pre base xs fit
  have read (k : ℕ) (hk : k < xs.length) : input (base+(k : Word w)).val = xs[k] := by
    have hsum : (base+(k : Word w)).val = base.val+k := by
      rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : k < 2^w),Nat.mod_eq_of_lt (by omega)]
    have ha := away ports.tag (by simp)
    change ports.tag.val < base.val ∨ base.val + (arity C+3) ≤ ports.tag.val at ha
    have hn : (base+(k : Word w)).val ≠ ports.tag.val := by rw [hsum]; omega
    rw [hd,writeMemory,ite_eq_right hn]
    exact stored_field stores ⟨k,hk⟩
  have hbase := same hiord
  have htag : input (Directory.rowBase C ports input).val = LiveStageLink.tagWord w i.succ := by
    rw [hbase]; simpa [xs] using read 0 (by omega)
  have hstart : Directory.start C ports input = st := by
    rw [Directory.start,hbase]; simpa [xs] using read 1 (by omega)
  have hstop : Directory.bound C ports input = stop := by
    rw [Directory.bound,hbase]; simpa [xs] using read 2 (by omega)
  have hp : Directory.words C ports i input = fun u ↦ params (Fin.castLE (params_le_arity C i) u) := by
    funext u
    have hu := u.isLt.trans_le (params_le_arity C i)
    change input ((Directory.rowBase C ports input + 2) + ((u.val+1 : ℕ) : Word w)).val = _
    rw [hbase, show (base+2)+((u.val+1 : ℕ) : Word w) = base+((u.val+3 : ℕ) : Word w) by push_cast; ring]
    have hk := read (u.val+3) (by omega)
    change input (base+((u.val+3 : ℕ) : Word w)).val =
      (LiveStageLink.tagWord w i.succ :: st :: stop :: List.ofFn params)[u.val.succ.succ.succ]'(by simp [hu]) at hk
    simp only [List.getElem_cons_succ,List.getElem_ofFn] at hk
    exact hk
  have hr := Directory.ready C ports input i frame htag
  rw [hp,hstop] at hr
  exact ⟨hiord,hitot,hstart,hr⟩

end CompressorRecords.Schedule.Online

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

theorem steps_le (w M : ℕ) : TermRecordScan.eventsPerRow G.block G.d G.e w M ≤
    G.stepConstant * (w + Nat.clog 2 (M+1) + 1) := by
  have hp := PayloadWrite.storedFuel_le G.block G.e w
  let l := Nat.clog 2 (M+1)
  have hsteps : TermRecordScan.eventsPerRow G.block G.d G.e w M ≤ G.stepConstant + 14*l + (4*G.e)*w := by
    dsimp only [TermRecordScan.eventsPerRow,TermRecordScan.prepFuel,stepConstant,l]
    ring_nf at hp ⊢
    omega
  have h14 : 14 ≤ G.stepConstant := by unfold stepConstant; omega
  have h4e : 4*G.e ≤ G.stepConstant := by unfold stepConstant; omega
  calc
    _ ≤ G.stepConstant + 14*l + (4*G.e)*w := hsteps
    _ ≤ G.stepConstant + G.stepConstant*l + G.stepConstant*w := Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ h14) _) (Nat.mul_le_mul_right _ h4e)
    _ = _ := by dsimp only [l] <;> ring

end Grid

/-- Common per-row call and probe charge for the two pass grids. -/
def phaseConstant (B : S.Templates) : ℕ := max (shrinkGrid B).charge (refreshGrid B).charge

end CompressorRecords.SelectedTerms

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedScore
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The established term readback predicate, over the actual filtered old arc list. -/
def Stored (s : Selection B X) (base : Fin (motifOrder X).length → Word w) (mem : Memory w) : Prop :=
  ∀ i, let m := (motifOrder X).entries i
    TermRecordScan.Fields B.shrink supplyOrder.entries demandMass_pos
      (X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth m) (s m).val (base i) mem

end CompressorRecords.SelectedScore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedScoreRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native selection of the actual shrinking layout

The two accumulators and the level's chosen-layout cell lie in the allocated
workspace. Each of eight coordinate passes visits the selected term rows in
motif order and reads the payload and repetition words directly.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedScore

open Compression BurstRAM PairSimulation.LocalHistory ShrinkMotif TermScores
open scoped Fin.CommRing Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

/-- Address of the term record for a motif at the given position in the physical score scan. -/
def headAt (L : Tables w) (i : Fin (motifOrder X).length) := rowBase L (TermScores.word i.val)

end CompressorRecords.SelectedScore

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

variable (termBase stride : Word w)

/-- Score-pass operands for the motif rows, selector bits, two consecutive score counters and
the layout-choice cell at offset two from the score origin. -/
def scoreTables (selectorBits : Word w) : TermScores.Tables w :=
  ⟨termBase,stride,Fin.ofNat _ (origin X termBase stride),selectorBits,Fin.ofNat _ (origin X termBase stride+2)⟩

end CompressorRecords.SelectedArena

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleGather
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recovering the two bundle numberings from the classified arc directory

The preimage pass stores original arc IDs. To rank one of them, gather the
keys at those IDs into a consecutive row and run the native rank scan on the
row. Both steps use the same actual arc order, including distinct parallel
arcs. Their order in memory can differ from their order by relative key.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather

open Compression Compression.PackingData BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open BundleLists Slots BundleRank

variable {V H Tag L : Type} {A n d c w N J : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)
variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)
variable (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w)

/-- The typed thick row is in the actual ID order used by the append scan. -/
def thickRow (b : _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.Port V Tag L d) : IncidentRow (fun a : P.ThickWire ↦ a.val.1) b :=
  incident ((ordinalEquiv P arcs site hA hn (.inl b)).trans (thickEquiv P b))

/-- The typed motif row has the same indices as the native row of original IDs. -/
def motifRow (b : _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.Port V Tag L d) : IncidentRow P.bundle b :=
  incident ((ordinalEquiv P arcs site hA hn (.inr b)).trans (motifEquiv P b))

end CompressorRecords.BundleGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selected layout, placement, role and child-directory visits

The two scores and chosen layout bit follow the strided term array.
Four placement columns and the absolute arc role rows follow. The
preimage collector appends old sites in their numeric order after clearing
a counter for each new site. The one-shot score stages return cursor one
after writing their result to its designated cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedPlan

open BurstRAM BurstRAM.PrivateRAM Compression BlockPlanner PhaseRecipe PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

variable (I : Inputs)

section Values

variable {a g : ℕ} (X : State a (packingLaneBits a g)) (p₀ : Fin 14 → Word w)
  (T : IncidenceDirectory w) (term : Word w) (pub : Fin 5 → Word w) (state : Word w) (m : Memory w)

local notation "ev" => Expr.eval pub state m

/-- Relates the evaluated input expressions to a shrinking state’s site, arc and motif counts,
term base, actual-out column and preliminary operands, and requires the term stride to fit
in a word. -/
structure Reads : Prop where
  sites : ev I.oldSites = ((ShrinkPreimages.oldCount X : ℕ) : Word w)
  nextSites : ev I.newSites = ((ShrinkPreimages.newCount X : ℕ) : Word w)
  slots : ev I.oldSlots = ((DemandRAM.oldCount X : ℕ) : Word w)
  motifs : ev I.motifs = ((SelectedArena.motifs X : ℕ) : Word w)
  term : ev I.termBase = term
  strideFit : I.termStride < 2^w
  oldOut : ev I.oldActualOut = T.actualOut
  prior : ∀ i, ev (I.preliminary i) = p₀ i

variable (read : Reads I X p₀ T term pub state m)

include read in
theorem score_head : ev (scoreBase I) = (SelectedArena.origin X term (I.termStride : Word w)
    : Word w) := by
  have ht : (term.val : Word w) = term := Fin.ext (Nat.mod_eq_of_lt term.isLt)
  simp [scoreBase, ev_add, ev_mul, ev_lit, read.term, read.motifs, SelectedArena.origin, ht,
    Nat.mod_eq_of_lt read.strideFit]

include read in
theorem roles_head : ev (roleBase I) = (SelectedArena.roleBase X term (I.termStride : Word w)
    : Word w) := by
  simp only [roleBase,placementBase,ev_add,ev_mul,ev_lit,score_head I X p₀ T term pub state m
    read,read.sites]
  simp [SelectedArena.roleBase, SelectedArena.placementBase, SelectedArena.positions,
    ShrinkPreimages.oldCount]

end Values
end CompressorRecords.SelectedPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A complete motif pass of the fixed native program

The native RAM starts at ordinal zero and returns the successor on every
admitted row. Its execution on a list of row tapes has the same final memory
as the five-call descriptor scan. Disjoint term rows preserve all demand
inputs as well as the descriptors already written.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM PrimedInputRAM TermRecordScan MotifGrid MotifBlocks MotifConversion MotifSelector
open scoped Fin.CommRing

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable {m d n w : ℕ} (order : Fin d ≃ D) (supply : Fin n ≃ S)

theorem addresses_strided (src dst srcStride termStride : ℕ) (hd : d ≤ srcStride) (hn : 2+n ≤ termStride)
    (hsep : src+m*srcStride ≤ dst) (hfit : dst+m*termStride < 2^w) :
    Addresses (strided m d n w src dst srcStride termStride hd hn hsep hfit)
      ![src,srcStride,dst,termStride] := fun i => strided_addresses w src dst srcStride termStride i.val

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAdmitted
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The native term choices of a degree refresh

Each port block's dense demand vector is read from its generated record. A single native
call at the block ordinal selects a fixed grid row, computes the repetition count and checks the admitted
supply payload. The successful bit streams biject with the actual branch choices of the
refresh. The width threshold is fixed before the number of blocks or the old widths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry MotifConversion
open NewSlots RefreshRAM
open scoped Fin.CommRing

variable {a a₀ g dH t bits : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH) (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K') (ties : Fin t ≃ Tie (2^a))

variable (X : State a (a+g)) (q : Fin 8 → BurstRAM.Word bits)
  (demandBase termBase : BurstRAM.Word bits) (stride : ℕ)

local notation "demand" => blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X)

variable (wide : 2+2^a*dH ≤ stride) (sep : demandBase.val + Fintype.card X.Base * 2^g * t ≤ termBase.val)
  (room : termBase.val + Fintype.card X.Base * 2^g * stride < 2^bits)
local notation "L" => termRows X demandBase termBase stride wide sep room

theorem termRows_source (s : X.Base × BitWord g) : (L).source (DemandScan.blocks X s) =
    DemandScan.rowBase X t demandBase s := by
  apply Fin.ext
  change (demandBase.val + (DemandScan.blocks X s).val * t) % _ =
    (demandBase + word ((DemandScan.blocks X s).val * t)).val
  rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]

/-- The supplied numerical rows are read by the exact term compiler. -/
theorem termInputs (m : Memory bits)
    (prepared : ∀ s, DemandPreparation.demandAt ties (DemandScan.rowBase X t demandBase s) m = demand s) :
    TermRecordScan.Inputs ties L (fun i => demand ((DemandScan.blocks X).symm i)) m := by
  intro i
  obtain ⟨s,rfl⟩ := (DemandScan.blocks X).surjective i
  rw [termRows_source]
  simpa only [Equiv.symm_apply_apply] using prepared s

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshPrepareAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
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

variable (X : State a (a+g)) (T : IncidenceDirectory bits) (a₀ dH t stride start : ℕ)

local notation "P" => plan X a₀ dH t stride start
local notation "Q" => Plan.scratch P bits
local notation "L" => (word (bits := bits) (2^g))
local notation "V" => Fintype.card X.Base
local notation "B" => V*2^g
local notation "N" => V*2^a*2^g
local notation "S" => N*2^a

theorem directory_layout (before : ∀ c : Fin 6, (T.column c).val+S ≤ start)
    (regions : RefreshRAM.Regions Q S) (droom : (P).demand ≤ 2^bits) :
    BundleDirectory.Layout (directoryWords Q L T.baseOut T.shift) (V*2^a) (2^g) := by
  let p := directoryWords Q L T.baseOut T.shift
  have ns : N ≤ S := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)
  have bn : V*2^a ≤ N := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g)
  have fixed (i : Fin 8) (h₂ : 2 ≤ i.val) (h₄ : i.val ≤ 4) : p i = Q i := by
    fin_cases i <;> first | rfl | simp at h₂ h₄
  refine ⟨ns.trans regions.fits,fun c u x y hc₁ hc₅ hu₂ hu₄ hx hy => ?_⟩
  have hu₀ : u ≠ 0 := by rintro rfl; simp at hu₂
  change (p c+x).val = (p u+y).val ↔ c=u ∧ x=y
  rw [fixed u hu₂ hu₄]
  have hafter := ((P).scratch_interval droom u hu₀ y (hy.trans_le ns)).1
  change start ≤ (Q u+y).val at hafter
  by_cases hread : c=1 ∨ c=5
  · rw [ite_eq_left hread] at hx
    have hbefore (i : Fin 6) : (T.column i+x).val < start :=
      (Nat.mod_le ((T.column i).val+x.val) _).trans_lt (by have := before i; have := hx.trans_le (bn.trans ns); omega)
    have hne : c ≠ u := by rcases hread with rfl | rfl <;> rintro rfl <;> simp at hu₂ hu₄
    have he : (p c+x).val ≠ (Q u+y).val := by
      rcases hread with rfl | rfl
      · exact Nat.ne_of_lt ((hbefore 0).trans_le hafter)
      · exact Nat.ne_of_lt ((hbefore 2).trans_le hafter)
    simp [he,hne]
  · rw [ite_eq_right hread] at hx
    have hn₁ : c.val ≠ 1 := fun h => hread (Or.inl (Fin.ext h))
    have hn₅ : c.val ≠ 5 := fun h => hread (Or.inr (Fin.ext h))
    rw [fixed c (by omega) (by omega)]
    exact regions.apart c u (by rintro rfl; simp at hc₁) hu₀ x y (hx.trans_le ns) (hy.trans_le ns)

/-- Packed prepass allocation. The six scalar end bounds on the old columns and one
total allocation bound replace all the per-cell separation conditions of the native scans. -/
theorem prepare_layout (before : ∀ c : Fin 6, (T.column c).val+S ≤ start) (room : (P).stop < 2^bits) :
    PrepareLayout X T a₀ dH t stride start := by
  have spos : 0 < N := by positivity
  have capPos : 0 < (P).capacity := Nat.mul_pos spos (Nat.two_pow_pos a₀)
  have regions := (P).scratch_regions room.le capPos
  have hs : 2^a ≤ (P).segments := Nat.le_mul_of_pos_left _ spos
  have hR : 2^g ≤ N := Nat.le_mul_of_pos_left _ (Nat.mul_pos Fintype.card_pos (Nat.two_pow_pos a))
  have ns : N ≤ S := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)
  have bn : V*2^a ≤ N := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g)
  have stopRoom : (P).supply < 2^bits := by
    dsimp only [Plan.stop,Plan.next,Plan.reverseSlot,Plan.targetPort] at room; omega
  have hsrc : start+7*S = (P).demand := rfl
  have hterm : (P).demand+B*t = (P).term := rfl
  have hsup : (P).term+B*stride = (P).supply := rfl
  change 2^a ≤ S at hs
  have hd : (Q 0).val = 2^a := by change (word (bits := bits) (2^a)).val = _; exact Nat.mod_eq_of_lt (by omega)
  have hr : (L).val = 2^g := Nat.mod_eq_of_lt (show 2^g < 2^bits by omega)
  have hm : (word (bits := bits) (P).demand).val = (P).demand := Nat.mod_eq_of_lt (by omega)
  have ht : (word (bits := bits) (P).term).val = (P).term := Nat.mod_eq_of_lt (by omega)
  have dir := directory_layout X T a₀ dH t stride start before regions (by omega)
  have low (c : Fin 6) (i : W bits) (hi : i.val < S) : (T.column c+i).val < start :=
    (Nat.mod_le ((T.column c).val+i.val) _).trans_lt (by have := before c; omega)
  have scratch (c : Fin 8) (hc : c ≠ 0) (j : W bits) (hj : j.val < S) :=
    (P).scratch_interval (by omega : (P).demand ≤ 2^bits) c hc j hj
  refine ⟨hd,hr,regions,dir,?_,?_,by rw [hm]; omega,?_,by rw [hm,ht]; omega,by rw [ht]; omega,?_⟩
  · intro i j hi hj
    have h := gather_index_lt (Q 0) L i V (by rw [hd]; exact Nat.two_pow_pos a) (by rw [hr]; exact Nat.two_pow_pos g)
      (by simpa only [hd,hr] using hi)
    rw [hd,hr] at h
    exact Nat.ne_of_lt ((low 5 _ h).trans_le (scratch 1 (by decide) j hj).1)
  · intro e j hj
    have he : (Fin.ofNat (2^bits) (IncidenceDirectory.baseOrder X e).val).val < S :=
      (Nat.mod_le ..).trans_lt ((IncidenceDirectory.baseOrder X e).isLt.trans_le (bn.trans ns))
    have ha := (scratch 1 (by decide) j hj).1
    exact ⟨Nat.ne_of_lt ((low 0 _ he).trans_le ha),Nat.ne_of_lt ((low 2 _ he).trans_le ha)⟩
  · intro c hc i hi
    exact Or.inl (by rw [hm]; exact (scratch c hc i hi).2)
  · intro c hc j hj b
    have upper := Nat.mul_le_mul_right stride b.isLt.le
    have hb : (P).term+b.val*stride < 2^bits := by omega
    rw [show (word (bits := bits) ((P).term+b.val*stride)).val = _ from Nat.mod_eq_of_lt hb]
    have ha := (scratch c hc j hj).2; omega

end CompressorRecords.PortRefresh.Allocation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshMapOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Operand slices of the degree-refresh map

The two old half-wires are stored independently at the child node. The
two external payloads and the internal expander halves belong to its parent
node. Both ends of an external segment use the prefix offset in the original
outgoing bundle, even when port translation permutes the incoming slots.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshMapOperands

open Compression Compression.Refresh Compression.DegreeRefresh NetworkKernel
open PairSimulation PairSimulation.NodeArguments PairSimulation.LocalHistory
open scoped Fin.CommRing

variable {a b l w : ℕ}

variable (X : State a (a+l)) (p : (X.Base × BitWord l) × Fin (2^a))
local notation "G" => splitSlots X
local notation "port" => bitWordFinEquiv a

variable {dH : ℕ} (P : SlotGraph (Fin (2^a)) dH) (hD : 1 < 2^a) (hd : dH+1 ≤ 2^b)
  (internal : X.Base × BitWord l → Fin (2^a) × Fin dH → ℕ)

local notation "Y" => newState X P hD hd internal

/-- The offset of port j's segment in the site's incoming or outgoing external bundle,
according to the direction bit. -/
def externalOffset (dir : Bool) (j : Fin (2^a)) : ℕ :=
  if dir then (PortRefresh.incomingRecord G port (splitWidths X) (p,j)).offset
  else (PortRefresh.outgoingRecord G port (splitWidths X) (p,j)).offset

/-- Every endpoint has its own physical operand pointer. The old half of a
tie uses its destination slot. The new external half uses its source port as
the segment index. Incoming expander halves use the reverse edge's port. -/
noncomputable def operandBase (A : Arena) (oldNode newNode : ℕ) :
    MapLookup.LabelField (Tie (2^a)) (Fin (2^a) × Fin dH) → ℕ
  | .inl (false,e) => A.fieldAddress X (oldSite X p) oldNode (!e.1) (tieTarget e)
  | .inl (true,e) => A.fieldAddress Y (promotedSites p) newNode (!e.1) (refreshSlots hd (.inl 0))
      + externalOffset X p (!e.1) (tieSource e)
  | .inr (false,e) => A.fieldAddress Y (promotedSites p) newNode false (refreshSlots hd (.inr (.inl e.2)))
  | .inr (true,e) => A.fieldAddress Y (promotedSites p) newNode true
      (refreshSlots hd (.inr (.inl (P.target e).2)))

end CompressorRecords.RefreshMapOperands

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshOperandInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Operand addresses for a selected refresh site

The child and parent carry independent private argument buffers. Their argument banks read
the old and new incidence widths, respectively. Both banks name the same physical site
ordinal. The four external segment heads describe independently oriented half-wires.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.OperandInputs

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PhaseRecipe NewSlots
open PairSimulation.NodeArguments RefreshMapOperands

variable {a b g dH w : ℕ} (I : Input) (pub : Fin 5 → W w) (state : W w) (m : Memory w)
  (X : State a (a+g)) (p : (X.Base × BitWord g) × Fin (2^a))
  (P : SlotGraph (Fin (2^a)) dH) (hD : 1 < 2^a) (hd : dH+1 ≤ 2^b)
  (internal : X.Base × BitWord g → Fin (2^a) × Fin dH → ℕ) (A : Arena) (child parent : ℕ)
  (old next : IncidenceDirectory w) (q : Fin 8 → W w) (demand term : W w)

local notation "Y" => newState X P hD hd internal
local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)

/-- The child and promoted parent expressions represent their actual arguments and incidence
directories. The parent site ordinal, lane count and segment, demand and term heads
evaluate to the specified live words. -/
structure Describes : Prop where
  childRep : ArgumentAddress.Represents pub state m I.child X (oldSite X p) old A child
  parentRep : ArgumentAddress.Represents pub state m I.parent Y (promotedSites p) next A parent
  site : (I.parent.siteOrd.eval pub state m).val = (O p).val
  lanes : (I.lanes.eval pub state m).val = 2^g
  offOut : I.offOut.eval pub state m = q 5
  offIn : I.offIn.eval pub state m = q 6
  widthOut : I.widthOut.eval pub state m = q 1
  widthIn : I.widthIn.eval pub state m = q 7
  demandBase : I.demandBase.eval pub state m = demand
  termBase : I.termBase.eval pub state m = term

end CompressorRecords.PortRefresh.OperandInputs

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBranchSegments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factoring a native compression pass at its term-selection row

Every surrounding descriptor scan has a verified run on empty choice tapes.
An accepting stream must follow those scans exactly. The selector row is
inverted on the actual intervening memory, and its source-worker inverse
recovers the selected term. Concatenation preserves the remaining native
calls, their reports and the memory used by the next compression level.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BranchSegments
open BurstRAM

variable {w : ℕ} {Q : Type*} {P : BurstRAM.Program w Q} {cap : ℕ}
variable {st : Option (Word w)} {m : Memory w}

namespace Cut

variable {I : Type*} (c : Cut P cap st m I)

/-- Prepend a forced part without adding an index to the selected terms. -/
def before (s : Segment P cap st m) (n : ℕ) (emptyBits : s.bits = List.replicate n [])
    (k : Cut P cap s.state s.memory I) : Cut P cap st m I where
  part i := s.append (k.part i)
  separate i j a b h := by
    change (s.bits ++ (k.part i).bits) ++ a = (s.bits ++ (k.part j).bits) ++ b at h
    simp only [List.append_assoc] at h
    exact k.separate i j _ _ (List.append_cancel_left h)
  cover bs rs run halt := by
    obtain ⟨_,tail,more,hb,_,hr,hh⟩ := (deterministic s n emptyBits).split run halt
    obtain ⟨i,rest,e⟩ := k.cover tail more hr hh
    exact ⟨i,rest,by simpa only [Segment.append,deterministic,List.append_assoc,e] using hb⟩

/-- Attach the forced output-directory scans for each selected term. -/
def afterChoice (k : ∀ i, Segment P cap (c.part i).state (c.part i).memory)
    (n : I → ℕ) (emptyBits : ∀ i, (k i).bits = List.replicate (n i) []) : Cut P cap st m I where
  part i := (c.part i).append (k i)
  separate i j a b h := by
    change ((c.part i).bits ++ (k i).bits) ++ a = ((c.part j).bits ++ (k j).bits) ++ b at h
    simp only [List.append_assoc] at h
    exact c.separate i j _ _ h
  cover bs rs run halt := by
    obtain ⟨i,tail,more,hb,_,hr,hh⟩ := c.split run halt
    obtain ⟨_,rest,e⟩ := (deterministic (k i) (n i) (emptyBits i)).cover tail more hr hh
    exact ⟨i,rest,by simpa only [Segment.append,deterministic,List.append_assoc,e] using hb⟩

end Cut
end CompressorRecords.BranchSegments

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineBranchCut
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native branch cuts of the fixed online descriptor table

The data bursts of a term row occur between three empty entering control
calls and one empty returning call. Every valid source tape selects a term,
and all terms use the same number of motifs. These facts distinguish the
terms even in the presence of arbitrary later native calls. The ordinary
descriptor rows are executed from the memory produced by each preceding row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online.Run

open BurstRAM BranchSegments

variable {w d initial phases : ℕ} {C : Catalog d} (plan : Config C initial phases) (ports : Ports w)
local notation "q" => initial + phases
local notation "prog" => program plan ports
local notation "tag" => LiveStageLink.tagWord w (calendarIndex d q)

variable {cap : ℕ} {m : Memory w} {state : Word w}

/-- Physical segment witnessing a valid interval of online rows with its original choice tapes
and report log. -/
def intervalSegment (bounds : ControlBounds plan cap (w := w)) (htag : m ports.tag.val = tag)
    (steps : List (Step d q w)) (h : Interval plan ports cap m steps) : Segment prog cap (some state) m where
  bits := intervalBits steps
  logs := intervalLog plan ports m steps
  run := by
    induction steps generalizing state m with
    | nil => rfl
    | cons s rest ih =>
      change runSegment _ _ _ _ (rowChoices s.row ++ intervalBits rest) = _
      rw [row_segment plan ports state m s.phase s.row h.1.input h.1.source htag bounds.tags h.1.active h.1.phase
        bounds.calendar h.1.recipeCap bounds.launch h.1.dataCap]
      rw [ih (state := 0) (by simp [post,writeMemory]) h.2]
      rfl

end CompressorRecords.Schedule.Online.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Memory agreement across online descriptor calls

The calendar, row recipe, launcher and closing worker call access the same
memory as the native source scans. Their writes end before the first level
header. In particular, a script can replay a source scan on the prepared
memory and carry its output into the next phase.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.OnlineFootprint

open BurstRAM DescriptorSpace BlockPlanner Schedule SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} (A : Script) (L : Layout) (base : Word w)
local notation "g₀" => arity (Script.catalog A)
local notation "P₀" => Workspace.ports (arity (Script.catalog A)) base
local notation "H" => levelStart L 0

variable (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base) (fit : levelStart L 0 < 2^w)

include hg hb fit in
theorem tag_before : (P₀).tag.val < H := by
  rw [(port_bounds A L base hg hb fit).2.2.1,first_level]
  simp only [directoryBase, plannerTag, frameBase]
  omega

include hg hb fit in
theorem calendar (m : Memory w) (j : Fin A.size) :
    Agree (H ≤ ·) m (after m (Online.calendarReport A.plan P₀ m j).events) := by
  rw [(Online.calendar_effect A.plan P₀ m j).2.1]
  intro a ha
  have hn := ne_of_gt ((tag_before A L base hg hb fit).trans_le ha)
  simp [writeMemory,hn]

include hg hb fit in
theorem recipe (j : Fin A.size) (s : Word w) (m : Memory w)
    (active : (m (P₀).ordinal.val).val < directoryRows L) :
    Agree (H ≤ ·) m (after m (Online.recipeReport A.plan P₀ j s m).events) := by
  let R := (A.phase j).recipe
  have bound : (R.address (P₀).data s m).val + (g₀+3) ≤ H := by
    rw [PhaseRecipe.recipe_address]
    exact row_bound A L base hg hb fit m active
  rw [(Online.recipe_effect A.plan P₀ j s m).2.1]
  intro a ha
  have hn := ne_of_gt ((tag_before A L base hg hb fit).trans_le ha)
  change m a = writeMemory (Greedy.writeRow m (R.address (P₀).data s m) (R.words (P₀).data s m)) (P₀).tag 0 a
  rw [writeMemory,ite_eq_right hn,← RowRecipe.after_row]
  exact (RowRecipe.row_outside R (P₀).data s m (bound.trans fit.le) a (.inr (bound.trans ha))).symm

include hg hb fit in
theorem launch (m : Memory w) :
    Agree (H ≤ ·) m (after m (Online.launchReport A.catalog A.size P₀ m).events) := by
  rw [(Online.launch_effect (C := A.catalog) (initial := A.initial.length)
    (phases := A.block.length) P₀ m).2.1]
  intro a ha
  obtain ⟨_,ho,_,hf⟩ := port_bounds A L base hg hb fit
  have ord : (P₀).ordinal.val < H := by
    rw [ho,first_level]
    simp only [directoryBase, plannerTag, frameBase]
    omega
  exact (Controller.after_row_outside g₀ (P₀).data m a (ne_of_gt (ord.trans_le ha))
    (ne_of_gt ((tag_before A L base hg hb fit).trans_le ha)) (fun i => ne_of_gt ((hf i).trans_le ha))).symm

include hg hb fit in
/-- The source worker enters with the same contents at every level address
as at entry to the calendar. -/
theorem prepared (m : Memory w) (j : Fin A.size) (active : (m (P₀).ordinal.val).val < directoryRows L) :
    Agree (H ≤ ·) m (Directory.prepared A.catalog P₀ (Online.rowInput A.plan P₀ m j)) := by
  let pre := Online.calendarMemory (d := A.size) P₀ m j
  let state := LevelCalendar.header (Online.calendar A.plan) (P₀).data m
  let input := Online.rowInput A.plan P₀ m j
  obtain ⟨_,ho,ht,_⟩ := port_bounds A L base hg hb fit
  have diff : (P₀).ordinal.val ≠ (P₀).tag.val := by omega
  have active' : (pre (P₀).ordinal.val).val < directoryRows L := by
    simpa only [pre,Online.calendarMemory,writeMemory,diff,↓reduceIte] using active
  have hc := calendar A L base hg hb fit m j
  rw [(Online.calendar_effect A.plan P₀ m j).2.1] at hc
  have hr := recipe A L base hg hb fit j state pre active'
  rw [(Online.recipe_effect A.plan P₀ j state pre).2.1] at hr
  have hl := launch A L base hg hb fit input
  rw [(Online.launch_effect (C := A.catalog) (initial := A.initial.length)
    (phases := A.block.length) P₀ input).2.1] at hl
  exact fun a ha => (hc a ha).trans ((hr a ha).trans (hl a ha))

end CompressorRecords.OnlineFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceLaunch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical launch certificate for the current script phase -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM Schedule BlockPlanner DescriptorSpace

variable {w : ℕ} (A : Script) (base : Word w)

/-- Actual stage operands depend on the current memory. Choice strings and
the worker's private clock are supplied by the source scan. -/
def evaluated (m : Memory w) (j : Fin A.size) (fuel : ℕ) (bits : List (List Bool)) : Visit A w :=
  ⟨j,fuel,A.operand base m j (A.visit j).initial,A.operand base m j (A.visit j).stop,
    fun i => A.operand base m j ((A.visit j).params i),bits⟩

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleTableReadback
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Typed readback of the complete rectangular bundle key table

The ID rows in the post-memory of the native append pass supply the addresses
for the complete key-gathering schedule. Every live cell of the resulting
rectangle contains the key of the corresponding thick wire or motif. The
whole schedule costs four calls-plus-probes per original arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather

open Compression Compression.PackingData BurstRAM BundleLists BundleRank BundleKeys

variable {V H Tag L : Type} {n d c A w N J : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)
variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)

/-- The mathematical ID rows held in the physical count and row arrays. -/
def Stored (p : Fin 6 → Word w) (mem : Memory w) : Prop :=
  ∀ b : Bucket V Tag L d, let u := Fin.ofNat (2^w) (bucketIndex site b).val
    rowRepresents mem (countAt p u) (rowAt p u) (arcList P arcs site b)

variable (p : Fin 6 → Word w) (keys out widths : Word w)
local notation "T" => table A n d c p keys out widths

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- Physical table readback directly in terms of the original typed arcs. -/
def KeyRows (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w) (initial final : Memory w) : Prop :=
  ∀ (b : Bucket V Tag L d) (i : Fin (arcList (w := w) P arcs site b).length),
    final ((T).outStart (bucketIndex site b).val+i.val) =
      initial (keys.val+(arcs (ordinalEquiv P arcs site hA hn b i).val).val)

end CompressorRecords.BundleGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedyLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fresh storage for the shrinking step's color and tag assignments

Both directed mate arrays and the original lane displacement stay in the
input incidence directory. New storage contains the two complete assignment
directories, one projected tag per outgoing base port, and a shared zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy

variable {w a l : ℕ}

theorem basePort_lt (X : State a l) (e : X.Base × Fin (2 ^ a)) :
    (IncidenceDirectory.basePort (w := w) X e).val < Fintype.card X.Base * 2 ^ l * 2 ^ a := by
  rw [IncidenceDirectory.basePort_number]
  have h := (IncidenceDirectory.baseOrder X e).isLt
  exact (Nat.mod_le _ _).trans_lt (h.trans_le (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l))))

theorem actualPort_lt (X : State a l) (e : (X.Base × BitWord l) × Fin (2 ^ a)) :
    (IncidenceDirectory.actualPort (w := w) X e).val < Fintype.card X.Base * 2 ^ l * 2 ^ a := by
  rw [IncidenceDirectory.actualPort_number]
  exact (Nat.mod_le _ _).trans_lt (IncidenceDirectory.actualOrder X e).isLt

theorem OldBelow.preserve {X : State a l} {T : IncidenceDirectory w} {origin : ℕ}
    {m post : Memory w} (h : OldBelow X T origin) (rep : T.Represents X m)
    (frame : ∀ z < origin, post z = m z) : T.Represents X post := by
  constructor
  · intro e; exact (frame _ (h.cell 0 _ (basePort_lt X e))).trans (rep.baseOut e)
  · intro e; exact (frame _ (h.cell 1 _ (basePort_lt X e))).trans (rep.baseIn e)
  · intro e; exact (frame _ (h.cell 2 _ (basePort_lt X e))).trans (rep.shift e)
  · intro e; exact (frame _ (h.cell 3 _ (actualPort_lt X e))).trans (rep.actualOut e)
  · intro e; exact (frame _ (h.cell 4 _ (actualPort_lt X e))).trans (rep.actualIn e)
  · intro e; exact (frame _ (h.cell 5 _ (actualPort_lt X e))).trans (rep.width e)

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing the shrinking placement directory from the old incidence table

The tag extraction visits the old outgoing slots and initializes the zero
operand. A color scan and an offset scan then fill their disjoint fresh
directories. The full old displacement word remains available to the
placement worker, while the offset worker sees only the projected tag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy
open scoped Fin.CommRing

variable {w a g : ℕ}

namespace Run

variable {X : ShrinkingState a g} {T : IncidenceDirectory w} {origin : ℕ} {m : Memory w}
variable (r : Run X T origin m)

theorem incidence : T.Represents X r.post := r.old.preserve r.input r.below

end Run

theorem Run.directory {X : ShrinkingState a g} {T : IncidenceDirectory w} {origin : ℕ} {m : Memory w}
    (r : Run X T origin m) : Shrink.Directory X.slots X.baseIndex
      (column r.post (CursorRAM.encode w (colorBase origin)))
      (column r.post (CursorRAM.encode w (offsetBase origin (Fintype.card X.Base) a)))
      (column r.post T.baseOut) (column r.post T.shift) := by
  let n := Fintype.card X.Base
  have hc := colorFits origin n a w Fintype.card_pos r.room
  have hb := bounds origin n a
  change origin + n ≤ _ ∧ _ at hb
  have hroom : greedyStop origin n a < 2 ^ w := r.room
  have hf := r.old.laneFits (by omega : origin < 2 ^ w)
  constructor
  · intro x
    rw [column, r.color_at]
    apply Nat.mod_eq_of_lt
    exact ((orderedDyadicPacking X.slots X.baseIndex).color x).isLt.trans_le (Nat.succ_le_of_lt hc)
  · intro x
    rw [column, r.offset_at, tagWord_val]
  · intro x i
    change (r.post (T.baseOut + IncidenceDirectory.basePort X (x,i)).val).val = _
    rw [r.incidence.baseOut, IncidenceDirectory.basePort_number, Shrink.join, ← IncidenceDirectory.baseOrder_val]
    exact Nat.mod_eq_of_lt ((IncidenceDirectory.baseOrder X _).isLt.trans_le (r.old.baseFits.trans (by omega)))
  · intro x i
    change (r.post (T.shift + IncidenceDirectory.basePort X (x,i)).val).val = _
    rw [r.incidence.shift]
    exact Nat.mod_eq_of_lt ((bitWordFinEquiv _ _).isLt.trans_le (Nat.pow_le_pow_right (by decide) hf))


end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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


section Readback

variable {step a shape origin} {g w : ℕ} (X : State a (packingLaneBits a g))
variable {pub : Fin 5 → Word w} {state : Word w} {m : Memory w} {T : IncidenceDirectory w} {start : ℕ}

local notation "ev" => Expr.eval pub state m
local notation "Z" => ShrinkInput.plan X start
local notation "q" => ShrinkRankSpace.Shape.collectBank (ShrinkInput.plan X start) w
local notation "sh" => ShrinkInput.placementBank X T start
local notation "rankWord" => (Fin.ofNat (2^w) (ShrinkRankSpace.Shape.ranks (ShrinkInput.plan X start)))
local notation "W" => ShrinkInput.widthBase X start
local notation "scatter" => ShrinkWidthArena.scatterBank T q rankWord W
local notation "prefix" => ShrinkWidthArena.prefixBase X q W

variable (h : Reads X shape step origin pub state m start T)

include h in
theorem end_heads (fit : (Z).stop < 2^w) :
    ev (prefixStart step a origin) = (prefix : Word w) ∧
    ev (totalStart step a origin) = ((prefix+2*((Z).B*(Z).Q) : ℕ) : Word w) ∧
    ev (abStart step a origin) = (ShrinkWidthArena.abBase X q W : Word w) := by
  have v := head_values X h
  have stride := ((Z).values T sh Fintype.card_pos fit).stride
  have p : ev (prefixStart step a origin) = (prefix : Word w) := by
    rw [prefixStart,eval_add,v.sorted,eval_mul,eval_lit,v.blockSize,← Nat.cast_mul,← Nat.cast_add,
      ShrinkWidthArena.prefixBase,stride]
  have t : ev (totalStart step a origin) = ((prefix+2*((Z).B*(Z).Q) : ℕ) : Word w) := by
    rw [totalStart,eval_add,p,eval_mul,eval_lit,v.blockSize,← Nat.cast_mul,← Nat.cast_add]
  refine ⟨p,t,?_⟩
  rw [abStart,eval_add,t,v.bucketCount,← Nat.cast_add,ShrinkWidthArena.abBase,stride]

include h in
theorem term_input (fit : (Z).stop < 2^w) :
    ShrinkTermRecipe.Describes (termInputs step a origin) X pub state m scatter (ShrinkWidthArena.abBase X q W) :=
  ⟨h.vertices,h.degree,h.lanes,h.residual,(head_values X h).sorted,rfl,(end_heads X h fit).2.2⟩

end Readback

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPrefixFrames
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Low-memory frames for arbitrary finite native prefixes

A partial successful execution may stop inside a pass with no accepting
extension. The frame invariant covers such prefixes directly. Once a
complete choice segment has been consumed, the same test continues in
its actual successor state and memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BranchSegments

open BurstRAM SourceBankFrame Compression

variable {w cap lo : ℕ} {Q : Type*} {P : BurstRAM.Program w Q} {st : Option (Word w)} {m : Memory w}

namespace Cut

/-- Low-memory stability of each branch and each successful prefix of the branch cut, including
prefixes ending before branch selection completes. -/
structure PrefixFrame {I : Type*} (c : Cut P cap st m I) (lo : ℕ) : Prop where
  parts : ∀ i, Stable lo m (c.part i).logs
  «prefix» : ∀ bs rs, runSegment P cap st m bs = some rs →
    Stable lo m rs ∨ ∃ i tail, bs = (c.part i).bits ++ tail

theorem partial_empty (n : ℕ) {logs rs : List (Report w)} {bs : List (List Bool)}
    (empty : runSegment P cap st m (List.replicate n []) = some logs) (frame : Stable lo m logs)
    (run : runSegment P cap st m bs = some rs) : Stable lo m rs ∨ ∃ tail, bs = List.replicate n [] ++ tail := by
  induction n generalizing st m logs rs bs with
  | zero => exact Or.inr ⟨bs,rfl⟩
  | succ n ih =>
    simp only [List.replicate_succ] at empty ⊢
    cases st with
    | none => contradiction
    | some a =>
      cases bs with
      | nil =>
        cases Option.some.inj run
        exact Or.inl trivial
      | cons b bs =>
        rw [runSegment] at empty run
        cases he : execute P cap (P.start a) m [] with
        | none => simp [he] at empty
        | some x =>
          cases hb : execute P cap (P.start a) m b with
          | none => simp [hb] at run
          | some y =>
            obtain ⟨rfl,rfl⟩ := execute_empty_forces he hb
            simp only [he,Option.map_eq_some_iff] at empty run
            obtain ⟨more,hm,rfl⟩ := empty
            obtain ⟨rest,hr,rfl⟩ := run
            rcases ih hm frame.2 hr with f | ⟨tail,ht⟩
            · exact Or.inl ⟨frame.1,f⟩
            · exact Or.inr ⟨tail,congrArg (List.cons []) ht⟩

/-- An arbitrary finite run either preserves all reserved low cells or
has already consumed the entire forced interval. -/
theorem deterministic_prefix (s : Segment P cap st m) (n : ℕ) (quiet : s.bits = List.replicate n [])
    (frame : Stable lo m s.logs) {bs rs} (run : runSegment P cap st m bs = some rs) :
    Stable lo m rs ∨ ∃ tail, bs = s.bits ++ tail := by
  rw [quiet]
  exact partial_empty n (quiet ▸ s.run) frame run

theorem PrefixFrame.deterministic (s : Segment P cap st m) (n : ℕ) (quiet : s.bits = List.replicate n [])
    (stable : Stable lo m s.logs) : (Cut.deterministic s n quiet).PrefixFrame lo := by
  refine ⟨fun _ => stable,fun bs rs run => ?_⟩
  exact (deterministic_prefix s n quiet stable run).imp id fun ⟨t,ht⟩ => ⟨(),t,ht⟩

variable {I : Type*} {c : Cut P cap st m I}

theorem PrefixFrame.bind (h : c.PrefixFrame lo) {J : I → Type*}
    {k : ∀ i, Cut P cap (c.part i).state (c.part i).memory (J i)}
    (hk : ∀ i, (k i).PrefixFrame lo) : (c.bind k).PrefixFrame lo := by
  refine ⟨fun i => (h.parts i.1).append ((hk i.1).parts i.2),fun bs rs run => ?_⟩
  rcases h.prefix bs rs run with stable | ⟨i,tail,rfl⟩
  · exact Or.inl stable
  · rw [PrimedSchedule.runSegment_append,(c.part i).run] at run
    change (runSegment P cap (c.part i).state (c.part i).memory tail).map _ = some rs at run
    obtain ⟨more,rest,rfl⟩ := Option.map_eq_some_iff.mp run
    rcases (hk i).prefix tail more rest with f | ⟨j,t,ht⟩
    · exact Or.inl ((h.parts i).append f)
    · exact Or.inr ⟨⟨i,j⟩,t,by simp only [ht,Cut.bind,Segment.append,List.append_assoc]⟩

theorem PrefixFrame.before (s : Segment P cap st m) (n : ℕ) (quiet : s.bits = List.replicate n [])
    (stable : Stable lo m s.logs) {k : Cut P cap s.state s.memory I} (hk : k.PrefixFrame lo) :
    (Cut.before s n quiet k).PrefixFrame lo := by
  have joined := (PrefixFrame.deterministic s n quiet stable).bind (fun _ : Unit => hk)
  refine ⟨fun i => joined.parts ⟨(),i⟩,fun bs rs run => ?_⟩
  exact (joined.prefix bs rs run).imp id fun ⟨z,tail,ht⟩ => ⟨z.2,tail,ht⟩

theorem PrefixFrame.afterChoice (h : c.PrefixFrame lo) (k : ∀ i, Segment P cap (c.part i).state (c.part i).memory)
    (n : I → ℕ) (quiet : ∀ i, (k i).bits = List.replicate (n i) [])
    (stable : ∀ i, Stable lo (c.part i).memory (k i).logs) : (c.afterChoice k n quiet).PrefixFrame lo := by
  have joined := h.bind fun i => PrefixFrame.deterministic (k i) (n i) (quiet i) (stable i)
  refine ⟨fun i => joined.parts ⟨i,()⟩,fun bs rs run => ?_⟩
  exact (joined.prefix bs rs run).imp id fun ⟨z,tail,ht⟩ => ⟨z.1,tail,ht⟩

end Cut

namespace ExecutionTrace

variable {R : Type*} [CommSemiring R] {a g b n : ℕ} {X : State a g} {E : StateExecution R b n X}

/-- The local frame proof required at each actual pass and terminal close. -/
def Framed {a g b n : ℕ} {X : State a g} {E : StateExecution R b n X} {st m}
    (t : ExecutionTrace P cap E st m) (lo : ℕ) : Prop :=
  match t with
  | .done s _ _ _ => Stable lo m s.logs
  | .more c next => c.PrefixFrame lo ∧ ∀ i, Framed (next i) lo

end ExecutionTrace
end CompressorRecords.BranchSegments

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWorkspaceIntervals
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framed descriptor intervals and the terminal calendar call -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Schedule BranchSegments BlockPlanner DescriptorSpace
open scoped Fin.CommRing

variable {w cap : ℕ}

namespace OnlineWorkspace

variable (A : Script) (pub : Fin 11 → Word w)
local notation "pt" => Workspace.ports (arity A.catalog) (pub 2)
local notation "prog" => program A.plan pub
variable {m : Memory w} (bounds : Online.Run.ControlBounds A.plan cap (w := w))
variable (htag : m (Workspace.ports (arity A.catalog) (pub 2)).tag.val =
    LiveStageLink.tagWord w (Online.calendarIndex A.size A.size)) (steps : List (Online.Run.Step A.size A.size w))
variable (valid : Online.Run.Interval A.plan (Workspace.ports (arity A.catalog) (pub 2)) cap m steps)
variable (stable : SourceBankFrame.Stable ((pub 2).val+6) m (Online.Run.intervalLog A.plan (Workspace.ports (arity A.catalog) (pub 2)) m steps))
variable (bank : Workspace.Installed (arity A.catalog) (pub 2) m)

/-- Run the chronological interval obtained from the actual source packets by
`SourceOnline.interval_stable`, reading the six stable pointers on every call. -/
def intervalSegment : Segment prog (cap+24) (some 0) m :=
  framedSegment A.plan pub (Online.Run.intervalSegment A.plan pt bounds htag steps valid) (stable.banks bank)

end OnlineWorkspace
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWorkspaceCore
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source reports of actual framed descriptor intervals

The six pointer reads are charged once per source call. The core clock can
be smaller than the clock of the framed table. Along concatenation the second
interval sees exactly the memory and cursor returned by the first. This
retains the actual core runs for charging work across repeated block visits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.OnlineWorkspace
open BurstRAM BlockPlanner Schedule BranchSegments

variable {w clock cap : ℕ} {A : Script} {pub : Fin 11 → Word w}
local notation "pt" => ports (C := A.catalog) pub
local notation "inner" => Online.program A.plan pt

variable {m : Memory w}

/-- The exact core reports of the closing physical call. -/
def terminalCore {small : ℕ} (bounds : Online.Run.ControlBounds A.plan cap (w := w))
    (smallBounds : Online.Run.ControlBounds A.plan small (w := w))
    (htag : m (pt).tag.val = LiveStageLink.tagWord w (Online.calendarIndex A.size A.size))
    (bank : Workspace.Installed (arity A.catalog) (pub 2) m) (stop : m (pt).rows.val ≤ m (pt).ordinal.val) :
    Core A pub (terminalSegment A pub bounds htag bank stop) small where
  logs := [Online.linked pt (Online.calendarIndex A.size A.size) (LevelCalendar.closedReport (pt).data m)]
  run := by
    change runSegment inner small (some 0) m [[]] = _
    rw [runSegment,Online.calendar_stop A.plan pt 0 m htag smallBounds.tags stop (by have := smallBounds.calendar; omega)]
    rfl
  frame := rfl

end CompressorRecords.OnlineWorkspace

end VPVNP
end Computability
end OAI
end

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

/-- Physical state shared by the preceding pass, the next recipe and the
eventual terminal traversal. -/
structure Boundary (resident : Resident B f hf w) (pub : Fin 11 → Word w) (pitch : Word w)
    (total ordinal : ℕ) (past : List (SelectedLevel B f hf)) {a g : ℕ} (X : State a g) (m : Memory w) : Prop where
  bank : Workspace.Installed (Schedule.arity (BlockProgram.script B).catalog) (pub 2) m
  tag : m (Workspace.ports (Schedule.arity (BlockProgram.script B).catalog) (pub 2)).tag.val =
    LiveStageLink.tagWord w (Schedule.Online.calendarIndex (BlockProgram.script B).size (BlockProgram.script B).size)
  ordinalValue : (m (Workspace.ports (Schedule.arity (BlockProgram.script B).catalog) (pub 2)).ordinal.val).val = ordinal
  totalValue : (m (Workspace.ports (Schedule.arity (BlockProgram.script B).catalog) (pub 2)).rows.val).val = total
  stride : m ((Workspace.ports (Schedule.arity (BlockProgram.script B).catalog) (pub 2)).directory-1).val = pitch
  stored : resident past X m

/-- Package a pass, its origin, the selected term, and that term's encoded tape as one history
level. -/
def level {a g b n : ℕ} {X : State a g} {p : StatePass R X b n}
    (o : PassOrigin B f hf p) (encode : p.step.Choice → List Bool) (i : p.step.Choice) : SelectedLevel B f hf :=
  ⟨a,g,b,n,X,p,o,i,encode i⟩

variable {a g b n : ℕ} {X : State a g} {E : StateExecution R b n X}

/-- All selected mathematical histories are retained in their real final
memories. Work counts visits with multiplicity, including repeated states. -/
structure Result (resident : Resident B f hf w) (pub : Fin 11 → Word w) (pitch : Word w)
    (total cap small budget : ℕ) (E : StateExecution R b n X) (o : PassOrigins B f hf E)
    (W : E.MapWitnesses f) (r : ExecutionReaders E W) (past : List (SelectedLevel B f hf))
    (st : Option (Word w)) (m : Memory w) where
  /-- Native execution trace for the scheduled descriptor program, indexed by branches of the
  compression execution. -/
  trace : ExecutionTrace (OnlineWorkspace.program (BlockProgram.script B).plan pub) (cap+24) E st m
  frame : trace.Framed ((pub 2).val+6)
  /-- Source reports underlying the native trace segment for each complete branch. -/
  source : ∀ z, OnlineWorkspace.Core (clock := cap+24) (BlockProgram.script B) pub (trace.cut.part z) small
  cost : ∀ z, RAMBuckets.cost Report.probes (source z).logs ≤ budget
  final : ∀ z, Boundary resident pub pitch total total (past++collectLevels B f hf E W r o z)
    (E.finalState z) (trace.cut.part z).memory

end CompressorRecords.ScheduledTrace

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalScanDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Directory witnesses from native placement scans

The physical owner computation may implement the selected placement by a
different function on unused word values. On all live identifiers the two
ordered scans agree, giving the exact input directory to the row worker.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open BurstRAM CompressorRecords LocalHistory NetworkKernel Compression
open scoped Fin.CommRing

variable {w : ℕ} {A : Type*} [CommRing A] {N : Network} (t : Term A N)

open Classical in
/-- A native scan of a word-level placement that agrees on every actual site
gives exactly the directory of the mathematical term. -/
def Directory.ofPhysical (old : Order N.Site) (next : Order t.output.Site) (pub : Fin 6 → Word w)
    (raw : Memory w) (limit : ℕ) (h₀ : (pub 0).val = old.length) (h₁ : (pub 2).val = next.length)
    (regions : RowRegions pub) (bounds : (pub 5).val + (pub 2).val * (pub 4).val ≤ limit)
    (p : Word w → Word w) (hp : RepresentsPlacement old next t.place p)
    (hs : PreimagesAt pub p raw old.length)
    (capacity : ∀ v, Fintype.card (t.Preimage v) ≤ (pub 4).val) :
    Directory t old next raw limit := by
  let actual : Word w → Word w := encodedPlacement old.entries.symm next.entries.symm t.place
  have ho : old.length ≤ 2 ^ w := h₀ ▸ (pub 0).isLt.le
  have hn : next.length ≤ 2 ^ w := h₁ ▸ (pub 2).isLt.le
  have ha := encodedPlacement_represents old next t.place (w := w) ho hn
  have fiberRow (v : Word w) (hv : v < pub 2) (q : Word w → Word w)
      (hq : RepresentsPlacement old next t.place q) :
      let y := next.entries ⟨v.val, (show v.val < (pub 2).val from hv).trans_eq h₁⟩
      preimagePrefix q v old.length =
        orderedIds w old (fun u => y = t.place u) (old.restrict _) := by
    let y := next.entries ⟨v.val, (show v.val < (pub 2).val from hv).trans_eq h₁⟩
    have h := preimagePrefix_eq_orderedIds old next t.place q hq ho hn y
    rwa [siteWord_entry next v _] at h
  refine ⟨pub, h₀, h₁, regions, bounds, ⟨fun i hi => ?_, fun v hv => ?_⟩, fun v hv => ?_⟩
  · let u := old.entries ⟨i.val, (show i.val < (pub 0).val from hi).trans_eq h₀⟩
    have eq := (hp u).trans (ha u).symm
    rw [siteWord_entry old i _] at eq
    exact (hs.owners i hi).trans eq
  · rw [fiberRow v hv actual ha, ← fiberRow v hv p hp]
    exact hs.rows v hv
  · let y := next.entries ⟨v.val, (show v.val < (pub 2).val from hv).trans_eq h₁⟩
    rw [fiberRow v hv actual ha, orderedIds, List.length_ofFn]
    have card := Fintype.card_congr (old.restrict (fun u => y = t.place u)).entries
    rw [Fintype.card_fin] at card
    exact card.trans_le (capacity y)

open _root_.OAI.Computability.VPVNP.PairSimulation.TraversalRows (placementLayer)

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceGroups
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joining contiguous groups of online descriptor packets

Each group retains the actual execution on the raw memory, the event footprint and
clock bounds, and the recipe evaluation at the packet's live ordinal. Groups are
joined at the exact post-memory of their predecessors, shifting the ordinal by the
number of preceding visits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM BlockPlanner DescriptorSpace

variable {w : ℕ}

theorem post_append {A : Script} (m : Memory w) (ps qs : List (Packet A w)) :
    post m (ps++qs) = post (post m ps) qs := by
  simp only [post,List.flatMap_append,SourceWalk.after_append]

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWindowPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checked chronological packets of an installed block window

Each stage runs with its own actual input memory. Source writes lie above
the controller words, so the row count and pitch stay valid throughout the
window. The native online launcher reads the same operands at the stage's
actual repeated-block ordinal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockPlanner.Window

open BurstRAM Schedule DescriptorSpace PhaseRecipe SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {A : Script} {visits : List BlockPlanner.Visit} (W : Window A visits)
variable (L : Layout) (base : Word w) (t : ℕ)
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "H" => levelStart L 0
local notation "gap" => Fin.val (Schedule.Ports.directory pt - 1)

open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script (field_addresses)

theorem lowCells (hg : arity A.catalog = L.shape.arity) (hb : base.val=L.base) (fit : H < 2^w) :
    (pt).rows.val < H ∧ gap < H := by
  have bound : base.val+(11+arity A.catalog) ≤ H := by
    rw [hb,hg]
    simp only [levelStart,levelsBase,directoryBase,plannerTag,frameBase,Nat.zero_mul,Nat.add_zero]
    omega
  obtain ⟨_,_,rows,dir,_⟩ := field_addresses _ base (bound.trans_lt fit)
  refine ⟨by rw [rows]; omega,?_⟩
  rw [Fin.val_sub_one_of_ne_zero]
  · rw [dir]; omega
  · intro h
    have v := congrArg Fin.val h
    change (pt).directory.val=0 at v
    rw [dir] at v; omega

end CompressorRecords.BlockPlanner.Window

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyVisitWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Chronological reports emitted by the chosen stage of the greedy shrinking pass. -/
def packetReports : Stage → List (Report w)
  | .extract => ShrinkTagColumn.scan (project (X := X) (T := T) (z := z)) 0 ((n (X := X))*2^a) m
  | .zero => [ShrinkTagColumn.zeroRow (project (X := X) (T := T) (z := z))]
  | .colorPrepare => r.color.prep
  | .colorRead => r.color.reads
  | .tagPrepare => r.offsets.prep
  | .tagRead => r.offsets.reads

/-- Input memory for the given stage after applying the reports of its predecessors in the
greedy walk. -/
def packetInput : Stage → Memory w
  | .extract => m
  | .zero => after m (eventLog (packetReports r .extract))
  | .colorPrepare => projectedMemory X T z m
  | .colorRead => after (projectedMemory X T z m) (eventLog r.color.prep)
  | .tagPrepare => r.color.post
  | .tagRead => after r.color.post (eventLog r.offsets.prep)

end CompressorRecords.GreedyVisit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkHeaderReads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Published level fields read by the shrinking calendar recipes

The old site, degree and residual-lane counts, the six incidence heads
and the first scratch pointer are read from the actual level header.
Agreement on the shared data region transports these values through the
scheduler's launch.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkHeaderReads

open BurstRAM BlockPlanner Compression DescriptorSpace ShrinkBlockInputs SourceTransport
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (L : Layout) (first : ℕ)

local notation "here" => levelStart L (first+i.val)

variable {i X T start L first}

theorem Header.keep_below {before after : Memory w} (h : Header i X T start L first before)
    (below : here+60 < start) (same : ∀ addr < start, after addr = before addr) :
    Header i X T start L first after := by
  have field (n : ℕ) (hn : n ≤ 60) : after (here+n) = before (here+n) := same _ (by omega)
  exact ⟨h.room,(field 0 (by decide)).trans h.vertices,(field 1 (by decide)).trans h.degree,
    (field 2 (by decide)).trans h.lanes,(field 3 (by decide)).trans h.residual,
    fun c => (field _ (by have := c.isLt; omega)).trans (h.incidence c),(field 60 le_rfl).trans h.scratch⟩

end CompressorRecords.ShrinkHeaderReads

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ten selected-score visits as a chronological native walk

The one-shot calendar programs return cursor one. Their memory operations
coincide with the clear and comparison operations in the score calculation.
The eight strided scans use exactly the original reports.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScorePackets

open BurstRAM BlockPlanner PhaseRecipe TermScores

variable {w : ℕ} (T : Tables w) (n : ℕ)

/-- Specifies a stage’s source reports. An axis executes its score worker once per motif with
empty choices, while clearing and comparison each produce one report returning cursor one. -/
def Native : Stage → Memory w → List (Report w) → Prop
  | .clear,_,rs => rs = [advance (clearReport T)]
  | .axis j,m,rs => runSegment (workerMachine T (SelectedScore.axes j)).program 27 (some 0) m
      (List.replicate n []) = some rs
  | .compare,m,rs => rs = [advance (compareReport T m)]

end CompressorRecords.ScorePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Memory footprints and cursor progress of the ten score stages -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScorePackets

open BurstRAM SourceTransport SourceOnline TermScores Compression
open scoped Classical Fin.CommRing

variable {w : ℕ} (T : Tables w) (n : ℕ)

/-- Physical address information used by every score visit. -/
structure Region : Prop where
  one : 1 < 2^w
  rows : n < 2^w
  counters : ∀ l, T.termBase.val ≤ (counter T l).val
  level : T.termBase.val ≤ T.levelCell.val
  repetitions : ∀ i < n, T.termBase.val ≤ (TermScores.repetitions T (word i)).val
  payload : ∀ j : Fin 8, ∀ i < n, T.termBase.val ≤ (TermScores.payload T (SelectedScore.axes j) (word i)).val

end CompressorRecords.ScorePackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Score operands in the actual shrinking block header -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScorePackets

open BurstRAM Compression BlockPlanner ShrinkBlockInputs DescriptorSpace PhaseRecipe
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
local notation "F" => BlockProgram.geometry B
local notation "O" => BlockProgram.arena B i.val 0
local notation "I" => selectedInputs B (BlockProgram.geometry B) i (BlockProgram.arena B i.val 0)
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "N" => SelectedArena.motifs X

variable (pub : Fin 5 → Word w) (st : Word w) (mem : Memory w)

set_option maxHeartbeats 1000000 in
theorem term_values (reads : ShrinkBundlePlan.Reads X F i.val O pub st mem start T)
    (room : ShrinkInput.termEnd X start 10 < 2^w) :
    (I).motifs.eval pub st mem = (N : Word w) ∧ (I).termBase.eval pub st mem = term := by
  let z := ShrinkInput.plan X start
  let q := ShrinkRankSpace.Shape.collectBank z w
  let W := ShrinkInput.widthBase X start
  let ab := ShrinkWidthArena.abBase X q W
  let M := ShrinkTermRecipe.M X
  let R := ShrinkBundlePlan.termInputs i.val (a i) O
  have stopEq : ShrinkInput.stop X start = W+6*M+2*z.B := rfl
  change ShrinkInput.stop X start+2*M+M*10 < 2^w at room
  have fit : z.stop < 2^w := by change W < _; omega
  have hv := z.values T (ShrinkInput.placementBank X T start) Fintype.card_pos fit
  have hd : ab+2*M = ShrinkInput.stop X start := by
    rw [stopEq]
    change W+2*(z.B*(q 4).val)+2*(z.B*(q 4).val)+2*z.B+2*M = _
    rw [hv.stride]
    change W+2*M+2*M+2*z.B+2*M = _
    omega
  have data := ShrinkBundlePlan.term_input X reads fit
  refine ⟨(ShrinkTermRecipe.eval_count R X pub st mem data).trans
    (congrArg (fun z : ℕ => (z : Word w)) (ShrinkTermRecipe.count_card X)),?_⟩
  have value := ShrinkTermRecipe.eval_term R X pub st mem data
  change (I).termBase.eval pub st mem = ((ab+2*M+2*M : ℕ) : Word w) at value
  rw [hd] at value; exact value

end CompressorRecords.ScorePackets

end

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

/-- The static visit count in a prefix of the twelve constituent windows. -/
noncomputable def visitsBefore (j : ℕ) := ((BlockGroups.parts B i).take j).flatten.length

end CompressorRecords.ShrinkForward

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

theorem order_visits : order.map (Stage.visit shape step a origin) = visits shape step a origin := rfl

end CompressorRecords.ShrinkBundlePlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadataShrinkReadback
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
    {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)

local notation "term" => ShrinkInput.termHead (w := w) X start

/-- Physical child-directory bases used by the selected placement and its
append worker. -/
def shrinkPlacement : Placement := ⟨ShrinkPreimages.newCount X,
  SelectedArena.placementBase X term 10,SelectedFinish.countStart X term 10,
  SelectedFinish.rowStart X term 10,ShrinkPreimages.capacity (a i)⟩

end CompressorRecords.BlockMetadata

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshLevelDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The selected refresh's immediate-preimage directory

The binary port coordinates become part of the new base without changing
the ordinal of a position. Consequently the physical singleton rows
produced by the refresh placement worker are exactly the preimages of the
chosen mathematical term in both states' stored orders.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshPlacement

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PairSimulation.LocalHistory
open PairSimulation.TraversalRows
open scoped Classical
set_option maxHeartbeats 1500000

variable {w g : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {A : Type*} [CommRing A] (f : B.Entry → A) (hf : B.IsSolution f)
variable (X : State S.portExponent (S.portExponent+g))

local notation "p₀" => PassOrigin.refresh (B := B) (f := f) (hf := hf) X

local notation "p" => actualPass f hf X

variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh)

/-- The directory accepted by the traversal kernel after the selected
refresh's native singleton-table scan. It can occupy a single packed
arena with three consecutive subarrays. -/
def directory (sel : List Bool) (pub : Fin 6 → BurstRAM.Word w) (mem : Memory w) (limit : ℕ)
    (regions : RowRegions pub) (oldCount : (pub 0).val = X.positions) (newCount : (pub 2).val = X.positions)
    (capacity : (pub 4).val = 1) (below : (pub 5).val + (pub 2).val ≤ limit) :
    let v : SelectedLevel B f hf := ⟨_,_,_,_,X,p,p₀,c,sel⟩
    LevelDirectory v (after mem (eventLog (log pub 0 X.positions))) limit := by
  intro v
  have hc := site_counts f hf X c
  exact Directory.ofPhysical ((p).step.term c) (siteOrder X) (siteOrder ((p).next c)) pub _ limit
    (oldCount.trans hc.1.symm) (newCount.trans hc.2.symm) regions (by simpa only [capacity,Nat.mul_one] using below)
    id (placement_identity f hf X c) (hc.1 ▸ (collected regions oldCount newCount capacity mem).1)
    (fun v ↦ (fiber_card_le_one f hf X c v).trans_eq capacity.symm)

end CompressorRecords.RefreshPlacement

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementPacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The selected refresh placement packet

The fourth refresh window fills three consecutive arrays in table four.
The old scalar header gives the number of sites and its native table-head
bank gives the base. The output identifies the singleton preimages of the
selected term and retains the headers and controller words.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshPlacement

open BurstRAM BlockPlanner Compression Compression.DegreeRefresh
open DescriptorSpace PhaseRecipe Schedule SourceTransport SourceOnline
open PairSimulation.TraversalRows
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {g w : ℕ} (base : Word w) (positions blocks t : ℕ)

/-- Occurrence of the singleton-directory scan in the compiled block. -/
def window : Window (BlockProgram.script B) [stage B] := BlockGroups.refresh B 3

end CompressorRecords.RefreshPlacement

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkOutputBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Constructing the next shrinking incidence directory from selected term rows

The width sweep reads the ten words written for each admitted motif. Its
absolute split rows feed the ordered-slot passes in the same memory. All
old directories below the new width rectangle and all interval records
of the sweep survive the slot construction.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotOwners SlotLevel ShrinkSlots
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM ShrinkSliceSweep

variable {a b g w : ℕ} {k : Type*} [_root_.Field k] {factor δ : ℝ}
variable (X : State a (packingLaneBits a g))
variable (F : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection F)
variable (term : Word w) (stride role retained : ℕ)

local notation "sitesOrd" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "sh" => levelShape (b := b) X
local notation "T" => splitBank (b := b) X F sel term stride role retained
local notation "h" => slotHeads (b := b) X term.val stride role retained
local notation "cutoff" => widthBase X term.val stride role retained
local notation "side" => selectedLayout X F sel
local notation "sizeAt" => selected X.packingData X.shrinkNumber sitesOrd T F X.packingWidth sel
local notation "splits" => SlotWidthScan.SplitRows X.packingData (Shape.subdivisions sh) X.baseIndex
  (bitWordFinEquiv (Shrink.J a)) (bitWordFinEquiv g) (branchWidth X F sel) cutoff

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.instDecidableEqBase_p0
/-- The complete slot build and the readbacks of the final shared memory. -/
structure Constructed (mem out : Memory w) (r : Build.Construction w)
    (slotStart : ℕ := (h).role) : Prop where
  inputRoles : DemandRAM.RoleColumns X side role out
  slots : r.Native sh (heads sh role slotStart) cutoff side out
  cursors : r.Cursors sh
  incidence : (directory sh (heads sh role slotStart) w).Represents (X.shrinkNext F ready sel) (r.final out)
  roles : DemandRAM.RoleColumns X side role (r.final out)
  widths : splits (r.final out)
  intervals : ∀ i, Image ((T).row i) (sizeAt i) (r.final out)
  frame : ∀ x, x < cutoff ∨ finish sh (heads sh role slotStart) ≤ x → r.final out x = mem x
  probes : RAMBuckets.cost Report.probes r.all = slotProbes sh

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scans of surviving wire subdivisions

Each role has a rectangular pass indexed by the dense motif and the subdivision.
A call writes the cells of one subdivision, including shared fields of its row.
Shared cells receive the same value on every write. The terminal memory therefore
contains every slice of every motif, even for widths smaller than the number of
subdivisions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingPass

open BurstRAM Allocation

variable {w : ℕ} {C : Type*}

variable {n A : ℕ}

/-- All native calls of one fixed role, and all output rows in their shared
terminal memory. -/
structure RoleRun (T : Allocation w n A) (width : Id n → ℕ) (t : Fin 4)
    (P : Program w C) (fuel : ℕ) (site : Report w → Prop) (initial : Memory w) (rs : List (Report w)) : Prop
    extends Segment P fuel (n*T.subdiv t) site initial rs where
  images : ∀ i, Image (T.row (i,t)) (width (i,t)) (after initial (eventLog rs))
  frame : ∀ x, (∀ i, (T.row (i,t)).Outside x) → after initial (eventLog rs) x = initial x

variable {E : Fin 4 → Type*}

/-- Successive role programs start at zero, with the memory actually produced
by all earlier programs. Each list in `batches` is one role's native segment. -/
inductive Roles (T : Allocation w n A) (width : Id n → ℕ) (P : ∀ t, Program w (E t))
    (fuel : Fin 4 → ℕ) (site : Fin 4 → Report w → Prop) :
    List (Fin 4) → Memory w → Memory w → List (List (Report w)) → Prop where
  | nil (m : Memory w) : Roles T width P fuel site [] m m []
  | cons {t ts m out rs batches} : RoleRun T width t (P t) (fuel t) (site t) m rs →
      Roles T width P fuel site ts (after m (eventLog rs)) out batches →
      Roles T width P fuel site (t::ts) m out (rs::batches)

end CompressorRecords.ShrinkSliceSweep.SurvivingPass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingVisit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A physical surviving subdivision call

The same table reads the four physical inputs on every ordinal. Its thirteen
stores write the width, the interval fields and the two compact references at
their exact addresses. All other external words retain their previous values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingNative

open BurstRAM Allocation
open scoped Fin.CommRing
variable {w n A : ℕ}

/-- Union of the writable row regions for this role over the dense motifs. -/
def writeRegion (T : Allocation w n A) (t : Fin 4) (x : ℕ) := ∃ i : Fin n, ¬(T.row (i,t)).Outside x

/-- Per-call report specification with seventeen probes, fixed instruction count, empty branch
tape, and read and write regions. -/
structure Site (T : Allocation w n A) (t : Fin 4) (abs layout : Word w) (r : Report w) : Prop where
  probes : r.probes = 17
  length : r.events.length = ops.length
  bits : choiceBits r.events = []
  reads : SourceTransport.Reads (readRegion T abs layout) r.events
  writes : SourceTransport.Writes (writeRegion T t) r.events

end CompressorRecords.ShrinkSliceSweep.SurvivingNative

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Word address of the chosen layout bit, two cells after the start of the score arena. -/
abbrev layoutWord := Fin.ofNat (2^w) (SelectedArena.origin X term stride+2)

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTablesPhysical
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Allocated tables for the AB, surviving-width and ordered-slot passes

At a live shrinking level the selected rows end in table zero. The interval
records and widths fit in the following two tables, and the native slot passes
end in table three. The calendar reads their starting addresses from the same
published header as the prefix. Scalar bounds hold uniformly on the selected
states once the input length reaches the word-capacity threshold.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open BurstRAM Compression BlockPlanner DescriptorSpace ShrinkBlockInputs Schedule
open ShrinkSliceSweep CursorBounds Filter
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (base : Word w) (positions blocks round : ℕ)

local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "blockStart" => (S.steps+1)*round
local notation "cur" => blockStart+i.val
local notation "cut" => tableBase L cur (0 : Fin 6)
local notation "first" => tableBase L cur (1 : Fin 6)
local notation "width" => tableBase L cur (2 : Fin 6)
local notation "slots" => tableBase L cur (3 : Fin 6)
local notation "term" => ShrinkInput.termHead (w := w) X cut
local notation "step" => (10 : Word w)
local notation "role" => SelectedArena.roleBase X term step
local notation "keepEnd" => SelectedFinish.stop X term step
local notation "sh" => ShrinkSlots.levelShape (b := b i) X
local notation "nt" => ShrinkBundlePlan.cap (a i)
local notation "ns" => ShrinkBundlePlan.thickCount (a i)

/-- The address bounds used by all three workers and by the preceding hidden-map frame. -/
structure TableSpace : Prop where
  termRoom : ShrinkInput.termEnd X cut 10 < 2^w
  fresh : ShrinkInput.stop X cut ≤ first
  selectedWithin : keepEnd ≤ cut+tableWords L
  abAfter : keepEnd ≤ first
  widthAfter : first+(ShrinkInput.plan X cut).B*IndexedStarts.capacity ns nt ≤ width
  slotAfter : slotsBase X (widthBase X (term).val (step).val role width) sh ≤ slots
  slotRoom : ShrinkSlots.finish sh (heads sh role slots) < 2^w
  packedRoom : stop (b := b i) X (term).val (step).val role width < 2^w

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotCopyLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Address bounds for copying the shrinking incidence directory

The three base columns occupy shorter intervals than the three lane columns.
The destination reserves one full lane column per field. A single interval
comparison therefore suffices to schedule the six canonical copy scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CopyIncidence

open Compression SlotLevel ShrinkSlots BurstRAM

variable {a l w : ℕ} (Y : State a l) (s : SlotLevel.Shape) (h : Heads)

/-- The descriptor's fixed column stride reserves all live rows of the selected state. -/
theorem packed_column_bounds (L : DescriptorSpace.Layout) (level : Fin L.levels)
    (laneRows : Fintype.card Y.Base*2^l*2^a = actualCount s) (levelRoom : DescriptorSpace.endAddress L < 2^w)
    (capacity : actualCount s ≤ DescriptorSpace.slotCapacity L) (c : Fin 6) :
    let start := DescriptorSpace.incidenceStart L level
    let n := actualCount s
    let U := DescriptorSpace.packedIncidence L w level n
    (U.column c).val = start+c.val*n ∧ (U.column c).val+rows Y c ≤ start+6*n := by
  intro start n U
  have room : start + 6*n < 2^w := DescriptorSpace.packed_incidence_room L levelRoom level capacity
  have destHead (c : Fin 6) : (U.column c).val = start+c.val*n := by
    rw [show U = DescriptorSpace.packedIncidence L w level n from rfl,DescriptorSpace.packed_column]
    have hc := Nat.mul_le_mul_right n c.isLt.le
    exact Nat.mod_eq_of_lt (by change start+c.val*n < _; omega)
  have counts (c : Fin 6) : rows Y c ≤ n := by
    have nr : Y.positions*2^a = n := by
      simpa only [State.positions,Fintype.card_prod,Fintype.card_congr (bitWordFinEquiv l),Fintype.card_fin] using laneRows
    exact (rows_le_slots Y c).trans_eq nr
  have dest (c : Fin 6) : (U.column c).val + rows Y c ≤ start + 6*n := by
    have hc := Nat.mul_le_mul_right n c.isLt
    rw [Nat.succ_mul] at hc
    rw [destHead]
    have := counts c; omega
  exact ⟨destHead c,dest c⟩

end CompressorRecords.CopyIncidence

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledRetention
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
local notation "tab" => (fun j : Fin 6 => tableBase L old j)
local notation "side" => SelectedFinish.chosen B X sel
local notation "hiddenBank" => ShrinkResidentLayout.layout X (tab 5)

/-- The six public words and both ordered lists of residents of a packed site. -/
structure HiddenReadbacks (out : Memory w) : Prop where
  heads : ∀ j : Fin 6, out (levelStart L old+(30+j.val)) =
    (ShrinkResidentsPlan.headValues hiddenBank j : Word w)
  directories : ∀ maps : Bool, ShrinkHistoryRows.Directory (ShrinkResidentDirectory.oldOrder X maps)
    (ShrinkHistoryRows.packedOrder X) (ShrinkResidentDirectory.place X maps side)
    (ShrinkResidentRun.outputBank X (tab 5) maps) out

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerDispatch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fused term scans in the guarded descriptor dispatcher

The term writes stay in a single strided row at each reset. A dispatch frame
outside those rows therefore remains ready through the exclusive motif count.
The closing guard transfers to the level calendar.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM TermRecordScan MotifGrid MotifBlocks MotifConversion MotifSelector Schedule OrdinalRun
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {J D S : Type} [Fintype J] [Fintype D] [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable {d n : ℕ} (order : Fin d ≃ D) (supply : Fin n ≃ S) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)

/-- Fixed word-width allowance used to prove that a successful call writes only its selected
term row. -/
noncomputable def frameFit : ℕ := (call_frame B order supply hp hq).choose

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedTermWorker
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Grid-dependent contribution to the word width needed for the scan's bound on each motif
visit. -/
def siteFit (G : Grid k) : ℕ :=
  (TermWorker.scan_site_bound G.block G.demandOrder.entries G.supplyOrder.entries G.pPos G.qPos).choose

/-- Common word-width allowance for the grid's term worker, individual visits, and write frame. -/
def gridFit (G : Grid k) := max (workerFit G) (max (siteFit G)
  (TermWorker.frameFit G.block G.demandOrder.entries G.supplyOrder.entries G.pPos G.qPos))

/-- Word-width allowance sufficient for both the shrinking and refresh term workers. -/
def fitConstant (B : S.Templates) := max (gridFit (shrinkGrid B)) (gridFit (refreshGrid B))

variable {a g b n : ℕ} {X : State a g} {p : StatePass A X b n} (o : PassOrigin B f hf p)

theorem grid_fit : gridFit (grid o) ≤ fitConstant B := by
  cases o <;> first | exact le_max_left .. | exact le_max_right ..

theorem frameFit_le :
    let G := grid o
    TermWorker.frameFit G.block G.demandOrder.entries G.supplyOrder.entries G.pPos G.qPos ≤ fitConstant B :=
  (le_max_right ..).trans ((le_max_right ..).trans (grid_fit o))

theorem grid_constants : workerFit (grid o) ≤ fitConstant B ∧ siteFit (grid o) ≤ fitConstant B ∧
    (grid o).stepConstant ≤ SelectedTerms.stepConstant B ∧ (grid o).charge ≤ SelectedTerms.phaseConstant B := by
  refine ⟨(le_max_left ..).trans (grid_fit o), (le_max_left ..).trans ((le_max_right ..).trans (grid_fit o)),?_⟩
  cases o with
  | shrink => exact ⟨le_max_left ..,le_max_left ..⟩
  | refresh => exact ⟨le_max_right ..,le_max_right ..⟩

theorem budget_le {w M : ℕ} (hfit : fitConstant B+4*Nat.clog 2 (M+1) ≤ w) :
    TermWorker.budget (grid o).block (grid o).d (grid o).e w M ≤ clock B w := by
  let G := grid o
  have plus : TermWorker.budget G.block G.d G.e w M = TermRecordScan.eventsPerRow G.block G.d G.e w M + 7 := by
    unfold TermWorker.budget TermRecordScan.eventsPerRow TermRecordScan.prepFuel
    omega
  have steps := G.steps_le w M
  obtain ⟨_,_,hle,_⟩ := grid_constants o
  have fit := Nat.mul_le_mul (show G.stepConstant ≤ SelectedTerms.stepConstant B from hle)
    (show w+Nat.clog 2 (M+1)+1 ≤ 2*w+1 by omega)
  change TermWorker.budget G.block _ _ _ _ ≤ _
  rw [plus,clock,Nat.add_mul]
  exact Nat.add_le_add (steps.trans fit) (Nat.le_mul_of_pos_right _ (by omega))

/-- The fields provided by the physical level directory suffice to construct
the reindexed worker input using the same instruction cap on every level. -/
def input {w : ℕ} (hfit : fitConstant B+4*Nat.clog 2 (X.maxWireWidth+1) ≤ w)
    (layout : TermRecordScan.Layout o.motifCount (grid o).d (grid o).e w) (addr : Fin 4 → Word w)
    (ha : TermWorker.Addresses layout addr) (mem : Memory w)
    (hin : TermRecordScan.Inputs (grid o).demandOrder.entries layout (termRows o).demand mem) : WorkerInput o w :=
  ⟨layout,addr,ha,mem,hin,(Nat.add_le_add_right (grid_constants o).1 _).trans hfit,clock B w,budget_le o hfit⟩

end CompressorRecords.SelectedTermWorker

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPassIntervalData
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Deterministic and selecting intervals on the physical block program -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM BranchSegments SourceBankFrame BlockPlanner

variable {w : ℕ}

/-- A forced interval of actual workspace-framed calls, with the original
inner reports at their computational clock. -/
structure QuietInterval (A : Script) (pub : Fin 11 → Word w) (cap small : ℕ)
    (st : Option (Word w)) (m : Memory w) where
  /-- Executed workspace-framed segment for an interval whose source calls have empty choice
  tapes. -/
  segment : Segment (OnlineWorkspace.program A.plan pub) (cap+24) st m
  quiet : segment.bits = List.replicate segment.bits.length []
  stable : Stable ((pub 2).val+6) m segment.logs
  state : segment.state = some 0
  /-- Inner source execution at the smaller clock underlying the deterministic workspace-framed
  interval. -/
  source : OnlineWorkspace.Core A pub segment small

/-- One physical selector row, indexed by the mathematical term. -/
structure SelectorInterval (A : Script) (pub : Fin 11 → Word w) (cap small : ℕ)
    (st : Option (Word w)) (m : Memory w) (I : Type*) where
  /-- Branch cut whose indexed segments represent the alternatives of the native selector
  interval. -/
  cut : Cut (OnlineWorkspace.program A.plan pub) (cap+24) st m I
  frame : cut.PrefixFrame ((pub 2).val+6)
  state : ∀ i, (cut.part i).state = some 0
  /-- Inner source execution for each branch of the selector cut at the prescribed source
  clock. -/
  source : ∀ i, OnlineWorkspace.Core A pub (cut.part i) small

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDeterministicGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing a deterministic group of source packets

The scheduled interval uses the public pointer bank and starts in the
calendar state. Its private-clock reports come from the native scheduler.
They include the control calls surrounding each packet. At the return
boundary the live memory agrees with the source on every data address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM BlockPlanner DescriptorSpace Schedule SourceTransport
open scoped Fin.CommRing

variable {w small cap ordinal total : ℕ} {A : Script} {L : Layout}
    {pub : Fin 11 → Word w} {m raw : Memory w} {ps : List (SourceOnline.Packet A w)}

/-- The total data calls and probes, with the descriptor and recipe charge
for every visited row. This includes the four control calls of an empty row. -/
def groupCost (A : Script) (ps : List (SourceOnline.Packet A w)) : ℕ :=
  RAMBuckets.cost Report.probes (ps.flatMap SourceWalk.Packet.reports) * (arity A.catalog+3) +
    ps.length * (Online.Run.maxReads A.plan+4*arity A.catalog+26)

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCopyGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The canonical successor incidence of the selected refresh

The fixed block allocates the temporary output in table zero of the old level.
The six actual copy packets read it and populate the new level's incidence
arrays. Every old record and both levels' published heads survive these copies.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshCopyPackets

open BurstRAM BlockPlanner DescriptorSpace Schedule Compression Compression.Refresh
  Compression.DegreeRefresh
open SourceTransport SourceOnline CopyIncidence PortRefresh
open scoped Fin.CommRing

/-- Exact post-memory, physical footprint, and native charge of the six-copy group. -/
structure CopyResult {w a g : ℕ} (state : State a g) (plan : Allocation.Plan) (layout : Layout)
    (nextLevel : ℕ) (m : Memory w) (rs : List (Report w)) : Prop where
  reports_eq : rs = reports state (plan.output w)
    (packedIncidence layout w nextLevel (state.positions * 2 ^ a)) allColumns m
  stop_before : plan.stop ≤ incidenceStart layout nextLevel
  stop_fits : plan.stop < 2 ^ w
  represents : (packedIncidence layout w nextLevel (state.positions * 2 ^ a)).Represents state
    (after m (eventLog rs))
  read : Reads (fun x => plan.next ≤ x ∧ x < plan.stop) (eventLog rs)
  write : Writes (fun x => incidenceStart layout nextLevel ≤ x ∧
    x < incidenceStart layout nextLevel + 6 * (state.positions * 2 ^ a)) (eventLog rs)
  calls : rs.length = 3 * (Fintype.card state.Base * 2 ^ a) + 3 * (state.positions * 2 ^ a)
  charge : RAMBuckets.cost Report.probes rs = 3 * rs.length

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  {w g : ℕ} (base : BurstRAM.Word w) (positions blocks t : ℕ) (X : State S.portExponent
    (S.portExponent + g))

local notation "s" => RefreshBlockPlan.shape B
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "first" => Script.levelsPerBlock scr * t
local notation "cur" => first + S.steps
local notation "nxt" => first + (S.steps + 1)
local notation "start" => arrayBase L cur
local notation "P" => Allocation.plan X (S.degreeExponent 0) (LevelRecipe.Shape.dH s)
  (LevelRecipe.Shape.ties s) (LevelRecipe.Shape.stride s) start
local notation "hC" => And.left (S.port_bound.connected_and_pos S.port_order)
local notation "hE" => Nat.two_pow_pos S.expanderExponent
variable (choice : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
local notation "Y" => dyadicRefreshNext X S.graph hE hC B.refresh S.port_order
  (And.right S.degree_bounds) choice

/-- Specializes the six-column copy result to the selected refresh state, allocation and next
descriptor level. -/
abbrev Copied (m : Memory w) (rs : List (Report w)) := CopyResult Y P L nxt m rs

end CompressorRecords.RefreshCopyPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshWindowRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selected native reports for the full expander-refresh window

At each chronological worker, the six input formulas read the previously
published counts and pointer bank. Its source program uses the same words
as the expander - refresh construction. Its stores are confined to the new
arrays, retaining the header for the next worker in the window.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

set_option quotPrecheck false

namespace CompressorRecords.RefreshCore

open BurstRAM Compression Compression.DegreeRefresh Compression.Refresh
open PortRefresh PortRefresh.LevelRecipe PhaseRecipe BlockPlanner Schedule
open DescriptorSpace SourceTransport NewSlots
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w g : ℕ} (X : State S.portExponent (S.portExponent + g))
local notation "hd" => S.degree_bounds.2
local notation "sh" => RefreshBlockPlan.shape B
local notation "ties" => RefreshBlockPlan.order B

variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh)
variable (old : IncidenceDirectory w) (start cap : ℕ)

/-- An actual worker run with the tape supplied for this calendar stage. -/
def StageRun (j : Stage sh) (bits : List (List Bool)) (m : Memory w) (rs : List
    (Report w)) : Prop :=
  let term := RefreshBlockPlan.term B
  let data := fun i ↦ j.nativeBank hd S.graph ties X start old
    (TermWorker.motifData B.refresh ties finProdFinEquiv.symm w) (Fin.cast
      (j.worker_params hd term) i)
  runSegment ((j.worker hd term).table.instantiate w data).program (Scheduled.fuel hd cap j)
    (some (word j.first)) m bits = some rs

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCoreBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online realization of the selected refresh's descriptor arrays

The graph at the old canonical incidence columns is the only graph read by
the source. Its size controls the packed allocation. The resulting packets
occupy exactly group one of the refresh calendar and retain both the
successor incidence and the chosen local motif records.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

set_option quotPrecheck false

namespace CompressorRecords.RefreshCore

open BurstRAM BlockPlanner Schedule DescriptorSpace Compression Compression.DegreeRefresh
open Compression.Refresh
open PortRefresh PortRefresh.Allocation PortRefresh.LevelRecipe SourceTransport SourceOnline
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w g : ℕ} (base : BurstRAM.Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent + g))
variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _) (S.port_bound.connected_and_pos
    S.port_order).1 B.refresh)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "cur" => Script.levelsPerBlock scr * t + S.steps
local notation "start" => arrayBase L cur
local notation "s₀" => RefreshBlockPlan.shape B
local notation "ties" => RefreshBlockPlan.order B
local notation "P" => plan X (S.degreeExponent 0) (s₀).dH (s₀).ties (s₀).stride start
local notation "hC" => (S.port_bound.connected_and_pos S.port_order).1
local notation "hE" => Nat.two_pow_pos S.expanderExponent
local notation "Y" => dyadicRefreshNext X S.graph hE hC B.refresh S.port_order S.degree_bounds.2 c
local notation "N" => X.positions * 2 ^ S.portExponent
local notation "old" => packedIncidence L w cur N

/-- Certificate that the native refresh implements the selected branch, stores its terms,
represents its output incidence, and confines writes to the arena. The total charge, one
per report plus its probes, is bounded by a fixed factor times the number of input
positions. -/
structure Built (termCap : ℕ) (m : Memory w) (rs : List (Report w)) : Prop where
  fits : (P).segments ≤ 2 ^ w
  source : ∃ alloc, Build.Run X S.graph hE hC B.refresh S.port_order S.degree_bounds.2 c ties old
    start
    (s₀).stride termCap alloc m rs
  represents : ((P).output w).Represents Y (after m (eventLog rs))
  stored : Build.Stored X S.graph hE hC B.refresh c ties start (s₀).stride fits (after m
    (eventLog rs))
  writes : Writes (TermDataFrame.InArena P) (eventLog rs)
  charge : RAMBuckets.cost Report.probes rs ≤ Build.chargeFactor S.graph hE hC B.refresh
    (s₀).ties * X.positions

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementResults
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Readback of the refresh placement and publication packets

The placement and metadata reports publish the selected directory, child
operands and traversal geometry. The final two windows add the term and
successor pointers while retaining the published words.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshPlacement

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule PhaseRecipe SourceOnline
open SelectedDirectoryHistory PairSimulation.TraversalRows SourceTransport
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable {g w : ℕ} (base : Word w) (positions blocks t cap : ℕ)
variable (f : B.Entry → R) (hf : B.IsSolution f) (X : State S.portExponent (S.portExponent + g))
variable (c : Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool)

local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "first" => Script.levelsPerBlock scr * t
local notation "cur" => (first) + S.steps
local notation "head" => levelStart L (cur)
local notation "nextHead" => levelStart L (cur + 1)
local notation "start" => tableBase L (cur) (4 : Fin 6)
local notation "level" => selectedLevel B f hf X c sel
local notation "data" => packed w start X.positions
local notation "W₃" => BlockGroups.refresh B 3
local notation "W₄" => BlockGroups.refresh B 4
local notation "W₅" => BlockGroups.refresh B 5
local notation "W₆" => BlockGroups.refresh B 6
local notation "off" => List.length (Script.initial scr) + t * List.length (Script.block scr)

set_option maxHeartbeats 1200000 in
/-- The two consecutive windows have filled a directory and published its
header. The physical directory ends before the successor header. -/
structure MetadataResult (m : Memory w) (ps : List (Packet scr w)) : Prop where
  group : SourceOnline.Group scr L base cap (off + (W₃).before.length) (directoryRows L) m ps
  phases : ps.map (fun p => p.stage.phase) = (W₃).indices ++ (W₄).indices
  charge : RAMBuckets.cost Report.probes (ps.flatMap SourceWalk.Packet.reports) =
    4 * X.positions + 17
  emits : ∃ e : Emission L (cur) level m (post m ps), e.dir.pub = data
  recordWords : post m ps (head + 15) = ((B.recordLimit + 2 : ℕ) : Word w)
  geometry : ∀ (n newRows : ℕ), m (levelStart L 0 + 29) = (n : Word w) →
    PortRefresh.TraversalHeaders.HeadBank L (cur + 1) newRows m →
    PortRefresh.TraversalHeaders.Geometry (Fintype.card X.Base) g head nextHead (arrayBase L (cur))
      ⟨n, PairSimulation.NodeArguments.frameStride (slotDegree S) n⟩
      (packedIncidence L w (cur) (level).oldSlots) (packedIncidence L w (cur + 1) newRows)
      (post m ps)
  child : ∀ n : ℕ, m (levelStart L 0+29) = (n : Word w) →
    SelectedChildDirectory.Stored B L (cur) n X (post m ps)
  tapes : ps.flatMap (fun p => p.stage.choices) = List.replicate (X.positions+3) []
  frame : ∀ x, OutsideMetadata B base positions blocks t X.positions x → post m ps x = m x

local notation "shape" => RefreshBlockPlan.shape B
local notation "arena" => arrayBase L (cur)
local notation "tmp" => PortRefresh.Allocation.plan X (S.degreeExponent 0)
  (PortRefresh.LevelRecipe.Shape.dH shape) (PortRefresh.LevelRecipe.Shape.ties shape)
  (PortRefresh.LevelRecipe.Shape.stride shape) arena

set_option maxHeartbeats 1200000 in
/-- Readback and source-group accounting for all four trailing windows. -/
structure TailResult (m : Memory w) (ps : List (Packet scr w)) : Prop where
  group : SourceOnline.Group scr L base cap (off + (W₃).before.length) (directoryRows L) m ps
  phases : ps.map (fun p => p.stage.phase) =
    ((W₃).indices ++ (W₄).indices) ++ ((W₅).indices ++ (W₆).indices)
  charge : RAMBuckets.cost Report.probes (ps.flatMap SourceWalk.Packet.reports) =
    4 * X.positions + 27
  emits : ∃ e : Emission L (cur) level m (post m ps), e.dir.pub = data
  termHead : post m ps (head + 36) = ((tmp).term : Word w)
  termStride : post m ps (head + 37) = ((shape).stride : Word w)
  side : post m ps (head + 38) = 0
  absolute : post m ps (head + 39) = 0
  successorHead : post m ps (head + 40) = (nextHead : Word w)
  recordWords : post m ps (head + 15) = ((B.recordLimit + 2 : ℕ) : Word w)
  geometry : ∀ (n newRows : ℕ), m (levelStart L 0 + 29) = (n : Word w) →
    PortRefresh.TraversalHeaders.HeadBank L (cur + 1) newRows m →
    PortRefresh.TraversalHeaders.Geometry (Fintype.card X.Base) g head nextHead (arrayBase L (cur))
      ⟨n, PairSimulation.NodeArguments.frameStride (slotDegree S) n⟩
      (packedIncidence L w (cur) (level).oldSlots) (packedIncidence L w (cur + 1) newRows)
      (post m ps)
  child : ∀ n : ℕ, m (levelStart L 0+29) = (n : Word w) →
    SelectedChildDirectory.Stored B L (cur) n X (post m ps)
  tapes : ps.flatMap (fun p => p.stage.choices) = List.replicate (X.positions+8) []
  frame : ∀ x, OutsideMetadata B base positions blocks t X.positions x →
    (x < head + 36 ∨ head + 41 ≤ x) → post m ps x = m x

end CompressorRecords.RefreshPlacement

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshEmitAfter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The canonical incidence and traversal output following a selected refresh -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshEmit

open BurstRAM BlockPlanner Compression DescriptorSpace PortRefresh PhaseRecipe Schedule
open SourceOnline SourceTransport
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable {g w : ℕ} (base : Word w) (positions blocks t cap : ℕ)
variable (f : B.Entry → R) (hf : B.IsSolution f) (X : State S.portExponent (S.portExponent + g))
variable (c : Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool)

local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "W₂" => BlockGroups.refresh B 2
local notation "W₃" => BlockGroups.refresh B 3
local notation "W₄" => BlockGroups.refresh B 4
local notation "W₅" => BlockGroups.refresh B 5
local notation "W₆" => BlockGroups.refresh B 6
local notation "off" => List.length (Script.initial scr) + t * List.length (Script.block scr)

/-- Reports and data readbacks for the six incidence copies and the nine
placement and traversal publications, in their actual order. -/
structure After (m : Memory w) (copies publications : List (Packet scr w)) : Prop where
  group : SourceOnline.Group scr L base cap (off + (W₂).before.length) (directoryRows L) m
    (copies ++ publications)
  phases : (copies ++ publications).map (fun p => p.stage.phase) =
    (W₂).indices ++ (((W₃).indices ++ (W₄).indices) ++ ((W₅).indices ++ (W₆).indices))
  count : (copies ++ publications).length = 15
  quiet : ∀ p ∈ copies ++ publications, p.stage.choices = List.replicate p.stage.choices.length []
  charge : RAMBuckets.cost Report.probes ((copies ++ publications).flatMap SourceWalk.Packet.reports) ≤
    X.positions * (18 * 2 ^ (S.degreeExponent 0) + 4) + 27
  copied : RefreshCopyPackets.Copied B base positions blocks t X c m (copies.flatMap SourceWalk.Packet.reports)
  installed : RefreshPlacement.TailResult B base positions blocks t cap f hf X c sel
    (post m copies) publications

end CompressorRecords.RefreshEmit

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPrepareGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native refresh prefix before reading the selected term

The gather, bundle, offset and demand scans execute from the current graph
with empty choice tapes. They produce the numerical input to the motif
worker even when the caller has not selected a term.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
set_option quotPrecheck false

namespace CompressorRecords.RefreshPrepare

open BurstRAM BlockPlanner Schedule DescriptorSpace Compression Compression.DegreeRefresh
open Compression.Refresh
open PortRefresh PortRefresh.Allocation PortRefresh.LevelRecipe SourceTransport SourceOnline
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w g : ℕ} (base : BurstRAM.Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent + g))

local notation "s₀" => RefreshBlockPlan.shape B
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "cur" => Script.levelsPerBlock scr * t + S.steps
local notation "start" => arrayBase L cur
local notation "P" => plan X (S.degreeExponent 0) (s₀).dH (s₀).ties (s₀).stride start
local notation "ties" => RefreshBlockPlan.order B
local notation "N" => X.positions * 2 ^ S.portExponent
local notation "old" => packedIncidence L w cur N
local notation "Q" => Plan.scratch P w
local notation "D" => NewSlots.word (bits := w) (Plan.demand P)
local notation "I" => RefreshBlockPlan.input (BlockProgram.geometry B) S.steps (0 : Fin 6)

/-- The actual contiguous block interval before the selector. -/
def window : Window scr ((stages B).map (RefreshBlockPlan.stage B I)) where
  before := (BlockGroups.refresh B 1).before
  after := (rest B).map (RefreshBlockPlan.stage B I) ++ (BlockGroups.refresh B 1).after
  block := by
    have h := (BlockGroups.refresh B 1).block
    change (scr).block = (BlockGroups.refresh B 1).before ++
      (order s₀).map (RefreshBlockPlan.stage B I) ++ (BlockGroups.refresh B 1).after at h
    simpa only [← stages_rest B,List.map_append,List.append_assoc] using h

/-- The reported prefix run materializes the segment fields and the actual block demand widths
in its post-memory, writes within the planned arena, uses empty choice tapes and incurs its
stated exact charge. -/
structure Prepared (m : Memory w) (rs : List (Report w)) : Prop where
  fits : (P).segments ≤ 2 ^ w
  run : PrepareRun X old Q D ties (NewSlots.word (2 ^ g)) fits m (after m (eventLog rs)) rs
  segments : SegmentFields X Q fits (after m (eventLog rs))
  demands : ∀ b, DemandPreparation.demandAt ties (DemandScan.rowBase X (s₀).ties D b) (after m
    (eventLog rs)) =
    blockDemandWidths (splitSlots X) (bitWordFinEquiv S.portExponent) (splitWidths X) b
  writes : Writes (TermDataFrame.InArena P) (eventLog rs)
  quiet : branchPaths rs = List.replicate rs.length []
  charge : RAMBuckets.cost Report.probes rs = 6 * (P).sites + 12 * (P).segments + 3 * (P).blocks *
    (s₀).ties

end CompressorRecords.RefreshPrepare

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshBeforeGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From a current graph boundary to the native refresh selector

The three header publishers and the full demand preparation are one quiet
interval. The header reports are independent of the mathematical term.
At its final memory the physical selector sees the original block demands.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
set_option quotPrecheck false

namespace CompressorRecords.RefreshBefore

open BurstRAM BlockPlanner Schedule DescriptorSpace Compression
open BlockHeaderRun SourceOnline SourceTransport PairSimulation.LocalHistory
open PortRefresh PortRefresh.LevelRecipe
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)
variable {w g : ℕ} (base : Word w) (positions blocks t : ℕ) (X : State S.portExponent
    (S.portExponent + g))
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "fl" => Script.levelsPerBlock scr * t
local notation "cur" => fl + S.steps
local notation "nxt" => fl + (S.steps + 1)
local notation "start" => arrayBase L cur
local notation "T" => packedIncidence L w cur (X.positions * 2 ^ S.portExponent)
local notation "role" => Scalars.Pass.refresh S.portExponent (S.degreeExponent 0) S.expanderExponent
local notation "origin" => PassOrigin.refresh (B := B) (f := f) (hf := hf) X
local notation "c₀" => defaultSelection origin
local notation "v" => RefreshPlacement.selectedLevel B f hf X c₀ []
local notation "hwin" => RefreshHeaders.window B
local notation "pwin" => RefreshPrepare.window B
local notation "offset" => (scr).initial.length + t * (scr).block.length + (hwin).before.length
local notation "log" => (fun xs : List (Packet scr w) ↦ xs.flatMap SourceWalk.Packet.reports)
local notation "P" => PortRefresh.Allocation.plan X (S.degreeExponent 0)
  (RefreshBlockPlan.shape B).dH
  (RefreshBlockPlan.shape B).ties (RefreshBlockPlan.shape B).stride start

/-- Certifies the consecutive header and preparation packet groups before the refresh core,
including their reports, preserved incidence and traversal headers, quiet choices and exact
probe charge. -/
structure Before (cap : ℕ) (m : Memory w) (hs ds : List (Packet scr w)) : Prop where
  group : SourceOnline.Group scr L base cap offset (directoryRows L) m (hs ++ ds)
  phases : (hs ++ ds).map (fun q ↦ q.stage.phase) = (hwin).indices ++ (pwin).indices
  headerReports : log hs = reports v L cur nxt m
  oldLive : cur < (L).levels
  newLive : nxt < (L).levels
  headerRun : Substep v L ⟨cur,oldLive⟩ ⟨nxt,newLive⟩ (by change 6 ≤ 54; decide) m
  counts : LevelFields.Published L cur v (Scalars.ofOrigin (v).origin).expanderDegree (post m hs)
  inputHeader : RefreshCore.Header (Fintype.card X.Base) g (levelStart L cur) start T (post m hs)
  represented : (T).Represents X (post m hs)
  atOldHeads : TraversalHeaders.HeadBank L cur (v).oldSlots (post m hs)
  atNewHeads : TraversalHeaders.HeadBank L nxt (v).outputSlots (post m hs)
  headerPitch : post m hs ((pt).directory - 1).val = (levelWords L : Word w)
  headerRows : post m hs (pt).rows.val = (directoryRows L : Word w)
  data : RefreshPrepare.Prepared B base positions blocks t X (post m hs) (log ds)
  header : RefreshCore.Header (Fintype.card X.Base) g (levelStart L cur) start T (post m (hs ++ ds))
  oldHeads : TraversalHeaders.HeadBank L cur (v).oldSlots (post m (hs ++ ds))
  newHeads : TraversalHeaders.HeadBank L nxt (v).outputSlots (post m (hs ++ ds))
  pitch : post m (hs ++ ds) ((pt).directory - 1).val = (levelWords L : Word w)
  rows : post m (hs ++ ds) (pt).rows.val = (directoryRows L : Word w)
  quiet : ∀ p ∈ hs ++ ds, p.stage.choices = List.replicate p.stage.choices.length []
  charge : RAMBuckets.cost Report.probes (log (hs ++ ds)) =
    ScheduledRates.headerRate (BlockProgram.geometry B) role + (6 * (P).sites + 12 *
      (P).segments + 3 * (P).blocks * (RefreshBlockPlan.shape B).ties)

end CompressorRecords.RefreshBefore

end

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
local notation "O" => BlockProgram.arena B i.val 0

/-- The exact two-visit interval occupied by demand gathering and term selection in the
repeated block script. -/
def window : BlockPlanner.Window A (termVisits B i O) where
  before := BlockIndex.earlier B i ++ prior B i
  after := remaining B i ++ BlockIndex.later B i
  block := by
    change BlockProgram.block B = _
    rw [BlockIndex.split_block B i]
    simp only [prior,remaining,BlockProgram.shrink,List.append_assoc,List.drop_left]
    simp only [ShrinkBlockInputs.beforeSlices,List.append_assoc]

end CompressorRecords.ShrinkTermOnline

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshSplitWindows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Three consecutive online windows around the refresh selector

Each native subwalk retains its reports while the dispatcher computes its
own rows. The earlier physical columns and the level header survive all
three subwalks, since every worker writes only to its refresh workspace.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
set_option quotPrecheck false

namespace CompressorRecords.RefreshCore

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PhaseRecipe BlockPlanner Schedule
open DescriptorSpace PortRefresh PortRefresh.LevelRecipe PortRefresh.Allocation SourceTransport SourceOnline
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
local notation "scr" => BlockProgram.script B
local notation "sh" => RefreshBlockPlan.shape B
local notation "I" => RefreshCore.input B
local notation "W" => BlockGroups.refresh B 1

def lists : List (List (BlockPlanner.Visit)) :=
  [(RefreshPrepare.stages B).map (RefreshBlockPlan.stage B I),[RefreshBlockPlan.stage B I .term],
    (afterTerm B).map (RefreshBlockPlan.stage B I)]

theorem flattened : (lists B).flatten = entries B := by
  change _ = (LevelRecipe.order sh).map (RefreshBlockPlan.stage B I)
  rw [stage_split]
  simp only [lists,List.flatten_cons,List.flatten_nil,List.append_nil,List.map_append,List.map_cons,
    List.cons_append,List.nil_append]

/-- The one-stage window for selecting a refresh term, immediately after the refresh
preparation stages. -/
def selectWindow : Window scr [RefreshBlockPlan.stage B I .term] :=
  BlockGroups.within W (lists B) (flattened B) ⟨1,show 1 < 3 by decide⟩

/-- The window for the remaining refresh stages after the selected term. -/
def finishWindow : Window scr ((afterTerm B).map (RefreshBlockPlan.stage B I)) :=
  BlockGroups.within W (lists B) (flattened B) ⟨2,show 2 < 3 by decide⟩

variable {w g : ℕ} (base : BurstRAM.Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent+g))
variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _) (S.port_bound.connected_and_pos S.port_order).1 B.refresh)
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "cur" => Script.levelsPerBlock scr*t+S.steps
local notation "head" => levelStart L cur
local notation "start" => arrayBase L cur
local notation "old" => packedIncidence L w cur (X.positions*2^S.portExponent)

/-- The three incoming memory facts needed by all refresh subwindows. -/
structure EntryState (m : Memory w) : Prop where
  header : Header (Fintype.card X.Base) g head start old m
  rows : m (pt).rows.val = (directoryRows L : BurstRAM.Word w)
  pitch : m ((pt).directory-1).val = (levelWords L : BurstRAM.Word w)

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshGroupSplit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The real refresh group on both sides of its selector

The prefix, singleton selector and suffix consume the original refresh
reports in order. Their online ordinals are consecutive. The prefix is the
choice-independent graph preparation, the singleton contains precisely
the canonical term choice, and each suffix packet consumes empty tapes.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
set_option quotPrecheck false

namespace CompressorRecords.RefreshCore

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PhaseRecipe BlockPlanner Schedule
open DescriptorSpace PortRefresh PortRefresh.LevelRecipe PortRefresh.Allocation SourceTransport SourceOnline
open PairSimulation.LocalHistory
open scoped Fin.CommRing Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable {w g : ℕ} (base : BurstRAM.Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent+g))
variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _) (S.port_bound.connected_and_pos S.port_order).1 B.refresh)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "cur" => Script.levelsPerBlock scr*t+S.steps
local notation "start" => arrayBase L cur
local notation "old" => packedIncidence L w cur (X.positions*2^S.portExponent)
local notation "sh" => RefreshBlockPlan.shape B
local notation "P" => plan X (sh).a₀ (sh).dH (sh).ties (sh).stride start
local notation "hc" => (S.port_bound.connected_and_pos S.port_order).1
local notation "he" => Nat.two_pow_pos S.expanderExponent
local notation "hd" => S.degree_bounds.2
local notation "ties" => RefreshBlockPlan.order B
local notation "dst" => NewSlots.word (bits := w) (Plan.term P)
local notation "W" => BlockGroups.refresh B 1
local notation "ord" => (scr).initial.length+t*(scr).block.length+(W).before.length
local notation "total" => directoryRows L
local notation "Pkt" => SourceOnline.Packet scr w
local notation "o" => PassOrigin.refresh (B:=B) (f:=f) (hf:=hf) X

/-- Three exact consecutive packet ranges of the compiled refresh. -/
structure SelectedSplit (termCap cap : ℕ) (m : Memory w) (pre : List Pkt) (sel : Pkt) (tail : List Pkt) : Prop where
  whole : Group scr L base cap ord total m (pre++sel::tail)
  prePhases : pre.map (fun p => p.stage.phase) = (RefreshPrepare.window B).indices
  selPhase : sel.stage.phase = index B (CanonicalWorker.refreshTermIndex B)
  tailPhases : tail.map (fun p => p.stage.phase) = (finishWindow B).indices
  preCount : pre.length = 3+(sh).ties
  preQuiet : ∀ p ∈ pre, p.stage.choices = List.replicate p.stage.choices.length []
  selTapes : sel.stage.choices = List.ofFn (workerTapes o w c)
  tailQuiet : ∀ p ∈ tail, p.stage.choices = List.replicate p.stage.choices.length []
  fits : (P).segments ≤ 2^w
  prepare : PrepareRun X old ((P).scratch w) (NewSlots.word (bits := w) (P).demand) ties (NewSlots.word (2^g))
    fits m (post m pre) (pre.flatMap SourceWalk.Packet.reports)
  selected : termRun S.graph he hc B.refresh ties X (NewSlots.word (P).demand) dst (sh).stride termCap
    (blockTapes S.graph he hc B.refresh X c w) sel.input = some sel.reports
  finished : Finish.Run X S.graph he hc B.refresh S.port_order hd c dst (sh).stride ((P).inputs w) ((P).output w)
    sel.output (tail.flatMap SourceWalk.Packet.reports)

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorNativePassRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Communication rates of the installed pass program

All source calls and probes are charged at their actual multiplicity. The
online controller charges a fixed amount per source call and a fixed recipe
overhead per source packet. The latter is bounded by the number of visits
in the single hardwired block. Neither charge uses the private burst clock.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM BlockPlanner Schedule Compression PassTimeline

/-- Charge per position when the raw source workers use at most `raw`
units per position in the pass. -/
def nativePassRate (A : Script) (raw : ℕ) : ℕ :=
  raw*(arity A.catalog+3) + A.block.length*(Online.Run.maxReads A.plan+4*arity A.catalog+26)

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshEmitCost
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Communication cost of the entire refresh pass

The three header publications, the selected native core, six incidence copies,
and the traversal publications account for all source reports. Their combined
charge is linear in the number of positions of the old graph. Calendar costs
use the number of actual visits in the fixed block.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.RefreshEmit

open BurstRAM BlockPlanner Schedule Compression DescriptorSpace SourceOnline ScheduledTrace
open PortRefresh PairSimulation.LocalHistory
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
local notation "role" => Scalars.Pass.refresh S.portExponent (S.degreeExponent 0) S.expanderExponent
local notation "headerRate" => ScheduledRates.headerRate (BlockProgram.geometry B) role
local notation "coreRate" => Build.chargeFactor S.graph (Nat.two_pow_pos S.expanderExponent)
  (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh (LevelRecipe.Shape.ties (RefreshBlockPlan.shape B))
local notation "copyRate" => 18*2^(S.degreeExponent 0)+4

/-- One fixed source charge per old position. The two additive publication
costs are absorbed because every incoming state has at least one position. -/
def rawRate : ℕ := headerRate + coreRate + copyRate + 27

end CompressorRecords.RefreshEmit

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

def segmentAt (s : Segment P cap st m) (eq : st' = st) : Segment P cap st' m :=
  ⟨s.bits,s.logs,by rw [eq]; exact s.run⟩

def cutAt (c : Cut P cap st m I) (eq : st' = st) : Cut P cap st' m I where
  part i := segmentAt (c.part i) eq
  separate i j a b e := c.separate i j a b e
  cover bs rs run halt := by rw [eq] at run halt; exact c.cover bs rs run halt

/-- Use the register state actually returned by a preceding interval,
leaving all tapes, reports, source costs and memories definitionally equal. -/
def QuietInterval.atState (s : QuietInterval A pub cap small st m) (eq : st' = st) :
    QuietInterval A pub cap small st' m where
  segment := segmentAt s.segment eq
  quiet := s.quiet
  stable := s.stable
  state := by change endState st' s.segment.logs = some 0; rw [eq]; exact s.state
  source := ⟨s.source.logs,by subst st'; exact s.source.run,s.source.frame⟩

/-- Transport a selector interval and its branch evidence to an equal initial state. -/
def SelectorInterval.atState (s : SelectorInterval A pub cap small st m I) (eq : st' = st) :
    SelectorInterval A pub cap small st' m I where
  cut := cutAt s.cut eq
  frame := ⟨s.frame.parts,fun bs rs run => s.frame.prefix bs rs (eq ▸ run)⟩
  state i := by change endState st' (s.cut.part i).logs = some 0; rw [eq]; exact s.state i
  source i := ⟨(s.source i).logs,by subst st'; exact (s.source i).run,(s.source i).frame⟩

end CompressorRecords.ScheduledTrace

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermRowStart
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical row invariant at a compressor term selector

The fixed term table reads a demand row and writes its selected supply
coordinates. For any successful choice tape it preserves all demand
inputs, writes outside the scheduler frame, returns the next ordinal,
and satisfies the row-specific clock. The script recipe supplies its
actual bank from the current RAM.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM TermRecordScan MotifGrid MotifBlocks MotifConversion MotifSelector Schedule OrdinalRun
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {J D S : Type} [Fintype J] [Fintype D] [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable {d n : ℕ} (order : Fin d ≃ D) (supply : Fin n ≃ S) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)

/-- Genuine local inverse for any catalog occurrence of the fixed term
worker, using its actual call-frame and event bound. -/
theorem workerStep {workers m M w cap fuel : ℕ} (C : Catalog workers) (j : Fin workers)
    (ports : Schedule.Ports w) (passEq : C j = motifPass B order n)
    (layout : Layout m d n w) (addr : Fin 4 → BurstRAM.Word w) (haddr : Addresses layout addr)
    (demand : Fin m → D → ℕ) (hD : ∀ i x, demand i x ≤ M)
    (width : frameFit B order supply hp hq + 4*Nat.clog 2 (M+1) ≤ w)
    (clock : budget B d n w M ≤ fuel) (hcap : fuel ≤ cap) (hstop : m < 2^w)
    (apart : ∀ i x, ControlCell (C j).params ports x → layout.Outside i x) :
    Online.WorkerStep ports j (catalogWords B order supply C j addr passEq) (m : BurstRAM.Word w) cap fuel
      (fun _ mem => Inputs order layout demand mem) := by
  intro st mem bs rep frame inv active source
  have hi : st.val < m := by
    change st.val < m % (2^w) at active
    rwa [Nat.mod_eq_of_lt hstop] at active
  let i : Fin m := ⟨st.val,hi⟩
  have stEq : (i.val : BurstRAM.Word w)=st := Fin.ext (Nat.mod_eq_of_lt st.isLt)
  have capBound := clock.trans hcap
  have concrete : execute (program B order supply addr) cap ((program B order supply addr).start st) mem bs = some rep :=
    (call_catalog B order supply passEq addr cap st mem bs).symm.trans source
  rw [← stEq] at concrete
  obtain ⟨next,inv',keep,_,short⟩ := (call_frame B order supply hp hq).choose_spec m M w width
    layout addr haddr demand hD cap capBound mem inv i bs rep concrete
  exact ⟨short.trans_le clock,_,next,ready_of_preserved C j ports frame (fun x hx => keep x (apart i x hx)),inv'⟩

open DescriptorSpace BlockPlanner SourceOnline SourceTransport

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationWorkspaceWorkerCut
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering a semantic term from the physical workspace-framed selector -/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords CompressorRecords.SelectedTerms NetworkKernel BurstRAM
open CompressorRecords.Schedule CompressorRecords.Schedule.Online
open DescriptorSpace BlockPlanner SourceTransport
open scoped Fin.CommRing

variable {k : Type*} [Field k] {S : BlockSchedule k} {B : S.Templates}
  {A : Type*} [CommRing A] {f : B.Entry → A} {hf : B.IsSolution f}
  {a g b n w cap : ℕ} {X : State a g} {p : StatePass A X b n} {o : PassOrigin B f hf p}

variable (I : WorkerInput o w) (script : Script) (L : DescriptorSpace.Layout) (pub : Fin 11 → Word w)

section Endpoints

variable {m : Memory w} (entry : Run.RowStart script.plan (OnlineWorkspace.ports (C := script.catalog) pub) cap m)
    (controls : Run.ControlBounds script.plan cap (w := w)) (state : Word w)
    (tag : m (OnlineWorkspace.ports (C := script.catalog) pub).tag.val = LiveStageLink.tagWord w (calendarIndex script.size script.size))
    (live : m (OnlineWorkspace.ports (C := script.catalog) pub).ordinal.val < m (OnlineWorkspace.ports (C := script.catalog) pub).rows.val) (installed : RowStartTable entry = I.table)
    (fuel : entry.fuel = I.fuel) (start : Directory.start script.catalog (OnlineWorkspace.ports (C := script.catalog) pub) (rowInput script.plan (OnlineWorkspace.ports (C := script.catalog) pub) m entry.phase) = 0)
    (stop : (Directory.bound script.catalog (OnlineWorkspace.ports (C := script.catalog) pub) (rowInput script.plan (OnlineWorkspace.ports (C := script.catalog) pub) m entry.phase)).val = o.motifCount)
    (memory : Directory.prepared script.catalog (OnlineWorkspace.ports (C := script.catalog) pub) (rowInput script.plan (OnlineWorkspace.ports (C := script.catalog) pub) m entry.phase) = I.memory)
    (hg : arity script.catalog = L.shape.arity) (hb : (pub 2).val = L.base) (fit : levelStart L 0 < 2^w)
    (bank : Workspace.Installed (arity script.catalog) (pub 2) m)
    (room : (m (OnlineWorkspace.ports (C := script.catalog) pub).ordinal.val).val < directoryRows L) (placement : ∀ i, levelStart L 0 ≤ (I.layout.base i).val)
local notation "cut" => I.workspaceSelectorCut script L pub entry controls state tag live installed fuel
  start stop memory hg hb fit bank room placement

/-- Every intermediate call in the selected prefix also preserves the words
preceding the workspace, including the enclosing machine's stage tag. -/
theorem WorkerInput.workspaceSelectorCut_stable (i : p.step.Choice) :
    SourceBankFrame.Stable ((pub 2).val+6) m ((cut).part i).logs := by
  have valid := I.selectedStep_valid entry live installed fuel start stop memory i
  exact (SourceBankFrame.row_stable script L (pub 2) hg hb fit m _ _ room valid.input valid.source
    (selected_writes I L i placement)).framed _

end Endpoints
end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationWorkspacePrefix
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Protected addresses on arbitrary partial terminal-selector tapes

A prefix ending between two motifs can be successful even when no choice
exists for a later motif. Each actual data call writes only in its placed
row. Once the closing guard is reached, the complete source tape decodes
to a mathematical term and the following calls belong to its continuation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords CompressorRecords.SelectedTerms NetworkKernel BurstRAM
open CompressorRecords.Schedule CompressorRecords.Schedule.Online
open DescriptorSpace BlockPlanner SourceTransport
open scoped Fin.CommRing

variable {k : Type*} [Field k] {S : BlockSchedule k} {B : S.Templates}
  {A : Type*} [CommRing A] {f : B.Entry → A} {hf : B.IsSolution f}
  {a g b n w cap : ℕ} {X : State a g} {p : StatePass A X b n} {o : PassOrigin B f hf p}

variable (I : WorkerInput o w) (script : Script) (L : DescriptorSpace.Layout) (pub : Fin 11 → Word w)
local notation "pt" => Workspace.ports (arity script.catalog) (pub 2)
local notation "H" => levelStart L 0

open BranchSegments
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (workerLow)
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (workerBanks)

variable {m : Memory w} (entry : Run.RowStart script.plan (OnlineWorkspace.ports (C := script.catalog) pub) cap m)
    (controls : Run.ControlBounds script.plan cap (w := w)) (state : Word w)
    (tag : m (OnlineWorkspace.ports (C := script.catalog) pub).tag.val = LiveStageLink.tagWord w (calendarIndex script.size script.size))
    (live : m (OnlineWorkspace.ports (C := script.catalog) pub).ordinal.val < m (OnlineWorkspace.ports (C := script.catalog) pub).rows.val) (installed : RowStartTable entry = I.table)
    (fuel : entry.fuel = I.fuel) (start : Directory.start script.catalog (OnlineWorkspace.ports (C := script.catalog) pub) (rowInput script.plan (OnlineWorkspace.ports (C := script.catalog) pub) m entry.phase) = 0)
    (stop : (Directory.bound script.catalog (OnlineWorkspace.ports (C := script.catalog) pub) (rowInput script.plan (OnlineWorkspace.ports (C := script.catalog) pub) m entry.phase)).val = o.motifCount)
    (memory : Directory.prepared script.catalog (OnlineWorkspace.ports (C := script.catalog) pub) (rowInput script.plan (OnlineWorkspace.ports (C := script.catalog) pub) m entry.phase) = I.memory)
    (hg : arity script.catalog = L.shape.arity) (hb : (pub 2).val = L.base) (fit : levelStart L 0 < 2^w)
    (bank : Workspace.Installed (arity script.catalog) (pub 2) m)
    (room : (m (OnlineWorkspace.ports (C := script.catalog) pub).ordinal.val).val < directoryRows L) (placement : ∀ i, levelStart L 0 ≤ (I.layout.base i).val)
local notation "cut" => I.workspaceSelectorCut script L pub entry controls state tag live installed fuel
  start stop memory hg hb fit bank room placement

/-- Invert every submitted prefix, including prefixes with no accepting
extension. The scheduler can pass control beyond this row only after the
actual choice tape has identified one of the mathematical terms. -/
theorem WorkerInput.workspaceSelectorCut_prefixFrame :
    (cut).PrefixFrame ((pub 2).val+6) := by
  constructor
  · exact I.workspaceSelectorCut_stable script L pub entry controls state tag live installed fuel start stop memory
      hg hb fit bank room placement
  · intro bits logs run
    let x := rowInput script.plan pt m entry.phase
    let prep : Segment (program script.plan pt) cap (some state) m :=
      ⟨List.replicate 3 [], preparation script.plan pt m entry.phase, by
        change runSegment _ _ _ _ ([] :: [] :: [] :: []) = _
        rw [prepare_segment script.plan pt state m entry.phase tag controls.tags live entry.calendarPhase entry.liveRow
          controls.calendar entry.recipeCap controls.launch []]
        simp [runSegment]⟩
    have stable := SourceBankFrame.preparation_stable script L (pub 2) hg hb fit m entry.phase room
    let framed := OnlineWorkspace.framedSegment script.plan pub prep (stable.banks bank)
    have keep : SourceBankFrame.Stable ((pub 2).val+6) m framed.logs := stable.framed _
    rcases Cut.deterministic_prefix framed 3 rfl keep run with short | ⟨tail,rfl⟩
    · exact Or.inl short
    rw [PrimedSchedule.runSegment_append, framed.run] at run
    change (runSegment _ _ framed.state framed.memory tail).map _ = some logs at run
    obtain ⟨reps,suffix,rfl⟩ := Option.map_eq_some_iff.mp run
    obtain ⟨ps,pm⟩ := preparation_effect script.plan pt state m entry.phase
    have stateEq : framed.state = some (Directory.start script.catalog pt x) :=
      (OnlineWorkspace.framedSegment_state script.plan pub prep _).trans ps
    have memoryEq : framed.memory = Directory.prepared script.catalog pt x :=
      (OnlineWorkspace.framedSegment_memory script.plan pub prep _).trans pm
    rw [stateEq,memoryEq] at suffix
    have prepared := stable.installed bank (preparation script.plan pt m entry.phase).length
    rw [List.take_length,pm] at prepared
    have low : (pub 2).val+6 ≤ H := by
      simp only [hb,levelStart,levelsBase,Nat.zero_mul,Nat.add_zero,directoryBase,plannerTag,frameBase]
      omega
    have apart := fun i => low.trans (placement i)
    rcases OnlineWorkspace.workerPrefixCases script.plan pub entry.worker _ _ cap entry.fuel entry.invariant
      entry.dataStep (workerBanks I script pub entry installed stop apart) ((pub 2).val+6)
      (fun st mem bs rep _ live run => workerLow I script pub entry installed stop apart st mem bs rep live run)
      controls.tags _ _ entry.ready entry.initialInv prepared tail reps suffix with ⟨hprefix,_⟩ | ⟨db,rest,raw,hb,hr,hv⟩
    · left
      apply keep.append
      change SourceBankFrame.Stable ((pub 2).val+6) framed.memory reps
      rw [memoryEq]
      exact hprefix
    · let recovered : Directory.Row script.size w := ⟨x,entry.worker,entry.fuel,db,raw⟩
      have valid : recovered.Valid script.catalog pt :=
        ⟨by simp [recovered,x,rowInput,writeMemory],entry.liveRow,entry.positiveFuel,hr,hv⟩
      obtain ⟨_,term,he,_⟩ := I.validRow_unique recovered valid installed fuel start stop memory
      right
      refine ⟨term,rest,?_⟩
      change [] :: [] :: [] :: tail = [] :: [] :: [] :: ((List.ofFn (workerTapes o w term) ++ [[]]) ++ rest)
      rw [hb,show db = List.ofFn (workerTapes o w term) from he,List.append_assoc]
      rfl

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationWorkspaceSelectorInterval
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical selector interval and its row-specific source clock -/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords CompressorRecords.SelectedTerms NetworkKernel BurstRAM
open CompressorRecords.Schedule CompressorRecords.Schedule.Online
open DescriptorSpace BlockPlanner SourceTransport
open scoped Fin.CommRing

variable {k : Type*} [Field k] {S : BlockSchedule k} {B : S.Templates}
  {A : Type*} [CommRing A] {f : B.Entry → A} {hf : B.IsSolution f}
  {a g b n w cap : ℕ} {X : State a g} {p : StatePass A X b n} {o : PassOrigin B f hf p}

variable (I : WorkerInput o w) (script : Script) (L : DescriptorSpace.Layout) (pub : Fin 11 → Word w)
local notation "pt" => Workspace.ports (arity script.catalog) (pub 2)

open BranchSegments

variable {m : Memory w} (entry : Run.RowStart script.plan (OnlineWorkspace.ports (C := script.catalog) pub) cap m)
    (controls : Run.ControlBounds script.plan cap (w := w)) (state : Word w)
    (tag : m (OnlineWorkspace.ports (C := script.catalog) pub).tag.val = LiveStageLink.tagWord w (calendarIndex script.size script.size))
    (live : m (OnlineWorkspace.ports (C := script.catalog) pub).ordinal.val < m (OnlineWorkspace.ports (C := script.catalog) pub).rows.val) (installed : RowStartTable entry = I.table)
    (fuel : entry.fuel = I.fuel) (start : Directory.start script.catalog (OnlineWorkspace.ports (C := script.catalog) pub) (rowInput script.plan (OnlineWorkspace.ports (C := script.catalog) pub) m entry.phase) = 0)
    (stop : (Directory.bound script.catalog (OnlineWorkspace.ports (C := script.catalog) pub) (rowInput script.plan (OnlineWorkspace.ports (C := script.catalog) pub) m entry.phase)).val = o.motifCount)
    (memory : Directory.prepared script.catalog (OnlineWorkspace.ports (C := script.catalog) pub) (rowInput script.plan (OnlineWorkspace.ports (C := script.catalog) pub) m entry.phase) = I.memory)
    (hg : arity script.catalog = L.shape.arity) (hb : (pub 2).val = L.base) (fit : levelStart L 0 < 2^w)
    (bank : Workspace.Installed (arity script.catalog) (pub 2) m)
    (room : (m (OnlineWorkspace.ports (C := script.catalog) pub).ordinal.val).val < directoryRows L) (placement : ∀ i, levelStart L 0 ≤ (I.layout.base i).val)
local notation "framedCut" => I.workspaceSelectorCut script L pub entry controls state tag live installed fuel
  start stop memory hg hb fit bank room placement
local notation "selected" => I.selectedStep entry


variable {small : ℕ} (smallBounds : Run.ControlBounds script.plan small (w := w))
    (recipeClock : (script.plan.recipes entry.phase).2.code.length+1+2*N script.size script.size+5 ≤ small)
    (dataClock : entry.fuel+3+4*((script.catalog entry.worker).params+1)+2*N script.size script.size+5 ≤ small)

/-- The physical selector at the outer clock, with the exact same inner row
reports verified at the smaller computational clock used for charging. -/
noncomputable def WorkerInput.workspaceSelectorInterval :
    ScheduledTrace.SelectorInterval script pub cap small (some state) m p.step.Choice where
  cut := framedCut
  frame := I.workspaceSelectorCut_prefixFrame script L pub entry controls state tag live installed fuel start stop memory
    hg hb fit bank room placement
  state := I.workspaceSelectorCut_state script L pub entry controls state tag live installed fuel start stop memory
    hg hb fit bank room placement
  source i :=
    let s := (selected) i
    let valid := I.selectedStep_valid entry live installed fuel start stop memory i
    let short : s.Valid script.plan pt small m := ⟨valid.phase,valid.active,valid.input,valid.source,recipeClock,dataClock⟩
    ⟨rowLog script.plan pt m s.phase s.row, (Run.oneRow script.plan pt (state := state) smallBounds tag s short).run,rfl⟩

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationWorkspaceSelectorPost
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected term packet at its physical workspace boundary

The script's selector occurrence determines the native worker input and
the private clock. Its workspace interval consumes the term's worker tapes.
A source packet with those tapes therefore describes the memory and cost
of that particular branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM Compression DescriptorSpace Schedule SourceTransport PairSimulation.LocalHistory
open scoped Fin.CommRing
attribute [local irreducible] BlockProgram.script

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
    {A : Type*} [CommRing A] {f : B.Entry → A} {hf : B.IsSolution f}
    {a g b n w : ℕ} {X : State a g} {p : StatePass A X b n}

/-- Inputs and clock bounds at the actual calendar occurrence of the native term selector. -/
structure SelectorSite (o : PassOrigin B f hf p) (L : Layout) (pub : Fin 11 → Word w)
    (cap small : ℕ) (m : Memory w) (script : BlockPlanner.Script := BlockProgram.script B) where
  /-- Native worker input for the term selector at this occurrence in the scheduled block. -/
  I : WorkerInput o w
  /-- Index of this term-selector occurrence in the block planner's script. -/
  j : Fin script.size
  /-- Certificate that the selected calendar occurrence starts this worker on its intended row,
  with the recorded table, fuel, bounds, and input memory. -/
  start : I.SelectorBoundary script (pub 2) m cap j
  placement : ∀ i, levelStart L 0 ≤ (I.layout.base i).val
  recipeClock : (script.plan.recipes start.entry.phase).2.code.length + 1 + 2 * Online.N script.size script.size + 5 ≤ small
  dataClock : start.entry.fuel + 3 + 4 * ((script.catalog start.entry.worker).params + 1) + 2 * Online.N script.size script.size + 5 ≤ small

namespace SelectorSite

variable {o : PassOrigin B f hf p} {L : Layout} {pub : Fin 11 → Word w} {cap small : ℕ} {m : Memory w}

variable {script : BlockPlanner.Script}

variable (site : SelectorSite o L pub cap small m script)
    (bounds : Online.Run.ControlBounds script.plan cap (w := w))
    (smallBounds : Online.Run.ControlBounds script.plan small (w := w))
    (hg : arity script.catalog = L.shape.arity) (hb : (pub 2).val = L.base)
    (fit : levelStart L 0 < 2 ^ w) (bank : Workspace.Installed (arity script.catalog) (pub 2) m)
    (tag : m (Workspace.ports (arity script.catalog) (pub 2)).tag.val = LiveStageLink.tagWord w (Online.calendarIndex script.size script.size)) (live : m (Workspace.ports (arity script.catalog) (pub 2)).ordinal.val < m (Workspace.ports (arity script.catalog) (pub 2)).rows.val)
    (room : (m (Workspace.ports (arity script.catalog) (pub 2)).ordinal.val).val < directoryRows L)

/-- Execute the installed selector from calendar state zero at its two clocks. -/
noncomputable def interval : SelectorInterval script pub cap small (some 0) m p.step.Choice :=
  site.I.workspaceSelectorInterval script L pub site.start.entry bounds 0 tag live
    site.start.table site.start.fuel site.start.start site.start.stop site.start.memory
    hg hb fit bank room site.placement smallBounds site.recipeClock site.dataClock

end SelectorSite
end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectorSitePacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing a native selector from its prepared source visit

The source worker carries the demand rows in the data suffix. The calendar
and launcher write their own fields below that suffix, so the worker can
use the actual prepared memory at this occurrence. Comparing the launch
with the evaluated recipe identifies all four public address parameters.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace.SelectorSite

open BurstRAM Compression DescriptorSpace Schedule SourceTransport PairSimulation.LocalHistory
open SelectedTerms BlockPlanner
open scoped Fin.CommRing
attribute [local irreducible] BlockProgram.script

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
    {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}
    {a g b n w : ℕ} {X : State a g} {p : StatePass R X b n}
    {o : PassOrigin B f hf p} {L : Layout} {pub : Fin 11 → Word w}
    {cap small ordinal total : ℕ} {m raw : Memory w}

local notation "script" => BlockProgram.script B

/-- Physical worker information for one source packet, independent of the
live calendar memory at which the corresponding row will be installed. -/
structure SourceWorker (I : WorkerInput o w) (L : Layout) (pkt : SourceOnline.Packet script w) : Prop where
  code : (script).catalog pkt.stage.phase =
    TermWorker.motifPass (grid o).block (grid o).demandOrder.entries (grid o).e
  start : pkt.stage.start = 0
  stop : pkt.stage.stop.val = o.motifCount
  params : ∀ j, pkt.stage.params j = TermWorker.catalogWords (grid o).block
    (grid o).demandOrder.entries (grid o).supplyOrder.entries (script).catalog pkt.stage.phase I.addr code j
  fuel : pkt.stage.fuel = I.fuel
  width : SelectedTermWorker.fitConstant B+4*Nat.clog 2 (X.maxWireWidth+1) ≤ w
  readable : ∀ i, levelStart L 0 ≤ (I.layout.source i).val
  writable : ∀ i, levelStart L 0 ≤ (I.layout.base i).val
  inputs : Agree (levelStart L 0 ≤ ·) I.memory pkt.input

end CompressorRecords.ScheduledTrace.SelectorSite

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshSelectorInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The actual term-worker input at a refresh boundary

The native preparation fills one demand row for each old base and residual lane.
Its physical order and term addresses give the input of the local-history
selector before any of its term bits are read.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.RefreshSelector

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PairSimulation.LocalHistory
open PortRefresh PortRefresh.LevelRecipe SelectedTerms NewSlots
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh (termInputs)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {A : Type*} [CommRing A] (f : B.Entry → A) (hf : B.IsSolution f)
variable {g w : ℕ} (X : State S.portExponent (S.portExponent+g))
local notation "O" => PassOrigin.refresh (B := B) (f := f) (hf := hf) X
local notation "sh" => RefreshBlockPlan.shape B
local notation "ord" => RefreshBlockPlan.order B
local notation "n" => Fintype.card X.Base * 2^g
local notation "d" => Shape.ties sh
local notation "stride" => Shape.stride sh
local notation "e" => (Shape.ports sh)*(Shape.dH sh)
local notation "demand" => blockDemandWidths (splitSlots X) (bitWordFinEquiv S.portExponent) (splitWidths X)

/-- The two allocations and the dense demand readback generated by `prepare_verified`
supply all machine inputs of the physical selector. The instruction budget may
be any supplied cap at least as large as the motif worker's checked budget. -/
def workerInput (source dest : BurstRAM.Word w) (sep : source.val+n*d ≤ dest.val) (room : dest.val+n*stride < 2^w)
    (width : SelectedTermWorker.fitConstant B+4*Nat.clog 2 (X.maxWireWidth+1) ≤ w)
    (cap : ℕ) (clock : TermWorker.budget B.refresh d e w X.maxWireWidth ≤ cap) (m : Memory w)
    (data : ∀ s, DemandPreparation.demandAt ord (DemandScan.rowBase X d source s) m = demand s) :
    WorkerInput O w := by
  let layout := PortRefresh.termRows X source dest stride le_rfl sep room
  let addr := PortRefresh.termAddresses source dest stride d
  have hin := termInputs ord X source dest stride le_rfl sep room m data
  have hi : TermRecordScan.Inputs (grid O).demandOrder.entries layout (PairSimulation.LocalHistory.termRows O).demand m := by
    intro i
    exact (hin i).trans (demand_order B f hf X i).symm
  let W := SelectedTermWorker.input O width layout addr
    (TermWorker.addresses_strided source.val dest.val d stride le_rfl le_rfl sep room) m hi
  exact {W with fuel := cap, clock := clock}

end CompressorRecords.RefreshSelector

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshSelectorPacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical selector packet at the degree-refresh cut

The fixed block index identifies the term worker following the gathered demand
rows. Its four address operands are computed from the live header. The same
packet is prepared at that ordinal in each repetition of the fixed script.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.RefreshSelector

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PairSimulation.LocalHistory
open PortRefresh PortRefresh.LevelRecipe SelectedTerms NewSlots BlockPlanner DescriptorSpace
open Schedule PhaseRecipe SourceTransport
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable {g w : ℕ} (X : State S.portExponent (S.portExponent+g))
local notation "scr" => BlockProgram.script B
local notation "V" => BlockIndex.refreshSelector B

/-- The occurrence immediately after the last demand scan, inside the complete script. -/
def selectorWindow : Window scr [V] :=
  let foc := BlockIndex.blockRefresh B
  ⟨foc.before,foc.after,foc.split.trans (by simp only [List.append_assoc,List.cons_append,List.nil_append]; rfl)⟩

/-- The fixed-script visit index of the refresh motif selector immediately after the
deterministic demand prefix. -/
def selectorIndex := (selectorWindow B).index 0

theorem selector_visit : (scr).visit (selectorIndex B) = V := (selectorWindow B).visit 0

/-- The packet uses the published header evaluated before the selector. It
may be mounted with any prospective tape, including an empty one. -/
def packet (C : Context w) (fuel : ℕ) (tapes : List (List Bool)) (rs : List (Report w)) : SourceOnline.Packet scr w :=
  ⟨HeaderPacket.attach scr (selectorIndex B) C.pub C.state C.memory fuel tapes,C.memory,rs⟩

end CompressorRecords.RefreshSelector

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledExecution
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {lanes : ℕ} (h : T*S.laneBits ≤ lanes) (X : State (S.degreeExponent 0) lanes)

/-- The term readers for the scheduled execution obtained by repeating the block readers across
all selected blocks. -/
noncomputable abbrev nativeReaders :=
  repeatReaders (blockReaders B f hf) _ T lanes (Nat.add_sub_of_le h).symm X

end CompressorRecords.ScheduledTrace

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The twelve resident-directory visits in the installed compressor script

The old hidden and map directories each use an owner scan, a counter clear
and a guarded append. Six single-word publishers then install their heads
at offsets 30 through 35. The window starts after the 36 preceding visits
of the same shrinking substep.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM BlockPlanner PhaseRecipe DescriptorSpace PrimedStackRAM SourceTransport
open ShrinkResidentRun ShrinkResidentLayout
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

/-- Locate the twelve resident visits in the installed block script after the earlier substeps
and this substep's prefix. -/
def window : Window (BlockProgram.script B) (plan B i).visits where
  before := BlockIndex.earlier B i ++ prior B i
  after := (tail_exists B i).choose ++ BlockIndex.later B i
  block := by
    change BlockProgram.block B = _
    conv_lhs => rw [BlockIndex.split_block,(tail_exists B i).choose_spec]
    simp only [List.append_assoc]

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorResidentNativeWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Chronological native source walk of the resident directories -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM BlockPlanner PhaseRecipe SourceTransport SourceOnline
open ShrinkResidentRun ShrinkResidentLayout
open scoped Fin.CommRing

variable {w : ℕ}

variable (P : Plan) {g : ℕ} (X : State P.exponent (packingLaneBits P.exponent g))
variable (first level : ℕ) (absolute role : Word w) (side : Bool)

/-- Assemble the resident-stage operands from the state layout, level header, absolute and role
array heads, and selected side. -/
def values : Values w := ⟨layout X first,level,absolute,role,side⟩

end CompressorRecords.ShrinkResidentPackets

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

/-- Word address of the old role array for the selected shrinking terms with ten-word records. -/
abbrev roleWord {a g w : ℕ} (Y : State a (packingLaneBits a g)) (start : ℕ) : Word w :=
  (SelectedArena.roleBase Y (ShrinkInput.termHead (w := w) Y start) (10 : Word w) : Word w)

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputHeaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scalar inputs for the final shrinking publication groups

The AB, surviving-width and slot visits preserve the controlling words and
both level headers. The final publishing calendar can therefore start from
the actual concatenation of Parts 5 through 8.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScheduledShrink

open BurstRAM Compression ShrinkBlockInputs DescriptorSpace SourceOnline BlockPlanner
open ShrinkOutput SlotLevel ShrinkSlots
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (base : Word w) (positions blocks round : ℕ)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (Schedule.arity (Script.catalog prog)) base
local notation "first" => Script.levelsPerBlock prog*round
local notation "old" => first+i.val
local notation "next" => old+1
local notation "tab" => (fun j : Fin 6 => tableBase L old j)
local notation "T" => packedIncidence L w old (DemandRAM.oldCount X)
local notation "sh" => levelShape (b := b i) X
local notation "headBank" => PortRefresh.TraversalHeaders.HeadBank L

/-- The old fields, old and new public column addresses and low controller
words required after the selected slot group. -/
structure TailInputs (memory : Memory w) : Prop where
  header : ShrinkHeaderReads.Header i X T (tab 0) L first memory
  oldHeads : headBank old (DemandRAM.oldCount X) memory
  nextHeads : headBank next (actualCount sh) memory
  rows : memory (pt).rows.val = (directoryRows L : Word w)
  pitch : memory ((pt).directory-1).val = (levelWords L : Word w)

end CompressorRecords.ScheduledShrink

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkGeometryCharge
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calls and probes of installed selected shrinking geometry -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BlockPlanner BurstRAM Schedule

/-- The catalog bounds frame probes per source call and scheduler probes
per packet. Both constants are fixed with the script. -/
def groupRate (A : Script) (dataRate rowRate : ℕ) :=
  dataRate*(arity A.catalog+3)+rowRate*(Online.Run.maxReads A.plan+4*arity A.catalog+26)

end CompressorRecords.ScheduledTrace

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (positions_eq)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (packed_le)

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputCharges
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source traffic of the four post-selection shrinking windows

The directory, AB, surviving-role and ordered-slot packets all use empty
choice tapes. Their combined call count depends only on the incoming shape
and fixed degrees. The cost includes copying the six actual incidence columns
into the next level.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScheduledShrink

open BurstRAM Compression ShrinkBlockInputs BlockPlanner DescriptorSpace SourceOnline
open SlotLevel ShrinkSlots ShrinkSlotPlan.Scheduled ShrinkOutput ShrinkScheduledCharges
open scoped Classical Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (positions_eq)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates} {i : Fin S.steps}
variable {g w : ℕ} {X : State (a i) (packingLaneBits (a i) g)}

/-- Native worker count including the resident publications and the three
base-port and three actual-port transfers. -/
def outputCalls (i : Fin S.steps) {g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) :=
  let s := levelShape (b := b i) X
  let q := ShrinkBundlePlan.cap (a i)
  let t := ShrinkBundlePlan.thickCount (a i)
  (ShrinkResidentLayout.layout X 0).calls + ShrinkTermSelection.bundles X*(t+q+2*(t*q)) +
    motifCount X*ShrinkLevelSpace.subdivisionSum (a i) (b i) +
    (constructionOrder.map (Stage.limit s)).sum + (3*baseArcs s+3*actualCount s)

end CompressorRecords.ScheduledShrink

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputRate
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scheduled traffic of the shrinking output and DFS publications

The four output windows pay for the resident scans, rectangle intersections,
width rows, ordered-slot construction and the six incidence transfers.
The remaining twenty-one rows have fixed total traffic.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScheduledShrink

open BurstRAM Compression ShrinkBlockInputs DescriptorSpace SourceOnline BlockPlanner ShrinkOutput
open SlotLevel ShrinkSlots ShrinkSliceSweep ScheduledTrace
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (base : Word w) (positions blocks round cap : ℕ)
local notation "prog" => BlockProgram.script B

/-- The scheduled cost bound per incoming position for shrink output stages 5 through 8,
including scheduler overhead for their visits. -/
def outputGroupRate := groupRate prog (outputRate (a i) (b i)) (ShrinkForward.visitsBefore B i 9)

/-- The scheduled cost bound per incoming position for the shrink publication tail, using a
source charge of 53 and a packet count of 21. -/
def tailGroupRate := groupRate prog 53 21

end CompressorRecords.ScheduledShrink

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryRefreshQuery
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The refresh call's public operands on the retained chronological log -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Carry Staff Strip VPVNP BurstRAM Compression CompressorRecords
open DyadicBudget DescriptorSpace PortRefresh StackInterpreter
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (encoded_short)
open scoped Fin.CommRing
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

def headerBits (q : RefreshQuery) :=
  let t := headerInput q
  let s := index (4*stepSize B) t.1.length
  let w := CursorBounds.wordBits 1 (scale B s)
  let site := Bits.short w q.1.2.length
  let head := historyHeader B t
  let next := historyHeader B (t.1,()::t.2)
  StackInterpreter.pack fun j : Fin 5 => if j=0 then site else if j=2 then next else head

def refreshQuery (q : RefreshQuery) : RefreshOperands.Query LogQuery :=
  let t := headerInput q
  let s := index (4*stepSize B) t.1.length
  ((((tally s,q.1.1.1.2),historyHeader B t),headerBits B q),q.2,tally (scale B s))

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory

def refreshContext (L : Layout) (i site : ℕ) {w : ℕ} (m : Memory w) : LevelRecipe.Context w :=
  ⟨fun j => if j=0 then (site : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) else if j=2 then (levelStart L (i+1) : ℕ) else (levelStart L i : ℕ),
    (levelStart L i : ℕ),m⟩

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenParser
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open _root_.OAI.Computability.VPVNP.PairSimulation.NodeArguments (fiber_encode)

theorem fiber_rows (layout : Bool) (widths : X.packingData.Motif → Bool × Fin 4 → ℕ)
    (v : (X.Base × BitWord (Shrink.J a)) × BitWord g)
    (h : Placed (X.packingData.shrinkInternalOwner layout) (internalLabel widths layout) v) :
    let owner := X.packingData.shrinkInternalOwner layout
    (fiber owner v (residents (hiddenOrder X) owner v)
      (fun e => ChoiceReader.bounded (widths e.1 (!layout,e.2)) _ le_rfl)).encode h =
      ((rows X layout widths v h).map Prod.snd).flatten := by
  intro owner
  erw [fiber_encode]
  rw [rows, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  exact bounded_encode _

end PairSimulation.ShrinkHiddenSlots

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairRefreshTraversalMapBody
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing the selected refresh body in the terminal DFS layout

The four geometry instructions and the resident map image run in one host program.
The old and new argument intervals are below the shared histogram. The actual map
workspace lies beyond the immutable geometry and finishes before the scalar cache.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.TraversalPlan

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open PhaseRecipe PairSimulation NodeArguments NewSlots RefreshMapOperands NetworkKernel
open MotifConversion MotifEntry MotifDemandPadding MotifSelector LocalHistory
open scoped Fin.CommRing

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) {t hist : ℕ}
  (ties : Fin t ≃ Tie (2 ^ S.portExponent)) (stride : ℕ) (order : B.Entry ≃ Fin hist)
local notation "P" => S.graph.toSlotGraph
local notation "hc" => And.left (S.port_bound.connected_and_pos S.port_order)
local notation "hd" => And.right S.degree_bounds

variable {pcs regs bits g : ℕ}
  (dfs : Fin 9 ↪ Fin regs)
  (done : Fin pcs)
  (M : Machine bits pcs regs 11)
  (X : State S.portExponent (S.portExponent + g))
  (choice : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
    (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
  (v : (X.Base × BitWord g) × Fin (2 ^ S.portExponent))
  (degree n rowEnd : ℕ)
  (U V : IncidenceDirectory bits)
  (m : Memory bits)
  (start parent child listHead oldHead newHead : ℕ)

local notation "supply" =>
  blockSupplyWidths (splitSlots X) (bitWordFinEquiv _) (splitWidths X) S.graph
    (Nat.two_pow_pos _) hc B.refresh choice
local notation "ws" => groupedWidths (bitWordFinEquiv _) (splitWidths X)
local notation "perm" => oldPortMatching (splitSlots X) (bitWordFinEquiv _)

variable (old : X.network.Half (oldSite X v))
  (new : (dyadicRefreshNext X S.graph (Nat.two_pow_pos _)
    (And.left (S.port_bound.connected_and_pos S.port_order))
    B.refresh S.port_order S.degree_bounds.2 choice).network.Half (promotedSites v))
local notation "diagonalValue" => portDiagonal perm ws (Prod.fst v) (Prod.snd v) (oldHalf X v old)
  (segments X v P S.port_order hd supply new)
local notation "E₀" => entryInput B X choice v old new
local notation "d" => demandBits tieSource tieTarget (Prod.snd v) (EntryInput.demandBits E₀)
local notation "x" => mapHalf S.portSupply (fun _ => inputBits) (EntryInput.supplyBits E₀)

/-- Histogram ordinals emitted by the selected refresh entry after its diagonal tie check
succeeds. -/
noncomputable def emitted : Option (List (Fin hist)) :=
  if diagonalValue = (1 : ℤ) then
    ((runEntry B.refresh (fun _ => zero_lt_one) (EntryInput.demand E₀)
      (EntryInput.payload E₀) v.2 d x).1.map (List.map (fun e => order (.inr e))))
  else none

end CompressorRecords.PortRefresh.TraversalPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshHookRetained
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selected refresh data in the physical DFS memory

The calendar history identifies the producing refresh by its chronological index.
The terminal prefix writes outside its retained cells. Its vertex-entry headers
locate the old graph and the row base used by the child decoder.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshHookRetained

open BurstRAM Compression Compression.Refresh DescriptorSpace PairSimulation
open LocalHistory TraversalRows TraversalRoles NodeArguments
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)
variable {w g : ℕ} (workspace : BurstRAM.Word w) (positions blocks n : ℕ)
variable (X : State S.portExponent (S.portExponent + g))
variable (choice : DyadicRefreshChoice (a₀ := S.degreeExponent 0) (g := g) X S.graph
  (Nat.two_pow_pos _) (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)

/-- All physical fields produced for one selected refresh at the given memory. -/
abbrev LevelData (i : ℕ) (m : Memory w) :=
  CompiledResident.RefreshPayload (g := g) B workspace positions blocks n i X choice m

end CompressorRecords.RefreshHookRetained

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalContraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common denominator for all physical terminal products -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory
open NetworkKernel DyadicBudget FactorizedCompression TemplateArithmetic
open scoped NumberField Classical
noncomputable section

variable {k K : Type} [_root_.Field k] [_root_.Field K] [NumberField K] {S : BlockSchedule k}
    (B : S.Templates) (f : B.Entry → K) (hf : B.IsSolution f) (d : ℤ) (clear : ∀ i, IsIntegral ℤ ((d:K)*f i))
    (volume : Tally)

variable (P : SiteParsers f (source B (gridIndex B volume)).network)

abbrev sharedHalf {a g : ℕ} (Y : State a g) (p : (e : Y.network.Edge) → Y.network.Payload e)
    (u : Y.network.Site) := WireTensor.edgeAssignment Y.network.src Y.network.dst p u

attribute [local irreducible] BlockProgram.script BlockProgram.layout OnlineWorkspace.table source scale entryMemory

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end


