-- Prove2me | Definitions.hex_78.hex_47.Def_OAIQ684E008
-- name    : OAIQ684E008
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T17:42:26.505953+00:00
-- url     : https://prove2.me/theorems/78472572-4af3-56e1-bfea-e3fa4544e72e
-- title:
--   Definitions bundle OAIQ684E008 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 261 declarations of OpenAI's Lean: 220 definitions, 29 inductive types or structures, 1 instance and 11 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Prog.update`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck.obs`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor.reg`, `OAI.Computability.MultitapeWeakETH.DyadicBudget.reg`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.initialBudget`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.Request`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.SignedPoly`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.clip`, `OAI.Computability.MultitapeWeakETH.TemplateArithmetic.regime`, `OAI.Computability.NearSquareRoot.Benes.ReadInput`, `OAI.Computability.NearSquareRoot.Benes.Small`, `OAI.Computability.NearSquareRoot.Benes.matching`, `OAI.Computability.NearSquareRoot.Benes.rewriteRow`, `OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.fixedOutsideLabels`, `OAI.Computability.VPVNP.CompressorRecords.Greedy.regValue`, `OAI.Computability.VPVNP.CompressorRecords.PortRankRAM.div`, `OAI.Computability.VPVNP.CompressorRecords.PortRankRAM.finalEvents`, `OAI.Computability.VPVNP.CompressorRecords.PortRefresh.TraversalPlan.place`, `OAI.Computability.VPVNP.CompressorRecords.PortRefresh.TraversalPlan.splitPlaced`, `OAI.Computability.VPVNP.CompressorRecords.RefreshPlacement.actualPass`, `OAI.Computability.VPVNP.CompressorRecords.RefreshPlacement.promoted`, `OAI.Computability.VPVNP.CompressorRecords.RefreshRAM.events`, `OAI.Computability.VPVNP.CompressorRecords.RefreshRAM.update`, `OAI.Computability.VPVNP.CompressorRecords.ResidentOwners.Written`, `OAI.Computability.VPVNP.CompressorRecords.ResidentOwners.absoluteAddr`, `OAI.Computability.VPVNP.CompressorRecords.ResidentOwners.four`, `OAI.Computability.VPVNP.CompressorRecords.ResidentOwners.mux`, `OAI.Computability.VPVNP.CompressorRecords.ResidentOwners.offset`, `OAI.Computability.VPVNP.CompressorRecords.ResidentOwners.radix`, `OAI.Computability.VPVNP.CompressorRecords.ResidentOwners.report`, `OAI.Computability.VPVNP.CompressorRecords.ResidentOwners.roleAddr`, `OAI.Computability.VPVNP.CompressorRecords.ScatterCall.applyStores`, `OAI.Computability.VPVNP.CompressorRecords.ScatterCall.report`, `OAI.Computability.VPVNP.CompressorRecords.ScatterCall.storeLog`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledRates.greedyRate`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledRates.selectedRate`, `OAI.Computability.VPVNP.CompressorRecords.ScorePackets.advance`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe.Stage.affineParams`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe.Stage.fuel`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkABSliceRecipe.Stage.localIdx` and 209 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `IntegerMultiplication_Prog_Compile`, `MultitapeWeakETH_CountRecovery`, `MultitapeWeakETH_IntegralInstructions`, `MultitapeWeakETH_IntegralResidues`, `MultitapeWeakETH_SearchWidth`, `MultitapeWeakETH_SiteRows`, `MultitapeWeakETH_SparsePreparation`, `MultitapeWeakETH_SwitchOrdinal`, `NearSquareRoot_CRTControlledBenes`, `NearSquareRoot_CRTControlledBenesRead`, `VPVNP_CompressionHistory`, `VPVNP_CompressorCompleteShrinkRates`, `VPVNP_CompressorGreedyWalkValid`, `VPVNP_CompressorLogAccess`, `VPVNP_CompressorRecordGreedyInit`, `VPVNP_CompressorRecordPreimages`, `VPVNP_CompressorRecordRefreshRAM`, `VPVNP_CompressorRecordsPortRankRAM`, `VPVNP_CompressorRecordsShrinkOutputBuild`, `VPVNP_CompressorRecordsShrinkPreimages`, `VPVNP_CompressorRecordsShrinkRAM`, `VPVNP_CompressorRecordsShrinkRankArena`, `VPVNP_CompressorRecordsShrinkScan`, `VPVNP_CompressorRecordsShrinkTagColumn`, `VPVNP_CompressorRecordsShrinkWidthArena`, `VPVNP_CompressorRecordsShrinkWords`, `VPVNP_CompressorRefreshLevelDirectory`, `VPVNP_CompressorScatterCall`, `VPVNP_CompressorScheduledGreedyRates`, `VPVNP_CompressorShrinkABSliceVisits`, `VPVNP_CompressorShrinkDemandGather`, `VPVNP_CompressorShrinkDemandGatherCall`, `VPVNP_CompressorShrinkFieldCapacity`, `VPVNP_CompressorShrinkGatherDispatch`, `VPVNP_CompressorShrinkHistoryAccess`, `VPVNP_CompressorShrinkMotifOrder`, `VPVNP_CompressorShrinkResidentHeaders`, `VPVNP_CompressorShrinkResidentOwners`, `VPVNP_CompressorShrinkResidentPackets`, `VPVNP_CompressorShrinkResidentRun`, `VPVNP_CompressorShrinkResidentScan`, `VPVNP_CompressorShrinkResidentsPlan`, `VPVNP_CompressorShrinkScoreWalk`, `VPVNP_CompressorShrinkSelectedOutput`, `VPVNP_CompressorShrinkSlotOperandFootprint`, `VPVNP_CompressorShrinkSlotPlan`, `VPVNP_CompressorShrinkSlotScheduledRuns`, `VPVNP_CompressorShrinkWidthFootprints`, `VPVNP_CompressorSliceAdjacencyNative`, `VPVNP_CompressorSlicePairVisit`, `VPVNP_CompressorSlicePreparation`, `VPVNP_CompressorSliceSchedule`, `VPVNP_CompressorSlotBasePass`, `VPVNP_CompressorSlotBaseScan`, `VPVNP_CompressorSlotBuild`, `VPVNP_CompressorSlotBuildInputs`, `VPVNP_CompressorSlotCopiedTables`, `VPVNP_CompressorSlotFillFootprint`, `VPVNP_CompressorSlotFinish`, `VPVNP_CompressorSlotIncidence`, `VPVNP_CompressorSlotLevel`, `VPVNP_CompressorSlotLevelRecipe`, `VPVNP_CompressorSlotLevelRun`, `VPVNP_CompressorSlotMateColumns`, `VPVNP_CompressorSlotOutputLayout`, `VPVNP_CompressorSlotOutputRecipe`, `VPVNP_CompressorSlotOwnerAux`, `VPVNP_CompressorSlotOwnerPass`, `VPVNP_CompressorSlotOwnerRuns`, `VPVNP_CompressorSlotOwners`, `VPVNP_CompressorSlotPipeline`, `VPVNP_CompressorSlotPostAccess`, `VPVNP_CompressorSlotScatter`, `VPVNP_CompressorSlotSchedule`, `VPVNP_CompressorSlotState`, `VPVNP_CompressorSlotWidthScan`, `VPVNP_CompressorSurvivingArithmetic`, `VPVNP_CompressorSurvivingEvents`, `VPVNP_CompressorSurvivingNative`, `VPVNP_CompressorSurvivingPass`, `VPVNP_CursorLanes`, `VPVNP_NetworkKernel`, `VPVNP_PairNodeChildPackets`, `VPVNP_PairNodeChildSlots`, `VPVNP_PairRefreshDiagonal`, `VPVNP_PairRefreshTraversalValue`, `VPVNP_PairShrinkInputRetention`, `VPVNP_PairShrinkResidentTermCapture`, `VPVNP_PairShrinkRoleChildTyped`, `VPVNP_PairSimulationSelectorBounds`, `VPVNP_PairTraversalNativeRows`, `VPVNP_PairTraversalRows`, `VPVNP_PairTraversalSelectedOrder`, `VPVNP_PairTraversalStageSize`, `VPVNP_RAMTapeISASemantics`.
--
--   **Imports.** It imports the bundles `OAIQ684E003` and `OAIQ684E004` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E011` and `OAIQ684E012`; the statement `OAI.Computability.VPVNP.CompressorRecords.ResidentOwners.roleAddr_eq`; the proofs of `OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_size` and `OAI.Computability.VPVNP.CompressorRecords.ResidentOwners.roleAddr_eq`.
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
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.Tape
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
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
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
import Mathlib.Data.Matrix.Mul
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
import Mathlib.Data.Real.Basic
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
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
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
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004

section
-- module Solutions.OAIQ684.IntegerMultiplication_Prog_Compile
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Prog

variable {A : Type} [Fintype A]

variable (U : List (Loc A))

def update (i : Ix U) (a : SM.Action (Sym U)) :
    Ix U → SM.Action (Sym U) :=
  open Classical in Function.update (fun _ => .skip) i a

end Prog

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_NetworkKernel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placed local kernels of a wire network

Equation (7.1) of *VP and VNP differ over every field* sums over motif choices
and then over one shared assignment per edge of the chosen output network.
A choice determines the topology, the widths, and the placement of whole old
vertex factors. Contracting the expansion against arbitrary factors only
requires independent old half-wire indices inside each new site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NetworkKernel

open WireTensor

variable {k : Type*} [CommSemiring k]

namespace History

/-- Fully enumerated paths carry every term choice, each old half-wire
assignment separately, and the one shared final payload on each final edge. -/
def Path {N : Network} : History k N → Type
  | .stop => (e : N.Edge) → N.Payload e
  | .branch s tail => (i : s.Choice) × ((u : N.Site) → N.Half u) × (tail i).Path

open scoped Classical in
noncomputable instance pathFintype {N : Network} (H : History k N) : Fintype H.Path := by
  induction H with
  | @stop N => exact inferInstanceAs (Fintype ((e : N.Edge) → N.Payload e))
  | @branch N s tail ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((i : s.Choice) × ((u : N.Site) → N.Half u) × (tail i).Path))

/-- Product of original factor entries and the kernel entries selected by the
path. Every intermediate assignment is explicitly part of the path. -/
noncomputable def weight {N : Network} (H : History k N) (F : Factors k N) : H.Path → k :=
  match H with
  | .stop => fun z ↦ ∏ u, F u (edgeAssignment N.src N.dst z u)
  | .branch s tail => fun ⟨i, a, path⟩ ↦
    (∏ u, F u (a u)) *
      (tail i).weight (fun v z ↦ (s.term i).kernel v (fun u _ ↦ a u) z) path

end History
end NetworkKernel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local histories of placed wire kernels

A term of (7.1) sends each complete old vertex to one new vertex. At a fixed
new vertex the recursive expansion visits precisely this placement fiber and
its local maps and fields. For a selected sequence of terms, Theorem 7.1 bounds
both the occurrence count and the largest field or individual map-entry degree
by exponentiating a constant per compressor block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NetworkKernel

open scoped Classical

variable {k : Type*} {N Y : Network}

/-- A new vertex visits all local records and each old history in its own fiber once. -/
noncomputable def Term.pushHistorySize (t : Term k N) (rec : t.output.Site → SiteRecords)
    (previous : N.Site → ℕ) (v : t.output.Site) : ℕ :=
  (rec v).count + ∑ u : t.Preimage v, previous u.val

namespace TermChain

/-- Count occurrences of the initial vertices and subsequent local records at each final site. -/
noncomputable def occurrences {N Y : Network} (chain : TermChain k N Y) (initial : N.Site → ℕ) : Y.Site → ℕ :=
  match chain with
  | .done _ => initial
  | .more t rec tail => tail.occurrences (t.pushHistorySize rec initial)

/-- Local bounds used at every substep. `W` is a bound on its incoming fields.
The next substep uses the actual largest field or degree from this one. -/
def Bounded (C : ℕ) {N Y : Network} : TermChain k N Y → ℕ → Prop
  | .done _, _ => True
  | .more t rec tail, W =>
      (∀ v, (rec v).count + Fintype.card (t.Preimage v) ≤ C) ∧
      largest rec + 1 ≤ C * (W + 1) ∧ tail.Bounded C (largest rec)

end TermChain
end NetworkKernel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IntegralInstructions
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time signed-word programs for arithmetic in a fixed integral basis -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code Bits Grid
open scoped Classical
noncomputable section

def SignedPoly {X : Type} [Codec X] (v : X → ℤ) :=
  ∃ w : X → S, Poly w ∧ ∀ x, whole (w x) = v x

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IntegralResidues
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded-word evaluation of an integral-basis arithmetic expression -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code Bits Grid
open scoped Classical
noncomputable section

def clip (x : Tally × S) : S := (x.2.1,resize (x.1,x.2.2))

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CountRecovery
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the exact sparse model count from the bounded integral accumulator -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code Bits Grid Staff Strip Carry
open scoped Classical
noncomputable section

/-- The three inputs are the denominator exponent, the binary modulus width
and the list of signed coordinates. The returned word is an unsigned count. -/
abbrev Request := Tally × Tally × List S
abbrev regime : Regime Request := ⟨size,send,Dom.base _⟩

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Beneš routing for controlled local address permutations

The network uses a fixed sequence of target positions for each block width. At a switch
only the target changes, by XOR with a function of the remaining bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open Finset

section Tape

open IntegerMultiplication.Code
variable {V : Type} [Codec V] [DecidableEq V] (v₀ : V)
  (eqCost : Poly (fun t : V × V => decide (t.1 = t.2)))

def matching (inpt : V × (V × (V × Bool))) : List (V × Bool) :=
  bif decide (inpt.1 = inpt.2.1) then [inpt.2.2] else []

def rewriteRow (D : ((V × Bool) × (V × Bool) × Bool) × Triple V) : Triple V :=
  let row := D.2
  let x := D.1.1
  let y := D.1.2.1
  let p := D.1.2.2
  (row.1,bif decide (row.2.1 = y.1) then (x.1,row.2.2 ^^ (x.2 ^^ y.2 ^^ p)) else row.2)

def Small (B : ℕ) (t : Labels V) :=
  ∀ row ∈ t, size row.1 ≤ B ∧ size row.2.1 ≤ B

end Tape
end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesRead
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charged switch-bit lookup in the emitted Beneš tables

The program selects a layer by its unary depth, then looks up the current bit
string in that layer. An absent layer or address yields the clear control bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open IntegerMultiplication.Code

abbrev ReadInput := SwitchTables × Bool × Tally × List Bool

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CursorLanes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Designating lane coordinates on the cursor graph

Number the bits of the site address in increasing order of significance. Any
partition of these coordinates supplies a base part and a binary vector of
lanes in the sense of Section 7. At a fixed cursor and slot, the displacement
in both parts is independent of the address. This also applies to the
zero-width parallel copies of the no-flip arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CursorNetwork

open CursorRouting
open Compression (BitWord SlotGraph LiftedSlots)

variable {D b l d : ℕ}

/-- Little-endian binary coordinates in the additive vector group. -/
def addressWord (D : ℕ) : Site D ≃ BitWord D := finFunctionFinEquiv.symm

end CursorNetwork

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning the placement array into local preimage lists

In the third scan of Appendix E, the selected layout has assigned each old site to one
new owner. Visit the old sites in index order. One fixed RAM call reads the selected
owner, appends the old site's index to that owner's bounded list, and returns the next
old index in the persistent state. The call rejects a malformed owner or an exhausted
row. The local traversal of §13 then has all immediate preimages in directly addressed
order, even when the same old vertex supplied several distinct motif roles.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Exact physical update of the count and data cells by this one scan call. -/
def collectUpdate (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w) : Memory w :=
  let owner := ownerAt pub mem i
  let c := countAt pub owner
  let length := mem c.val
  writeMemory (writeMemory mem (rowAt pub owner + length) i) c (length + 1)

/-- The report of a successful visit includes the two reads and two writes. -/
def collectEvents (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w) : List (Event w) :=
  let owner := ownerAt pub mem i
  let c := countAt pub owner
  let length := mem c.val
  [.tick, .tick, .tick, .tick, .tick, .read (pub 1 + i) owner, .tick, .tick,
    .tick, .tick, .tick, .tick, .tick, .tick, .read c length, .tick, .tick,
    .write (rowAt pub owner + length) i, .tick, .tick, .write c (length + 1), .tick]

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Writing external segment records during a degree refresh

Appendix E visits the source ports of each bundle consecutively. The directory stores the
translated destination bundle and the port displacement for each source bundle. Each visit
reads the old width and the running total. It writes the offset at both ends, the incoming
width at the translated port, and the new total. The outgoing width remains directly
available in the old-width array. All addresses below are word addresses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Physical update, including the two offset records in the same source-port order. -/
def update (p : Fin 8 → Word w) (m : Memory w) (i : Word w) : Memory w :=
  let b := bundle p i
  let j := destination p m i
  let width := m (p 1 + i).val
  let offset := m (p 4 + b).val
  let out := writeMemory m (p 5 + i) offset
  let inc := writeMemory (writeMemory out (p 6 + j) offset) (p 7 + j) width
  writeMemory inc (p 4 + b) (offset + width)

/-- External accesses and local word steps in scan order. -/
def events (p : Fin 8 → Word w) (m : Memory w) (i : Word w) : List (Event w) :=
  let b := bundle p i
  let j := destination p m i
  let width := m (p 1 + i).val
  let offset := m (p 4 + b).val
  [.tick, .tick, .tick, .tick, .tick, .tick, .read (p 2 + b) (m (p 2 + b).val),
    .tick, .tick, .read (p 3 + b) (m (p 3 + b).val), .tick, .tick, .tick,
    .tick, .tick, .read (p 1 + i) width, .tick, .tick, .read (p 4 + b) offset,
    .tick, .tick, .write (p 5 + i) offset, .tick, .tick, .write (p 6 + j) offset,
    .tick, .tick, .write (p 7 + j) width, .tick, .write (p 4 + b) (offset + width), .tick, .tick]

end CompressorRecords.RefreshRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkMotifOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The physical order of shrinking terms

A CD occurrence is stored in the row of its assigned port, at the
lane-relative rank used to split the AB bundle. The product of the two
ordinals indexes the dense demand, term and score arrays.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkMotifOrder

open Compression Compression.PackingData

variable {V H Tag L : Type} {n d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (cd : P.BundleNumbering) (site : Site V Tag L ≃ Fin n)

theorem entries_ordinal {a g : ℕ} (X : State a (packingLaneBits a g)) (m : X.packingData.Motif) :
    ((entries X).symm m).val = (stateNumber X m).val := rfl

end CompressorRecords.ShrinkMotifOrder

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationSelectorBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary size of the descriptor scans

At a shrinking level the motifs are a subset of the old actual arcs. At
a refresh level there is one motif per port block. Each consumes a fixed
number of checked coordinates whose bit length is logarithmic in the
largest incoming width. The estimates here sum the concrete selector
stream and the old site and slot lists along the actual execution branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords NetworkKernel
open scoped Classical

variable {R : Type*} [CommRing R] {L : Type} [Fintype L] {κ : L → R}

/-- Number of old site records and outgoing-slot records scanned once, plus
the number of binary guesses made by the actual outer-term parser. -/
def scanUnits {a g b n : ℕ} {X : State a g} :
    (E : StateExecution R b n X) → (W : E.MapWitnesses κ) → ExecutionReaders E W → E.Choices → ℕ
  | .done _, _, _, _ => 0
  | @StateExecution.more _ _ _ _ a _ _ _ X _ tail, W, r, z =>
    X.positions * (2 ^ a + 1) + (r.1.select.encode z.1).length + scanUnits (tail z.1) (W.2 z.1) (r.2 z.1) z.2

/-- For every term choice, the next state has at most as many positions as the old one. The
number of old site and slot records plus selector bits is at most `positions * K * (K +
Nat.clog 2 (maxWireWidth + 1))`. -/
def PassScanBound {a g b n : ℕ} {X : State a g} {p : StatePass R X b n} {W : p.MapWitnesses κ}
    (r : PassReaders p W) (K : ℕ) : Prop :=
  ∀ i, (p.next i).positions ≤ X.positions ∧
    X.positions * (2 ^ a + 1) + (r.select.encode i).length ≤
      X.positions * K * (K + Nat.clog 2 (X.maxWireWidth+1))

/-- Require the same per-pass scan constant at every branch of a state execution. -/
def ScanBound {a g b n : ℕ} {X : State a g} :
    (E : StateExecution R b n X) → (W : E.MapWitnesses κ) → ExecutionReaders E W → ℕ → Prop
  | .done _, _, _, _ => True
  | .more _ tail, W, r, K => PassScanBound r.1 K ∧ ∀ i, ScanBound (tail i) (W.2 i) (r.2 i) K

variable {a b l d K : ℕ} {μ : ℝ}

/-- A uniform per-pass scan bound for every execution of a procedure, over all admissible lane
counts and input states. -/
abbrev ProcedureScanBound {P : Procedure R a b l d μ} {W : P.MapWitnesses κ} (r : ProcedureReaders P W) (K : ℕ) :=
  ∀ g n h X, ScanBound (P.run g n h X) _ (r g n h X) K

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (prefixReaders)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)

variable {k : Type*} [Field k] (S : BlockSchedule k)


section Concrete

open MotifGrid MotifBlocks MotifConversion MotifSelector ShrinkMotif Refresh DegreeRefresh

def capBits {J D E : Type} [Fintype J] [Fintype D] [Fintype E]
    {src dst : D → J} {P : Supply J E} {p : D → ℚ} {q : E → ℚ} {H H' : ℝ}
    (F : FixedBlock k src dst P (realWidths p) (realWidths q) H H') : ℕ :=
  (((∑ i, MotifAdmission.weight p i) + 1) * F.scale * F.radius.num.natAbs * MotifAdmission.denominator q).size

variable {S} (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)

/-- Uniform coefficient for a scan in the fixed block. The width
constant is determined by the two templates; the multiplicities by
the degree schedule and the expander. -/
noncomputable def scanConstant : ℕ :=
  max (1 + max (capBits B.shrink) (capBits B.refresh))
    (max (Finset.univ.sup (fun i : Fin S.steps =>
      let d := 2 ^ S.degreeExponent i.castSucc
      (d + 1) + d * 8))
      ((2 ^ S.portExponent + 1) + 2 ^ S.portExponent * 2 ^ S.expanderExponent))

end Concrete
end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SearchWidth
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the exact real-power cutoff by integer comparisons -/

namespace OAI.Computability.MultitapeWeakETH.DyadicBudget

open IntegerMultiplication Code Strip Staff Carry

abbrev reg : Regime (Tally × Tally) := ⟨size,send,Dom.base _⟩

end OAI.Computability.MultitapeWeakETH.DyadicBudget
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyInit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def regValue (rs : Regs w 13) : Operand d → Word w
  | .zero => rs 7
  | .arc => rs 5 + rs 8
  | .neighborLabel => rs 6 + rs 9
  | .increment remote i =>
    rs 5 + (rs (if remote then 9 else 0) * rs 2 + slotNumbers w d i.castSucc)

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native computation of shrinking placement rows

Scan old positions in their original order. Four reads recover the greedy color and
offset and the selected outgoing base slot's mate and shift. The resulting four
columns give the layout owner, the thickness bit, the assigned bundle's outgoing
index, and its target site. The bundle's source site is the quotient of its index by
the degree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- The four machine words obtained by unpacking an old-position cursor in the shrinking scan. -/
structure Fields (w : ℕ) where
  /-- Base vertex index used to look up the greedy color and tag offset. -/
  base : Word w
  /-- Color mask of the old position. Its bit for the base vertex's color determines thickness. -/
  mask : Word w
  /-- Slot label selecting the outgoing base port whose mate and displacement are read. -/
  slot : Word w
  /-- The tag and residual lane packed together, with the residual lane in the least
  significant bits. -/
  low : Word w

/-- Split the old-position cursor into base vertex, color mask, slot label, and combined tag
and residual lane using the public radices. -/
def decode (p : Fin 14 → Word w) (i : Word w) : Fields w :=
  let chunk := p 1 * p 0
  let v := div i chunk
  let b := div v (p 2)
  ⟨div b (p 3), mod b (p 3), mod v (p 2), mod i chunk⟩

/-- Linear index of the outgoing base port, computed as the base vertex index times the degree
plus the slot label. -/
def baseArc (p : Fin 14 → Word w) (f : Fields w) := f.base * p 2 + f.slot

/-- Read the color and tag offset at the base vertex, then the mate and displacement at its
selected outgoing port. -/
def readColumns (p : Fin 14 → Word w) (m : Memory w) (f : Fields w) :
    Word w × Word w × Word w × Word w :=
  (m (p 6+f.base).val, m (p 7+f.base).val, m (p 8+baseArc p f).val, m (p 9+baseArc p f).val)

/-- Compute the placement row from the four input columns. A thick position keeps its packed
site, while the layout bit selects the source or target for a thin position. -/
def outputs (p : Fin 14 → Word w) (m : Memory w) (i : Word w) : Outputs (Word w) :=
  let f := decode p i
  let cols := readColumns p m f
  let chunk := p 1 * p 0
  let thick := mod (BinaryOp.shiftRight.eval f.mask (p 4-cols.1)) 2
  let laneA := xor f.low (cols.2.1 * p 0)
  let A := f.base * chunk + laneA
  let B := div cols.2.2.1 (p 2) * chunk + xor laneA (mod cols.2.2.2 chunk)
  let packed := f.base * chunk + f.low
  ⟨select thick (select (p 5) A B) packed,thick,A*p 2+f.slot,B⟩

/-- The 64-event trace of one shrinking visit, including four directory reads and four output
writes at the old-position cursor. -/
def events (p : Fin 14 → Word w) (m : Memory w) (i : Word w) : List (Event w) :=
  let f := decode p i
  let c := readColumns p m f
  let out := outputs p m i
  List.replicate 18 .tick ++ [.read (p 6+f.base) c.1, .tick,.tick,
    .read (p 7+f.base) c.2.1,.tick,.tick,.tick,.tick,.read (p 8+baseArc p f) c.2.2.1,
    .tick,.tick,.read (p 9+baseArc p f) c.2.2.2] ++ List.replicate 23 .tick ++
    [.write (p 10+i) out.owner,.tick,.tick,.write (p 11+i) out.thick,.tick,.tick,
     .write (p 12+i) out.assigned,.tick,.tick,.write (p 13+i) out.target,.tick]

/-- Write the owner, thickness, assigned port, and target to their respective output columns at
the old-position cursor. -/
def store (p : Fin 14 → Word w) (m : Memory w) (i : Word w) (out : Outputs (Word w)) : Memory w :=
  writeMemory (writeMemory (writeMemory (writeMemory m (p 10+i) out.owner)
    (p 11+i) out.thick) (p 12+i) out.assigned) (p 13+i) out.target

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scan of the shrinking placement rows

The four input columns are looked up in the original greedy and incidence
directories. Their addresses can vary with the decoded base and arc. Every
visited old position receives four private-to-that-position output cells.
The only restriction on input placement is disjointness from the output
cells, so the scan can use directories produced by earlier passes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- The physical address read from each of the color, offset, mate and
displacement columns when visiting row `i`. -/
def readAddr (p : Fin 14 → Word w) (c : Fin 4) (i : Word w) : ℕ :=
  let f := decode p i
  ![(p 6+f.base).val, (p 7+f.base).val, (p 8+baseArc p f).val, (p 9+baseArc p f).val] c

/-- The report sequence in increasing old-position order. Every lookup is
expressed directly in the initial external memory. -/
def scanReports (p : Fin 14 → Word w) (snapshot : Memory w) (k : ℕ) : ℕ → List (Report w)
  | 0 => []
  | n+1 => ⟨events p snapshot (Fin.ofNat _ k), some (Fin.ofNat _ (k+1))⟩ ::
      scanReports p snapshot (k+1) n

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word correctness of the shrinking owner computation

The native directory arithmetic is carried out modulo the machine word size. Only
the low-field XOR and the color-bit test need a nonwrapping intermediate. Addresses
of the four inputs are taken in the actual external memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM BurstRAM.PrivateRAM Compression

variable {w : ℕ}

/-- Conditions on the shrinking worker's public radices, last color, and layout selector that
justify decoding the low field and testing the color bit in a machine word. -/
structure Params (p : Fin 14 → Word w) (a c j g : ℕ) (layout : Bool) : Prop where
  lane : (p 0).val = 2^g
  tag : (p 1).val = 2^j
  degree : (p 2).val = 2^a
  mask : (p 3).val = 2^c
  last : (p 4).val = c-1
  choose : p 5 = if layout then 1 else 0
  low_fit : 2^(j+g) < 2^w
  color_fit : c-1 < w
  two_fit : 2 < 2^w

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotScatter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverting a rectangular endpoint table in external RAM

The input is indexed by ordered incidence and gives the absolute endpoint field of
that incidence. One burst call reads this field and stores the incidence index at
that field in the inverse table. An injective input can leave holes in the inverse
table. The pass preserves every hole as well as all memory outside the table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotScatter

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w n capacity : ℕ}

/-- The read and the write in program order, including the intervening arithmetic. -/
def events (pub : Fin 2 → Word w) (i field : Word w) : List (Event w) :=
  [.tick, .tick, .tick, .read (pub 0 + i) field, .tick, .tick, .write (pub 1 + field) i,
   .tick, .tick]

end CompressorRecords.SlotScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Filling the local slot arrays in address order

A scan over absolute endpoint fields visits each genuine arc in relative-key
order, followed by the padding arcs. Nonexistent mixed-radix IDs are each
sent to a separate unused row, so the scan requires no preliminary compacting
pass. Each real row then contains the absolute field addresses in slot order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotSchedule

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {E : Type*} {A B w : ℕ} (D : Directory E A B)

/-- End-site index stored in the owner array for each candidate absolute field. -/
def Directory.wordOwner (D : Directory E A B) : Word w → Word w :=
  encodedPlacement (Equiv.refl (Fin A)) (Equiv.refl (Fin (B+A))) D.destination

/-- The count and bounded row arrays lie immediately after the owner stream. -/
def parameters (w base A B deg : ℕ) : Fin 6 → Word w :=
  ![Fin.ofNat _ A, Fin.ofNat _ base, Fin.ofNat _ (B+A), Fin.ofNat _ (base+A),
    Fin.ofNat _ deg, Fin.ofNat _ (base+A+(B+A))]

/-- Allocate the inverse immediately after all bounded rows. -/
def scatterParameters (w base A B deg : ℕ) : Fin 2 → Word w :=
  let rows := base+A+(B+A)
  ![Fin.ofNat _ rows, Fin.ofNat _ (rows+(B+A)*deg)]

end CompressorRecords.SlotSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwners
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing endpoint owners in absolute field order

A genuine candidate has an edge type, an original base arc, a subdivision index,
an absolute source lane, and an endpoint side. The scan reads one selected role
from the layout table and follows it to the packed site in the original arc
record. Each missing candidate receives its own auxiliary owner. A separate
scan handles the contiguous dummy fields and uses the cyclic next-site table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Trace of one genuine candidate visit, reading its role selector, site, CD flag, and
subdivision count before writing its owner. -/
def genuineEvents (p : Fin 8 → Word w) (m : Memory w) (i : Word w) : List (Event w) :=
  let f := digits p i
  let role := roleAddress p f
  let a := oldAddress p f
  let site := a + m role.val
  let cd := a+3
  let n := subdivAddress p f
  List.replicate 24 .tick ++ [.read role (m role.val), .tick, .read site (m site.val),
    .tick, .tick, .read cd (m cd.val), .tick, .tick, .read n (m n.val)] ++
    List.replicate 13 .tick ++ [.write (p 7+i) (genuineOwner p m i), .tick]

/-- Trace of one dummy field visit, reading the source site's cyclic successor and writing the
selected endpoint owner. -/
def dummyEvents (p : Fin 3 → Word w) (m : Memory w) (i : Word w) : List (Event w) :=
  let a := p 1 + dummySource p i
  List.replicate 9 .tick ++ [.read a (m a.val)] ++ List.replicate 7 .tick ++
    [.write (p 2+i) (dummyOwner p m i), .tick]

end CompressorRecords.SlotOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sequential generation of the endpoint owner table

The genuine-field and padding-field workers each scan a consecutive interval of
endpoint IDs. This pass lifts a single worker's native RAM execution to the
whole interval. The single-call proof may read any cell outside the completed
prefix, since all those cells still contain their initial words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwnerPass

open BurstRAM

variable {w : ℕ} {C : Type*}

/-- A worker for one endpoint ID. Only the output cells of earlier calls may
have changed when the worker starts. -/
def Visit (P : Program w C) (fuel probes ticks base start count : ℕ)
    (value : ℕ → Word w) (initial : Memory w) : Prop :=
  ∀ i, start ≤ i → i < start + count → ∀ mem : Memory w,
    (∀ a, a < base + start ∨ base + i ≤ a → mem a = initial a) →
    ∃ es, execute P fuel (P.start (Fin.ofNat _ i)) mem [] =
        some ⟨es, some (Fin.ofNat _ (i + 1))⟩ ∧
      after mem es = writeMemory mem (Fin.ofNat _ (base + i)) (value i) ∧
      countProbes es = probes ∧ es.length = ticks

end CompressorRecords.SlotOwnerPass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerRuns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two native endpoint-owner scans

The genuine scan reads the role, the chosen site, the CD indicator, and the
subdivision count. The padding scan reads the cyclic successor of a site.
Disjointness of those inputs from the output interval suffices to compute
both scans from the original descriptor memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ} {C : Type*}

abbrev word (i : ℕ) : Word w := Fin.ofNat _ i

/-- The four external addresses consulted by the genuine worker. The second
read depends on the role word returned by the first. -/
def genuineInputs (p : Fin 8 → Word w) (m : Memory w) (i : Word w) : List (Word w) :=
  let f := digits p i
  let role := roleAddress p f
  let old := oldAddress p f
  [role, old + m role.val, old + 3, subdivAddress p f]

end CompressorRecords.SlotOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceAdjacencyNative
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Write one candidate number at the current end of a row and increment its count. -/
def adjAppend (mem : Memory w) (count row value : Word w) : Memory w :=
  writeMemory (writeMemory mem (row + mem count.val) value) count (mem count.val + 1)

/-- Append the frame ordinal to both endpoint rows exactly when its recorded length is
positive. -/
def adjUpdate (pub : Fin 7 → Word w) (mem : Memory w) (k : Word w) : Memory w :=
  if mem (adjFrameLength pub k).val = 0 then mem else
    adjAppend (adjAppend mem (adjOldCount pub (k / pub 0)) (adjOldRow pub (k / pub 0)) k)
      (adjNewCount pub (k % pub 0)) (adjNewRow pub (k % pub 0)) k

def appendEvents (mem : Memory w) (count row k : Word w) : List (Event w) :=
  let size := mem count.val
  [.read count size, .tick, .tick, .tick, .tick, .write (row + size) k, .tick,
    .write count (size + 1)]

/-- The target row's size is read from memory after the source row's two writes. -/
def adjEvents (pub : Fin 7 → Word w) (mem : Memory w) (k : Word w) : List (Event w) :=
  let a := adjFrameLength pub k
  let length := mem a.val
  let i := k / pub 0
  let j := k % pub 0
  let updated := adjAppend mem (adjOldCount pub i) (adjOldRow pub i) k
  List.replicate 8 .tick ++ [.read a length, .tick] ++
    (if length = 0 then [] else
      List.replicate 5 .tick ++ appendEvents mem (adjOldCount pub i) (adjOldRow pub i) k ++
      List.replicate 3 .tick ++ appendEvents updated (adjNewCount pub j) (adjNewRow pub j) k) ++
    [.tick]

open Fin.NatCast

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlicePairVisit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def reads (p : Fin 6 → Word w) (k : Word w) (m : Memory w) : List (Event w) :=
  let a := p 1 + oldIndex p k
  let b := p 2 + oldIndex p k
  let c := p 3 + newIndex p k
  let d := p 4 + newIndex p k
  [.tick, .tick, .tick, .tick, .tick, .tick, .read a (m a.val), .tick, .tick,
    .read b (m b.val), .tick, .tick, .read c (m c.val), .tick, .tick,
    .read d (m d.val)] ++ List.replicate 8 .tick

def stores (a : Word w) (s : CopySlice) : List (Event w) :=
  if s.length = 0 then List.replicate 8 .tick ++ [.write (a+1+1) 0] else
    List.replicate 10 .tick ++ [.write a (Fin.ofNat _ s.sourceOffset),
      .write (a+1) (Fin.ofNat _ s.targetOffset), .write (a+1+1) (Fin.ofNat _ s.length)]

/-- Full trace of an indexed visit, including the four array reads. -/
def report (p : Fin 6 → Word w) (k : Word w) (m : Memory w) (s : CopySlice) : Report w :=
  ⟨reads p k m ++ stores (base p k) s, some (k+1)⟩

def wordStores (a s t lo hi : Word w) : List (Event w) :=
  if lo < hi then List.replicate 10 .tick ++
    [.write a (lo-s), .write (a+1) (lo-t), .write (a+1+1) (hi-lo)]
  else List.replicate 8 .tick ++ [.write (a+1+1) 0]

end CompressorRecords.SliceRAM.IndexedPair

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlicePreparation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Native report for zeroing one workspace cell and advancing the clearing cursor. -/
def clearReport (base i : Word w) : Report w :=
  ⟨[.tick, .tick, .tick, .tick, .write (base + i) 0, .tick, .tick], some (i + 1)⟩

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scheduling the compressor's interval records

The source-major Cartesian scan uses one persistent pair number. Its quotient
and remainder select source and target fields in their two external arrays.
The output frame for that pair consists of three words, two offsets and a
length. Empty intersections have length zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceSchedule

open BurstRAM BurstRAM.PrivateRAM Compression.PackingData

/-- The four arrays read by the pair visitor contain natural width and start
coordinates. Array heads are in words 1–4 of the visitor's public data. -/
structure Inputs {w : ℕ} (p : Fin 6 → Word w) (old new : List ℕ) (mem : Memory w) : Prop where
  oldStart : ∀ i, i < old.length → (mem ((p 1).val + i)).val = (old.take i).sum
  oldWidth : ∀ i (hi : i < old.length), (mem ((p 2).val + i)).val = old[i]
  newStart : ∀ j, j < new.length → (mem ((p 3).val + j)).val = (new.take j).sum
  newWidth : ∀ j (hj : j < new.length), (mem ((p 4).val + j)).val = new[j]

/-- All five physical arrays fit their word addresses. Only the frame array
is written during the pair pass. Input arrays may share other data. -/
structure FrameSpace {w : ℕ} (p : Fin 6 → Word w) (m n : ℕ) : Prop where
  targetCount : (p 0).val = n
  cursorFit : m * n < 2^w
  inputsFit : ∀ t : Fin 4, (p t.succ.castSucc).val + (if t.val < 2 then m else n) ≤ 2^w
  framesFit : (p 5).val + 3 * (m*n) ≤ 2^w
  apart : ∀ t : Fin 4, (p t.succ.castSucc).val + (if t.val < 2 then m else n) ≤ (p 5).val ∨
    (p 5).val + 3*(m*n) ≤ (p t.succ.castSucc).val

/-- Contents of all completed frames. The length word is overwritten even
on the empty branch so arbitrary stale output cannot be read as a record. -/
structure FramesAt {w : ℕ} (p : Fin 6 → Word w) (old new : List ℕ)
    (initial mem : Memory w) (k : ℕ) : Prop where
  inputs : Inputs p old new mem
  lengths : ∀ a, a < k → (mem ((p 5).val + 3*a + 2)).val = (sliceAt old new a).length
  offsets : ∀ a, a < k → 0 < (sliceAt old new a).length →
    (mem ((p 5).val + 3*a)).val = (sliceAt old new a).sourceOffset ∧
    (mem ((p 5).val + 3*a + 1)).val = (sliceAt old new a).targetOffset
  outside : ∀ x, x < (p 5).val ∨ (p 5).val + 3*k ≤ x → mem x = initial x

variable {w : ℕ}

/-- Physical writes of a frame, using the ordinary natural offsets of a
validated array. The two empty offsets can have arbitrary prior contents. -/
def writeFrame (m : Memory w) (a : ℕ) (s : CopySlice) : Memory w := fun x =>
  if x = a + 2 then Fin.ofNat _ s.length else if s.length = 0 then m x
  else if x = a then Fin.ofNat _ s.sourceOffset else if x = a + 1 then Fin.ofNat _ s.targetOffset
  else m x

open SliceRAM.IndexedPair

open SliceRAM

end CompressorRecords.SliceSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBasePass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning two output tables of the compressed base graph

The worker at cursor `i` writes the destination base arc and lane displacement
into separate tables. Outside their completed prefixes, all input words retain
their initial values. This lets one lift a single native call to a full scan
with an exact calls-plus-probes count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotBasePass

open BurstRAM

variable {w : ℕ} {C : Type*}

/-- Execution of one call under the frame left by all preceding calls. -/
def Visit (P : Program w C) (fuel probes ticks base₁ base₂ count : ℕ)
    (value₁ value₂ : ℕ → Word w) (initial : Memory w) : Prop :=
  ∀ i < count, ∀ mem : Memory w,
    (∀ a, (a < base₁ ∨ base₁ + i ≤ a) → (a < base₂ ∨ base₂ + i ≤ a) →
      mem a = initial a) →
    ∃ es, execute P fuel (P.start (Fin.ofNat _ i)) mem [] =
        some ⟨es, some (Fin.ofNat _ (i + 1))⟩ ∧
      after mem es = writeMemory (writeMemory mem (Fin.ofNat _ (base₁ + i)) (value₁ i))
        (Fin.ofNat _ (base₂ + i)) (value₂ i) ∧
      countProbes es = probes ∧ es.length = ticks

/-- The two completed tables, persistent state, and resource use of a scan. -/
structure FilledRun (P : Program w C) (fuel probes ticks base₁ base₂ count : ℕ)
    (value₁ value₂ : ℕ → Word w) (initial : Memory w) (rs : List (Report w)) : Prop where
  executed : runSegment P fuel (some 0) initial (List.replicate count []) = some rs
  cursor : endState (some 0) rs = some (Fin.ofNat _ count)
  first : ∀ i < count, after initial (eventLog rs) (base₁ + i) = value₁ i
  second : ∀ i < count, after initial (eventLog rs) (base₂ + i) = value₂ i
  frame : ∀ a, (a < base₁ ∨ base₁ + count ≤ a) → (a < base₂ ∨ base₂ + count ≤ a) →
    after initial (eventLog rs) a = initial a
  length : rs.length = count
  calls : ∀ r ∈ rs, r.probes = probes ∧ r.events.length = ticks
  cost : RAMBuckets.cost Report.probes rs = (1 + probes) * count

end CompressorRecords.SlotBasePass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBaseScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scan of packed base arcs

Each call starts at one packed base and outgoing slot. Two reads follow the
lane-zero source row to its adjacent incoming field in the inverse table.
The worker strips the incoming side and lane digits, writes the base target
and lane displacement to separate arrays, and advances its persistent cursor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotBaseScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

abbrev divWord := @BinaryOp.eval w .div
abbrev modWord := @BinaryOp.eval w .mod

/-- Row of the outgoing slot over lane zero. -/
def srcRect (p : Fin 6 → Word w) (i : Word w) : Word w :=
  divWord i (p 0) * p 1 * 2 * p 0 + modWord i (p 0)

/-- Address of the outgoing endpoint field in the row table at lane zero for the given base
port. -/
def rowAddr (p : Fin 6 → Word w) (i : Word w) : Word w := p 2 + srcRect p i

/-- Address in the inverse table of the incoming field paired with the source field read at
lane zero. -/
def invAddr (p : Fin 6 → Word w) (m : Memory w) (i : Word w) : Word w :=
  p 3 + (m (rowAddr p i).val + 1)

/-- Incoming rectangular slot of the same arc. -/
def dstRect (p : Fin 6 → Word w) (m : Memory w) (i : Word w) : Word w :=
  m (invAddr p m i).val

/-- Recover the target site index from the incoming rectangular slot by removing the slot and
side digits. -/
def dstSite (p : Fin 6 → Word w) (m : Memory w) (i : Word w) : Word w :=
  divWord (divWord (dstRect p m i) (p 0)) 2

/-- Base index and incoming slot, encoded in the same radix as the source cursor. -/
def target (p : Fin 6 → Word w) (m : Memory w) (i : Word w) : Word w :=
  divWord (dstSite p m i) (p 1) * p 0 + modWord (dstRect p m i) (p 0)

/-- Residual lane of the target reached from source lane zero, giving the base arc's lane
displacement. -/
def displacement (p : Fin 6 → Word w) (m : Memory w) (i : Word w) : Word w :=
  modWord (dstSite p m i) (p 1)

/-- Trace of one base-port visit, reading the row and inverse tables before writing the target
base port and lane displacement. -/
def events (p : Fin 6 → Word w) (m : Memory w) (i : Word w) : List (Event w) :=
  List.replicate 13 .tick ++ [.read (rowAddr p i) (m (rowAddr p i).val)] ++
    List.replicate 3 .tick ++ [.read (invAddr p m i) (dstRect p m i)] ++
    List.replicate 9 .tick ++ [.write (p 4+i) (target p m i), .tick, .tick,
      .write (p 5+i) (displacement p m i), .tick]

/-- Each table lookup falls outside the two output regions. The inverse address
is specified using the field returned by the original row-table read. -/
def ReadsOutside (p : Fin 6 → Word w) (m : Memory w) (count : ℕ) : Prop :=
  ∀ i < count, ∀ a ∈ [rowAddr p (Fin.ofNat _ i), invAddr p m (Fin.ofNat _ i)],
    (a.val < (p 4).val ∨ (p 4).val+count ≤ a.val) ∧
    (a.val < (p 5).val ∨ (p 5).val+count ≤ a.val)

end CompressorRecords.SlotBaseScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotPipeline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The four physical passes that construct the next slot matching

Generate the genuine and dummy owner fields in two contiguous portions of
one directory. Feed that directory to the bounded append pass, then invert
the real incidence rows. Each pass reads the actual post-memory of its
predecessor. All four cursor ranges and both address bounds are explicit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotSchedule

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SlotOwners

variable {E : Type*} [Fintype E] {A B w : ℕ} (D : Directory E A B)

/-- The selected input records determine the two portions of the owner array.
All four genuine inputs and the cyclic successor table precede the scratch
space allocated at `base`. -/
structure OwnerInput (g : Fin 8 → Word w) (p : Fin 3 → Word w) (mem : Memory w)
    (base genuineCount dummyCount : ℕ) : Prop where
  total : genuineCount+dummyCount=A
  startGenuine : (g 7).val=base
  startDummy : (p 2).val=base+genuineCount
  genuineSources : ∀ i < genuineCount, ∀ a ∈ genuineInputs g mem (Fin.ofNat _ i), a.val < base
  dummySource : ∀ i < dummyCount, (p 1 + SlotOwners.dummySource p (Fin.ofNat _ i)).val < base
  genuineValue : ∀ i < genuineCount, genuineOwner g mem (Fin.ofNat _ i) = D.wordOwner (Fin.ofNat _ i)
  dummyValue : ∀ i < dummyCount, dummyOwner p mem (Fin.ofNat _ i) = D.wordOwner (Fin.ofNat _ (genuineCount+i))

end CompressorRecords.SlotSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotLevel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The shrinking level's slot directory

The current level supplies the old-arc records, the chosen layout's role
table, the fixed subdivision counts and the cyclic tag-successor table.
From the current level counts one computes all five native pass frames.
The last two arrays are the next graph's base-slot matching and displacement.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotLevel

open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotSchedule SlotOwners
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable (s : Shape) (h : Heads)

/-- The five public banks. Each worker starts its own cursor at zero. -/
def bank (w : ℕ) : (phase : Phase) → Fin (arity phase) → Word w
  | .genuineOwners => (Fin.ofNat (2^w)) ∘ ![s.lanes, ∑ t, s.subdivisions t,
      oldBaseArcCount s.bases s.tags s.oldDegree s.colors, h.oldArc, h.role, h.subdivisions, owners s, h.scratch]
  | .dummyOwners => (Fin.ofNat (2^w)) ∘ ![pad s, h.nextSite, h.scratch+genuineCount s]
  | .appendFields => SlotSchedule.parameters w h.scratch (fields s) (owners s) s.newDegree
  | .invertFields => SlotSchedule.scatterParameters w h.scratch (fields s) (owners s) s.newDegree
  | .baseMatching => (Fin.ofNat (2^w)) ∘ ![s.newDegree,s.lanes,rowsHead s h,inverseHead s h,targetsHead s h,shiftsHead s h]

/-- The controller row begins with the dispatch tag, initial cursor and exclusive stop. -/
def frame {w : ℕ} (tag : Phase → Word w) (phase : Phase) : List (Word w) :=
  tag phase :: 0 :: Fin.ofNat _ (limit s phase) :: List.ofFn (bank s h w phase)

end CompressorRecords.SlotLevel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotLevelRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The physical base matching produced by a shrinking level

The first four passes construct the absolute endpoint tables. The fifth
visits each base slot at lane zero and writes its matching base slot and
its lane displacement. These are exactly the words that serve as the old
base tables of the following compression level.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotLevel

open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotSchedule SlotOwners
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {V H Tag L : Type*} {d c N J nL degree w : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L] [Module (ZMod 2) Tag]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- Reports of the five actual passes, in directory order. -/
structure Reports (w : ℕ) where
  /-- Reports assigning each genuine candidate field to its endpoint owner or its reserved hole
  row. -/
  genuine : List (Report w)
  /-- Reports assigning the outgoing and incoming fields of padding arcs to their packed site
  owners. -/
  dummy : List (Report w)
  /-- Reports that append each absolute field identifier to its owner's row. -/
  append : List (Report w)
  /-- Reports that invert the real endpoint rows to recover the rectangular slot of each field. -/
  scatter : List (Report w)
  /-- Reports that follow lane-zero endpoints to write the base matching and its lane
  displacements. -/
  bases : List (Report w)

/-- The five slot-directory report lists in chronological order from the first owner scan
through base matching. -/
def Reports.all (r : Reports w) := r.genuine++r.dummy++r.append++r.scatter++r.bases

/-- Memory after replaying all five slot-directory scans in sequence. -/
def Reports.final (r : Reports w) (m : Memory w) :=
  after (after (after (after (after m (eventLog r.genuine)) (eventLog r.dummy)) (eventLog r.append))
    (eventLog r.scatter)) (eventLog r.bases)

/-- The public banks and local cursor stops used by all five successive scans. -/
def Reports.Native (r : Reports w) (s : Shape) (h : Heads) (m : Memory w) : Prop :=
  let m₁ := after m (eventLog r.genuine)
  let m₂ := after m₁ (eventLog r.dummy)
  let m₃ := after m₂ (eventLog r.append)
  let m₄ := after m₃ (eventLog r.scatter)
  runSegment ((template SlotOwners.genuine 0).instantiate w (bank s h w .genuineOwners)).program 49
      (some 0) m (List.replicate (genuineCount s) []) = some r.genuine ∧
    runSegment ((template SlotOwners.dummy 0).instantiate w (bank s h w .dummyOwners)).program 20
      (some 0) m₁ (List.replicate (dummyCount s) []) = some r.dummy ∧
    runSegment ((template collectPreimage 3).instantiate w (bank s h w .appendFields)).program 23
      (some 0) m₂ (List.replicate (fields s) []) = some r.append ∧
    runSegment ((template SlotScatter.visit 0).instantiate w (bank s h w .invertFields)).program 10
      (some 0) m₃ (List.replicate (owners s*s.newDegree) []) = some r.scatter ∧
    runSegment ((template SlotBaseScan.code 0).instantiate w (bank s h w .baseMatching)).program 33
      (some 0) m₄ (List.replicate (baseArcs s) []) = some r.bases

/-- Exclusive stops are also the values returned by the last visits. -/
def Reports.Cursors (r : Reports w) (s : Shape) : Prop :=
  endState (some 0) r.genuine = some (Fin.ofNat _ (genuineCount s)) ∧
    endState (some 0) r.dummy = some (Fin.ofNat _ (dummyCount s)) ∧
    endState (some 0) r.append = some (Fin.ofNat _ (fields s)) ∧
    endState (some 0) r.scatter = some (Fin.ofNat _ (owners s*s.newDegree)) ∧
    endState (some 0) r.bases = some (Fin.ofNat _ (baseArcs s))

end CompressorRecords.SlotLevel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerAux
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native initialization of the auxiliary endpoint owner tables

One eight-cell scan writes the selected layout's A, B, and D column offsets.
Another scan rotates the tag digit of each site, keeping its vertex and lane.
Both tables are produced by fixed straight-line programs, using one write per
cell and no external reads.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners.Aux

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open Compression Compression.SurvivingSlots Slots SlotSchedule

variable {w : ℕ}

abbrev wd (n : ℕ) : Word w := Fin.ofNat _ n
abbrev div := @BinaryOp.eval w .div
abbrev mod := @BinaryOp.eval w .mod
abbrev xor := @BinaryOp.eval w .bitXor

def choose (b x y : Word w) := x + b*(y-x)

/-- Select the role-site offset for an edge type and endpoint side in the chosen layout, using
the low cursor bit for the side. -/
def roleValue (l i : Word w) : Word w :=
  let side := mod i 2
  let t := div i 2
  let low := mod t 2
  let high := div t 2
  let dst := choose (xor low high) l 2
  let src := choose high (1-l) (choose low l 2)
  choose side src dst

def oneWrite (n : ℕ) (a v : Word w) : List (Event w) :=
  List.replicate n .tick ++ [.write a v, .tick]

/-- Compute a packed site's cyclic successor by advancing its tag modulo the tag count at the
same base vertex and residual lane. -/
def nextValue (p : Fin 3 → Word w) (i : Word w) : Word w :=
  let base := div i (p 0)
  (div base (p 1)*p 1 + mod (mod base (p 1)+1) (p 1))*p 0 + mod i (p 0)

end CompressorRecords.SlotOwners.Aux

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

namespace PairSimulation.LocalHistory

open NetworkKernel Compression

variable {R : Type*}

/-- The actual numerical order of sites at the output of each selected term. -/
def ChainOrders {N Y : Network} : TermChain R N Y → Type
  | .done _ => PUnit
  | .more t _ tail => Order t.output.Site × ChainOrders tail

end PairSimulation.LocalHistory

namespace PairSimulation.TraversalRows

open BurstRAM BurstRAM.PrivateRAM NetworkKernel LocalHistory Compression
open scoped Fin.CommRing

/-- Child identifiers have the exact order in which the local history reader
visits the placement fiber. -/
def stepLayer {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}
    {N : Network} {t : Term A N} (old : Order N.Site) (next : Order t.output.Site)
    (r : TermParsers κ t) : Layer :=
  ⟨next.length, fun i => List.ofFn fun j =>
    (old.entries.symm (((r.order.children (next.entries i)).entries j).val)).val⟩

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalNativeRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From the native placement scan to the ordered children of a site

The descriptor scan enumerates numerical identifiers in increasing order. The
local history reader restricts that same order to the placement fiber. Equality
of these lists keeps their indices aligned even when the placement is many to
one or its fiber is empty.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open NetworkKernel LocalHistory CompressorRecords BurstRAM
open scoped Fin.CommRing

variable {w : ℕ} {I J : Type}

theorem preimagePrefix_sorted (place : Word w → Word w) (v : Word w)
    {k : ℕ} (fit : k ≤ 2 ^ w) : (preimagePrefix place v k).SortedLT := by
  apply List.Pairwise.sortedLT
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  refine List.pairwise_lt_range.imp_of_mem ?_
  intro i j hi hj hij
  change i % (2 ^ w) < j % (2 ^ w)
  rwa [Nat.mod_eq_of_lt ((List.mem_range.mp hi).trans_le fit),
    Nat.mod_eq_of_lt ((List.mem_range.mp hj).trans_le fit)]

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalSelectedOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The order of placement fibers throughout a selected compressor branch

The shrink and refresh readers both enumerate children in the numerical order
of the preceding state. Joining procedures and repeating the compression block
preserve these orders along each branch of the selected kernel history.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel Compression

variable {R : Type*} [CommRing R] {L : Type} [Fintype L] {κ : L → R}

open Classical in
/-- The local descriptor uses the actual child, outgoing, and incoming orders of its source state. -/
def PassOrders {a g b n : ℕ} {X : State a g} {p : StatePass R X b n}
    {W : p.MapWitnesses κ} (r : PassReaders p W) : Prop :=
  (∀ i v, (r.order i).children v = (siteOrder X).restrict (fun u => v = (p.step.term i).place u)) ∧
    (∀ i u, (r.order i).outgoing u = outgoingOrder X u) ∧
    ∀ i u, (r.order i).incoming u = incomingOrder X u

/-- Orders at all stages and all choices of this execution. -/
def ExecutionOrders {a g b n : ℕ} {X : State a g} :
    (E : StateExecution R b n X) → (W : E.MapWitnesses κ) → ExecutionReaders E W → Prop
  | .done _, _, _ => True
  | .more _ tail, W, r => PassOrders r.1 ∧ ∀ i, ExecutionOrders (tail i) (W.2 i) (r.2 i)

def castOrders {N M Y : Network} (h : N = M) (c : TermChain R M Y) (r : ChainOrders c) :
    ChainOrders (h.symm ▸ c : TermChain R N Y) := by cases h; exact r

variable {a b l d : ℕ} {μ : ℝ}

abbrev procedureOrdered {P : Procedure R a b l d μ} {W : P.MapWitnesses κ}
    (r : ProcedureReaders P W) : Prop :=
  ∀ g n h X, ExecutionOrders (P.run g n h X) _ (r g n h X)

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (prefixReaders)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalStageSize
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descriptor storage along the compression schedule

The descriptor arena begins with the cursor input sites, followed by one row
for every output site of every selected elementary pass. The selected pass
origins identify those counts with the actual shrink and refresh outputs.
Neither pass increases the number of sites.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open NetworkKernel LocalHistory Compression CompressorRecords

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}

noncomputable def placementLayers {N Y : Network} (c : TermChain A N Y)
    (orders : ChainOrders c) (initial : Order N.Site) : List Layer :=
  match c with
  | .done _ => []
  | .more t _ tail => placementLayer t initial orders.1 :: placementLayers tail orders.2 orders.1

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (castOrders)
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The term chosen by the shrink selection in the state's compression step. Its placement
determines the children used by the traversal directory. -/
noncomputable abbrev selectedTerm := (X.shrinkStatePass B κ hκ ready).step.term s

end Selected

end CompressorRecords.ShrinkPreimages

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISASemantics
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Instruction dispatch and its typed exits

A local instruction updates the register or private-log bank before reporting
the next program counter. Binary choices and external reads and writes are
returned to the call controller. This separates their charging and bit choices
from the deterministic work of fetching and interpreting the instruction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM TapeWord

variable {v w p r k : ℕ}

/-- Native continuation represented by the exit label and the resulting
architectural bank. The outer call controller handles the read answer and the
binary choice. -/
def Callback.action (cb : Callback p r) (c : LogConfig w p r) : CallAction w (LogConfig w p r) :=
  match cb with
  | .next j => .localStep {c with pc := j}
  | .choose yes no => .branch fun b => {c with pc := if b then yes else no}
  | .read dst addr j => .read (c.reg addr) fun x => {c with pc := j, reg := Function.update c.reg dst x}
  | .write addr src j => .write (c.reg addr) (c.reg src) {c with pc := j}
  | .returnState src => .finish (some (c.reg src))
  | .accept => .finish none
  | .reject => .reject

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPortRankRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-degree rank worker indexed by the old outgoing port

The burst call loads the port's classified owner, its key, and its owner's
count. It scans a fixed number of cells in the owner's key row. A saturating
countdown masks the unused tail of a thick row, so the initial contents of the
tail cells are immaterial. The resulting rank is written at the old port's
absolute address, and the returned cursor advances to the next port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRankRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

abbrev div (x y : Word w) := BinaryOp.div.eval x y

def finalEvents (p : Fin 6 → Word w) (i rank : Word w) : List (Event w) :=
  [.tick,.tick,.write (p 5+i) rank,.tick]

end CompressorRecords.PortRankRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkTagColumn
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extracting the shrinking tag increments from the displacement column

Before the greedy tag scan, each base port contributes the tag component of its
old displacement. The worker skips the residual lane bits by division, takes
the low tag bits, and writes a separate column in base-port order. A final call
initializes the zero operand used for absent increments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTagColumn

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression
open scoped Fin.CommRing

variable {w a g : ℕ}

theorem radices_fit {a g w : ℕ} (h : packingLaneBits a g ≤ w) :
    2^g < 2^w ∧ 2^(Shrink.J a) < 2^w ∧ Shrink.J a ≤ w := by
  change (2 * 2^a + 1) + (a + (Shrink.J a + g)) ≤ w at h
  exact ⟨Nat.pow_lt_pow_right Nat.one_lt_two (by omega), Nat.pow_lt_pow_right Nat.one_lt_two (by omega),
    by omega⟩

end CompressorRecords.ShrinkTagColumn

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkRankArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable (shr : Fin 14 → Word w)
  (origin : ℕ)

/-- Memory at the end of each of the five report segments. -/
def finalMemory (m : Memory w) (zero cs ls gs rs : List (Report w)) : Memory w :=
  after (after (after (after (after m (eventLog zero)) (eventLog cs)) (eventLog ls)) (eventLog gs)) (eventLog rs)

end CompressorRecords.ShrinkRankArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkWidthArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable (q : Fin 6 → Word w)
  (dest : Word w)
  (start : ℕ)

/-- Memory after scattering the widths and applying first the thick-wire and then the motif
prefix-scan reports. -/
def prefixedMemory (m : Memory w) (ws ts us : List (Report w)) : Memory w :=
  after (after (after m (eventLog ws)) (eventLog ts)) (eventLog us)

/-- Memory after the AB piece reports have written widths and starts on top of the completed
scatter and prefix scans. -/
def finalMemory (m : Memory w) (ws ts us rs : List (Report w)) : Memory w :=
  after (prefixedMemory m ws ts us) (eventLog rs)

end CompressorRecords.ShrinkWidthArena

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

/-- Decode cursor `i` into a row and column and compute the source address using the specified
stride and base operands. -/
def src (p : Fin 6 → Word w) (i : Word w) (stride base : Fin 6) : Word w :=
  p base + BinaryOp.div.eval i (p 0) * p stride + BinaryOp.mod.eval i (p 0)

/-- Address of the first of the two dense demand words for cursor `i`, two words per motif from
the output base. -/
def dst (p : Fin 6 → Word w) (i : Word w) : Word w := p 5 + i + i

/-- Complete report of a call, with each read carrying the word from the
incoming memory. The returned cursor points to the next width pair. -/
def visits (p : Fin 6 → Word w) (i : Word w) (m : Memory w) : Report w :=
  let a := src p i 1 3
  let b := src p i 2 4
  let d := dst p i
  ⟨List.replicate 9 .tick ++ [.read a (m a.val)] ++
    List.replicate 5 .tick ++ [.read b (m b.val)] ++
    [.tick, .tick, .tick, .write d (m a.val), .tick, .tick, .write (d+1) (m b.val), .tick],
   some (i+1)⟩

theorem visits_result (p : Fin 6 → Word w) (i : Word w) (m : Memory w) :
    (visits p i m).result = some (i+1) := rfl

theorem visit_ticks (p : Fin 6 → Word w) (i : Word w) (m : Memory w) :
    (visits p i m).events.count .tick = 20 := rfl

theorem visit_after (p : Fin 6 → Word w) (i : Word w) (m : Memory w) :
    after m (visits p i m).events =
      writeMemory (writeMemory m (dst p i) (m (src p i 1 3).val))
        (dst p i+1) (m (src p i 2 4).val) := rfl

end CompressorRecords.ShrinkDemandGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkDemandGather
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

abbrev word (i : ℕ) : Word w := Fin.ofNat _ i

def sourceCell (p : Fin 6 → Word w) (Q i : ℕ) (s a : Fin 6) : ℕ :=
  (p a).val+(i/Q)*(p s).val+i%Q

structure Prefix (p : Fin 6 → Word w) (Q k : ℕ) (ref mem : Memory w) : Prop where
  rows : ∀ j < k, mem ((p 5).val+2*j) = ref (sourceCell p Q j 1 3) ∧
    mem ((p 5).val+2*j+1) = ref (sourceCell p Q j 2 4)
  frame : ∀ a, a < (p 5).val ∨ (p 5).val+2*k ≤ a → mem a = ref a

end CompressorRecords.ShrinkDemandGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotState
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Passing the sorted shrinking graph to the next compressor state

The graph used by `State.shrinkNext` uses the same current base index, binary
tag index, subdivisions and common layout as the native slot builder. Its
base-arc numbers are exactly the ordinary port numbers in the shared
incidence directory. A scatter of the forward base table constructs the
inverse at the same numerical indices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel SlotOwners SlotSchedule
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {a b g w : ℕ}
  {δ factor : ℝ}
  {k : Type*}
  [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.instDecidableEqBase_p0
/-- Base columns shared by the following level in the canonical port order. -/
structure BaseForward {a l : ℕ} (Y : State a l) (target shift : ℕ) (mem : Memory w) : Prop where
  mate : ∀ e, mem (target+(IncidenceDirectory.baseOrder Y e).val) = Fin.ofNat _ (IncidenceDirectory.baseOrder Y (Y.slots.base.target e)).val
  displacement : ∀ e, mem (shift+(IncidenceDirectory.baseOrder Y e).val) = Fin.ofNat _ (bitWordFinEquiv l (Y.slots.displacement e)).val

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expanding base incidence into the actual slot columns

The forward scan reads the base mate and the source arc's displacement. The
reverse scan first recovers the source from the inverse base permutation and
then reads that source's displacement. In both directions the lane changes by
one native XOR, since binary-vector translations are their own inverses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotIncidencePass

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression IncidenceDirectory SourceTransport

variable {w a l : ℕ}

abbrev divW := @BinaryOp.eval w .div
abbrev modW := @BinaryOp.eval w .mod

variable (p : Fin 5 → Word w)

def base (i : Word w) :=
  divW (divW i (p 0)) (p 1) * p 0 + modW i (p 0)

def lane (i : Word w) := modW (divW i (p 0)) (p 1)

def mate (m : Memory w) (i : Word w) := m (p 2 + base p i).val

def shiftAddr (reverse : Bool) (m : Memory w) (i : Word w) :=
  p 3 + (if reverse then mate p m i else base p i)

def dest (reverse : Bool) (m : Memory w) (i : Word w) :=
  let t := mate p m i
  let sh := m (shiftAddr p reverse m i).val
  (divW t (p 0) * p 1 + BinaryOp.bitXor.eval (lane p i) sh) * p 0 + modW t (p 0)

/-- Trace of one forward or reverse incidence visit, reading a base mate and the source arc's
displacement before writing the translated actual port. -/
def events (reverse : Bool) (m : Memory w) (i : Word w) : List (Event w) :=
  List.replicate 11 .tick ++ [.read (p 2 + base p i) (mate p m i), .tick, .tick,
    .read (shiftAddr p reverse m i) (m (shiftAddr p reverse m i).val)] ++
    List.replicate 9 .tick ++ [.write (p 4+i) (dest p reverse m i), .tick, .tick]

end CompressorRecords.SlotIncidencePass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotLevelRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native row planners for the five shrinking slot passes

The template fixes the degree, consumed colors, tag count and subdivisions
for this substep. The planner reads the current base and residual lane counts,
the heads of the selected input tables, and the start of scratch space. It
computes each pass's exclusive stop and every address in its public bank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotLevel.Recipe

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe
open scoped Fin.CommRing
open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotOwners

variable {w : ℕ}

/-- The current expressions read the two shape scalars and the five array heads. -/
structure Reads (I : Inputs) (pub : Fin 5 → Word w) (state : Word w) (m : Memory w)
    (bases lanes : ℕ) (h : Heads) : Prop where
  bases_eq : I.bases.eval pub state m = (bases : Word w)
  lanes_eq : I.lanes.eval pub state m = (lanes : Word w)
  oldArc_eq : I.oldArc.eval pub state m = (h.oldArc : Word w)
  role_eq : I.role.eval pub state m = (h.role : Word w)
  subdivisions_eq : I.subdivisions.eval pub state m = (h.subdivisions : Word w)
  nextSite_eq : I.nextSite.eval pub state m = (h.nextSite : Word w)
  scratch_eq : I.scratch.eval pub state m = (h.scratch : Word w)

end CompressorRecords.SlotLevel.Recipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOutputLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The six shared columns of a shrinking output

The sorted slot pass already writes the base mate and displacement. Allocate
the base inverse, actual forward and inverse, and outgoing widths in the
following address ranges. Their lengths are the actual numbers of base or
lifted slots. The full six-column directory then supplies subsequent passes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots

open SlotLevel BurstRAM Compression Slots

variable (s : Shape) (h : Heads)

/-- Source and destination addresses for scattering the forward base matching into its inverse. -/
def inverseBank (w : ℕ) : Fin 2 → Word w := (Fin.ofNat (2^w)) ∘ ![targetsHead s h,inverseBaseHead s h]

/-- Public degree, lane count, matching, displacement, and destination parameters for lifting
the forward or inverse base matching to actual ports. -/
def actualBank (reverse : Bool) (w : ℕ) : Fin 5 → Word w :=
  (Fin.ofNat (2^w)) ∘ ![s.newDegree,s.lanes,if reverse then inverseBaseHead s h else targetsHead s h,
    shiftsHead s h,if reverse then inHead s h else outHead s h]

/-- The radices, genuine range bound, and row, split-width, and output addresses used to gather
widths in actual outgoing-port order. -/
def widthBank (splitHead w : ℕ) : Fin 8 → Word w :=
  (Fin.ofNat (2^w)) ∘ ![s.newDegree,s.lanes,∑t,s.subdivisions t,oldBaseArcCount s.bases s.tags s.oldDegree s.colors,
    keyCount s.bases s.tags s.oldDegree s.colors s.subdivisions*s.lanes,rowsHead s h,splitHead,widthHead s h]

/-- Natural-address readback of the six arrays in their canonical finite port orders. -/
structure Stored {a l w : ℕ} (Y : State a l) (m : Memory w) : Prop where
  baseOut : ∀ e, m (targetsHead s h+(IncidenceDirectory.baseOrder Y e).val) =
    Fin.ofNat _ (IncidenceDirectory.baseOrder Y (Y.slots.base.target e)).val
  baseIn : ∀ e, m (inverseBaseHead s h+(IncidenceDirectory.baseOrder Y e).val) =
    Fin.ofNat _ (IncidenceDirectory.baseOrder Y (Y.slots.base.target.symm e)).val
  shift : ∀ e, m (shiftsHead s h+(IncidenceDirectory.baseOrder Y e).val) =
    Fin.ofNat _ (bitWordFinEquiv l (Y.slots.displacement e)).val
  actualOut : ∀ e, m (outHead s h+(IncidenceDirectory.actualOrder Y e).val) =
    Fin.ofNat _ (IncidenceDirectory.actualOrder Y (Y.slots.actualGraph.target e)).val
  actualIn : ∀ e, m (inHead s h+(IncidenceDirectory.actualOrder Y e).val) =
    Fin.ofNat _ (IncidenceDirectory.actualOrder Y (Y.slots.actualGraph.target.symm e)).val
  width : ∀ e, m (widthHead s h+(IncidenceDirectory.actualOrder Y e).val) = Fin.ofNat _ (Y.width ((e.1.1,e.2),e.1.2))

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOutputRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Planning the shrinking output columns

The base inverse, two actual incidence permutations, and width column are
allocated immediately after the sorted slot directory. Their native planner
rows are computed from the selected level's counts and heads. Only the width
worker also reads the head of the already materialized split-width input.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Recipe

open SlotLevel.Recipe PhaseRecipe BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

/-- Select the native parameter bank for the requested output phase, including the split-width
input head for the width scan. -/
def bank (s : SlotLevel.Shape) (h : SlotLevel.Heads) (split w : ℕ) : (p : Phase) → Fin (arity p) → Word w
  | .baseInverse => inverseBank s h w
  | .actualOut => actualBank s h false w
  | .actualIn => actualBank s h true w
  | .widths => widthBank s h split w

/-- Controller row containing the output worker tag, zero starting cursor, exclusive stop, and
public parameters. -/
def frame {w : ℕ} (s : SlotLevel.Shape) (h : SlotLevel.Heads) (split : ℕ)
    (tag : Phase → Word w) (p : Phase) : List (Word w) :=
  tag p :: 0 :: Fin.ofNat _ (limit s p) :: List.ofFn (bank s h split w p)

variable {w : ℕ} (T : SlotLevel.Recipe.Template) (I : Inputs) (split : Expr)
variable {pub : Fin 5 → Word w} {state : Word w} {m : Memory w} {bases lanes : ℕ} {h : SlotLevel.Heads}
variable (read : Reads I pub state m bases lanes h)

/-- Evaluating the planner expressions yields the word encodings of the actual port count, the
four output heads, and the final address. -/
structure ColumnValues (c : Columns) (pub : Fin 5 → Word w) (state : Word w) (m : Memory w)
    (s : SlotLevel.Shape) (h : SlotLevel.Heads) : Prop where
  count : c.count.eval pub state m = (actualCount s : Word w)
  baseInverse : c.baseInverse.eval pub state m = (inverseBaseHead s h : Word w)
  actualOut : c.actualOut.eval pub state m = (outHead s h : Word w)
  actualIn : c.actualIn.eval pub state m = (inHead s h : Word w)
  width : c.width.eval pub state m = (widthHead s h : Word w)
  finish : c.finish.eval pub state m = (ShrinkSlots.finish s h : Word w)

end CompressorRecords.ShrinkSlots.Recipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidthScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Materializing widths in canonical outgoing-port order

Look up an outgoing slot's absolute field in the sorted incidence row. Its
numeric arc identifier identifies the old arc, role edge and subdivision.
Read the corresponding split-width cell. A dummy uses a masked zero offset
and writes zero independently of the value read there.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotWidthScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}
abbrev divW := @BinaryOp.eval w .div
abbrev modW := @BinaryOp.eval w .mod

/-- Address of the source endpoint field for an actual outgoing port in the rectangular row
table. -/
def row (p : Fin 8 → Word w) (i : Word w) := p 5 + (divW i (p 0)*2*(p 0)+modW i (p 0))

/-- Absolute arc ID recovered from the source field in the row table by dropping its endpoint
bit. -/
def arc (p : Fin 8 → Word w) (m : Memory w) (i : Word w) := divW (m (row p i).val) 2

def keep (p : Fin 8 → Word w) (a : Word w) : Word w :=
  let q := divW (p 4) (a+1)
  divW q q

/-- Reindex a genuine candidate arc as a split-width table offset ordered by absolute old arc,
edge type, and subdivision. -/
def offset (p : Fin 8 → Word w) (a : Word w) :=
  let key := divW a (p 1)
  let pair := divW key (p 2)
  let old := modW pair (p 3)*p 1 + modW a (p 1)
  (old*(2+2)+divW pair (p 3))*p 2 + modW key (p 2)

/-- Address of the selected split-width entry for a genuine arc, or the split table base for a
dummy arc. -/
def splitAddr (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :=
  let a := arc p m i
  p 6 + keep p a * offset p a

/-- Width written for the actual outgoing port, taking the selected split width for a genuine
arc and zero for a dummy. -/
def width (p : Fin 8 → Word w) (m : Memory w) (i : Word w) := keep p (arc p m i) * m (splitAddr p m i).val

/-- Trace of one width visit, reading the source field and split-width table before writing the
outgoing port's width. -/
def events (p : Fin 8 → Word w) (m : Memory w) (i : Word w) : List (Event w) :=
  List.replicate 11 .tick ++ [.read (row p i) (m (row p i).val)] ++ List.replicate 24 .tick ++
    [.read (splitAddr p m i) (m (splitAddr p m i).val)] ++ List.replicate 3 .tick ++ [.write (p 7+i) (width p m i),.tick]

end CompressorRecords.SlotWidthScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The chronological shrinking slot program

Four fixed writes install the subdivision counts. Two scans prepare the
selected role and cyclic successor tables, and one clears the append counters.
Five sorted-slot scans and four output scans fill the six incidence columns.
Finally the program copies these columns, at their own base or lane-slot
lengths, into the following level's canonical incidence arrays.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPlan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM PhaseRecipe BlockPlanner
open scoped Fin.CommRing

variable {w : ℕ} {pub : Fin 5 → Word w} {state : Word w} {m : Memory w}
variable {bases lanes : ℕ} {h : SlotLevel.Heads} (T : Template) (I : Inputs)
variable (read : SlotLevel.Recipe.Reads I pub state m bases lanes h)

/-- Agreement of a worker's actual register arity, cursor bounds and operands
with its native unpadded frame. The external catalog assigns its tag. -/
def words (v : Visit) (tag : Word w) (pub : Fin 5 → Word w) (state : Word w) (m : Memory w) : List (Word w) :=
  tag :: v.initial.eval pub state m :: v.stop.eval pub state m ::
    List.ofFn (fun i ↦ (v.params i).eval pub state m)

end CompressorRecords.ShrinkSlotPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScatterCall
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A native call with a bank of scattered stores

A finite list of assignments snapshots every operand from the entry memory.
The call then stores selected registers to computed addresses and returns
one designated register. The exact external effect is a fold of these stores.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScatterCall

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe

variable {w r k : ℕ}

/-- Encode the ordered address-value pairs as external write events. -/
def storeLog (xs : List (Word w × Word w)) : List (Event w) := xs.map (fun (a,v) => .write a v)

/-- Apply the ordered stores to memory, with later writes taking precedence at a repeated
address. -/
def applyStores (mem : Memory w) (xs : List (Word w × Word w)) :=
  xs.foldl (fun m av => writeMemory m av.1 av.2) mem

/-- Evaluate the assignments from zero registers, append the selected stores to the event log,
and return the designated register's value. -/
def report (xs : List (Assign r k)) (writes : List (Fin r × Fin r)) (ret : Fin r) (pub : Fin k → Word w)
    (st : Word w) (m : Memory w) : Report w :=
  let out := evaluate pub st m xs (fun _ => 0)
  ⟨out.1 ++ storeLog (stores out.2 writes),some (out.2 ret)⟩

end CompressorRecords.ScatterCall

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingNative
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed native surviving-slice visit for one subdivision

Each of the four role passes has a constant public bank. Its ordinal gives
the dense motif number and subdivision index. Four reads obtain the absolute
arc number, the common layout, the repetition word and the selected payload.
The call writes the balanced width and both endpoint directories directly.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingNative

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe PhaseRecipe
open scoped Fin.CommRing

variable {w : ℕ}

/-- The eleven public operand words shared by the visits for a surviving role. -/
abbrev Public (w : ℕ) := Fin 11 → Word w

abbrev div (x y : Word w) := BinaryOp.div.eval x y
abbrev mod (x y : Word w) := BinaryOp.mod.eval x y
abbrev flag (x : Word w) := div x x

/-- All dynamic fields of a single call, in machine-word arithmetic. -/
structure Data (w : ℕ) where
  /-- Zero-based index of the subdivision visited within the motif and role. -/
  rank : Word w
  /-- Number of subdivisions into which the role's width is split. -/
  count : Word w
  /-- Full role width obtained by adding the selected payload to the repetition contribution. -/
  width : Word w
  /-- Address of the total-width cell at the start of the motif and role's interval record. -/
  total : Word w
  /-- Base of the output width row for this absolute arc and role. -/
  dst : Word w

/-- Decode the motif and subdivision from the cursor and read the arc ID, layout, repetition
count, and payload to form the visit's data. -/
def read (p : Public w) (st : Word w) (m : Memory w) : Data w :=
  let i := div st (p 0)
  let j := mod st (p 0)
  let four : Word w := 2+2
  let term := p 2+i*p 3
  let id := m (p 4+i).val
  let layout := m (p 5).val
  let u := m (term+1).val
  let payload := m (term+2+(layout*four+p 1)).val
  ⟨j,p 0,u*p 6+payload,p 9+(i*four+p 1)*p 10,p 7+(id*four+p 1)*p 8⟩

/-- Absolute ID, common layout, repetition word and selected payload word,
in the order in which the instruction table reads them. -/
def readAddresses (p : Public w) (st : Word w) (m : Memory w) : Fin 4 → Word w :=
  let i := div st (p 0)
  let term := p 2+i*p 3
  ![p 4+i,p 5,term+1,term+2+(m (p 5).val*(2+2)+p 1)]

/-- Width assigned to this subdivision, including one extra unit for the first subdivisions
that share the remainder. -/
def Data.piece (d : Data w) := div d.width d.count + flag (div (mod d.width d.count) (d.rank+1))

/-- Starting offset of this subdivision in the balanced split of the role's width. -/
def Data.offset (d : Data w) :=
  let rem := mod d.width d.count
  let pick := flag (div rem (d.rank+1))
  d.rank * div d.width d.count + (rem + (d.rank-rem)*pick)

/-- Number of positive-width subdivisions in the balanced split. -/
def Data.live (d : Data w) := d.width + (d.count-d.width)*flag (div d.width d.count)

/-- The thirteen destination cells for the total, piece width, interval metadata, copy frame,
and endpoint references. -/
def Data.addresses (d : Data w) : Fin 13 → Word w :=
  let B := d.total+1
  let two : Word w := 2
  let four := two+two
  let frame := B+four+(d.count+d.count)
  let pair := frame+3*d.rank
  ![d.total,d.dst+d.rank,B,B+1,B+two,B+3+d.rank,B+3+d.count,B+four+d.count+d.rank,
    pair,pair+1,pair+two,frame+3*d.count+d.rank,frame+four*d.count+d.rank]

/-- The thirteen field values to store, ordered to match the visit's destination addresses. -/
def Data.values (d : Data w) : Fin 13 → Word w :=
  ![d.width,d.piece,d.width,d.width,d.live,flag d.piece,0,d.offset,d.offset,0,d.piece,d.rank,d.rank]

/-- Ordered address and value pairs describing the surviving-piece call's effect on memory. -/
def stores (d : Data w) := List.ofFn fun f : Fin 13 => (d.addresses f,d.values f)

end CompressorRecords.ShrinkSliceSweep.SurvivingNative

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBuildInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the input tables for the selected slot directory

Four independent one-call phases publish the subdivision lengths. The following
scans write the selected roles, compute the cyclic site successor and clear every
append counter. The old arc and split-width rows precede the newly allocated
tables and survive all seven phases.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Preparation

open Compression Compression.PackingData SlotOwners SlotLevel Slots
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

abbrev word (i : ℕ) : Word w := Fin.ofNat _ i

/-- Public address and value words for writing one of the four subdivision counts to its
designated cell. -/
def publishBank (base : ℕ) (values : Fin 4 → ℕ) (w : ℕ) (i : Fin 4) : Fin 2 → Word w :=
  ![word (base+i.val), word (values i)]

/-- The single-call report that writes one subdivision count and returns cursor one. -/
def published (base : ℕ) (values : Fin 4 → ℕ) (w : ℕ) (i : Fin 4) : Report w :=
  ⟨[.tick,.tick,.tick,.write (word (base+i.val)) (word (values i)),.tick,.tick], some 1⟩

/-- Public layout bit and destination table base for computing the endpoint roles of the four
edge types. -/
def roleBank (h : Heads) (l : Bool) (w : ℕ) : Fin 2 → Word w := ![word l.toNat,word h.role]

/-- Public lane count, tag count, and destination base for writing the cyclic tag successor of
every packed site. -/
def cyclicBank (s : Shape) (h : Heads) (w : ℕ) : Fin 3 → Word w := ![word s.lanes,word s.tags,word h.nextSite]

/-- Reports for the seven input preparation phases, covering four subdivision writes and three
subsequent scans. -/
structure Reports (w : ℕ) where
  /-- One native write report for each of the four subdivision counts. -/
  publish : Fin 4 → Report w
  /-- Reports that populate the eight endpoint role entries for the chosen layout. -/
  roles : List (Report w)
  /-- Reports that write the site reached by advancing the tag at each packed site. -/
  cyclic : List (Report w)
  /-- Reports that zero the append counters for the real endpoint owners and the reserved hole
  owners. -/
  clear : List (Report w)

/-- Preparation reports in order of execution, from the four subdivision writes through the
counter clear. -/
def Reports.all (r : Reports w) := List.ofFn r.publish ++ r.roles ++ r.cyclic ++ r.clear

/-- Memory after applying all input preparation reports in order. -/
def Reports.final (r : Reports w) (mem : Memory w) := after mem (eventLog r.all)

/-- All public banks, per-phase fuel and reset cursors, in the planner's visit order. -/
def Reports.Native (r : Reports w) (s : Shape) (h : Heads) (layout : Bool) (mem : Memory w) : Prop :=
  let ps := List.ofFn r.publish
  let m₁ := after mem (eventLog ps)
  let m₂ := after m₁ (eventLog r.roles)
  let m₃ := after m₂ (eventLog r.cyclic)
  (∀ i : Fin 4,
      let P := ((BlockPlanner.publish (.lit (h.subdivisions+i.val)) (.lit (s.subdivisions i))).worker.table.instantiate
        w (publishBank h.subdivisions s.subdivisions w i)).program
      runSegment P 7 (some 0) (after mem (eventLog (ps.take i.val))) [[]] = some [r.publish i]) ∧
    runSegment ((template Aux.roleCode 0).instantiate w (roleBank h layout w)).program 26 (some 0) m₁
      (List.replicate 8 []) = some r.roles ∧
    runSegment ((template Aux.nextCode 0).instantiate w (cyclicBank s h w)).program 19 (some 0) m₂
      (List.replicate (sites s) []) = some r.cyclic ∧
    runSegment ((template SliceRAM.clearOps 0).instantiate w (fun _ ↦ word (h.scratch+fields s))).program 8
      (some 0) m₃ (List.replicate (owners s+fields s) []) = some r.clear

/-- The four publishers return cursor one, and the role, successor, and clear scans return
their respective row counts. -/
def Reports.Cursors (r : Reports w) (s : Shape) : Prop :=
  (∀ i, endState (some 0) [r.publish i] = some 1) ∧
    endState (some 0) r.roles = some 8 ∧ endState (some 0) r.cyclic = some (word (sites s)) ∧
    endState (some 0) r.clear = some (word (owners s+fields s))

end CompressorRecords.ShrinkSlots.Preparation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotMateColumns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The three remaining incidence permutations

After the base-target scan, invert its permutation and expand both directions
to all binary lanes. Each pass starts with the previous pass's physical memory.
The base mate, inverse, displacement and two actual mate columns coexist in
the final memory; older tables and the reserved width region are preserved.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots

open SlotLevel BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression IncidenceDirectory

variable {a l w : ℕ} (Y : State a l) (s : Shape) (h : Heads)

/-- Memory represents the next state's forward and inverse base matching, base displacements,
and both directions of actual port incidence in canonical port order. -/
structure Mates (m : Memory w) : Prop where
  forward : BaseForward Y (targetsHead s h) (shiftsHead s h) m
  baseIn : ∀ e, m (inverseBaseHead s h+(baseOrder Y e).val) = Fin.ofNat _ (baseOrder Y (Y.slots.base.target.symm e)).val
  actualOut : ∀ e, m (outHead s h+(actualOrder Y e).val) = Fin.ofNat _ (actualOrder Y (Y.slots.actualGraph.target e)).val
  actualIn : ∀ e, m (inHead s h+(actualOrder Y e).val) = Fin.ofNat _ (actualOrder Y (Y.slots.actualGraph.target.symm e)).val

/-- Reports for the base inverse scan followed by the two scans that lift the matching to every
residual lane. -/
structure MateReports (w : ℕ) where
  /-- Reports that invert the base-target permutation, giving the source base port at each
  incoming base port. -/
  baseIn : List (Report w)
  /-- Reports that expand the forward base matching and displacements into the outgoing
  actual-port mate column. -/
  actualOut : List (Report w)
  /-- Reports that expand the inverse base matching and source displacements into the incoming
  actual-port mate column. -/
  actualIn : List (Report w)

/-- Concatenate the base inverse, actual forward, and actual inverse reports in execution
order. -/
def MateReports.all (r : MateReports w) := r.baseIn++r.actualOut++r.actualIn

/-- Memory after replaying the base inverse and the two actual mate scans in sequence. -/
def MateReports.final (r : MateReports w) (m : Memory w) :=
  after (after (after m (eventLog r.baseIn)) (eventLog r.actualOut)) (eventLog r.actualIn)

/-- The three mate report lists arise from their native workers starting at cursor zero on
successive memory states. -/
def MateReports.Native (r : MateReports w) (s : Shape) (h : Heads) (m : Memory w) : Prop :=
  let m₁ := after m (eventLog r.baseIn)
  let m₂ := after m₁ (eventLog r.actualOut)
  runSegment ((template SlotScatter.visit 0).instantiate w (inverseBank s h w)).program 10 (some 0) m
      (List.replicate (baseArcs s) []) = some r.baseIn ∧
    runSegment ((template (SlotIncidencePass.visit false) 0).instantiate w (actualBank s h false w)).program 28
      (some 0) m₁ (List.replicate (actualCount s) []) = some r.actualOut ∧
    runSegment ((template (SlotIncidencePass.visit true) 0).instantiate w (actualBank s h true w)).program 28
      (some 0) m₂ (List.replicate (actualCount s) []) = some r.actualIn

/-- The base inverse scan returns the base port count and both lifted mate scans return the
actual port count. -/
def MateReports.Cursors (r : MateReports w) (s : Shape) : Prop :=
  endState (some 0) r.baseIn=some (Fin.ofNat _ (baseArcs s)) ∧
    endState (some 0) r.actualOut=some (Fin.ofNat _ (actualCount s)) ∧ endState (some 0) r.actualIn=some (Fin.ofNat _ (actualCount s))

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotFinish
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the selected shrinking state's incidence directory

One native run produces the sorted endpoint and base tables. The following
three scans invert and lift the base matching, and a final scan gathers the
selected split widths. All six output columns use the exact canonical port
numbers of the next compressor state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Build

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel SlotOwners SlotSchedule
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

/-- Reports for the nine passes that build the endpoint tables, lift the base matching, and
gather the next state's widths. -/
structure Passes (w : ℕ) where
  /-- Reports for the five passes that order endpoint fields and recover the base matching and
  displacements. -/
  slots : Reports w
  /-- Reports for inverting the base matching and writing the two directions of actual port
  incidence. -/
  mates : MateReports w
  /-- Reports that gather the selected split widths for actual outgoing slots, including zero
  widths for dummy slots. -/
  widths : List (Report w)

/-- All slot, mate, and width reports in the order their workers execute. -/
def Passes.all {w : ℕ} (r : Passes w) := r.slots.all++r.mates.all++r.widths

/-- Memory after applying the slot passes, the mate passes, and the final width scan. -/
def Passes.final {w : ℕ} (r : Passes w) (m : Memory w) := after (r.mates.final (r.slots.final m)) (eventLog r.widths)

/-- The three groups of reports arise from native slot, mate, and width executions on
successive memory states. -/
def Passes.Native {w : ℕ} (r : Passes w) (s : Shape) (h : Heads) (splitHead : ℕ) (m : Memory w) :=
  let m₁ := r.slots.final m
  let m₂ := r.mates.final m₁
  r.slots.Native s h m ∧ r.mates.Native s h m₁ ∧
    runSegment ((template SlotWidthScan.visit 0).instantiate w (widthBank s h splitHead w)).program 43 (some 0)
      m₂ (List.replicate (actualCount s) []) = some r.widths

/-- The slot and mate scans reach their prescribed stops and the width scan returns the actual
port count. -/
def Passes.Cursors {w : ℕ} (r : Passes w) (s : Shape) := r.slots.Cursors s ∧ r.mates.Cursors s ∧
  endState (some 0) r.widths = some (Fin.ofNat _ (actualCount s))

end CompressorRecords.ShrinkSlots.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete shrinking slot and incidence construction from the selected rows

The demand-role scan supplies the CD indicator and three packed role sites
on each old arc. The term/slice scan supplies each genuine subdivision width.
Beginning with those rows, native preparation, ordering, inversion and width
scans construct all six incidence columns for the very next compressor state.
The scratch and output counters may initially contain arbitrary words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Build

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel SlotOwners SlotSchedule
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

/-- Reports for a complete shrinking slot construction, from preparing the selected input
tables to writing the next state's incidence columns. -/
structure Construction (w : ℕ) where
  /-- Reports for publishing subdivisions, building the role and successor tables, and clearing
  the append counters. -/
  prepare : Preparation.Reports w
  /-- Reports for constructing the slot and mate directories and gathering their widths from
  the prepared inputs. -/
  passes : Passes w

/-- All preparation and construction reports in execution order. -/
def Construction.all {w : ℕ} (r : Construction w) := r.prepare.all++r.passes.all

/-- Memory after replaying the preparation reports and then the slot, mate, and width passes. -/
def Construction.final {w : ℕ} (r : Construction w) (m : Memory w) := r.passes.final (r.prepare.final m)

/-- The memory consumed by the next level is the replay of this construction's chronological log. -/
theorem Construction.final_eq {w : ℕ} (r : Construction w) (m : Memory w) :
    r.final m = after m (eventLog r.all) := by
  simp only [Construction.all, Construction.final, Preparation.Reports.final, Passes.all, Passes.final,
    SlotLevel.Reports.all, SlotLevel.Reports.final, MateReports.all, MateReports.final, eventLog,
    List.flatMap_append, after, List.foldl_append]

/-- The preparation and construction reports are produced by their respective native workers,
with construction starting from the prepared memory. -/
def Construction.Native {w : ℕ} (r : Construction w) (s : Shape) (h : Heads) (splitHead : ℕ) (layout : Bool) (m : Memory w) :=
  r.prepare.Native s h layout m ∧ r.passes.Native s h splitHead (r.prepare.final m)

/-- All preparation and construction passes return their prescribed ending cursors for this
level. -/
def Construction.Cursors {w : ℕ} (r : Construction w) (s : Shape) := r.prepare.Cursors s ∧ r.passes.Cursors s

end CompressorRecords.ShrinkSlots.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentOwners
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native generation of the shrinking resident owner columns

A history cursor combines its motif number with either a party ordinal or an
absorbed edge type. The worker uses the sorted absolute-CD column and the
selected layout's A/B/D role words to write the owner at that cursor. It needs
two memory reads and one write.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ResidentOwners

open Compression Compression.ShrinkMotif BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open PhaseRecipe BlockPlanner
open scoped Fin.CommRing

variable {w : ℕ}

def four : Word w := 2*2
def radix (maps : Bool) : Word w := (if maps then 3 else 2)*2

def mux (flag lo hi : Word w) := lo + flag*(hi-lo)

/-- Compute the role-word offset within a four-word old-arc record from the selected layout and
the local field or party-map tag. -/
def offset (maps : Bool) (layout tag : Word w) : Word w :=
  let lo := BinaryOp.mod.eval tag 2
  let mid := BinaryOp.mod.eval (BinaryOp.div.eval tag 2) 2
  let hi := BinaryOp.div.eval tag four
  if maps then mux hi (mux mid lo (mux lo layout 2)) (mux lo (2*layout) (2-layout))
    else mux (lo*mid) layout 2

/-- Address of the occurrence's absolute CD identifier, using the quotient of its cursor by the
number of occurrences per motif. -/
def absoluteAddr (maps : Bool) (p : Fin 4 → Word w) (s : Word w) :=
  p 0 + BinaryOp.div.eval s (radix maps)

/-- Address of the packed-owner word in the old arc's four-word role record, using the stored
CD identifier and the occurrence's selected role. -/
def roleAddr (maps : Bool) (p : Fin 4 → Word w) (m : Memory w) (s : Word w) :=
  p 1 + four*m (absoluteAddr maps p s).val + offset maps (p 2) (BinaryOp.mod.eval s (radix maps))

/-- Trace of one owner visit, reading the motif identifier and selected role word, writing that
owner at the occurrence cursor, and returning the next cursor. -/
def report (maps : Bool) (p : Fin 4 → Word w) (s : Word w) (m : Memory w) : Report w :=
  let abs := absoluteAddr maps p s
  let role := roleAddr maps p m s
  let value := m role.val
  ⟨List.replicate (14+(roleOps maps).length) .tick ++ [.read abs (m abs.val)] ++
    List.replicate 4 .tick ++ [.read role value] ++ List.replicate 2 .tick ++
    [.write (p 3+s) value] ++ List.replicate 2 .tick, some (s+1)⟩

end CompressorRecords.ResidentOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentsPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native planner rows for the six-party resident directories

Build hidden and map owner columns, clear their counters, append the dense
ordinals, and publish the six absolute heads in level header cells 30–35.
The chosen layout is read from the score comparison's actual output cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkResidentsPlan

open BurstRAM BlockPlanner PhaseRecipe PrimedStackRAM ShrinkResidentLayout
open scoped Fin.CommRing

variable (I : SelectedPlan.Inputs) (first : Expr)

section Words

variable {w : ℕ} (pub : Fin 5 → Word w) (st : Word w) (mem : Memory w) (L : Layout)
local notation "ev" => Expr.eval pub st mem

/-- Only the site count, motif count and start of the allocated arena vary
across the linked levels. -/
structure Ready : Prop where
  sites : ev I.newSites = (L.sites : Word w)
  motifs : ev I.motifs = (L.motifs : Word w)
  arena : ev first = (L.first : Word w)

end Words
end CompressorRecords.ShrinkResidentsPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyWalkValid
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dispatcher guards for the greedy record readers

Every call writes its vertex's label, reads the next cursor from the immutable
record header and leaves the active dispatcher frame intact. Consequently
the guard continues through all records and stops at the first address past
the directory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.WalkLayout

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w N width q : ℕ}

def fixedOutsideLabels (L : WalkLayout w N width) (initial m : Memory w) : Prop :=
  ∀ z, z < L.origin ∨ L.origin + N ≤ z → m z = initial z

end CompressorRecords.Greedy.WalkLayout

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

open BurstRAM BlockPlanner PhaseRecipe

variable {w : ℕ}
  (n : ℕ)

/-- Give a one-shot score report the calendar’s return cursor of one while retaining its event
trace. -/
def advance (r : Report w) : Report w := ⟨r.events,some 1⟩

end CompressorRecords.ScorePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkHistoryAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # External read and write addresses of the selected shrinking rows -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkHistoryTrace

open BurstRAM SourceTransport PrimedStackRAM
open scoped Fin.CommRing Classical

variable {w : ℕ}

open Compression

/-- Lowest address among the old color, offset, mate and displacement columns supplied to the
shrinking pass. -/
def inputFloor (p : Fin 14 → Word w) := min (min (p 6).val (p 7).val) (min (p 8).val (p 9).val)

end CompressorRecords.ShrinkHistoryTrace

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

/-- The operands compiled into this occurrence of the slot plan. -/
structure Plan where
  /-- Fixed slot geometry and role subdivision counts for this scheduled shrinking step. -/
  template : ShrinkSlotPlan.Template
  /-- Expressions locating the dynamic dimensions and working tables of the slot builder. -/
  input : Inputs
  /-- Expression reading the layout side selected by the shrink score. -/
  layout : Expr
  /-- Expression locating the surviving-width table used to fill the output slot widths. -/
  split : Expr
  /-- Descriptor shape used to locate the next level's canonical incidence pointers. -/
  space : DescriptorSpace.Shape
  /-- Substep number used to locate the level receiving the six completed columns. -/
  step : ℕ

/-- Compile a slot-builder stage into the corresponding planned worker visit and operands. -/
def Stage.visit (P : Plan) : Stage → Visit
  | .subdivision i => ShrinkSlotPlan.subdivision P.template P.input i
  | .roles => ShrinkSlotPlan.roles P.input P.layout
  | .cyclic => ShrinkSlotPlan.cyclic P.template P.input
  | .clear => ShrinkSlotPlan.clear P.template P.input
  | .core p => ShrinkSlotPlan.core P.template P.input p
  | .output p => ShrinkSlotPlan.output P.template P.input P.split p
  | .copy c => ShrinkSlotPlan.copyColumn P.template P.input P.space P.step c

/-- The stage enumeration uses exactly the same chronological visits as the
native block planner, including its six per-column destinations. -/
theorem order_visits (P : Plan) :
    order.map (Stage.visit P) = visits P.template P.input P.layout P.split P.space P.step := rfl

/-- Exclusive worker cursor for each stage, using its actual site, owner, field or
incidence-column count. -/
def Stage.limit (s : Shape) : Stage → ℕ
  | .subdivision _ => 1
  | .roles => 8
  | .cyclic => sites s
  | .clear => owners s+fields s
  | .core p => SlotLevel.limit s p
  | .output p => ShrinkSlots.Recipe.limit s p
  | .copy c => if c.val < 3 then baseArcs s else actualCount s

theorem Stage.params (P : Plan) (j : Stage) : (j.visit P).worker.params = j.arity := by
  cases j with
  | core p => cases p <;> rfl
  | output p => cases p <;> rfl
  | _ => rfl

end CompressorRecords.ShrinkSlotPlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotFillFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe addresses in the shrinking slot array passes

The append pass reads the owner and count columns and writes the count and row
columns. Scattering the resulting real rows, or the base-mate permutation, reads
the forward column and writes the inverse column. These bounds apply to the
actual chronological event log, so a scheduler can change unrelated control cells
and replay the same native calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotFillFootprint

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport
open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

variable {w : ℕ}

/-- An address in the owner column or count column that the field append pass may read. -/
def AppendReads (p : Fin 6 → Word w) (addr : ℕ) : Prop :=
  InColumn (p 1).val (p 0).val addr ∨ InColumn (p 3).val (p 2).val addr

/-- An address in the count column or the rectangular row table that the field append pass may
write. -/
def AppendWrites (p : Fin 6 → Word w) (addr : ℕ) : Prop :=
  InColumn (p 3).val (p 2).val addr ∨ InColumn (p 5).val ((p 2).val * (p 4).val) addr

open SlotLevel

end CompressorRecords.SlotFillFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshLevelDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

local notation "a" => S.portExponent
abbrev actualPass := dyadicRefreshPass X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh S.port_order S.degree_bounds.2
  (f ∘ Sum.inr) ((B.solution_iff f).mp hf).2

local notation "p" => actualPass f hf X

variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh)

def promoted : X.network.Site ≃ ((p).next c).network.Site :=
  ((Equiv.refl X.Base).prodCongr (splitBitWord a g).toEquiv).trans (refreshPositions (bitWordFinEquiv a))

theorem fiber_card_le_one (u : ((p).step.term c).output.Site) :
    Fintype.card (((p).step.term c).Preimage u) ≤ 1 := by
  apply Fintype.card_le_one_iff_subsingleton.mpr
  constructor
  intro x y
  apply Subtype.ext
  exact (promoted f hf X c).injective (x.property.symm.trans y.property)

theorem site_counts :
    (siteOrder X).length = X.positions ∧ (siteOrder ((p).next c)).length = X.positions := by
  have eqn {a' g' : ℕ} (Y : State a' g') : (siteOrder Y).length = Y.positions := by
    change (siteOrder Y).length = Fintype.card Y.network.Site
    simpa only [Fintype.card_fin] using Fintype.card_congr (siteOrder Y).entries
  exact ⟨eqn _,(eqn _).trans (dyadicRefreshNext_positions X S.graph (Nat.two_pow_pos _)
    (S.port_bound.connected_and_pos S.port_order).1 B.refresh _ _ c)⟩

end CompressorRecords.RefreshPlacement

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLogAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Read and write bounds for native report lists

The bounds compose when report lists are concatenated. A scan that writes
one cell at each ordinal accesses exactly its addressed column.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM SourceTransport
open scoped Fin.CommRing

variable {w : ℕ}

/-- Event trace of one direct external write surrounded by specified numbers of tick events. -/
def directEvents (before ticks : ℕ) (addr v : Word w) : List (Event w) :=
  List.replicate before .tick ++ [.write addr v] ++ List.replicate ticks .tick

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeChildSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Filling all half-wire arguments of a child

A finite scan enters the width and guess block at each of the old site's
outgoing slots, then its incoming slots. The fixed slot ordinal is added
to the first physical port. The destination cursor advances by the width
actually read at that port. The scan consumes exactly the semantic child
payload and leaves it in one private interval.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments.ChildSlots

open BurstRAM BurstRAM.PrivateRAM Compression CompressorRecords LocalHistory
open scoped Fin.CommRing

variable {w p r k a g : ℕ}

/-- Total semantic field length in the specified part of the scan. -/
noncomputable def length (X : State a g) (u : X.network.Site)
    (slots : List (Bool × Fin (2 ^ a))) : ℕ :=
  (slots.map fun i ↦ X.halfWidth u i.1 i.2).sum

/-- The guessed half-wire bits concatenated in the given slot order, with each field listed in
increasing bit index. -/
noncomputable def bits (X : State a g) (u : X.network.Site)
    (data : (i : Bool × Fin (2 ^ a)) → Fin (X.halfWidth u i.1 i.2) → Bool)
    (slots : List (Bool × Fin (2 ^ a))) : List Bool := slots.flatMap fun i ↦ List.ofFn (data i)

end PairSimulation.NodeArguments.ChildSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeChildPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordered arguments at the child addresses in a descriptor row

Each child keeps its old site number, its actual outgoing and incoming
half-wire coordinates, and its absolute DFS node. Machine writes to these
addresses give the same scratch update as the logical list of packets.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments.ChildScan

open BurstRAM BurstRAM.PrivateRAM LocalHistory Compression TraversalRows
open scoped Fin.CommRing

variable {w a g endAddr : ℕ} (X : State a g)

/-- An old site and all independent field values guessed there. -/
structure Child where
  /-- Site in the older network whose descriptor row and incidence widths determine this
  child’s argument buffer and field lengths. -/
  site : X.network.Site
  /-- Independent bit values for every outgoing and incoming slot at the child site, indexed
  within the actual half-wire width of that slot. -/
  data : (i : Bool × Fin (2 ^ a)) → Fin (X.halfWidth site i.1 i.2) → Bool

/-- Serializes the child’s fields in port order, first for outgoing ports and then for incoming
ports. Each field contributes exactly its own bits. -/
noncomputable def Child.payload (v : Child X) : List Bool :=
  ChildSlots.bits X v.site v.data (ChildSlots.slots (2 ^ a))

end PairSimulation.NodeArguments.ChildScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceVisits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native whole-bundle segments of the AB calendar -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM BlockPlanner
open ShrinkABSliceTable IndexedStarts SliceRAM

variable {w m n rows first : ℕ}

/-- The local worker template executed at this AB stage before compilation into a whole-bundle
scan. -/
def Stage.pass : Stage m n → Schedule.Pass
  | .clear _ => ⟨_,_,_,template clearOps 0⟩
  | .pair _ => ⟨_,_,_,IndexedPair.table⟩
  | .refs _ => ⟨_,_,_,adjTemplate⟩

/-- The fixed endpoint or field-pair index that this stage processes at every bundle. -/
def Stage.localIdx : Stage m n → ℕ | .clear i | .pair i | .refs i => i.val
/-- Local call fuel for an AB stage, with 8 steps for clearing, 38 for a field pair and 36 for
references. -/
def Stage.fuel : Stage m n → ℕ | .clear _ => 8 | .pair _ => 38 | .refs _ => 36

/-- Select the clear, intersection or reference operand expressions for the stage's local
worker. -/
def Stage.affineParams (I : Inputs) : (j : Stage m n) → Fin j.pass.params → Affine
  | .clear _ => clearParams I m n
  | .pair _ => pairParams I m n
  | .refs _ => refParams I m n

open scoped Fin.CommRing

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkOutputBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

noncomputable local instance instDecidableEqBase_p0 : DecidableEq X.Base := Classical.decEq _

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

/-- A scan starts at ordinal zero, returns the ordinal after the last call,
and satisfies the stated per-call bounds and memory access conditions. -/
structure Segment (P : Program w C) (fuel count : ℕ) (site : Report w → Prop)
    (initial : Memory w) (rs : List (Report w)) : Prop where
  executed : runSegment P fuel (some 0) initial (List.replicate count []) = some rs
  cursor : endState (some 0) rs = some (Fin.ofNat _ count)
  length : rs.length = count
  advance : ∀ j (hj : j < rs.length), rs[j].result = some (Fin.ofNat _ (j+1))
  sites : ∀ r ∈ rs, site r

end CompressorRecords.ShrinkSliceSweep.SurvivingPass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingArithmetic
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer readback of the surviving subdivision instruction table

The native masks are division by the same word, yielding zero or one.
They compute both minima needed by a balanced subdivision, even when
the selected supply width is zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingNative

open BurstRAM BurstRAM.PrivateRAM SliceSchedule
open scoped Fin.CommRing

variable {w : ℕ}

abbrev wd (a : ℕ) : Word w := (a : Word w)

end CompressorRecords.ShrinkSliceSweep.SurvivingNative

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingEvents
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External footprint of one surviving subdivision call

The call reads its four input words before issuing the thirteen stores.
This identifies the physical addresses protected against scheduler writes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingNative

open BurstRAM RowRecipe
variable {w : ℕ}

def rd (m : Memory w) (a : Word w) : Event w := .read a (m a.val)

def inputLog (a : Fin 4 → Word w) (m : Memory w) : List (Event w) :=
  List.replicate 10 .tick ++ [rd m (a 0),.tick,rd m (a 1)] ++ List.replicate 5 .tick ++
    [rd m (a 2)] ++ List.replicate 4 .tick ++ [rd m (a 3)] ++ List.replicate 56 .tick

def readCell : Event w → Option (Word w)
  | .read a _ => some a
  | _ => none

def writeCell : Event w → Option (Word w)
  | .write a _ => some a
  | _ => none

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
variable (ready : Ready (2^a) (Shrink.colors a) (2^b) δ)
variable (term stride abs : Word w)

/-- The width-scan traces for the four surviving roles, their output memory, and the subsequent
construction of the successor’s slot tables. -/
structure Passes (w : ℕ) where
  /-- Lists of native width reports grouped by surviving role, in the order of the four role
  sweeps. -/
  widthRows : List (List (Report w))
  /-- The memory handed from the four role width sweeps to the slot-table construction. -/
  postWidths : Memory w
  /-- Construction traces that consume the role widths and build the successor’s slot and
  incidence tables. -/
  slots : Build.Construction w

/-- The full output trace, with the role width reports flattened in sweep order and followed by
all slot-construction reports. -/
def Passes.reports (p : Passes w) := p.widthRows.flatten++p.slots.all
/-- Memory obtained by replaying the slot construction from the memory produced by the width
sweeps. -/
def Passes.final (p : Passes w) := p.slots.final p.postWidths

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkFieldCapacity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word capacity of the selected shrinking arithmetic

The grid coefficients and degree transition determine all constant field
bounds before the input length is chosen. Residual lane count is at most
the old site count. On every selected cursor branch the incoming maximum
width is at most the input length. Together these discharge the arithmetic
fields of the shrinking output worker's actual word-format contract.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkOutput

open Compression ShrinkMotif CursorBounds CursorNetwork Filter BurstRAM

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k}

noncomputable def transitionConstant (S : BlockSchedule k) (i : Fin S.steps) : ℕ :=
  let a := S.degreeExponent i.castSucc
  let b := S.degreeExponent i.succ
  2^(packingTagBits (2^a)) + (∑ t, subdivisions (2^a) (2*2^a+1) (2^b) t) + 2^b

end CompressorRecords.ShrinkOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentHeaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Publishing the six resident-directory heads of a shrinking level -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkResidentsPlan

open BurstRAM BlockPlanner PhaseRecipe ShrinkResidentLayout
open scoped Fin.CommRing

variable {w : ℕ}

/-- The two publisher operands for head `i`, its destination at old-level offset `30 + i` and
the corresponding directory pointer. -/
def headerBank (level : ℕ) (L : Layout) (w : ℕ) (i : Fin 6) : Fin 2 → Word w :=
  ![((level+(30+i.val) : ℕ) : Word w),(headValues L i : Word w)]

/-- The single-head publication trace, including the pointer write at the designated header
offset and the return of cursor one. -/
def headerReport (level : ℕ) (L : Layout) (w : ℕ) (i : Fin 6) : Report w :=
  ⟨[.tick,.tick,.tick,.write (headerBank level L w i 0) (headerBank level L w i 1),.tick,.tick],some 1⟩

/-- Plan the one-word publication of the chosen resident directory pointer at offset `30 + i`
of the old level. -/
def headerVisit (I : SelectedPlan.Inputs) (first oldLevel : Expr) (i : Fin 6) :=
  publish (oldLevel.add (.lit (30+i.val))) (heads I first i)

/-- A successful single publication call from cursor zero with the concrete head operands,
seven units of fuel and an empty branch stream. -/
def headerSource (I : SelectedPlan.Inputs) (first oldLevel : Expr) (level : ℕ) (L : Layout)
    (i : Fin 6) (m : Memory w) (rs : List (Report w)) :=
  let M := ((headerVisit I first oldLevel i).worker.table.instantiate w (headerBank level L w i)).program
  runSegment M 7 (some 0) m [[]] = some rs

end CompressorRecords.ShrinkResidentsPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing the dense resident owner scan

The role and absolute-CD input cells lie outside the fresh output column.
A pass preserves its source cells while writing exactly one owner for each
dense history index.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ResidentOwners

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

def Written (maps : Bool) (p : Fin 4 → Word w) (old m : Memory w) (k : ℕ) : Prop :=
  (∀ j < k, m ((p 3).val+j) = old (roleAddr maps p old (j : Word w)).val) ∧
  ∀ a, a < (p 3).val ∨ (p 3).val+k ≤ a → m a = old a

end CompressorRecords.ResidentOwners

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

variable {X first absolute roleHead}

/-- Reports from the three successive scans that build a directory of hidden residents or map
residents at the packed sites. -/
structure Passes (w : ℕ) where
  /-- Reports from writing the packed owner of each resident in motif-major order. -/
  owners : List (Report w)
  /-- Reports from setting each packed site’s resident counter to zero before collecting its
  IDs. -/
  clear : List (Report w)
  /-- Reports from appending each resident’s dense ID to its owner’s row and incrementing that
  site’s counter. -/
  collect : List (Report w)

/-- Memory after replaying the owner-column writes on the entry memory, ready for the
counter-clear scan. -/
def Passes.mid (p : Passes w) (m : Memory w) := after m (eventLog p.owners)
/-- Memory after the owner scan and the counter-clear scan, where the ID collection starts. -/
def Passes.cleared (p : Passes w) (m : Memory w) := after (p.mid m) (eventLog p.clear)
/-- Memory after collecting the resident IDs on top of the owner and counter scans. -/
def Passes.final (p : Passes w) (m : Memory w) := after (p.cleared m) (eventLog p.collect)
/-- The complete directory trace in execution order, from the owner writes through counter
clearing to ID collection. -/
def Passes.all (p : Passes w) := p.owners++p.clear++p.collect

end CompressorRecords.ShrinkResidentRun

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotPostAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retained endpoint identifiers after all shrinking output scans

The native mate and width passes write beyond the rectangular row and inverse
field arrays. Both lookup directions remain available to the selector after
the completed incidence directory has been produced.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Build

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel ShrinkSlots BurstRAM

variable {a b g w : ℕ} {δ factor : ℝ} {k : Type*} [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)

noncomputable local instance instDecidableEqBase_p4 : DecidableEq X.Base := Classical.decEq _

end CompressorRecords.ShrinkSlots.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotCopiedTables
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Persistence of sorted endpoint records in a distinct descriptor level

The canonical incidence copies write within the six live destination columns.
A distinct allocation retains every source and inverse endpoint record.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Build

open Compression Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel BurstRAM

variable {a b g w : ℕ} {k : Type*} [_root_.Field k] {factor δ : ℝ}
variable (X : State a (packingLaneBits a g))
variable (F : FixedBlock k demandSource demandTarget Compression.ShrinkMotif.supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection F)
noncomputable local instance instDecidableEqBase_p1 : DecidableEq X.Base := Classical.decEq _

end CompressorRecords.ShrinkSlots.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkInputRetention
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading original arc lists and ranks during a shrinking simulation

The append pass lists old outgoing identifiers in scan order. The gather pass
writes its keys above these lists, and the rank pass writes above the keys.
The absolute-identifier scatter reuses the gathered-key rectangle. The list
rows, counters and owners lie below that rectangle, and the ranks lie above
it. Consequently the simulation can combine the original scan-order lists
with the ranks in the selected ordering in the same memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput.Run

open BurstRAM Compression Compression.PackingData BundleLists BundleKeys
open ShrinkRankSpace BundleGather
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

variable {w a g : ℕ}
  {X : State a (packingLaneBits a g)}
variable {start : ℕ}
  {m : Memory w}

noncomputable local instance instDecidableEqBase : DecidableEq X.Base := Classical.decEq _

end CompressorRecords.ShrinkInput.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkResidentTermCapture
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

namespace CompressorRecords.ShrinkBranch

open BurstRAM Compression Compression.ShrinkMotif

variable {w a g start cap : ℕ}
  {X : State a (packingLaneBits a g)}
variable {m : Memory w}
noncomputable local instance captureBaseDecidable : DecidableEq X.Base := Classical.decEq _

end CompressorRecords.ShrinkBranch

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledGreedyRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform traffic of the shrinking assignment and level publishers

The greedy run contains all six native projection, preparation and read visits.
At each substep two scalar rows and one array-head row are published.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledRates

open Compression BurstRAM Greedy Greedy.WalkLayout
open PhaseRecipe DescriptorSpace

variable {w : ℕ}

/-- Uniform coefficient for the relocated six-visit color and tag directory. -/
def greedyRate (d : ℕ) := 18+7*d+8*d^2+5*tagCount d+8*(tagCount d)^2

end CompressorRecords.ScheduledRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkWidthFootprints
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probes of dense shrinking width, prefix, AB and absolute-ID workers

All bounds concern the chronological source events. For both scattered
payloads the rank and owner cells keep their original values throughout
the scan, so indirect writes stay in the two reserved rectangles.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkWidthFootprints

open BurstRAM PrimedStackRAM SourceTransport
open SlotFillFootprint (InColumn)
open scoped Fin.CommRing

variable {w : ℕ}

/-- Addresses the prefix worker may read in the per-bundle width rectangle and the column of
running bundle totals. -/
def prefixReads (p : Fin 5 → Word w) (B x : ℕ) :=
  InColumn (p 2).val (B*(p 1).val) x ∨ InColumn (p 4).val B x

/-- Addresses the prefix worker may write in the per-bundle start-offset rectangle and the
totals column. -/
def prefixWrites (p : Fin 5 → Word w) (B x : ℕ) :=
  InColumn (p 3).val (B*(p 1).val) x ∨ InColumn (p 4).val B x

/-- The bundle-total column from which the AB worker reads its balancing inputs. -/
def abReads (p : Fin 5 → Word w) (B x : ℕ) := InColumn (p 2).val B x

/-- Allowed write addresses for the AB worker. The two rectangles reserve a full row stride per
bundle for piece widths and starting offsets. -/
def abWrites (p : Fin 5 → Word w) (B x : ℕ) :=
  ∃ t : Fin 2, InColumn (p (t.natAdd 3)).val (B*(p 1).val) x

/-- Addresses in the owner, rank and old-width columns consulted by the width scatter. -/
def scatterReads (p : Fin 5 → Word w) (A x : ℕ) := ∃ t : Fin 3, InColumn (p (t.castAdd 2)).val A x

/-- The two consecutive sorted-width rectangles, one for thick entries and one for CD entries,
that receive the scatter writes. -/
def scatterWrites (p : Fin 5 → Word w) (B x : ℕ) := InColumn (p 4).val ((B+B)*(p 3).val) x

end CompressorRecords.ShrinkWidthFootprints

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkGatherDispatch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dispatching the shrinking width gather

The finite width worker reads only its two sorted rectangles. Its
writes stay within the dense demand pairs. The same reports can thus
be replayed after the online scheduler has prepared the active frame.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkDemandGather

open BurstRAM Schedule SourceTransport
open scoped Fin.CommRing

variable {B Q w : ℕ}
  (p : Fin 6 → Word w)

/-- Union of the two source rectangles from which the gather worker may read across `B` rows,
each with its own base and stride. -/
def ReadRegion (B : ℕ) (p : Fin 6 → Word w) (x : ℕ) : Prop :=
  ((p 3).val ≤ x ∧ x < (p 3).val+B*(p 1).val) ∨ ((p 4).val ≤ x ∧ x < (p 4).val+B*(p 2).val)

/-- Dense output interval for the width pairs, containing two words for each of the `B * Q`
visited motifs. -/
def WriteRegion (B Q : ℕ) (p : Fin 6 → Word w) (x : ℕ) : Prop :=
  (p 5).val ≤ x ∧ x < (p 5).val+2*(B*Q)

end CompressorRecords.ShrinkDemandGather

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

/-- Expressions and degree exponent used to plan the two resident directory builds and their
six header publications for a selected shrink. -/
structure Plan where
  /-- Selected-shrink input formulas supplying the site and motif counts, role-record base and
  layout choice. -/
  chosen : SelectedPlan.Inputs
  /-- Expression for the first workspace address assigned to the hidden-field and party-map
  directories. -/
  first : Expr
  /-- Expression for the old level header where the six completed directory heads are
  published. -/
  oldLevel : Expr
  /-- Expression for the dense motif-indexed array of absolute CD identifiers read by the owner
  scans. -/
  absoluteCD : Expr
  /-- Old degree exponent used to compute the preimage-row capacity for the collector's operand
  bank. -/
  exponent : ℕ

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotOperandFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reads of the twenty-two shrinking slot planners

All level-dependent counts and column heads are computed arithmetically
from the seven inputs to the sorted-slot passes. The remaining reads come
from the chosen layout, the split-width head, and the six destination heads.
These are footprints of the planner operands in their entry memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPlan.Scheduled

open BurstRAM PhaseRecipe

variable {w : ℕ}

variable (P : Plan) {data : ℕ → Prop} {pub : Fin 5 → Word w} {state : Word w} {m : Memory w}

structure CountReads (c : SlotLevel.Recipe.Counts Expr) (r : Expr → Prop) : Prop where
  sites : r c.sites
  pad : r c.pad
  oldBaseArcs : r c.oldBaseArcs
  genuineArcs : r c.genuineArcs
  genuine : r c.genuine
  dummy : r c.dummy
  fields : r c.fields
  owners : r c.owners
  baseArcs : r c.baseArcs
  rows : r c.rows
  inverse : r c.inverse
  targets : r c.targets
  shifts : r c.shifts
  stopAddress : r c.stopAddress

structure ColumnReads (c : ShrinkSlots.Recipe.Columns) (r : Expr → Prop) : Prop where
  count : r c.count
  baseInverse : r c.baseInverse
  actualOut : r c.actualOut
  actualIn : r c.actualIn
  width : r c.width

end CompressorRecords.ShrinkSlotPlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCompleteShrinkRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform traffic of a complete admitted shrinking branch

The source trace includes the relocated greedy program, all dense rank and width
scans, the admitted motif calls, chosen scores, roles and preimages, and the
physical surviving-width and slot outputs. The coefficients precede the state
and its term choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledRates

open BurstRAM Compression Compression.PackingData Compression.ShrinkMotif
open ShrinkBranch

/-- All shrinking reports up through the chosen role and preimage directories,
before the AB, surviving-width, and ordered-slot passes. -/
noncomputable def selectedRate {k : Type*} [_root_.Field k] {S : BlockSchedule k}
    (B : S.Templates) (a : ℕ) :=
  let d := 2 ^ a
  let Q := ShrinkRankSpace.cap a
  greedyRate d + 32 + (Q+53)*d + (50+TermRecordScan.probesPerRow B.shrink 2 8)*(d*Q)

end CompressorRecords.ScheduledRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SiteRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the endpoint observations of a formula site -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck

open Algorithms.SubexponentialSAT IntegerMultiplication Code FormulaRanks SyntaxProgram
open VPVNP NearSquareRoot.Benes
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (Context)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (atOwner)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (left)
noncomputable section

variable {n g r : ℕ} (F : SAT.CNF (Fin n)) (fit : Fintype.card (Site F) ≤ 2^(g+r)) (wd : SAT.WidthAtMost 3 F)
    (input output : Fin (2^(r+2)) → Bool)

def obs : Observations := (tally g,List.ofFn input,List.ofFn output)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparsePreparation
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executable threshold selection and normalization for variable-count sparsification -/

namespace OAI.Computability.MultitapeWeakETH.SparsePreparation

open IntegerMultiplication Code Bits Strip Staff Carry StackInterpreter BitInterpreter
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open scoped Classical
noncomputable section

attribute [local irreducible] SubexpNormalizationProgram.program

abbrev initialBudget (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) := ParametersProgram.state (fun _ => false) (SparseBudgetProgram.inputWords w)

end
end OAI.Computability.MultitapeWeakETH.SparsePreparation
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchOrdinal
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical preparation of the switch column from its traversal ordinal and packet -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor

open IntegerMultiplication Code Staff Carry Strip NearSquareRoot.Benes VPVNP Compression PairSimulation
open PackedSwitches SyntaxProgram SiteCheck
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork (stages)
noncomputable section

abbrev reg : Regime (Tally × Tally) := ⟨size,send,Dom.base _⟩

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end

section
-- module Solutions.OAIQ684.VPVNP_PairRefreshDiagonal
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Testing the two diagonal ties in a refresh kernel

At a port the outgoing old half is compared to its outgoing external
segment, and the incoming external segment to the incoming old half. The
widths of these two comparisons can differ. Both use the same discrepancy
mask, so success means every bit of both ties agrees.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.RefreshDiagonal

open BurstRAM BurstRAM.PrivateRAM PrimedCounter.GuessWord
open scoped Fin.CommRing

variable {w p r k : ℕ}

variable {M : Machine w p r k} {pc first second : Fin 7 → Fin p} {reg : Fin 10 ↪ Fin r}
variable {yes no : Fin p}

/-- Private starts of the two old halves and their corresponding external
segments. The lengths belong to the original, independent half-wires. -/
structure Pointers (w : ℕ) where
  /-- Private start address of the old outgoing half-word. -/
  oldOut : Word w
  /-- Private start address of the outgoing segment against which the old outgoing half is
  checked. -/
  externalOut : Word w
  /-- Private start address of the old incoming half-word. -/
  oldIn : Word w
  /-- Private start address of the incoming segment against which the old incoming half is
  checked. -/
  externalIn : Word w

end PairSimulation.RefreshDiagonal

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairRefreshTraversalValue
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Evaluation of the local refresh action

The old physical node is the unique preimage of the promoted site. The product
of the scalar labels emitted by the native local visit is the selected dyadic
refresh kernel over every specialization of the common parameter equations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.TraversalPlan

open Compression Compression.Refresh Compression.DegreeRefresh NetworkKernel
open PairSimulation MotifConversion

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  {hist g : ℕ} (order : B.Entry ≃ Fin hist) (X : State S.portExponent (S.portExponent + g))
  (choice : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
    (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
  (v : (X.Base × BitWord g) × Fin (2 ^ S.portExponent))

local notation "port" => bitWordFinEquiv S.portExponent
local notation "splitIso" => relaneIso X.slots (splitBitWord S.portExponent g) X.width

/-- The numerical refresh placement is the lane split followed by port promotion. -/
noncomputable def place : X.network.Site ≃ (X.Base × Fin (2 ^ S.portExponent)) × BitWord g :=
  ((Equiv.refl X.Base).prodCongr (splitBitWord S.portExponent g).toEquiv).trans
    (refreshPositions (bitWordFinEquiv _))

variable (new : (dyadicRefreshNext X S.graph (Nat.two_pow_pos _)
    (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh
    S.port_order S.degree_bounds.2 choice).network.Half (promotedSites v))

variable (before : Placed (place X) X.network.Half (promotedSites v))

/-- Pull the placed old half-wire assignment through the lane-splitting isomorphism for use by
the refresh kernel. -/
noncomputable def splitPlaced :
    Placed (refreshPositions port) (actualWireGraph (splitSlots X) (splitWidths X)).Half
      (promotedSites v) :=
  fun u hu => (splitIso).pullHalf u (before ((splitIso).site u) (by
    change promotedSites v = refreshPositions port (u.1,
      splitBitWord S.portExponent g ((splitBitWord S.portExponent g).symm u.2))
    rwa [AddEquiv.apply_symm_apply]))

end CompressorRecords.PortRefresh.TraversalPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkRoleChildTyped
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recovering the old half-wire assignment from the native child tape

The outgoing slot order and the inverse incoming slot order reconstruct both
independent halves of each child. The native reader therefore returns the
actual typed arguments of a supplied witness, and every complete decode in
placement order yields such an assignment.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments.ChildScan

open Compression LocalHistory NetworkKernel CompressorRecords
variable {a g : ℕ} (X : State a g)

/-- The inverse to recording independent outgoing and incoming slot fields. -/
noncomputable def Child.half (x : Child X) : X.network.Half x.site :=
  let unorder {f : X.network.Edge → X.network.Site} (ord : Order {e // x.site = f e})
      (values : (j : Fin ord.length) → X.network.Payload (ord.entries j).val) :=
    fun e h => Equiv.piCongrLeft (fun z : {e // x.site = f e} => X.network.Payload z.val)
      ord.entries values ⟨e,h⟩
  (unorder (outgoingOrder X x.site) (fun j => x.data (false,j)),
    unorder (incomingOrder X x.site) (fun j => x.data (true,j)))

end PairSimulation.NodeArguments.ChildScan

end VPVNP
end Computability
end OAI
end


