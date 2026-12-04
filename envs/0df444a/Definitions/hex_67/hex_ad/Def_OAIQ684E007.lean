-- Prove2me | Definitions.hex_67.hex_ad.Def_OAIQ684E007
-- name    : OAIQ684E007
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T17:42:02.942156+00:00
-- url     : https://prove2.me/theorems/67ad85cd-7f7f-5772-a370-4cfb66fc30f5
-- title:
--   Definitions bundle OAIQ684E007 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 433 declarations of OpenAI's Lean: 294 definitions, 50 inductive types or structures, 1 instance and 88 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.OperandSpan.Input`, `OAI.Computability.MultitapeWeakETH.PackedSwitches.Payloads`, `OAI.Computability.MultitapeWeakETH.PackedSwitches.localBank`, `OAI.Computability.MultitapeWeakETH.PackedSwitches.shared`, `OAI.Computability.MultitapeWeakETH.ReaderEnumeration.padded`, `OAI.Computability.MultitapeWeakETH.RefreshOperands.Query`, `OAI.Computability.MultitapeWeakETH.RefreshOperands.finitePort`, `OAI.Computability.MultitapeWeakETH.ShrinkHidden.countExpr`, `OAI.Computability.MultitapeWeakETH.ShrinkHidden.idExpr`, `OAI.Computability.MultitapeWeakETH.ShrinkHidden.regime`, `OAI.Computability.MultitapeWeakETH.ShrinkHidden.widthExpr`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.demandHeader`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.inputs`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.key`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.label`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.ordinal`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.packetStride`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.party`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.rowsAt`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.sharedKey`, `OAI.Computability.MultitapeWeakETH.ShrinkMap.supplyHeader`, `OAI.Computability.MultitapeWeakETH.SliceLookup.Input`, `OAI.Computability.MultitapeWeakETH.SliceLookup.column`, `OAI.Computability.MultitapeWeakETH.SliceLookup.frameWord`, `OAI.Computability.MultitapeWeakETH.SliceLookup.hit`, `OAI.Computability.MultitapeWeakETH.SliceLookup.locate`, `OAI.Computability.MultitapeWeakETH.SliceLookup.overlay`, `OAI.Computability.MultitapeWeakETH.SliceLookup.regime`, `OAI.Computability.MultitapeWeakETH.SliceLookup.startExpr`, `OAI.Computability.MultitapeWeakETH.SliceLookup.targetExpr`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.Request`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.Scan`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.advance`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.clockWord`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.header`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.initial_image`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.scanning`, `OAI.Computability.MultitapeWeakETH.SparsePreparation.tapeReg`, `OAI.Computability.MultitapeWeakETH.TerminalWords.unpack`, `OAI.Computability.MultitapeWeakETH.TraceNetwork.memory` and 304 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_OperandSpan`, `MultitapeWeakETH_ReaderEnumeration`, `MultitapeWeakETH_RefreshRecipe`, `MultitapeWeakETH_ResidentResults`, `MultitapeWeakETH_ShrinkDemandAddress`, `MultitapeWeakETH_ShrinkHiddenRecipe`, `MultitapeWeakETH_ShrinkMapEntry`, `MultitapeWeakETH_ShrinkMapRecord`, `MultitapeWeakETH_ShrinkSharedTape`, `MultitapeWeakETH_ShrinkSupplyFrame`, `MultitapeWeakETH_SliceColumn`, `MultitapeWeakETH_SliceLookup`, `MultitapeWeakETH_SparseNode`, `MultitapeWeakETH_SparsePreparation`, `MultitapeWeakETH_SwitchBanks`, `MultitapeWeakETH_SwitchChecks`, `MultitapeWeakETH_SwitchContraction`, `MultitapeWeakETH_SwitchPayloads`, `MultitapeWeakETH_TerminalWords`, `MultitapeWeakETH_TraceNetwork`, `MultitapeWeakETH_VariableInput`, `NearSquareRoot_CRTControlledBenes`, `NearSquareRoot_CRTControlledBenesSplit`, `VPVNP_CompressionPowers`, `VPVNP_CompressionState`, `VPVNP_CompressorBlockGroups`, `VPVNP_CompressorBlockHeaderFootprint`, `VPVNP_CompressorBlockHeaderRun`, `VPVNP_CompressorBlockMetadata`, `VPVNP_CompressorBundleFixedGather`, `VPVNP_CompressorBundleFixedGatherScan`, `VPVNP_CompressorBundleGatherCoordinates`, `VPVNP_CompressorBundleKeyTable`, `VPVNP_CompressorBundleRankLayout`, `VPVNP_CompressorBundleTableReadback`, `VPVNP_CompressorCatalogRates`, `VPVNP_CompressorCurrentGraph`, `VPVNP_CompressorCurrentGraphFrame`, `VPVNP_CompressorDescriptorScalars`, `VPVNP_CompressorDescriptorSpace`, `VPVNP_CompressorFlatRowOperands`, `VPVNP_CompressorFormulaFootprint`, `VPVNP_CompressorGreedyVisitWalk`, `VPVNP_CompressorLevelCounts`, `VPVNP_CompressorLevelOrder`, `VPVNP_CompressorLogAccess`, `VPVNP_CompressorPublishedHeadWindows`, `VPVNP_CompressorRecordChoices`, `VPVNP_CompressorRecordGreedy`, `VPVNP_CompressorRecordGreedyPass`, `VPVNP_CompressorRecordGreedyPrepare`, `VPVNP_CompressorRecordGreedySlots`, `VPVNP_CompressorRecordGreedyWalk`, `VPVNP_CompressorRecordRefresh`, `VPVNP_CompressorRecordRefreshAdmitted`, `VPVNP_CompressorRecordRefreshAllSlots`, `VPVNP_CompressorRecordRefreshArgumentAddress`, `VPVNP_CompressorRecordRefreshArgumentSite`, `VPVNP_CompressorRecordRefreshBaseOutput`, `VPVNP_CompressorRecordRefreshBuild`, `VPVNP_CompressorRecordRefreshDemandScan`, `VPVNP_CompressorRecordRefreshDirectory`, `VPVNP_CompressorRecordRefreshExpanderROM`, `VPVNP_CompressorRecordRefreshFinish`, `VPVNP_CompressorRecordRefreshNewSlots`, `VPVNP_CompressorRecordRefreshOldWidths`, `VPVNP_CompressorRecordRefreshPrepare`, `VPVNP_CompressorRecordRefreshPrepareAllocation`, `VPVNP_CompressorRecordRefreshSupplyScan`, `VPVNP_CompressorRecordTermScores`, `VPVNP_CompressorRecordsABGraph`, `VPVNP_CompressorRecordsABScan`, `VPVNP_CompressorRecordsABWidths`, `VPVNP_CompressorRecordsBlockPlanner`, `VPVNP_CompressorRecordsBundlePrefixGraph`, `VPVNP_CompressorRecordsBundlePrefixRAM`, `VPVNP_CompressorRecordsBundleRAM`, `VPVNP_CompressorRecordsBundleScan`, `VPVNP_CompressorRecordsBundleWidthScatter`, `VPVNP_CompressorRecordsBundleWords`, `VPVNP_CompressorRecordsChosenGeometry`, `VPVNP_CompressorRecordsCopyIncidence`, `VPVNP_CompressorRecordsDemandRAM`, `VPVNP_CompressorRecordsDemandScan`, `VPVNP_CompressorRecordsDemandWidths`, `VPVNP_CompressorRecordsLevelFields`, `VPVNP_CompressorRecordsOnline`, `VPVNP_CompressorRecordsPhaseRecipe`, `VPVNP_CompressorRecordsPortRankRAM`, `VPVNP_CompressorRecordsPortRankScan`, `VPVNP_CompressorRecordsSelectedPreimages`, `VPVNP_CompressorRecordsSelectedStage`, `VPVNP_CompressorRecordsShrink`, `VPVNP_CompressorRecordsShrinkGreedy`, `VPVNP_CompressorRecordsShrinkGreedyLayout`, `VPVNP_CompressorRefreshCopyGeometry`, `VPVNP_CompressorRefreshDiagonalFrame`, `VPVNP_CompressorRefreshIncidenceWorkerSafety`, `VPVNP_CompressorRefreshLevelRecipe`, `VPVNP_CompressorRefreshMapFrameFields`, `VPVNP_CompressorRefreshMapOperands`, `VPVNP_CompressorRefreshPlacementRows`, `VPVNP_CompressorRefreshPlacementTrace`, `VPVNP_CompressorRefreshStageFrame`, `VPVNP_CompressorRefreshTraversalHeaders`, `VPVNP_CompressorShrinkABSliceProgress`, `VPVNP_CompressorShrinkABSliceTable`, `VPVNP_CompressorShrinkBundlePlan`, `VPVNP_CompressorShrinkDemandFrame`, `VPVNP_CompressorShrinkDemandGather`, `VPVNP_CompressorShrinkLevelSpace`, `VPVNP_CompressorShrinkMotifAbsolute`, `VPVNP_CompressorShrinkMotifOrder`, `VPVNP_CompressorShrinkSelectedPlan`, `VPVNP_CompressorShrinkSliceArrays`, `VPVNP_CompressorShrinkSlotFootprint`, `VPVNP_CompressorShrinkTermAllocation`, `VPVNP_CompressorShrinkTermInputs`, `VPVNP_CompressorShrinkTermRecipe`, `VPVNP_CompressorSliceIndexedStarts`, `VPVNP_CompressorSliceSchedule`, `VPVNP_CompressorSlotCopyLayout`, `VPVNP_CompressorSlotOwnerRuns`, `VPVNP_CompressorSlotWidthState`, `VPVNP_CompressorSourceGroups`, `VPVNP_CompressorSourceOnline`, `VPVNP_CompressorSourceWalk`, `VPVNP_CompressorWindowPackets`, `VPVNP_IteratedCompression`, `VPVNP_LiveHeaderBits`, `VPVNP_PairNodeArguments`, `VPVNP_PairResidentFrameColumn`, `VPVNP_PairShrinkABFrameAddress`, `VPVNP_PairShrinkCDFieldAddress`, `VPVNP_PairShrinkCallDemandCells`, `VPVNP_PairShrinkCallFields`, `VPVNP_PairShrinkHiddenParser`, `VPVNP_PairShrinkHiddenTypedDecode`, `VPVNP_PairShrinkHiddenWidth`, `VPVNP_PairShrinkOldHalfAddresses`, `VPVNP_PairShrinkOldTableTransfer`, `VPVNP_PairShrinkPartyNative`, `VPVNP_PairShrinkResidentTermCapture`, `VPVNP_PairShrinkRoleMapLabels`, `VPVNP_PairShrinkSurvivingAddress`, `VPVNP_PairShrinkSurvivingColumn`, `VPVNP_PairShrinkSurvivingPointers`, `VPVNP_PairShrinkSurvivingRect`, `VPVNP_PairShrinkSurvivingSelected`, `VPVNP_PairSimulationAssembly`, `VPVNP_PairSimulationHistory`, `VPVNP_PairSimulationHistoryBounds`, `VPVNP_PairSimulationKernels`, `VPVNP_PairSimulationPrivateFields`, `VPVNP_PairSimulationPrivateLabels`, `VPVNP_PairSimulationScanTrace`, `VPVNP_PairSimulationSelectorBounds`, `VPVNP_PairTerminalGatherGeometry`, `VPVNP_PairTerminalPrefix`, `VPVNP_RAMFinite`, `VPVNP_RAMPrivateLogRun`, `VPVNP_SlotRegularization`.
--
--   **Imports.** It imports the published bundle `Def_OAIIntMulTapes`; the bundles `OAIQ684E003` and `OAIQ684E004` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E009`, `OAIQ684E010`, `OAIQ684E011` and `OAIQ684E012`; the proofs of `OAI.Computability.MultitapeWeakETH.NativeGrid.Sweep.total_eq` and `OAI.Computability.MultitapeWeakETH.main_of_weakETH`.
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
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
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
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004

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

section Rename
variable {A D : Type} [DecidableEq A] [DecidableEq D] (f : A → D) (hf : Function.Injective f)

def renameLabels (t : Labels A) : Labels D :=
  t.map fun row => (f row.1,f row.2.1,row.2.2)

def renameEq (e : Equation A) : Equation D := ⟨f e.left,f e.right,e.parity⟩

end Rename

def indexedPort {A D : Type} (num : A → D) (v : Bool × A) : Bool × D := (v.1,num v.2)

end Tape
end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesSplit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of recursive splitting on raw Beneš tables

Filtering the physical table can change the enumeration order of the child addresses.
The table invariant accepts every complete duplicate-free order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes

/-- The switch setting read from a padded table at one logical tail. -/
def rawControl {d : ℕ} (t : RawTable) (side : Bool) (x : Word d) : Bool :=
  (label (rawLabels t) (side,List.ofFn x)).2

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionState
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree and lane states of the compressor

A state retains the actual slots, their binary displacements and the width
of every individual wire. A substep specifies one such output per admitted
term of its local tensor identity. These types let Section 7.4 compose the
shrinking and degree-refresh identities even when the next topology depends
on all term choices made so far.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open NetworkKernel

variable {a b g n : ℕ}

namespace State

theorem positions_pos (X : State a g) : 0 < X.positions := Fintype.card_pos

end State

namespace StateExecution

variable {R : Type*} [CommSemiring R] {X : State a g}

/-- The coefficient identity is iterated over exactly these substeps. -/
noncomputable def history {a g : ℕ} {X : State a g} (P : StateExecution R b n X) :
    NetworkKernel.History R X.network :=
  match P with
  | .done _ => .stop
  | .more p tail => .branch p.step fun i => (p.output_eq i).symm ▸ (tail i).history

end StateExecution
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchPayloads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Encoding independent stage registers in the actual lifted wire payloads -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open NearSquareRoot.Benes VPVNP VPVNP.Compression VPVNP.NetworkKernel
open scoped Classical
noncomputable section

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (t : RawTable) (ha : 2 ≤ 2^a)

abbrev Payloads (stages : Fin (m+2) → Bool × ℕ) (a g l : ℕ) :=
  (e : (state stages a g l).network.Edge) → (state stages a g l).network.Payload e

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchChecks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local checks on the packed lifted graph and their unique extensions -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open NearSquareRoot.Benes VPVNP VPVNP.Compression VPVNP.NetworkKernel
open scoped Classical
noncomputable section

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (t : RawTable) (ha : 2 ≤ 2^a)

abbrev shared (z : Payloads stages a g l) (v : site m g) :=
  WireTensor.edgeAssignment (state stages a g l).network.src (state stages a g l).network.dst z v

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchContraction
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Contraction of the packed lifted switch state -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open NearSquareRoot.Benes VPVNP VPVNP.Compression VPVNP.NetworkKernel Finset
open scoped Classical
noncomputable section

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (t : RawTable) (ha : 2 ≤ 2^a)
variable {R : Type} [CommSemiring R]

def localBank (x : _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l) → Bool) (v : BitWord g) := fun s => x (addressAt v s)

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word code for the greedy descriptor choices

A vertex's record contains a fixed number of forbidden expressions. Each
expression is the xor of the words named by its row of pointers. A color
test uses one pointer to the neighbor's current assignment. The tag tests
in Appendix C use the arc displacement, up to two increments, and the
neighbor's current offset. Zero terms can be supplied by a shared zero cell.
The instruction table is fixed once the degree and row arity are fixed.

Starting from candidate zero, each pass increments the candidate exactly
when it occurs among the forbidden expressions. The length of that list
bounds the number of passes needed, including when entries are repeated.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Starting a fresh burst call uses the persistent input as the row address. -/
def chooseFromState (arity n : ℕ) : List (Op 8 0) :=
  [.stateWord 0] ++ choose arity n

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedySlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descriptor rows for the greedy vertex scan

Each record lists addresses of the fields needed for its comparisons.
The pointer-row invariant is independent of the current partial assignment.
Reading through those pointers in the native template recovers the forbidden
indices of the mathematical scan, including at as-yet unassigned neighbors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.SlotGraph

variable {w : ℕ}

/-- The result and the exact accounting of the call from a fresh private state. -/
def Returns (m : Memory w) (base : Word w) (arity n result : ℕ) : Prop :=
  let code := chooseFromState arity n
  let M := (template code 2).instantiate w Fin.elim0
  ∃ es, execute M.program (1 + code.length) (M.program.start base) m [] =
      some ⟨es, some (Fin.ofNat _ result)⟩ ∧
    es.length = 3 + ((4 * arity + 4) * n + 4) * n ∧ countProbes es = 2 * arity * n * n

variable {V : Type*} {d : ℕ}

/-- The four operands of a local or a two-end tag exclusion. Padding a local
test with two references to the zero cell permits one fixed instruction table. -/
def tagPointers (G : SlotGraph V d) (A : TagAddresses V d w) (x : V) : TagTests d → List (Word w)
  | ((true, i), .inl a) => [A.displacement (x, i), A.increment x a, A.zero, A.zero]
  | ((false, i), .inl a) => [A.displacement (G.target.symm (x, i)), A.increment x a, A.zero, A.zero]
  | ((true, i), .inr (a, b)) =>
    let y := (G.target (x, i)).1
    [A.displacement (x, i), A.increment x a, A.increment y b, A.label y]
  | ((false, i), .inr (a, b)) =>
    let e := G.target.symm (x, i)
    [A.displacement e, A.increment e.1 a, A.increment x b, A.label e.1]

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMFinite
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite path counts for burst RAMs

The fuel bound makes the event history of an individual call finite. The
charge for starting a call also bounds the number of calls in an accepting
execution. These two bounds suffice even when the set of private machine
configurations is infinite. Fixing all shared bits leaves an independent
choice of a valid report list at each site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

deriving instance Fintype for Event

end BurstRAM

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

/-- Persistent level scalars, including vertex count, degree, row count,
residual lane count and the operands of the next refresh. -/
def scalarHead (level : ℕ) (j : Fin L.shape.scalarFields) := levelStart L level + j.val

theorem incidence_end_le (level : ℕ) :
    arrayBase L level ≤ levelStart L (level + 1) := by
  simp only [arrayBase, incidenceStart, levelStart, Nat.succ_mul, levelWords]
  omega

end CompressorRecords.DescriptorSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotRegularization
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regularizing labeled wire slots

In Section 7.2 and Appendix C of *VP and VNP differ over every field*,
surviving role edges carry an identifier for their motif, role pair and
subdivision number. Once their two base-endpoint fibers have a common size,
the fibers can be numbered separately. Parallel dummy edges fill any
deficit. All numbering is at the base, so it transports along the remaining
lane without depending on widths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {B E L : Type*} {k d : ℕ}

/-- The two slot numbers of a real ID can be recovered from the two local
incidence lists alone. Each is the number of smaller IDs in its list. -/
theorem paddedSlot_numbers [Fintype E] [LinearOrder E] [DecidableEq B] [Zero L]
    (src dst : E → B) (shift : E → L) (hends : ∀ e, dst e ≠ src e)
    (hsrc : ∀ b, Fintype.card {e // src e = b} = k)
    (hdst : ∀ b, Fintype.card {e // dst e = b} = k)
    (hkd : k ≤ d) (next : Equiv.Perm B) (hnext : ∀ b, next b ≠ b)
    (e : E) (outIds inIds : Finset E) (hout : ∀ a, a ∈ outIds ↔ src a = src e)
    (hin : ∀ a, a ∈ inIds ↔ dst a = dst e) :
    let I := paddedSlotIndexing src dst shift hends hsrc hdst hkd next hnext
    ((I.outgoing (.inl e)).2 : ℕ) = (outIds.filter (· < e)).card ∧
    ((I.incoming (.inl e)).2 : ℕ) = (inIds.filter (· < e)).card :=
  ⟨numberFiber_rank src hsrc e outIds hout, numberFiber_rank dst hdst e inIds hin⟩

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefresh
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Directly indexed records of the degree-restoring step

A source bundle specifies the old base arc and the remaining lane. Its numbered segments
are in source-port order. At the destination the incoming slot and translated port index
the same segment. We relate the emitted offset and width records to the bit indices of the
actual refresh kernel, including local diagonal checks and the two copies of the off-diagonal
demand. We also give the endpoint and width tables for the external, expander and dummy slots.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression Compression.Refresh Compression.DegreeRefresh

variable {V H L : Type} {D dH d₀ : ℕ} [AddCommGroup H] [AddCommGroup L]
variable (G : LiftedSlots V D (H × L)) (port : H ≃ Fin D) (w : (V × Fin D) × (H × L) → ℕ)

variable (P : SlotGraph (Fin D) dH) (hD : 1 < D) (hd : dH + 1 ≤ d₀)

/-- Append the sole external slot, the expander slots in expander order and the dummy slots
in padding order. The same expander edge table supplies the incoming slot number. -/
def slotRecord (internal : (V × L) → Fin D × Fin dH → ℕ) (p : (V × L) × Fin D) :
    RefreshSlot dH d₀ → NewSlot V L D d₀
  | .inl k => ⟨(promotedSites p, refreshSlots hd (.inl k)),
      (promotedSites (bundleTarget G p), refreshSlots hd (.inl k)), ∑ j, bundleWidths port w p j⟩
  | .inr (.inl k) => ⟨(promotedSites p, refreshSlots hd (.inr (.inl k))),
      (promotedSites (p.1,(P.target (p.2,k)).1), refreshSlots hd (.inr (.inl (P.target (p.2,k)).2))),
      internal p.1 (p.2,k)⟩
  | .inr (.inr k) => ⟨(promotedSites p, refreshSlots hd (.inr (.inr k))),
      (promotedSites (p.1,finRotate D p.2), refreshSlots hd (.inr (.inr k))), 0⟩

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshOldWidths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gathering the old actual widths in source-port order

The old directory stores widths by site and outgoing slot. The degree refresh consumes
a port prefix of the old lane. A scan decodes the bundle, residual lane and port fields,
reads each old slot’s width directly and writes it in source-port order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshGather

open Compression BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- The 23-event gather visit reads the old slot width and writes it at the source-ordered
segment index. -/
def events (p : Fin 4 → Word w) (m : Memory w) (i : Word w) : List (Event w) :=
  let a := widthAddress p i
  [.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,
    .read a (m a.val),.tick,.tick,.write (p 3 + i) (m a.val),.tick,.tick]

open Refresh (groupedWidths splitWidths)
open PortRefresh

end CompressorRecords.RefreshGather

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

/-- Directory invariant at the start of a placement scan. Base slots retain both their
outgoing and incoming numbers; displacement is stored in the full old lane order. -/
structure Directory (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g)))
    (order : V ≃ Fin n) (color offset mate displacement : ℕ → ℕ) : Prop where
  color_at : ∀ v, color (order v).val = ((orderedDyadicPacking G order).color v).val
  offset_at : ∀ v, offset (order v).val =
    (bitWordFinEquiv (J a) ((orderedDyadicPacking G order).offset v)).val
  mate_at : ∀ v h, mate (join a (order v).val h.val) =
    join a (order (G.base.target (v,h)).1).val (G.base.target (v,h)).2.val
  shift_at : ∀ v h, displacement (join a (order v).val h.val) =
    (bitWordFinEquiv (packingLaneBits a g) (G.displacement (v,h))).val

end CompressorRecords.Shrink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native classification of old segments in a shrinking pass

For each old outgoing port, the worker follows the actual incidence once and
reads the shrinking placement at both endpoints. It emits a bundle identifier
and a key for the segment's order within that bundle. Thick-to-thick wires use
the source owner and old outgoing slot. The other wires use the thin endpoint's
assigned bundle. The old width column is already indexed by this same port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open ShrinkRAM (div mod select)

variable {w : ℕ}

/-- Recover the source base, tag, outgoing slot, mask, and slot label from a linear old-port
index and the public radices. -/
def decode (p : Fin 11 → Word w) (i : Word w) : Digits (Word w) :=
  let site := div i (p 0)
  let q := div site (p 1)
  let lane := div q (p 2)
  let baseMask := div lane (p 0)
  ⟨div baseMask (p 3), mod q (p 2), mod i (p 0), mod baseMask (p 3), mod lane (p 0)⟩

/-- Remove the outgoing-slot digit to obtain the source site of the current old port. -/
def sourceSite (p : Fin 11 → Word w) (i : Word w) := div i (p 0)
/-- Follow the current port's actual incidence and remove its incoming-slot digit to obtain the
target site. -/
def targetSite (p : Fin 11 → Word w) (m : Memory w) (i : Word w) := div (m (p 5+i).val) (p 0)

/-- The destination depends on the first probe. Remaining addresses depend
only on that destination, the persistent index and the public radices. -/
def readAddress (p : Fin 11 → Word w) (m : Memory w) (i : Word w) : Fin 6 → Word w :=
  let src := sourceSite p i
  let dst := targetSite p m i
  ![p 5+i, p 6+src, p 6+dst, p 7+src, p 8+src, p 8+dst]

/-- Read one of the six classification inputs for the old port, including incidence and
endpoint placement data. -/
def readValue (p : Fin 11 → Word w) (m : Memory w) (i : Word w) (t : Fin 6) :=
  m (readAddress p m i t).val

/-- Choose the thick source-port bucket when both endpoints are thick, or the assigned thin
endpoint's CD bucket otherwise. -/
def bucket (p : Fin 11 → Word w) (m : Memory w) (i : Word w) : Word w :=
  let r := readValue p m i
  let cd := p 4 + select (r 1) (r 4) (r 5)
  let dd := r 3 * p 0 + (decode p i).slot
  select (r 1 * r 2) cd dd

/-- Encode the old port's sort key, using mask and label for thick wires and the normalized
source fields for CD motifs. -/
def key (p : Fin 11 → Word w) (m : Memory w) (i : Word w) : Word w :=
  let r := readValue p m i
  let f := decode p i
  let cd := (((f.base * p 2 + f.tag) * p 0 + f.slot) * p 3 + f.mask) * p 0 + f.label
  let dd := f.mask * p 0 + f.label
  select (r 1 * r 2) cd dd

/-- Write the classified bucket and sort key into separate columns indexed by the old outgoing
port. -/
def update (p : Fin 11 → Word w) (m : Memory w) (i : Word w) : Memory w :=
  writeMemory (writeMemory m (p 9+i) (bucket p m i)) (p 10+i) (key p m i)

/-- The classifier visit's six input reads, local calculation ticks, and writes of the bucket
and key at the old port index. -/
def events (p : Fin 11 → Word w) (m : Memory w) (i : Word w) : List (Event w) :=
  let read (t : Fin 6) := Event.read (readAddress p m i t) (readValue p m i t)
  List.replicate 9 .tick ++ [read 0,.tick,.tick,.tick,read 1,.tick,.tick,read 2,
    .tick,.tick,read 3,.tick,.tick,read 4,.tick,.tick,read 5] ++
  List.replicate (classify.length+2) .tick ++ [.write (p 9+i) (bucket p m i),
    .tick,.tick,.write (p 10+i) (key p m i),.tick,.tick]

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact bundle keys from the native classifier

An old physical site ends in a tag and a residual lane. Successive word
quotients separate those digits without multiplying their radices in a word.
The old outgoing port is a further least-significant digit. The resulting
keys agree with the thick-fiber and motif numbering of the compressor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open BurstRAM Compression
open ShrinkRAM (div mod select)
open scoped Fin.CommRing

variable {w : ℕ}

/-- The binary radices are exact for digit decoding. The bucket offset
enters only sums and products, so its word encoding suffices. -/
structure Params (p : Fin 11 → Word w) (a c j g numBundles : ℕ) : Prop where
  degree : (p 0).val = 2^a
  residual : (p 1).val = 2^g
  tag : (p 2).val = 2^j
  mask : (p 3).val = 2^c
  offset : p 4 = (numBundles : Word w)

/-- The five shrinking values the classifier reads from its old source and
destination. The destination index is obtained by its first, actual-mate read. -/
structure ReadsPlacement (p : Fin 11 → Word w) (m : Memory w) (i : Word w)
    (src dst : Shrink.Row ℕ) : Prop where
  srcThick : readValue p m i 1 = (src.thick.toNat : Word w)
  dstThick : readValue p m i 2 = (dst.thick.toNat : Word w)
  owner : readValue p m i 3 = (src.owner : Word w)
  srcAssigned : readValue p m i 4 = (src.assigned : Word w)
  dstAssigned : readValue p m i 5 = (dst.assigned : Word w)

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPhaseRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling current-level formulas to native row planners

Expressions can read the level pointer, the five controller ports, and memory
at computed addresses. The compiler allocates disjoint output registers and
reuses a bounded scratch interval between formulas. Natural literals are
synthesized from their binary digits using word additions. Every read finishes
before the row writer installs its first field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe
open scoped Fin.CommRing

variable {w r g : ℕ}

/-- Number of external reads when evaluating an expression. Repeated occurrences
are counted separately, including repeated loads of the same header field. -/
def Expr.loads : Expr → ℕ
  | .lit _ | .publicWord _ | .state => 0
  | .load a => a.loads+1
  | .binary _ a b => a.loads+b.loads

/-- Evaluate the directory row in the current header and memory, yielding the tag, starting
cursor, exclusive stop and all parameter words in storage order. -/
def Phase.words (P : Phase g) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) :=
  (P.tag : Word w) :: P.initial.eval pub s m :: P.stop.eval pub s m ::
    List.ofFn (fun i ↦ (P.params i).eval pub s m)

end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionPowers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Repeating an exact compressor block

Theorem 7.1 of *VP and VNP differ over every field* repeats the same block
along every branch of its tensor expansion. For the energy estimate (7.4),
adding a fixed multiple of the squared position count to the energy makes
this quantity contract by a factor of four at each block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Procedure

variable {R : Type*} [CommSemiring R] {a k κ : ℕ} {μ : ℝ} (P : Procedure R a a k κ μ)

/-- Coefficient of the squared position count in the contracting quantity. -/
noncomputable def potentialWeight : ℝ := 4 * P.error / (1 - 4 / (κ : ℝ) ^ 2)

end Compression.Procedure

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_IteratedCompression
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Fixed coefficient of the initial position count in the shared-width bound. -/
noncomputable def widthAllowance : ℝ :=
  Real.sqrt (B.procedure B.exists_solution.choose B.exists_solution.choose_spec).potentialWeight

end BlockSchedule.Templates

open SpectralGeometry

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMPrivateLogRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Call simulation and log capacity

The list-backed machine produces the direct machine's exact report, unused
suffix, and all three counters even on rejecting inputs. Along every possible
prefix, including arbitrary read guesses, the log grows by at most one entry
per instruction. Hence the same fixed scan allowance applies on every path.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C D : Type*}

/-- All continuations of a dispatched instruction, before enforcing fuel,
probe caps, or correctness of the supplied read value. -/
def CallAction.continuesTo (action : CallAction w C) (c : C) : Prop :=
  match action with
  | .localStep next | .write _ _ next => c = next
  | .branch next => ∃ b, c = next b
  | .read _ next => ∃ v, c = next v
  | .finish _ | .reject => False

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkMotifOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem number_val (m : P.Motif) : (number P cd site m).val =
    (BundleLists.portIndex site (P.bundle m)).val * pieceCount d c + (cd (P.bundle m) ⟨m,rfl⟩).val := by
  change _ + _ * _ = _ * _ + _
  ac_rfl

end CompressorRecords.ShrinkMotifOrder

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordChoices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the outer compressor term choices

In the second shrinking scan of Appendix E, and in the corresponding port-block
scan, the term index consists of one integer per supply edge. The reader checks
each binary word against the payload cap and tests the quadratic energy of the
result. Its successful streams are in bijection with the outer indices of
Theorem 6.1. The readers compose in motif order and along branch-dependent
compression passes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open MotifGrid MotifBlocks MotifConversion MotifSelector

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

namespace ChoiceReader

open Compression

/-- At each compression pass, the complete next set of motifs can depend on
the earlier layout and widths. A pass reader consumes just its own prefix. -/
def passReaders {R : Type*} [CommSemiring R] {b n : ℕ} {a g : ℕ} {X : State a g} :
    StateExecution R b n X → Type
  | .done _ => Unit
  | .more p tail => ChoiceReader p.step.Choice × (∀ i, passReaders (tail i))

/-- The complete descriptor-phase reader on a branch-dependent sequence of
compression passes. Its output is the existing compressor's term sequence. -/
def execution {R : Type*} [CommSemiring R] {b n : ℕ} {a g : ℕ} {X : State a g}
    (P : StateExecution R b n X) : passReaders P → ChoiceReader P.Choices :=
  match P with
  | .done _ => fun _ => single () (fun _ => rfl)
  | .more _ tail => fun readers => readers.1.sigma fun i => execution (tail i) (readers.2 i)

end ChoiceReader
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem fiber_length {I V : Type} (p : I → V) {B : I → Type} (v : V)
    [Fintype {i // v = p i}] (order : Order {i // v = p i}) (c : ∀ i, ChoiceReader (B i))
    (a : Placed p B v) :
    ((fiber p v order c).encode a).length = ∑ i : {i // v = p i}, ((c i.val).encode (a i.val i.prop)).length :=
  order.reader_length (fun i => c i.val) (fun i => a i.val i.prop)

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationKernels
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary readers at the two compression kernels

The shrinking kernel reads a separate word for each locally absorbed edge
and traverses all six-party entries resident at the site. The degree refresh
tests its diagonal segments and evaluates a single entry. The fixed motif
evaluator produces the ordered list of parameter names even before scalar
specialization.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel CompressorRecords MotifGrid MotifBlocks MotifConversion MotifDemandPadding MotifSelector

section Motif

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
  {a b : D → J}
  {P : Supply J S}
  {p : D → ℚ}
  {q : S → ℚ}
  {H H' : ℝ}
  (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

variable {R : Type*} [CommRing R] {Label : Type} [Fintype Label] (κ : Label → R)

theorem listedEntryReader_length {u : ℕ} (idx : Option (Fin u → Label)) (names : Option (List Label))
    (hn : names = idx.map List.ofFn) (x : (entryWitness κ idx).Choice) :
    ((listedEntryReader κ idx names hn).encode x).length = 0 := by
  cases idx with
  | none => exact x.elim
  | some t => subst names; rfl

end Motif

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationHistoryBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size of the binary stream at a final vertex

Only locally summed fields contribute bits at an internal history node.
The other bits belong to the placement-fiber children. This gives the
same recursion as the occurrence count in Theorem 7.1, with the maximum
per-record or initial-validator bit length as its multiplier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open NetworkKernel CompressorRecords Compression
open scoped Classical

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A} {N Y : Network}

section Slots

variable {a b g n : ℕ} (X : State a g)

theorem statePayload_length (e : X.network.Edge) (p : X.network.Payload e) :
    ((statePayload X e).encode p).length = X.width ((e.1.1,e.2),e.1.2) := bitField_length _ _

end Slots

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationAssembly
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary readers for the repeated RAM compressor

The branch selectors read the admitted payload coordinates of each motif.
At the selected term, the layout reader consumes the absorbed fields and
checks the local map entries. These choices compose along the same
branch-dependent executions as the monomial witnesses of equation (12.2).
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open CompressorRecords Compression NetworkKernel
open scoped Classical

variable {R : Type*} [CommRing R] {L : Type} [Fintype L] {κ : L → R}

/-- Order all outgoing edges first by their source site's base and lane coordinates, then by
their slot number. The terminal history reader uses this order to read one payload per
edge. -/
def edgeOrder {a g : ℕ} (X : State a g) : Order X.network.Edge :=
  (siteOrder X).prod (Order.fin (2 ^ a))


open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)

end PairSimulation.LocalHistory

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

variable {a b l d K : ℕ} {μ : ℝ}

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (prefixReaders)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)

variable {k : Type*} [Field k] (S : BlockSchedule k)


section Concrete

open MotifGrid MotifBlocks MotifConversion MotifSelector ShrinkMotif Refresh DegreeRefresh

variable {S} (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)

theorem shrinkMotif_count {a g : ℕ} (X : State a (packingLaneBits a g)) :
    (shrinkMotifOrder X).length ≤ X.positions * (2 ^ a) := by
  have h := Fintype.card_le_of_injective (fun m : X.packingData.Motif => packingInputEdges X.Base a g m.val)
    ((packingInputEdges X.Base a g).injective.comp Subtype.val_injective)
  change Fintype.card X.packingData.Motif ≤ _
  simpa only [State.positions, Fintype.card_prod, Fintype.card_fin] using h

end Concrete
end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLevelCounts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sizes of the actual arrays scanned at a selected compressor level

Shrinking indexes motifs by old arcs and refresh indexes motifs by port blocks.
The bounds here follow the chosen term through its original state pass. They
control the base, site, arc, motif and resulting slot scans uniformly along
the execution, as well as the largest input field of every intermediate level.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open Compression PairSimulation.LocalHistory
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (shrinkMotif_count)
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

namespace PassOrigin

variable {a g b n : ℕ} {X : State a g} {p : StatePass R X b n}

theorem next_positions_le (o : PassOrigin B f hf p) (c : p.step.Choice) :
    (p.next c).positions ≤ X.positions := by
  cases o with
  | shrink i h X =>
    exact (Nat.le_mul_of_pos_left _ ((two_lt_packingFactor _).trans' (by decide))).trans_eq
      (B.shrinkPassAt_positions f hf i h X c).symm
  | refresh X =>
    exact (Refresh.dyadicRefreshNext_positions X S.graph (Nat.two_pow_pos _) _ B.refresh _ _ c).le

end PassOrigin

namespace SelectedLevel

variable (v : SelectedLevel B f hf)

/-- Number of input incidence slots, counting each incident port at every input position. -/
def oldSlots : ℕ := v.input.positions * 2^v.inputExponent

/-- Number of positions in the successor state produced by the selected term. -/
def outputSites : ℕ := (v.pass.next v.term).positions

/-- Number of successor incidence slots, obtained by multiplying output positions by output
degree. -/
def outputSlots : ℕ := v.outputSites * 2^v.outputExponent

theorem oldDegree_le : 2^v.inputExponent ≤ slotDegree S := by
  obtain ⟨a,g,b,n,X,p,o,c,sel⟩ := v
  cases o with
  | shrink i _ _ => exact (Finset.le_sup (f := fun j : Fin (S.steps+1) ↦ 2 ^ S.degreeExponent j)
      (Finset.mem_univ i.castSucc)).trans (le_max_right _ _)
  | refresh _ => exact le_max_left _ _

theorem outputDegree_le : 2^v.outputExponent ≤ slotDegree S := by
  obtain ⟨a,g,b,n,X,p,o,c,sel⟩ := v
  cases o with
  | shrink i _ _ => exact (Finset.le_sup (f := fun j : Fin (S.steps+1) ↦ 2 ^ S.degreeExponent j)
      (Finset.mem_univ i.succ)).trans (le_max_right _ _)
  | refresh _ => exact (Finset.le_sup (f := fun j : Fin (S.steps+1) ↦ 2 ^ S.degreeExponent j)
      (Finset.mem_univ 0)).trans (le_max_right _ _)

end SelectedLevel

end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDescriptorScalars
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing the six level scalars for the online compressor

A header describes the current graph and the fixed pass that will consume it.
The initial burst reads the generated cursor parameter frame. Each subsequent
burst reads the preceding level header. Its vertex count grows by the tag radix
for a shrink and by the old degree for a refresh. Its lane count is the preceding
residual radix. The destination address is the worker's first public operand.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DescriptorSpace.Scalars

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe Compression
open scoped Fin.CommRing

variable {a b c w : ℕ}

/-- Multiplier for the input base-vertex count when publishing the successor header. Shrinking
uses the tag radix and refresh uses the old degree. -/
def Pass.baseFactor : Pass a b → ℕ
  | .shrink _ _ => 2 ^ packingTagBits (2^a)
  | .refresh _ _ _ => 2^a
  | .terminal _ => 1

/-- All six scalar values for this pass and input size fit in words of width `w`. -/
def Fits (p : Pass a b) (vertices laneBits w : ℕ) : Prop :=
  ∀ j, values p vertices laneBits j < 2^w

/-- Scalar fields occupy the first six words of the persistent level header. -/
def fieldIndex (L : Layout) (six : 6 ≤ L.shape.scalarFields) (i : Fin 6) : Fin L.shape.scalarFields :=
  i.castLE six

end CompressorRecords.DescriptorSpace.Scalars

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- Read the next level's slot degree from scalar four of the current level. -/
def nextDegree (step : ℕ) := scalar step 4
/-- Read the refresh expander's degree from scalar five of the selected level. -/
def expanderDegree (step : ℕ) := scalar step 5

/-- Runtime metadata identifying the first level in this block. -/
structure Entry (L : DescriptorSpace.Layout) (first : ℕ) (pub : Fin 5 → Word w)
    (state : Word w) (m : Memory w) : Prop where
  pointer : state = ((levelStart L) first : Word w)
  pitch : m (pub 1-1).val = ((levelWords L) : Word w)

variable {L : DescriptorSpace.Layout} {first : ℕ} {pub : Fin 5 → Word w} {state : Word w}
    {m : Memory w}

theorem eval_stride (e : Entry L first pub state m) : stride.eval pub state m = ((levelWords L)
    : Word w) :=
  e.pitch

theorem eval_atLevel (e : Entry L first pub state m) (step : ℕ) :
    (atLevel step).eval pub state m = ((levelStart L) (first+step) : Word w) := by
  change state + (step : Word w) * stride.eval pub state m = _
  rw [eval_stride e,e.pointer]
  simp [levelStart, Nat.add_mul, add_assoc]

theorem eval_address (e : Entry L first pub state m) (step offset : ℕ) :
    (address step offset).eval pub state m = ((levelStart L) (first+step)+offset : ℕ) := by
  change (atLevel step).eval pub state m + (offset : Word w) = _
  rw [eval_atLevel e]; simp

theorem eval_scalar (e : Entry L first pub state m) (step offset : ℕ)
    (room : (levelStart L) (first + step) + offset < 2 ^ w) :
    (scalar step offset).eval pub state m = m ((levelStart L) (first+step)+offset) := by
  change m ((address step offset).eval pub state m).val = _
  rw [eval_address e, Fin.val_natCast, Nat.mod_eq_of_lt room]

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

/-- The first five persistent scalars describe the actual selected step, including
its residual lanes and next degree. The sixth scalar is the fixed expander degree
for a refresh. -/
structure Published (L : DescriptorSpace.Layout) (i : ℕ) (v : SelectedLevel B f hf) (dH : ℕ)
    (m : Memory w) : Prop where
  room : (levelStart L) i + 5 < 2^w
  vertices : m ((levelStart L) i+0) = (Fintype.card v.input.Base : Word w)
  degree : m ((levelStart L) i+1) = ((2^v.inputExponent : ℕ) : Word w)
  lanes : m ((levelStart L) i+2) = ((2^v.inputLanes : ℕ) : Word w)
  residual : m ((levelStart L) i+3) = ((2^v.outputLanes : ℕ) : Word w)
  nextDegree : m ((levelStart L) i+4) = ((2^v.outputExponent : ℕ) : Word w)
  expander : m ((levelStart L) i+5) = (dH : Word w)

end CompressorRecords.LevelFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

theorem stored_field {m : Memory w} {base : Word w} {xs : List (Word w)}
    (h : Greedy.Stores m base xs) (i : Fin xs.length) : m (base+(i.val : Word w)).val = xs[i.val] := by
  induction xs generalizing base with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero => simpa using h.1
    | succ i =>
      simpa only [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1 : Word w) (i.val : Word w),
        List.getElem_cons_succ] using ih h.2 i

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveHeaderBits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native reads of the distributed live header

One processor location stores its four local header bits in the low end of
one external word. A microcall addresses a single site, extracts a statically
chosen field, and stores one bit in a separate scratch array. The cursor and
the array base are words, independently of the distributed index length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveHeader

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

theorem testBit_wordBits (x : Word w) (i : Fin w) :
    x.val.testBit i.val = RAMSerialization.wordBits w x i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide (x.val / 2 ^ i.val % 2 = 1) = (finFunctionFinEquiv.symm x i == 1)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Fin.ext_iff, finFunctionFinEquiv_symm_apply_val]
  rfl

end LiveHeader

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBlockPlanner
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling a finite block of native scans

Each phase contains its worker and exactly the expressions for that worker's
public bank. The phase's position in the program determines the tag written
by its planner. The initial sequence and one complete block determine the
instruction table. The number of repeated blocks enters through the runtime
row count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockPlanner

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe PrimedStackRAM Schedule
open scoped Fin.CommRing

namespace Script

variable (A : Script)

theorem block_visit (j : Fin A.block.length) : A.visit (j.natAdd A.initial.length) =
    A.block[j.val] :=
  Fin.addCases_right ..

end Script

end CompressorRecords.BlockPlanner

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological source kernels in external memory

The native descriptor recipe consists of heterogeneous kernels, with
each segment starting from the data memory produced by the preceding one.
Packets retain the source ordinal, actual input memory and report list
when the online dispatcher inserts its control calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords
open BurstRAM

namespace SourceWalk

/-- A source stage together with its entry memory and sequence of native reports. -/
structure Packet (J : Type*) (w : ℕ) where
  /-- Source stage executed to produce this packet. -/
  stage : J
  /-- Memory supplied to the source stage before its first call. -/
  input : Memory w
  /-- Reports returned by the stage in execution order. -/
  reports : List (Report w)

/-- Memory obtained by replaying the packet's reports on its entry memory. -/
def Packet.output {w : ℕ} {J : Type*} (p : Packet J w) := after p.input (eventLog p.reports)

/-- Each packet runs its named stage on the preceding packet's output, beginning with the
supplied memory. -/
def Chronological {w : ℕ} {J : Type*} (source : J → Memory w → List (Report w) → Prop) :
    Memory w → List (Packet J w) → Prop
  | _, [] => True
  | m, p::ps => p.input = m ∧ source p.stage p.input p.reports ∧ Chronological source p.output ps

end SourceWalk
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological publication of selected compressor level headers

The input header of each substep begins in terminal format. The first visit
relabels it in place using the selected pass. The second visit computes the
output state's terminal scalars. The third visits the new header and writes
its incidence and table pointers using the initial level's capacities.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockHeaderRun

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe DescriptorSpace LevelFields
open scoped Fin.CommRing

variable {w a b : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
  {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

variable (v : SelectedLevel B f hf)

/-- The three chronological reports for a selected substep, each computed from the preceding
visit's output memory. -/
def reports (L : Layout) (i j : ℕ) (m : Memory w) : List (Report w) :=
  [scalarReport (inputRow v) (header w L i) (header w L i) m,
   scalarReport (outputRow v) (header w L i) (header w L j) (inputMemory v L i m),
   headReport L j (outputMemory v L i j m)]

end CompressorRecords.BlockHeaderRun

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFormulaFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses accessed by a compiled formula row

A load first evaluates its address in entry memory. The compiler's scratch
register then contains exactly that address when the read executes. After
the destination and field expressions finish, the row writer stores one
word at each consecutive machine address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.formulas)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.scratch)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.slot)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.emit)
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (storeLog)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (FormulaRow.carrier)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (FormulaRow.paramIndex)

variable {w r k g : ℕ}

/-- Every external address read while evaluating an expression belongs to
the specified region, including reads needed to compute another address. -/
def Expr.ReadsFrom (data : ℕ → Prop) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) : Expr → Prop
  | .lit _ | .publicWord _ | .state => True
  | .load e => e.ReadsFrom data pub s m ∧ data (e.eval pub s m).val
  | .binary _ a b => a.ReadsFrom data pub s m ∧ b.ReadsFrom data pub s m

end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshStageFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Guarded deterministic compressor scans

The source call at ordinal `j` emits a concrete list of events and returns
`j+1`. Bounds on the read and write addresses of those events preserve the
scheduler's frame and control words throughout the scan. The resulting
trace can be replayed after the scheduler changes its own cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.StageFrame

open BurstRAM Schedule SourceTransport
open scoped Fin.CommRing

variable {w d : ℕ} {Q : Type*}

/-- The exact returned cursor in each source report, including the terminal ordinal. -/
inductive Scanned : ℕ → ℕ → List (Report w) → Prop where
  | done (N : ℕ) : Scanned N N []
  | next {j N : ℕ} {r : Report w} {rs : List (Report w)} (live : j < N)
      (cursor : r.result = some ((j+1 : ℕ) : Word w)) (tail : Scanned (j+1) N rs) :
      Scanned j N (r :: rs)

end CompressorRecords.StageFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Materializing the selected roles of each old shrinking arc

The scan cursor uses the old physical outgoing-port order. The output record address
uses the old arc's absolute ID in the surviving-slot directory, which moves the tag
and port ahead of the mask and keeps the residual lane least significant. Read both
thickness bits, follow the thin C endpoint for A and B, and read the opposite
endpoint's chosen owner for D. All arcs have a CD indicator, including thick–thick
arcs that occupy unused addresses of the genuine slot range.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open ShrinkRAM (div mod select)
open scoped Fin.CommRing

variable {w : ℕ}

/-- Address of an old arc's four-word demand record, obtained by permuting the scan index into
absolute arc order and adding the output table base. -/
def address (p : Fin 11 → Word w) (i : Word w) : Word w :=
  let f := BundleRAM.decode p i
  let hi := (((f.base*p 2+f.tag)*p 0+f.slot)*p 3+f.mask)*p 0+f.label
  let lane := mod (BundleRAM.sourceSite p i) (p 1)
  p 10 + 4*(hi*p 1+lane)

/-- Order the physical source and target according to the source's thickness bit, putting the C
endpoint first on a CD arc. -/
def endpoints (p : Fin 11 → Word w) (m : Memory w) (i : Word w) : Word w × Word w :=
  let src := BundleRAM.sourceSite p i
  let dst := BundleRAM.targetSite p m i
  let thick := m (p 6+src).val
  let delta := thick*(dst-src)
  (src+delta,dst-delta)

/-- Read the placement data at the two endpoints to compute A, B and D, and use their thickness
bits to compute the CD flag. -/
def roles (p : Fin 11 → Word w) (m : Memory w) (i : Word w) : Roles (Word w) :=
  let s := BundleRAM.sourceSite p i
  let t := BundleRAM.targetSite p m i
  let z := endpoints p m i
  ⟨div (m (p 8+z.1).val) (p 0),m (p 9+z.1).val,m (p 7+z.2).val,1-m (p 6+s).val * m (p 6+t).val⟩

/-- Trace of one demand visit, reading the old target, endpoint thicknesses and selected
placement data before writing the four demand fields. -/
def events (p : Fin 11 → Word w) (m : Memory w) (i : Word w) : List (Event w) :=
  let s := BundleRAM.sourceSite p i
  let t := BundleRAM.targetSite p m i
  let z := endpoints p m i
  let v := roles p m i
  let a := address p i
  List.replicate 10 .tick ++ [.read (p 5+i) (m (p 5+i).val),.tick,.tick,.tick,
    .read (p 6+s) (m (p 6+s).val),.tick,.read (p 6+t) (m (p 6+t).val)] ++
    List.replicate 6 .tick ++ [.read (p 8+z.1) (m (p 8+z.1).val),.tick,.tick,.tick,
    .read (p 9+z.1) v.B,.tick,.tick,.read (p 7+z.2) v.D] ++ List.replicate 25 .tick ++
    [.write a v.A,.tick,.write (a+1) v.B,.tick,.write (a+1+1) v.D,.tick,
     .write (a+1+1+1) v.cd,.tick]

/-- Write the computed A, B, D and CD words to the four consecutive cells of the old arc's
demand record. -/
def store (p : Fin 11 → Word w) (m : Memory w) (i : Word w) : Memory w :=
  let a := address p i
  let v := roles p m i
  writeMemory (writeMemory (writeMemory (writeMemory m a v.A) (a+1) v.B)
    (a+1+1) v.D) (a+1+1+1) v.cd

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Full scan of selected A, B, D and CD records

The scan follows each old outgoing slot. The first probe finds its opposite site,
and later probes follow its selected C and D positions. Old directory cells remain
readable throughout. Each row is written at its own permuted absolute arc ID.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

/-- Address and value of one output component. -/
def fieldAddr (p : Fin 11 → Word w) (i : Word w) (t : Fin 4) : ℕ :=
  let a := address p i
  ![a.val,(a+1).val,(a+1+1).val,(a+1+1+1).val] t

/-- The address of each of the six reads needed for one demand record, including the three
placement reads at its ordered endpoints. -/
def inputAddr (p : Fin 11 → Word w) (m : Memory w) (i : Word w) (c : Fin 6) : ℕ :=
  let src := BundleRAM.sourceSite p i
  let dst := BundleRAM.targetSite p m i
  let ends := endpoints p m i
  ![(p 5+i).val,(p 6+src).val,(p 6+dst).val,(p 8+ends.1).val,(p 9+ends.1).val,(p 7+ends.2).val] c

/-- The output family can occupy any disjoint region of the external workspace. -/
structure Regions (p : Fin 11 → Word w) (old : Memory w) (N : ℕ) : Prop where
  fits : N ≤ 2^w
  unique : ∀ (i j : Word w) (t u : Fin 4), i.val<N → j.val<N →
    (fieldAddr p i t = fieldAddr p j u ↔ i=j ∧ t=u)
  input : ∀ (i j : Word w) (c : Fin 6) (t : Fin 4), i.val<N → j.val<N →
    inputAddr p old i c ≠ fieldAddr p j t

/-- The finished prefix contains precisely the rows for the visited source arcs. -/
structure Written (p : Fin 11 → Word w) (old m : Memory w) (k : ℕ) : Prop where
  row : ∀ (i : Word w) (t : Fin 4), i.val<k → m (fieldAddr p i t) = (roles p old i).field t
  frame : ∀ x : ℕ, (∀ (i : Word w) (t : Fin 4), i.val<k → x ≠ fieldAddr p i t) → m x = old x

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordTermScores
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two layout counters on the stored motif terms

The dense term row has its repetition count at offset one and its vector of payload
coordinates starting at offset two. One pass visits all motif rows for a fixed role
and layout. Its native worker computes the supply width, including the selector bits.
Eight such passes are preceded by a two-cell clear and followed by one comparison
that writes the common layout into its level's cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermScores

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Encode a natural term-score parameter as a machine word. -/
abbrev word (n : ℕ) : Word w := Fin.ofNat _ n

/-- The dense term layout, score-counter base, selector width, and destination for the common
layout choice. -/
structure Tables (w : ℕ) where
  /-- First address of the fixed-stride term rows. -/
  termBase : Word w
  /-- Distance in words between successive motif term rows. -/
  termStride : Word w
  /-- Address of the first of two adjacent layout score counters. -/
  scoreBase : Word w
  /-- Selector width charged once for each repetition in the term record. -/
  selectorBits : Word w
  /-- Address where the final comparison publishes the chosen layout. -/
  levelCell : Word w

/-- Parameters for one scoring pass over a fixed payload coordinate and layout side. -/
structure Axis (w : ℕ) where
  /-- Payload coordinate whose width contributes to this scoring pass. -/
  coordinate : Word w
  /-- Layout side whose counter the pass updates. -/
  side : Bool
  /-- Weight multiplying the squared supply width in this pass. -/
  weight : Word w

/-- Assemble the seven public operands for the term-score worker from the term layout and
selected scoring axis. -/
def params (L : Tables w) (A : Axis w) : Fin 7 → Word w :=
  ![L.termBase, L.termStride, L.scoreBase, L.selectorBits, A.coordinate, word A.side.toNat, A.weight]

/-- First word of motif term row `i` at the configured stride. -/
def rowBase (L : Tables w) (i : Word w) := L.termBase + i * L.termStride

end CompressorRecords.TermScores

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing the degree-refresh bundle directory

The degree refresh in Appendix E enumerates bundles by base arc and residual lane.
The base slot table contains the destination arc and the old binary displacement.
One native call unpacks these words, translates the lane, and writes the destination
bundle number, the port shift and the initial concatenation offset.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {V : Type} {a g n bits : ℕ}

namespace BundleDirectory

variable (X : LiftedSlots V (2^a) (BitWord a × BitWord g)) (base : V × Fin (2^a) ≃ Fin n)
  (p : Fin 8 → Word bits)

/-- Write the translated bundle number and port shift, and initialize_ the bundle's running
width total to zero. -/
def update (m : Memory bits) (i : Word bits) : Memory bits :=
  writeMemory (writeMemory (writeMemory m (p 2 + i) (targetWord p m i))
    (p 3 + i) (portShift p m i)) (p 4 + i) 0

/-- The 27-event directory visit reads the old mate and shift and writes the target, port
shift, and zero total. -/
def events (m : Memory bits) (i : Word bits) : List (Event bits) :=
  let e := sourceArc p i
  [.tick, .tick, .tick, .tick, .tick, .tick, .read (p 1 + e) (cell p m 1 e),
   .tick, .tick, .read (p 5 + e) (cell p m 5 e), .tick, .tick, .tick, .tick, .tick,
   .tick, .tick, .write (p 2 + i) (targetWord p m i),
   .tick, .tick, .write (p 3 + i) (portShift p m i),
   .tick, .tick, .tick, .write (p 4 + i) 0, .tick, .tick]

end BundleDirectory
end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshNewSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native writes of the refreshed endpoint and width tables

Each visit takes a bundle (new site) number as its persistent cursor. The bundle
order is old base vertex, port, residual lane. At a fixed local slot, one call
writes the translated incoming identifier, the inverse link and the actual
width. The expander's two fixed columns are indexed by port and expander slot.
The selected supply widths are indexed by the full site and expander slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.NewSlots

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open Compression Compression.Refresh Compression.DegreeRefresh

variable {bits : ℕ}

def ticks (n : ℕ) : List (Event bits) := List.replicate n .tick

end CompressorRecords.PortRefresh.NewSlots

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

/-- Addresses of the five read-only tables used to write all refreshed arcs. -/
structure Tables (bits : ℕ) where
  /-- Base address of the table mapping each external bundle to its destination. -/
  target : W bits
  /-- Base address of the total width of each external bundle. -/
  total : W bits
  /-- Base address of the expander destination-port table, indexed by source port and local
  expander slot. -/
  targetPort : W bits
  /-- Base address of the corresponding reverse expander slot numbers at the destination ports. -/
  reverseSlot : W bits
  /-- Base address of the internal widths selected for each site and expander slot. -/
  supply : W bits

end CompressorRecords.PortRefresh.AllSlots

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

/-- A complete worker scan starts at cursor zero and fills its output cells
in address order. The frame covers arbitrary external addresses. -/
structure FilledRun (P : Program w C) (fuel probes ticks count : ℕ)
    (base : Word w) (value : ℕ → Word w) (initial : Memory w) (rs : List (Report w)) : Prop where
  executed : runSegment P fuel (some 0) initial (List.replicate count []) = some rs
  cursor : endState (some 0) rs = some (Fin.ofNat _ count)
  filled : ∀ i < count, after initial (eventLog rs) (base.val+i) = value i
  frame : ∀ a, a < base.val ∨ base.val+count ≤ a → after initial (eventLog rs) a = initial a
  length : rs.length = count
  calls : ∀ r ∈ rs, r.probes = probes ∧ r.events.length = ticks
  cost : RAMBuckets.cost Report.probes rs = (1+probes)*count

end CompressorRecords.SlotOwners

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

variable {w : ℕ}

open SliceRAM.IndexedPair

open SliceRAM

/-- Address bounds and separation of the slice workspace from both input width arrays. -/
structure Workspace (oldBase newBase B : Word w) (m n : ℕ) : Prop where
  fits : stop B.val m n < 2^w
  oldFit : oldBase.val + m ≤ 2^w
  newFit : newBase.val + n ≤ 2^w
  oldApart : oldBase.val + m ≤ B.val ∨ stop B.val m n ≤ oldBase.val
  newApart : newBase.val + n ≤ B.val ∨ stop B.val m n ≤ newBase.val

end CompressorRecords.SliceSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {a g : ℕ}
  (X : State a (packingLaneBits a g))
  (p₀ : Fin 14 → Word w)
  (term : Word w)
  (pub : Fin 5 → Word w)
  (state : Word w)
  (m : Memory w)

local notation "ev" => Expr.eval pub state m

theorem ev_add (u v : Expr) : ev (u.add v) = ev u + ev v := rfl
theorem ev_mul (u v : Expr) : ev (u.mul v) = ev u * ev v := rfl
theorem ev_lit (u : ℕ) : ev (.lit u) = (u : Word w) := rfl

end Values
end CompressorRecords.SelectedPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationPrivateFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {M : Machine w p r k}
  {pc : Fin 7 → Fin p}
  {reg : Fin 5 ↪ Fin r}
  {done : Fin p}

/-- The abstract reader serializes the bits in exactly the native store order. -/
theorem bitField_encode {n : ℕ} (f : Fin n → Bool) :
    (LocalHistory.bitField n).encode f = List.ofFn f := by
  let x := (RAMSerialization.wordBits n).symm f
  change List.ofFn (RAMSerialization.wordBits n (Fin.ofNat _ x.val)) = _
  rw [show Fin.ofNat (2^n) x.val = x from Fin.ext (Nat.mod_eq_of_lt x.isLt)]
  exact congrArg List.ofFn ((RAMSerialization.wordBits n).apply_symm_apply f)

end PairSimulation.PrivateFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeArguments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem fiber_encode {I V : Type} {B : I → Type} (p : I → V) (v : V)
    (o : Order {i // v = p i}) (r : ∀ i, ChoiceReader (B i)) (h : NetworkKernel.Placed p B v) :
    ((fiber p v o r).encode h) =
      (List.ofFn fun j ↦ (r (o.entries j).val).encode
        (h (o.entries j).val (o.entries j).prop)).flatten := by
  unfold fiber Order.reader ChoiceReader.reindex
  dsimp only
  rw [ChoiceReader.vector_encode]
  rfl

/-- Slot offset uses widths only and has no dependence on the guessed values. -/
noncomputable def offset (dir : Bool) (j : Fin (2 ^ a)) : ℕ :=
  (if dir then ∑ t, X.halfWidth u false t else 0) +
    ((List.ofFn (X.halfWidth u dir)).take j.val).sum

/-- Start of a numbered half-wire field within a node's private interval. Incoming fields
follow the entire outgoing block, and earlier fields contribute their widths. -/
noncomputable def Arena.fieldAddress (A : Arena) (node : ℕ) (dir : Bool) (j : Fin (2 ^ a)) : ℕ :=
  A.base node + offset X u dir j

end PairSimulation.NodeArguments

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadata
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing the DFS descriptor and prefix of a compressor substep

The planner emits three one-call rows. The first worker copies twelve
computed operands into the input graph header. The other two workers set
the next graph's DFS layer base and producing role. The native writer
reads its public operand bank before its first external store.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockMetadata

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe RowRecipe DescriptorSpace BlockPlanner LevelFields
open scoped Fin.CommRing

variable {w : ℕ}

open SourceTransport
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (storeLog)

/-- Evaluate a phase's public parameters before executing its worker. -/
def bank (visit : Visit) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) : Fin visit.worker.params → Word w :=
  fun j ↦ (visit.params j).eval pub s m

/-- The planner's five placement expressions evaluate to the recorded site count, column bases
and row capacity. -/
def Placement.reads (data : Placement) (v : Fields) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) : Prop :=
  v.newSites.eval pub s m = (data.newSites : Word w) ∧ v.owner.eval pub s m = (data.owner : Word w) ∧
    v.count.eval pub s m = (data.count : Word w) ∧ v.row.eval pub s m = (data.row : Word w) ∧
      v.cap.eval pub s m = (data.cap : Word w)

/-- Agreement with the DFS row stride, private arena, actual incidence pointers,
and the five placement operands. This statement allows arbitrarily different
old and new site counts. -/
theorem field_values {L : Layout} {step : ℕ} {pub : Fin 5 → Word w} {s : Word w} {m : Memory w}
    (recordLimit slotDegree : ℕ) (v : Fields) (x : Placement)
    {n dg oldSites actualIn width : ℕ} (firstHead : BlockHeaderPlan.firstHeader.eval pub s m = (levelStart L 0 : Word w))
    (firstRoom : levelStart L 0+29 < 2^w) (nCell : m (levelStart L 0+29) = (n : Word w))
    (deg : (degree step).eval pub s m = (dg : Word w)) (sitesEq : (sites step).eval pub s m = (oldSites : Word w))
    (inPtr : (incidence L.shape step 4).eval pub s m = (actualIn : Word w))
    (widthPtr : (incidence L.shape step 5).eval pub s m = (width : Word w))
    (placement : x.reads v pub s m) (j : Fin 12) :
    (fieldExprs L.shape step recordLimit slotDegree v j).eval pub s m =
      (payload recordLimit slotDegree dg n actualIn width oldSites x j : Word w) := by
  have len : lengthWord.eval pub s m = (n : Word w) := by
    change m (BlockHeaderPlan.firstHeader.eval pub s m + (29 : Word w)).val = _
    rw [firstHead, ← show ((levelStart L 0+29 : ℕ) : Word w) = (levelStart L 0 : Word w)+29 by simp,
      Fin.val_natCast, Nat.mod_eq_of_lt firstRoom, nCell]
  obtain ⟨newSites,owner,count,row,cap⟩ := placement
  fin_cases j
  · rfl
  · exact deg
  · exact len
  · change ((2*slotDegree : ℕ) : Word w)*lengthWord.eval pub s m+1 = ((2*slotDegree*n+1 : ℕ) : Word w)
    simp only [len,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  · exact inPtr
  · exact widthPtr
  · exact sitesEq
  · exact newSites
  · exact owner
  · exact count
  · exact row
  · exact cap

/-- The one-store worker's report, writing the given value at its destination and returning
cursor one. -/
def storeReport (dest val : Word w) : Report w :=
  ⟨[.tick,.tick,.tick,.write dest val,.tick,.tick],some (0+1)⟩

open PairSimulation.TraversalRoles PairSimulation.TraversalRows

end CompressorRecords.BlockMetadata

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshDemandScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
/-- Eight public words that specify a tie's ports, the block dimensions, the selected width
column, and the dense demand destination. -/
abbrev Params (w : ℕ) := Fin 8 → W w

/-- Address of the selected segment width for the block and ordered tie being scanned. -/
def inputAddr (p : Params w) (i : W w) : W w :=
  let v := BinaryOp.div.eval i (p 0)
  let l := BinaryOp.mod.eval i (p 0)
  p 6 + (((v * p 1 + p 2) * p 0 + l) * p 1 + p 3)

/-- Address of one demand entry, indexed first by block ordinal and then by tie ordinal. -/
def outputAddr (p : Params w) (i : W w) : W w := p 7 + (i * p 4 + p 5)

/-- The 25 events that read a selected width and write it into the block's dense demand vector. -/
def events (p : Params w) (m : Memory w) (i : W w) : List (Event w) :=
  let v := m (inputAddr p i).val
  List.replicate 15 .tick ++ [.read (inputAddr p i) v] ++ List.replicate 6 .tick ++
    [.write (outputAddr p i) v, .tick, .tick]

variable (p : Fin t → Params w) (ref : Memory w)

section Graph

variable {a g : ℕ} (X : State a (a+g)) (ties : Fin t ≃ Tie (2^a))
  (q : Fin 8 → W w) (out : W w)

local notation "B" => (Fintype.card X.Base * 2^g)
local notation "S" => (Fintype.card X.Base * 2^a * 2^g * 2^a)

/-- The source columns are disjoint from the dense output interval. -/
def Apart : Prop :=
  ∀ c : Fin 8, c = 1 ∨ c = 7 → ∀ i : W w, i.val < S →
    (q c+i).val < out.val ∨ out.val+B*t ≤ (q c+i).val

end Graph

end CompressorRecords.PortRefresh.DemandScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshPrepare
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {a g bits t : ℕ}
  (X : State a (a+g))
  (q : Fin 8 → BurstRAM.Word bits)
  (out : BurstRAM.Word bits)
  (ties : Fin t ≃ Tie (2^a))

local notation "V" => Fintype.card X.Base
local notation "B" => V * 2^g
local notation "N" => V * 2^a * 2^g
local notation "S" => N * 2^a

/-- A demand row lies outside the seven segment arrays so all segment descriptors remain
available for the local kernel, even after copying the dense internal demand vector. -/
def demandApart : Prop := ∀ c : Fin 8, c ≠ 0 → ∀ i : BurstRAM.Word bits, i.val < S →
  (q c + i).val < out.val ∨ out.val+B*t ≤ (q c+i).val

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshSupplyScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the chosen supply widths of every refresh block

A term record stores its grid row, repetition count, and integer payload widths in
port/expander-slot order. The internal arcs in the degree refresh have additional selector
fields, one per repetition. This pass reads the chosen term at the source's block and
writes the total width to the supply column in the site order used by the slot emitter.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.SupplyScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open Compression Compression.Refresh Compression.DegreeRefresh NewSlots
open scoped Fin.CommRing

variable {bits : ℕ}

variable (p : Fin 7 → BurstRAM.Word bits)

/-- Recover the promoted site from a supply cursor by dividing out the expander slot. -/
def site (i : BurstRAM.Word bits) := BinaryOp.div.eval i (p 2)
/-- Recover the packed old vertex and promoted port by dividing out the residual lane. -/
def vertexPort (i : BurstRAM.Word bits) := BinaryOp.div.eval (site p i) (p 1)
/-- Compute the selected term's block ordinal from the old vertex and residual lane, discarding
the promoted port. -/
def block (i : BurstRAM.Word bits) :=
  BinaryOp.div.eval (vertexPort p i) (p 0) * p 1 + BinaryOp.mod.eval (site p i) (p 1)
/-- Index the selected payload coordinate by promoted port and local expander slot. -/
def coordinate (i : BurstRAM.Word bits) :=
  BinaryOp.mod.eval (vertexPort p i) (p 0) * p 2 + BinaryOp.mod.eval i (p 2)
/-- First word of the fixed-stride term record for the cursor's block. -/
def header (i : BurstRAM.Word bits) := p 3 + block p i * p 4
/-- Address of the selected port-and-slot payload width after the term record's two header
words. -/
def payload (i : BurstRAM.Word bits) := header p i + (coordinate p i + 2)
/-- Compute the internal width as the stored payload width plus the repetition count times the
selector width. -/
def value (m : Memory bits) (i : BurstRAM.Word bits) :=
  m (payload p i).val + m (header p i+1).val * p 5

/-- The 33-event visit reads the repetition count and payload width and publishes the resulting
internal width. -/
def events (m : Memory bits) (i : BurstRAM.Word bits) : List (Event bits) :=
  [.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,
   .tick,.tick,.tick,.tick,.read (header p i+1) (m (header p i+1).val),.tick,.tick,.tick,
   .tick,.tick,.tick,.tick,.read (payload p i) (m (payload p i).val),.tick,.tick,.tick,
   .write (p 6+i) (value p m i),.tick,.tick]

/-- The term fields used by the pass lie outside the output column. -/
def Apart (n : ℕ) : Prop :=
  ∀ i j : BurstRAM.Word bits, i.val < n → j.val < n →
    (header p i+1).val ≠ (p 6+j).val ∧ (payload p i).val ≠ (p 6+j).val

/-- The address is outside every supply destination whose cursor is less than the specified
count. -/
def Outside (n addr : ℕ) : Prop :=
  ∀ j : BurstRAM.Word bits, j.val < n → addr ≠ (p 6+j).val

/-- Materialized width rows and the memory frame through the given cursor. -/
structure Prefix (initial m : Memory bits) (k : ℕ) : Prop where
  rows : ∀ i : BurstRAM.Word bits, i.val < k → m (p 6+i).val = value p initial i
  frame : ∀ addr, Outside p k addr → m addr = initial addr

end CompressorRecords.PortRefresh.SupplyScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAdmitted
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

local notation "B" => Fintype.card X.Base * 2^g
local notation "demand" => blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X)

variable (wide : 2+2^a*dH ≤ stride) (sep : demandBase.val + Fintype.card X.Base * 2^g * t ≤ termBase.val)
  (room : termBase.val + Fintype.card X.Base * 2^g * stride < 2^bits)

/-- The admissible mathematical term families, reindexed in the native scan order. -/
noncomputable def blockChoicesEquiv : DyadicRefreshChoice X E hdH conn F ≃
    TermRecordScan.Choices F (fun i : Fin B => demand ((DemandScan.blocks X).symm i)) :=
  Equiv.piCongrLeft' (fun s => ↥(outerIndices F (demand s))) (DemandScan.blocks X)

/-- Four public address operands of the native term worker. -/
def termAddresses (t : ℕ) : Fin 4 → BurstRAM.Word bits := ![demandBase.val, t, termBase.val, stride]

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshExpanderROM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initializing the fixed expander incidence table

The fixed expander supplies one finite schedule row per outgoing port and
local slot. Each row carries the port and local slot of its reverse edge as
public words. A native call writes the two columns read by the degree-refresh
slot writer. These public values depend only on the expander.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.ExpanderROM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM NewSlots SpectralGeometry

variable {w D dH : ℕ}

/-- The 11 events that publish an expander edge's destination port and reverse slot at its
fixed ordinal. -/
def events (p : Fin 5 → W w) : List (Event w) :=
  [.tick,.tick,.tick,.tick,.write (p 3+p 0) (p 1),.tick,.tick,.tick,.write (p 4+p 0) (p 2),.tick,.tick]

variable (E : RegularArcGraph (Fin D) dH) (I : AllSlots.Tables w)

/-- Both output regions fit, and their intervals are disjoint. -/
structure Regions (I : AllSlots.Tables w) (n : ℕ) : Prop where
  ports : I.targetPort.val+n ≤ 2^w
  slots : I.reverseSlot.val+n ≤ 2^w
  apart : I.targetPort.val+n ≤ I.reverseSlot.val ∨ I.reverseSlot.val+n ≤ I.targetPort.val

end CompressorRecords.PortRefresh.ExpanderROM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshBaseOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the base slots at lane zero

In a lifted slot graph the target of an outgoing slot at lane zero contains the destination
base vertex, its incoming slot, and the displacement. Appendix E uses one scan of these
slots to emit both base incidence tables and the displacement table of the next level.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BaseOutput

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression IncidenceDirectory
open CursorRAM (encode)

variable {w a l : ℕ}
  (X : State a l)

variable (p : Fin 6 → Word w)

/-- Convert a packed base slot index into the actual slot index of that vertex and port at lane
zero. -/
def source (i : Word w) := BinaryOp.div.eval i (p 0) * p 1 * p 0 + BinaryOp.mod.eval i (p 0)

/-- Read the actual outgoing mate of a lane-zero source slot. -/
def mate (m : Memory w) (i : Word w) := m (p 2 + source p i).val

/-- Discard the lane from an actual mate index to recover its destination base slot. -/
def destination (y : Word w) :=
  BinaryOp.div.eval (BinaryOp.div.eval y (p 0)) (p 1) * p 0 + BinaryOp.mod.eval y (p 0)

/-- Extract the destination lane of a lane-zero arc, which equals its displacement. -/
def displacement (y : Word w) := BinaryOp.mod.eval (BinaryOp.div.eval y (p 0)) (p 1)

/-- Install the base mate, reverse mate, and displacement recovered from a single lane-zero
lookup. -/
def update (m : Memory w) (i : Word w) : Memory w :=
  let j := destination p (mate p m i)
  writeMemory (writeMemory (writeMemory m (p 3+i) j) (p 4+j) i) (p 5+i) (displacement p (mate p m i))

/-- The 28-event trace of one base-output visit, with one actual-mate read and three
base-column writes. -/
def events (m : Memory w) (i : Word w) : List (Event w) :=
  let y := mate p m i
  let j := destination p y
  [.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.read (p 2 + source p i) y,
   .tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.write (p 3+i) j,
   .tick,.tick,.write (p 4+j) i,.tick,.tick,.write (p 5+i) (displacement p y),.tick,.tick]

end CompressorRecords.BaseOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshFinish
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Completing a degree refresh from its selected term records

The selected payloads and repetition headers determine all expander widths. The fixed
expander table then gives their endpoint slots. The actual incidence scans consume those
fields and the retained external bundle directory, and the lane-zero scan recovers the base
slots of the chosen next state. Each stage receives the preceding stage's physical memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Finish

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry NewSlots

variable {bits a a₀ g dH : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g))
  (E : RegularArcGraph (Fin (2^a)) dH)
  (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a)
  (hd : dH+1 ≤ 2^a₀)
  (choice : DyadicRefreshChoice X E hdH conn F)
  (q : Fin 8 → W bits)
  (termBase : W bits)
  (stride : ℕ)
  (I : AllSlots.Tables bits)

/-- The two fixed expander output intervals, in the representation used by its ROM pass. -/
def ROMOutside (n addr : ℕ) : Prop :=
  (addr < I.targetPort.val ∨ I.targetPort.val+n ≤ addr) ∧
  (addr < I.reverseSlot.val ∨ I.reverseSlot.val+n ≤ addr)

end CompressorRecords.PortRefresh.Finish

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

/-- Transposing port and residual lane in the gather index stays inside the old
site-major width table, including when the dimensions are powers of two of size one. -/
theorem gather_index_lt (D R i : W bits) (v : ℕ) (hd : 0 < D.val) (hr : 0 < R.val)
    (hi : i.val < v*D.val*R.val*D.val) :
    (RefreshGather.oldIndex D R i).val < v*D.val*R.val*D.val := by
  let b := i.val/D.val
  let j := i.val%D.val
  let x := b/R.val
  let l := b%R.val
  have hb : b < v*D.val*R.val := (Nat.div_lt_iff_lt_mul hd).mpr hi
  have hx : x < v*D.val := (Nat.div_lt_iff_lt_mul hr).mpr hb
  have hj : j < D.val := Nat.mod_lt _ hd
  have hl : l < R.val := Nat.mod_lt _ hr
  have outer : i.val = b*D.val+j := (Nat.div_add_mod' ..).symm
  have inner : b = x*R.val+l := (Nat.div_add_mod' ..).symm
  have key := RefreshGather.oldIndex_val D R i hj hl (inner ▸ outer)
  rw [key]
  exact (Nat.mod_le ..).trans_lt (packed_lt_p1 (packed_lt_p1 (packed_lt_p1 ((Nat.div_lt_iff_lt_mul hd).mpr hx) hj) hl)
    (Nat.mod_lt _ hd))

end CompressorRecords.PortRefresh.Allocation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
variable (X : State a (a+g))
  (E : RegularArcGraph (Fin (2^a)) dH)
  (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a)
  (hd : dH+1 ≤ 2^a₀)
  (choice : DyadicRefreshChoice X E hdH conn F)
  (ties : Fin t ≃ Tie (2^a))
  (start stride : ℕ)

local notation "Y" => dyadicRefreshNext X E hdH conn F hD hd choice
local notation "N" => Fintype.card X.Base * 2^a * 2^g
local notation "B" => Fintype.card X.Base * 2^g
local notation "S" => N*2^a

/-- The report count plus all RAM probes. Only the fixed expander ROM is independent of
the old graph's position and block counts. -/
noncomputable def charge : ℕ := 6*N + 12*S + 3*B*t + B*(1+TermRecordScan.probesPerRow F t (2^a*dH)) +
  (4*(N*dH) + 3*(2^a*dH) + ((6+7*dH+4*(2^a₀-(dH+1)))*X.positions + 5*BaseOutput.baseCount Y))

end CompressorRecords.PortRefresh.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshLevelRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online row planners for a complete degree refresh

The old base-vertex and residual-lane counts, allocation start, and three
input incidence pointers are expressions over the current level header. The
port degrees, motif strides, role order and expander are fixed for a block.
Every worker's stop cursor and public bank are computed in the planner
before dispatch, in the order used by the native refresh proofs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.LevelRecipe

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry PhaseRecipe NewSlots

variable (s : Shape) (I : Input)

/-- Exclusive end of the level allocation after all six output columns. -/
def allocationStop := (outputStart s I).add ((Expr.lit 6).mul (capacity s I))

variable {s} (tags : Tags) (hd : s.dH+1 ≤ s.degree)

variable {termPorts G : ℕ}
  (E : RegularArcGraph (Fin s.ports) s.dH) (tieOrder : Fin s.ties ≃ Tie s.ports)
  (termBank : (Fin 4 → Expr) → Fin termPorts → Expr)

/-- The public inputs, state word and memory against which a level's planner expressions are
evaluated. -/
structure Context (w : ℕ) where
  /-- The five public input words available to a refresh planner expression. -/
  pub : Fin 5 → W w
  /-- The state word available to the refresh planner during expression evaluation. -/
  state : W w
  /-- The memory read by load expressions in the refresh level planner. -/
  memory : Memory w

variable {w g : ℕ} (C : Context w)

/-- Evaluates a planner expression with the context's public words, state and memory. -/
abbrev Context.eval (e : Expr) := e.eval C.pub C.state C.memory

open MotifConversion

end CompressorRecords.PortRefresh.LevelRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshArgumentAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- When the dynamic slot is `j`, the factor is one for `i < j` and zero
otherwise. The first division detects whether `j` reaches `i + 1`. -/
def before (j : Expr) (i : Fin d) : Expr :=
  (Expr.lit 1).sub ((Expr.lit 1).div ((j.div (.lit (i.val+1))).add (.lit 1)))

/-- Dynamic slot address. The loop bound is the fixed graph degree. -/
def field (d : ℕ) (I : Input) (incoming : Bool) (j : Expr) : Expr :=
  I.nodeBase.add ((outgoing d I incoming).add
    (sum ((List.finRange d).map fun i => (before j i).mul (I.half incoming i))))

variable (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)
variable (I : Input)
  (X : State a g)
  (u : X.network.Site)
  (A : Arena)
  (node : ℕ)

theorem encode_add (x y : ℕ) :
    CursorRAM.encode w x + CursorRAM.encode w y = CursorRAM.encode w (x+y) :=
  Fin.ext (Nat.add_mod x y _).symm

theorem encode_mul (x y : ℕ) :
    CursorRAM.encode w x * CursorRAM.encode w y = CursorRAM.encode w (x*y) :=
  Fin.ext (Nat.mul_mod x y _).symm

variable {pub state mem I X u T A node}

theorem eval_before (i j : Fin d) (slot : Expr) (fits : d < 2^w)
    (hj : slot.eval pub state mem = CursorRAM.encode w j.val) :
    (before slot i).eval pub state mem = if i.val < j.val then (1 : Word w) else 0 := by
  have hjv : (slot.eval pub state mem).val = j.val := (congrArg Fin.val hj).trans
    (Nat.mod_eq_of_lt (j.isLt.trans fits))
  have hinc : i.val+1 < 2^w := (Nat.succ_le_of_lt i.isLt).trans_lt fits
  have hdiv : (slot.div (.lit (i.val+1))).eval pub state mem = CursorRAM.encode w (j.val/(i.val+1)) := by
    change Fin.ofNat _ ((slot.eval pub state mem).val / (CursorRAM.encode w (i.val+1)).val) = _
    rw [hjv,show (CursorRAM.encode w (i.val+1)).val = i.val+1 from Nat.mod_eq_of_lt hinc]
  have denom : j.val/(i.val+1)+1 < 2^w := by
    have := Nat.div_le_self j.val (i.val+1)
    have := j.isLt
    omega
  have one : (1 : Word w).val = 1 := by
    change 1 % (2^w) = 1
    exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
  have hv : (((slot.div (.lit (i.val+1))).add (.lit 1)).eval pub state mem).val = j.val/(i.val+1)+1 := by
    change ((slot.div (.lit (i.val+1))).eval pub state mem + CursorRAM.encode w 1).val = _
    rw [hdiv,encode_add]
    exact Nat.mod_eq_of_lt denom
  change 1 - Fin.ofNat _ ((1 : Word w).val / (((slot.div (.lit (i.val+1))).add (.lit 1)).eval pub state mem).val) = _
  rw [one,hv]
  by_cases earlier : i.val < j.val
  · have hq : 0 < j.val/(i.val+1) := Nat.div_pos earlier (by omega)
    rw [ite_eq_left earlier,Nat.div_eq_of_lt (by omega)]
    change (1 : Word w) - 0 = 1
    exact sub_zero _
  · rw [ite_eq_right earlier,Nat.div_eq_of_lt (by omega : j.val < i.val+1)]
    change (1 : Word w) - 1 = 0
    exact sub_self _

theorem eval_sum {J : Type*} (xs : List J) (expr : J → Expr) (vals : J → ℕ)
    (eqn : ∀ j, (expr j).eval pub state mem = CursorRAM.encode w (vals j)) :
    (sum (xs.map expr)).eval pub state mem = CursorRAM.encode w (xs.map vals).sum := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change (expr i).eval pub state mem + (sum (is.map expr)).eval pub state mem = _
    rw [eqn,ih,encode_add]
    rfl

end CompressorRecords.PortRefresh.ArgumentAddress

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationPrivateLabels
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Accumulating one map's labels in private memory

The motif interpreter emits one ordinal per copy, including repeated
ordinals. Seven opcodes visit these private words in sequence and increment
the corresponding private counters. This is the array read by the external
histogram flush at the end of the final-site call.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.PrivateLabels

open BurstRAM BurstRAM.PrivateRAM PrimedCounter.GuessWord
open scoped Fin.CommRing

variable {w p r k t : ℕ}

variable {M : Machine w p r k} {pc : Fin 7 → Fin p} {reg : Fin 6 ↪ Fin r} {done : Fin p}

/-- Counting copies in the emitted list recovers the formal map exponent. -/
theorem count_entry {Label : Type} [DecidableEq Label] {u : ℕ} (f : Fin u → Label)
    (idx : Label ≃ Fin t) (label : Label) :
    ((List.ofFn f).map idx).count (idx label) = MotifConversion.entryMultiplicity f label := by
  rw [List.count_map_of_injective _ _ idx.injective]
  induction u with
  | zero => simp [MotifConversion.entryMultiplicity]
  | succ u ih =>
    unfold MotifConversion.entryMultiplicity
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.count_cons]
    by_cases h : f 0 = label <;> simp [h, ih, MotifConversion.entryMultiplicity, Nat.add_comm]


end PairSimulation.PrivateLabels

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshMapOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The original site whose lanes are promoted to this port. -/
def oldSite (X : State a (a+l)) (p : (X.Base × BitWord l) × Fin (2^a)) : X.network.Site :=
  (p.1.1,(splitBitWord a l).symm ((bitWordFinEquiv a).symm p.2,p.1.2))

/-- Pulls the incoming half-wire assignment back to the port-split coordinates of the selected
site. -/
noncomputable abbrev oldHalf (X : State a (a+l)) (p : (X.Base × BitWord l) × Fin (2^a))
    (z : X.network.Half (oldSite X p)) :=
  (originalIso (splitSlots X) (bitWordFinEquiv a) (splitWidths X)).pullHalf p
    ((relaneIso X.slots (splitBitWord a l) X.width).pullHalf (originalSites (bitWordFinEquiv a) p) z)

variable (X : State a (a+l)) (p : (X.Base × BitWord l) × Fin (2^a))
local notation "G" => splitSlots X
local notation "port" => bitWordFinEquiv a
local notation "widths" => groupedWidths port (splitWidths X)
local notation "matchOld" => oldPortMatching G port

variable {dH : ℕ} (P : SlotGraph (Fin (2^a)) dH) (hD : 1 < 2^a) (hd : dH+1 ≤ 2^b)
  (internal : X.Base × BitWord l → Fin (2^a) × Fin dH → ℕ)

/-- The graph whose independent new halves the selected kernel receives. Taking
the selected block supply widths gives exactly the dyadic refresh output state. -/
noncomputable def newState : State b l where
  Base := X.Base × Fin (2^a)
  baseFintype := inferInstance
  baseNonempty := inferInstance
  baseIndex := State.productIndex X.baseIndex (Equiv.refl (Fin (2^a)))
  slots := degreeRefresh G P hD hd
  width := actualWidths hd port (splitWidths X) internal

local notation "Y" => newState X P hD hd internal

/-- Identifies the promoted network with its refreshed wire coordinates, including the binary
encoding of each internal payload. -/
noncomputable abbrev newIso := promotedIso G port (splitWidths X) P hD hd
  (fun s e ↦ Fin (2^internal s e)) internal (fun s e ↦ (wordIndex (internal s e)).symm)

/-- Pulls the output half-wire assignment at a promoted site back along the promotion
isomorphism. -/
noncomputable abbrev newHalf (z : (Y).network.Half (promotedSites p)) :=
  (newIso X P hD hd internal).pullHalf p z

/-- The outgoing external bundle of the promoted site's half-wire assignment. -/
noncomputable abbrev externalOut (z : (Y).network.Half (promotedSites p)) :=
  (newHalf X p P hD hd internal z).1 (.inl p) rfl

/-- The incoming external bundle indexed by the inverse bundle target at the promoted site. -/
noncomputable abbrev externalIn (z : (Y).network.Half (promotedSites p)) :=
  (newHalf X p P hD hd internal z).2 (.inl ((bundleTarget G).symm p))
    ((bundleTarget G).apply_symm_apply p).symm

/-- Splits the incoming and outgoing external bundles into the incident old-port segments of
this site. -/
noncomputable abbrev segments (z : (Y).network.Half (promotedSites p)) :=
  incidentPortSegments (matchOld) (bundleTarget G) (oldPortMatching_bundle G port) widths p
    (externalOut X p P hD hd internal z) (externalIn X p P hD hd internal z)

end CompressorRecords.RefreshMapOperands

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshArgumentSite
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word coordinates of a refresh argument site

The promoted site has coordinates `(base, port, residual lane)`. The old lane stores the
same port as its high field, so promotion preserves the numerical site ordinal. The old
and new first slots multiply that ordinal by their respective degrees. The external
segment directory instead uses the old port as the segment index within the bundle.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.ArgumentSite

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open PhaseRecipe NewSlots
open scoped Fin.CommRing

/-- The port of a promoted site, above the residual-lane field. -/
def portIndex (D : ℕ) (z lanes : Expr) : Expr := (z.div lanes).mod (.lit D)

/-- Block ordinal for the term table. Consecutive divisions recover the base vertex. -/
def blockIndex (D : ℕ) (z lanes : Expr) : Expr :=
  (((z.div lanes).div (.lit D)).mul lanes).add (z.mod lanes)

/-- Address the diagonal segment by using the site's own promoted port as the segment number. -/
def diagonal (D : ℕ) (z lanes : Expr) : Expr := segment D z (portIndex D z lanes)

end CompressorRecords.PortRefresh.ArgumentSite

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

/-- Read the six level-plan operands from the old header. The first table pointer
starts the packed refresh scratch region. -/
def level : LevelRecipe.Input :=
  ⟨.header 60, .header 0, .header 3, .header 54, .header 56, .header 59⟩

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

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
  {f : B.Entry → R} {hf : B.IsSolution f}


/-- All first-level cells needed from startup, including the saved length and
the immutable descriptor arena end. -/
def startupCell (L : Layout) (x : ℕ) := ∃ offset ∈ ([0,1,2,14,28,29] : List ℕ), x=levelStart L 0+offset

/-- The six scalar words and the two families of pointers that describe a
current graph. The remaining header words hold local traversal metadata. -/
def graphCell (L : Layout) (i x : ℕ) :=
  (levelStart L i ≤ x ∧ x < levelStart L i+6) ∨
  (levelStart L i+L.shape.scalarFields ≤ x ∧ x < incidenceStart L i)

end CompressorRecords.CurrentGraph

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCurrentGraphFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the original cursor frame at all selected boundaries -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CurrentGraph

open BurstRAM Compression DescriptorSpace BlockHeaderRun SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {L : Layout} {m out : Memory w}

/-- The eight persistent input words begin at level zero, scalar offset six. -/
def frameCell (L : Layout) (x : ℕ) := levelStart L 0+6 ≤ x ∧ x < levelStart L 0+14

end CompressorRecords.CurrentGraph

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Read and write addresses of the compressor's header visits

All reads of the initial scalar publisher come from the immutable cursor
bank in level zero. The relabel and successor workers read the old header.
The head publisher reads the new level's dimensions and level zero's
capacity. Their report logs can therefore be replayed on memories agreeing
from the first level header onwards.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockHeaderFootprint

open BurstRAM Compression PhaseRecipe DescriptorSpace BlockHeaderRun SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.Scalars (fields)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.Scalars (nextVertices)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorHeads (loadAt)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorHeads (rowCount)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorHeads (capacity)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorHeads (firstColumn)

variable {w a b c : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
  {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

/-- External addresses at or above the first level header, where descriptor data are read and
written. -/
abbrev Data (L : Layout) (address : ℕ) := levelStart L 0 ≤ address

end CompressorRecords.BlockHeaderFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lifting a physical source scan into the online block program

A visit identifies an occurrence of an actual finite worker, its operand
bank, initial and final cursors, and the complete branch tape. The launch
certificate reads those operands from the online recipe. The source trace
then replays on the prepared RAM. The scheduler's ordinal advances once
and the shared data for the next worker agrees with the raw source memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM Schedule BlockPlanner SourceTransport DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

/-- Values supplied to one occurrence of the script's actual worker. -/
structure Visit (A : Script) (w : ℕ) where
  /-- Catalog occurrence identifying the worker used by this visit. -/
  phase : Fin A.size
  /-- Private instruction cap for each worker call in this visit. -/
  fuel : ℕ
  /-- Initial persistent cursor passed to the worker. -/
  start : Word w
  /-- Cursor value marking the end of the scheduled visit. -/
  stop : Word w
  /-- Public operand words for the selected catalog worker. -/
  params : Fin (A.catalog phase).params → Word w
  /-- Sequence of branch tapes, one per call of this worker. -/
  choices : List (List Bool)

namespace Visit

variable {A : Script} (v : Visit A w)

/-- Running the selected worker with the visit's operands, cursor, fuel, and tapes yields
exactly the supplied reports. -/
def Runs (m : Memory w) (rs : List (Report w)) : Prop :=
  runSegment ((A.catalog v.phase).table.instantiate w v.params).program v.fuel (some v.start) m v.choices = some rs

end Visit

/-- Cursor guard facts, independent of the control memory inserted by the
dispatcher. Some scanners advance by a record stride or start at a nonzero
cursor. -/
inductive Progress (stop : Word w) : Word w → List (Report w) → Prop where
  | done {cursor} (closed : stop ≤ cursor) : Progress stop cursor []
  | next {cursor next r rs} (active : cursor < stop) (returns : r.result = some next)
      (rest : Progress stop next rs) : Progress stop cursor (r::rs)

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlatRowOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading local worker operands in a whole-level scan

For each parameter and for the local cursor, the prologue computes
`base + globalRow * stride`, optionally reads the word there, and adds a
fixed offset. The source-worker registers remain zero until its body starts.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.FlatRows

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

open _root_.OAI.Computability.VPVNP.CompressorRecords.Frame (update_left)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Frame (update_right)

variable {w r k : ℕ}

/-- Public operand bank indexed by the address-field positions of a flattened row worker. -/
abbrev Public (k w : ℕ) := Fin (Params k) → Word w

/-- Row-dependent address computed from an operand's public base and stride. -/
def addr (p : Public k w) (s : Word w) (j : Fin (k+1)) := p (field j 0)+s*p (field j 1)
/-- Operand supplied to the body after optionally loading from its row address and adding the
public offset. -/
def value (load : Fin (k+1) → Bool) (p : Public k w) (s : Word w) (m : Memory w) (j : Fin (k+1)) :=
  (if load j then m (addr p s j).val else addr p s j)+p (field j 2)

/-- Seven prologue events for one operand, including an external read precisely when its load
flag is set. -/
def operandEvents (load : Fin (k+1) → Bool) (p : Public k w) (s : Word w) (m : Memory w) (j : Fin (k+1)) :
    List (Event w) :=
  [.tick,.tick,.tick,.tick,if load j then .read (addr p s j) (m (addr p s j).val) else .tick,.tick,.tick]

end CompressorRecords.FlatRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSliceArrays
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width arrays for shrinking-step kernel slices

The AB bundle and each surviving supply wire are repartitioned by the same
quotient and remainder rule. Each visit reads the total from external memory
and writes one subdivision width. A surviving supply total includes the
selected payload and one selector field per repetition.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceArrays

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression
open Compression.PackingData

variable {w : ℕ}

abbrev div (a b : Word w) := BinaryOp.div.eval a b
abbrev mod (a b : Word w) := BinaryOp.mod.eval a b

/-- Word width assigned to piece `i` when splitting a total `b` among `q` pieces. For `i < q`,
the first `b % q` pieces get one more than `b / q`. -/
def splitValue (b q i : Word w) : Word w :=
  let t := div (mod b q) (i+1)
  div b q + div t t


open SliceSchedule

/-- Total width of the selected supply field, equal to its payload word plus the repetition
count times the selector width. -/
def supplyValue (p : Fin 3 → Word w) (base : Word w) (m : Memory w) : Word w :=
  m (base+2+p 0).val + m (base+1).val * p 1

theorem supplyValue_eq (p : Fin 3 → Word w) (base : Word w) (m : Memory w)
    {width : ℕ} (hfit : base.val+2+(p 0).val < 2^w)
    (read : (m (base.val+2+(p 0).val)).val + (m (base.val+1)).val * (p 1).val = width)
    (hw : width < 2^w) : (supplyValue p base m).val = width := by
  have h1 : (base+1).val = base.val+1 := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < 2^w by omega),Nat.mod_eq_of_lt (by omega)]
  have h2 : (2 : Word w).val = 2 := Nat.mod_eq_of_lt (show 2 < 2^w by omega)
  have h3 : (base+2+p 0).val = base.val+2+(p 0).val := by
    simp only [Fin.val_add,h2,Nat.mod_add_mod,Nat.mod_eq_of_lt hfit]
  rw [supplyValue,Fin.val_add,Fin.val_mul,h3,h1,Nat.add_mod_mod,read,Nat.mod_eq_of_lt hw]

end CompressorRecords.ShrinkSliceArrays

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsABWidths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native equal-piece widths and prefix offsets for all AB bundles

The source index enumerates the piece ranks of each bundle consecutively.
One probe retrieves its total thick width. Two writes give the width and
prefix offset of this particular piece. Division by zero at a zero remainder
implements the zero indicator in the machine's prescribed word arithmetic.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ABWidths

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression
open ShrinkRAM (div mod select)
open scoped Fin.CommRing

variable {w : ℕ}

/-- Recover the bundle number from the linear piece cursor by dividing by the number of pieces
per bundle. -/
def row (p : Fin 5 → Word w) (i : Word w) := div i (p 0)
/-- Recover the piece's rank within its bundle as the remainder of the linear cursor. -/
def rank (p : Fin 5 → Word w) (i : Word w) := mod i (p 0)
/-- Address of the selected bundle's total-width word in the input column. -/
def input (p : Fin 5 → Word w) (i : Word w) := p 2+row p i
/-- Address of a piece's width or offset in the corresponding output rectangle, using the
bundle stride and piece rank. -/
def address (p : Fin 5 → Word w) (t : Fin 2) (i : Word w) :=
  p (t.natAdd 3)+(row p i*p 1+rank p i)

/-- The machine-word indicator that this rank receives one of the extra units left over after
dividing the bundle width. -/
def extra (b q r : Word w) :=
  let t := div (mod b q) (r+1)
  div t t

/-- The sum of the widths assigned to earlier pieces, including their share of the division
remainder. -/
def offset (b q r : Word w) :=
  r * div b q + select (extra b q r) (mod b q) r

/-- The events for one AB-piece visit, including the read of the bundle total and the writes of
the piece width and prefix offset. -/
def events (p : Fin 5 → Word w) (m : Memory w) (i : Word w) : List (Event w) :=
  let t := m (input p i).val
  List.replicate 6 .tick ++ [.read (input p i) t] ++ List.replicate 17 .tick ++
    [.write (address p 0 i) (ShrinkSliceArrays.splitValue t (p 0) (rank p i)), .tick, .tick,
     .write (address p 1 i) (offset t (p 0) (rank p i)), .tick]

end CompressorRecords.ABWidths

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsABScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The complete rectangular AB-piece scan

One finite program iterates over all piece ranks at all bundles. The total
column remains readable at every visit. Both output rectangles are directly
indexed by bundle and sorted rank; stride padding is untouched.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ABWidths

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression
variable {w : ℕ}

abbrev word (n : ℕ) : Word w := Fin.ofNat _ n

/-- The two words produced for one AB piece, its equal-split width and its starting offset in
the bundle's concatenated payload. -/
def value (p : Fin 5 → Word w) (m : Memory w) (i : Word w) : Fin 2 → Word w :=
  let t := m (input p i).val
  ![ShrinkSliceArrays.splitValue t (p 0) (rank p i), offset t (p 0) (rank p i)]

/-- Separation of the row-total column and the two write rectangles. -/
structure Regions (p : Fin 5 → Word w) (N : ℕ) : Prop where
  fits : N ≤ 2^w
  unique : ∀ (t u : Fin 2) j, j<N → ∀ k, k<N →
    address p t (word j) = address p u (word k) → t=u ∧ j=k
  apart : ∀ j, j<N → ∀ (t : Fin 2) k, k<N → input p (word j) ≠ address p t (word k)

/-- A natural address layout may place the total column and both output rectangles
at any pairwise disjoint ranges. Their padding cells require no initialization. -/
structure Layout (p : Fin 5 → Word w) (B : ℕ) : Prop where
  positive : 0 < (p 0).val
  stride : (p 0).val ≤ (p 1).val
  totalFit : (p 2).val+B ≤ 2^w
  outFit : ∀ t : Fin 2, (p (t.natAdd 3)).val+B*(p 1).val ≤ 2^w
  totalApart : ∀ t : Fin 2, (p 2).val+B ≤ (p (t.natAdd 3)).val ∨
    (p (t.natAdd 3)).val+B*(p 1).val ≤ (p 2).val
  outputsApart : (p 3).val+B*(p 1).val ≤ (p 4).val ∨ (p 4).val+B*(p 1).val ≤ (p 3).val

/-- All completed ranks and the exact frame of their writes. -/
structure Filled (p : Fin 5 → Word w) (initial m : Memory w) (k : ℕ) : Prop where
  readback : ∀ t j, j<k → m (address p t (word j)).val = value p initial (word j) t
  frame : ∀ addr, (∀ t j, j<k → addr ≠ (address p t (word j)).val) → m addr = initial addr

end CompressorRecords.ABWidths

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsABGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# AB rows in the mathematical motif numbering

The bundle-total column is indexed by the assigned outgoing port. The native
piece scan constructs widths and starts in the same order as the AB demands
at their two packed endpoints, for every absolute lane and every parallel port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ABWidths

open Compression Compression.PackingData BurstRAM PrimedStackRAM

variable {V H T L : Type} {d c n w : ℕ}
variable [Fintype V] [Fintype H] [Fintype T] [Fintype L]
variable [DecidableEq V] [DecidableEq T] [DecidableEq L]
variable [AddCommGroup H] [AddCommGroup T] [AddCommGroup L]
variable (P : PackingData V H T L d c) (number : P.BundleNumbering) (site : Site V T L ≃ Fin n)
variable (old : Arc V H T L d c → ℕ)

/-- Memory representation of all two-ended AB fields, with natural addresses and
the stride used by the term-row and kernel-slice readers. -/
structure ABColumns (p : Fin 5 → Word w) (m : Memory w) : Prop where
  widths : ∀ b : Site V T L × Fin d, ∀ j : Fin (pieceCount d c),
    (m ((p 3).val+(BundleLists.portIndex site b).val*(p 1).val+j.val)).val =
      P.abWidth number old ((number b).symm j).val
  starts : ∀ b : Site V T L × Fin d, ∀ j : Fin (pieceCount d c),
    (m ((p 4).val+(BundleLists.portIndex site b).val*(p 1).val+j.val)).val =
      fieldStart (number b) (fun z ↦ P.abWidth number old z.val) ((number b).symm j)

end CompressorRecords.ABWidths

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleKeyTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Materializing keys for every thick-wire and motif bundle

The preimage table has two consecutive sets of bundle rows. Each set has
a fixed number of live entries per row. The key table uses the same stride
as the ID table, so the rank scan reads its row and offset directly.
Successive runs of the three-probe worker share their external memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleKeys

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression

variable {w : ℕ}

/-- The four external arrays and the shape of the two sets of bundle rows. -/
structure KeyTable (w : ℕ) where
  /-- Base of the strided bundle rows containing the arc identifiers to look up. -/
  idsBase : Word w
  /-- Base of the key array addressed by arc identifier. -/
  keyBase : Word w
  /-- Base of the strided output rows receiving the gathered keys. -/
  outputBase : Word w
  /-- Base of the width array associated with the bundle key table. -/
  widthBase : Word w
  /-- Number of bundles represented in each of the thick-wire and motif row banks. -/
  bundles : ℕ
  /-- Number of words reserved per physical bundle row. -/
  stride : ℕ
  /-- Number of occupied thick-wire entries in each bundle. -/
  thickCount : ℕ
  /-- Number of occupied motif entries in each bundle. -/
  motifCount : ℕ
  /-- Size of the arc-identifier domain used to look up keys. -/
  arcCount : ℕ

namespace KeyTable

variable (t : KeyTable w)

/-- Thick-wire rows precede the motif rows. -/
def rowSize (b : ℕ) : ℕ := if b < t.bundles then t.thickCount else t.motifCount

/-- Natural address of the first identifier in physical row `b`. -/
def idStart (b : ℕ) : ℕ := t.idsBase.val + b * t.stride
/-- Natural address at which gathered keys for physical row `b` begin. -/
def outStart (b : ℕ) : ℕ := t.outputBase.val + b * t.stride

/-- Read the identifier at row `b`, offset `i`, then read its key from the lookup array. -/
def lookup (m : Memory w) (b i : ℕ) : Word w :=
  m (t.keyBase.val + (m (t.idStart b + i)).val)

/-- Both row tables occupy whole rectangles. The destination rectangle is
disjoint from the ID table and from both absolute-arc columns. -/
structure Layout : Prop where
  thickFits : t.thickCount ≤ t.stride
  motifFits : t.motifCount ≤ t.stride
  idsFit : t.idStart (2 * t.bundles) ≤ 2 ^ w
  outputFits : t.outStart (2 * t.bundles) ≤ 2 ^ w
  keysFit : t.keyBase.val + t.arcCount ≤ 2 ^ w
  idsApart : t.idStart (2 * t.bundles) ≤ t.outputBase.val ∨
    t.outStart (2 * t.bundles) ≤ t.idsBase.val
  keysApart : t.keyBase.val + t.arcCount ≤ t.outputBase.val ∨
    t.outStart (2 * t.bundles) ≤ t.keyBase.val
  widthsApart : t.widthBase.val + t.arcCount ≤ t.outputBase.val ∨
    t.outStart (2 * t.bundles) ≤ t.widthBase.val

/-- Exactly the live prefixes of the completed rows have been written. The
frame also covers every unused padding cell inside a completed row. -/
structure Completed (initial final : Memory w) (k : ℕ) : Prop where
  filled : ∀ b < k, ∀ i < t.rowSize b, final (t.outStart b + i) = t.lookup initial b i
  frame : ∀ addr, (∀ b < k, addr < t.outStart b ∨ t.outStart b + t.rowSize b ≤ addr) →
    final addr = initial addr

end KeyTable

end CompressorRecords.BundleKeys

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleFixedGather
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed-bank worker for gathering the complete pair of bundle key tables

The cursor visits a packed port's thick-wire entries followed by its motif
entries. The physical rectangular arrays keep all thick rows first and all
motif rows second. Integer division and a single bit computed from the
within-port position give the correct physical row without changing the
public parameter bank between calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open ShrinkRAM (div mod)

variable {w : ℕ}

/-- Encode a natural table size, index or address as a machine word of the chosen width. -/
abbrev word (j : ℕ) : Word w := Fin.ofNat (2^w) j

/-- The quotient test is positive exactly in the thick part of a port. -/
def offset (p : Fin 7 → Word w) (i : Word w) : Word w :=
  let z := mod i (p 0)
  let ratio := div (p 1) (z+1)
  let cd := 1 - div ratio ratio
  (div i (p 0) + cd * p 2) * p 3 + (z - cd * p 1)

/-- The visit reads the stored arc identifier, looks up its key, and writes that key into the
corresponding output slot. -/
def events (p : Fin 7 → Word w) (m : Memory w) (i : Word w) : List (Event w) :=
  let off := offset p i
  let src := p 4+off
  let id := m src.val
  let keyAddr := p 5+id
  let key := m keyAddr.val
  List.replicate 20 .tick ++ [.read src id,.tick,.tick,.read keyAddr key,.tick,.tick,.write (p 6+off) key,.tick]

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleFixedGatherScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A complete fixed-program scan of the two bundle key tables

A cursor visits the live positions of the uniform-stride rectangle. At each
position the program reads the stored arc ID, follows it to the original key,
and writes the key at the same physical slot in the output. The slot embedding
determines every live address and lets the frame include all padding.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w N S A : ℕ}

/-- Fit and pairwise separation from the output rectangle. -/
structure ScanLayout (p : Fin 7 → Word w) (S A : ℕ) : Prop where
  idsFit : (p 4).val + S ≤ 2 ^ w
  keysFit : (p 5).val + A ≤ 2 ^ w
  outputFits : (p 6).val + S ≤ 2 ^ w
  idsApart : (p 4).val + S ≤ (p 6).val ∨ (p 6).val + S ≤ (p 4).val
  keysApart : (p 5).val + A ≤ (p 6).val ∨ (p 6).val + S ≤ (p 5).val

/-- Readback and memory frame after the first `k` calls. -/
structure Filled (p : Fin 7 → Word w) (initial m : Memory w) (slot : Fin N ↪ Fin S) (k : ℕ) : Prop where
  readback : ∀ j : Fin N, j.val < k → m ((p 6).val + (slot j).val) =
    initial ((p 5).val + (initial ((p 4).val + (slot j).val)).val)
  frame : ∀ a, (∀ j : Fin N, j.val < k → a ≠ (p 6).val + (slot j).val) → m a = initial a

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleGatherCoordinates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense cursor order and physical addresses for the fixed-bank key gather

Each cursor decodes to a packed port and an element of the disjoint sum of
its thick and motif entries. The physical address embeds this sum into two
separate sets of equal-stride rows. Both maps work with empty classes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BundleKeys
open ShrinkRAM (div mod)
open scoped Fin.CommRing

variable {w : ℕ} (t : KeyTable w)

/-- A live entry identified by a bundle and either a thick-wire index or a motif index. -/
abbrev Entry (t : KeyTable w) := Fin t.bundles × (Fin t.thickCount ⊕ Fin t.motifCount)
/-- Total number of live thick-wire and motif entries across all bundles. -/
abbrev entryCount (t : KeyTable w) := t.bundles*(t.thickCount+t.motifCount)
/-- Number of physical slots reserved for the two strided row banks, including padding. -/
abbrev slots (t : KeyTable w) := (t.bundles+t.bundles)*t.stride

/-- Number the live entries consecutively, using the thick-wire indices before the motif
indices within each bundle. -/
def entryIndex : Entry t ≃ Fin (entryCount t) :=
  ((Equiv.refl (Fin t.bundles)).prodCongr finSumFinEquiv).trans finProdFinEquiv

/-- Place thick-wire entries in the first bank of rows and motif entries in the second,
retaining their index within each row. -/
def physical (reg : t.Layout) : Entry t ↪ Fin (t.bundles+t.bundles) × Fin t.stride where
  toFun z := match z.2 with
    | .inl i => (finSumFinEquiv (.inl z.1),i.castLE reg.thickFits)
    | .inr i => (finSumFinEquiv (.inr z.1),i.castLE reg.motifFits)
  inj' := by
    rintro ⟨a,i | i⟩ ⟨b,j | j⟩ h <;>
      have hr := finSumFinEquiv.injective (congrArg Prod.fst h)
    · exact Prod.ext (Sum.inl.inj hr) (congrArg Sum.inl (Fin.ext (congrArg (Fin.val ∘ Prod.snd) h)))
    · contradiction
    · contradiction
    · exact Prod.ext (Sum.inr.inj hr) (congrArg Sum.inr (Fin.ext (congrArg (Fin.val ∘ Prod.snd) h)))

/-- Map the dense cursor range bijectively onto the live rectangular slots. -/
def slot (reg : t.Layout) : Fin (entryCount t) ↪ Fin (slots t) :=
  (entryIndex t).symm.toEmbedding.trans ((physical t reg).trans finProdFinEquiv.toEmbedding)

/-- The gather worker's seven operands, encoding the row dimensions and the identifier,
lookup-key and output bases. -/
def parameters : Fin 7 → Word w :=
  ![word (t.thickCount+t.motifCount),word t.thickCount,word t.bundles,word t.stride,
    t.idsBase,t.keyBase,t.outputBase]

end CompressorRecords.BundleGather.Fixed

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

open Compression Compression.PackingData BurstRAM BundleLists BundleKeys

variable {V H Tag L : Type} {n d c A w N J : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)
variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)

/-- Specialize the rectangular key table to the row stride and ID base
written by the preimage pass. -/
def table (A n d c : ℕ) (p : Fin 6 → Word w) (keys out widths : Word w) : KeyTable w where
  idsBase := p 5
  keyBase := keys
  outputBase := out
  widthBase := widths
  bundles := n*d
  stride := (p 4).val
  thickCount := 2^c*d/4
  motifCount := pieceCount d c
  arcCount := A

end CompressorRecords.BundleGather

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

/-- Read the classified owner of old port `i` from the owner column addressed by public operand
zero. -/
def owner (p : Fin 6 → Word w) (m : Memory w) (i : Word w) := m (p 0+i).val
/-- Read the key of old port `i` that the worker compares with keys belonging to the same
owner. -/
def pivot (p : Fin 6 → Word w) (m : Memory w) (i : Word w) := m (p 1+i).val
/-- Read the number of valid entries in the old port owner's key row from the count column. -/
def lengthAt (p : Fin 6 → Word w) (m : Memory w) (i : Word w) := m (p 4+owner p m i).val
/-- Address of the first key in the old port owner's row, computed from the key-array base,
owner index and row stride. -/
def start (p : Fin 6 → Word w) (m : Memory w) (i : Word w) := p 2+owner p m i*p 3

end CompressorRecords.PortRankRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPortRankScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Filling the absolute-port rank table

The classifier's owner and pivot columns, the bundle counts and the rectangular
key table are read-only throughout the scan. The output column is indexed by
the original arc's full outgoing-port ID, including the residual lane.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRankRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- All addresses that can be read by the call at this port in its input memory. -/
def inputs (p : Fin 6 → Word w) (m : Memory w) (i : Word w) (cap : ℕ) : List (Word w) :=
  [p 0+i, p 1+i, p 4+owner p m i] ++ (List.range cap).map (fun j ↦ start p m i + Fin.ofNat _ j)

/-- Regions for a full absolute-port scan. Input arrays may be placed in
arbitrary order and used by other phases of the compressor. -/
structure Regions (p : Fin 6 → Word w) (m : Memory w) (cap A : ℕ) : Prop where
  outputFits : (p 5).val + A ≤ 2^w
  reads : ∀ i < A, ∀ a ∈ inputs p m (Fin.ofNat _ i) cap,
    a.val < (p 5).val ∨ (p 5).val + A ≤ a.val

/-- Contents of the cells read for one genuine port. The live keys can
occupy any prefix of the uniform-stride row. -/
structure StoredRow {E : Type*} {K : ℕ} (p : Fin 6 → Word w) (m : Memory w) (i : Word w)
    (cap : ℕ) (key : E → Fin K) (fit : K ≤ 2^w) (e : E) (ids : List E) : Prop where
  count : (lengthAt p m i).val = ids.length
  capacity : ids.length ≤ cap
  pivot_eq : pivot p m i = (key e).castLE fit
  rowFits : (start p m i).val + ids.length ≤ 2^w
  keys : ∀ j : Fin ids.length, m ((start p m i).val + j.val) = (key ids[j.val]).castLE fit

open Compression Compression.PackingData Slots

end CompressorRecords.PortRankRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleRankLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Array layout for gathering keys and ranking every original arc

The rank pass shares the append pass's owner, stride, and count parameters.
It reads the classifier's key column and the new rectangular key rows. Static
interval bounds verify its memory frame even for probes in the padding at the
end of a short thick row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather

open BurstRAM Compression.PackingData PortRankRAM

variable {w A n d c : ℕ}

/-- Construct the six operands of the bundle ranking pass from the inherited parameters and the
supplied key, output and destination words. -/
def rankPublic (p : Fin 6 → Word w) (keys out dest : Word w) : Fin 6 → Word w :=
  ![p 1,keys,out,p 4,p 3,dest]

variable (p : Fin 6 → Word w) (keys out widths dest : Word w)

/-- The materialized key rectangle must preserve the owner/count columns.
The rank destination column is separate from all four arrays read by ranking. -/
structure RankLayout (p : Fin 6 → Word w) (keys out dest : Word w) (A buckets : ℕ) : Prop where
  keepOwners : separated (p 1).val A out.val (buckets*(p 4).val)
  keepCounts : separated (p 3).val buckets out.val (buckets*(p 4).val)
  destFits : dest.val + A ≤ 2^w
  owners : separated (p 1).val A dest.val A
  counts : separated (p 3).val buckets dest.val A
  keys : separated keys.val A dest.val A
  rows : separated out.val (buckets*(p 4).val) dest.val A

end CompressorRecords.BundleGather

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

variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)

/-- Both sets of rows share a stride. The three input arrays can occupy any
intervals disjoint from the output rectangle. -/
structure Layout (p : Fin 5 → Word w) (A n d c : ℕ) : Prop where
  slots : pieceCount d c ≤ (p 3).val
  bucketsFit : n*d+n*d ≤ 2^w
  sourceFits : ∀ t : Fin 3, (p (t.castAdd 2)).val+A ≤ 2^w
  rectangle : (p 4).val+(n*d+n*d)*(p 3).val ≤ 2^w
  apart : ∀ t : Fin 3, (p (t.castAdd 2)).val+A ≤ (p 4).val ∨
    (p 4).val+(n*d+n*d)*(p 3).val ≤ (p (t.castAdd 2)).val

end CompressorRecords.BundleWidthScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundlePrefixRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native prefix sums of sorted thick-wire widths

A persistent cursor visits each live width in row order. On the first visit
to a bundle the running total is reset, regardless of the previous memory
contents. The start of each wire and the final total of each bundle are
written to separate descriptor tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundlePrefixRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

/-- The bundle row visited by a linear prefix-scan cursor. -/
def row (p : Fin 5 → Word w) (i : Word w) : Word w := BinaryOp.div.eval i (p 0)
/-- The cursor's position among the live items of its current bundle row. -/
def pos (p : Fin 5 → Word w) (i : Word w) : Word w := BinaryOp.mod.eval i (p 0)
/-- The item's offset in a strided rectangle, computed from its row number and live position. -/
def index (p : Fin 5 → Word w) (i : Word w) : Word w := row p i * p 1 + pos p i
/-- The word multiplier that discards the previous total at position zero and retains it at
later positions of a live row. -/
def gate (j : Word w) : Word w := 1 - BinaryOp.div.eval 1 (j + 1)
/-- The prefix offset for the current item, starting a fresh sum at the first item in each
bundle. -/
def start (p : Fin 5 → Word w) (mem : Memory w) (i : Word w) : Word w :=
  gate (pos p i) * mem (p 4 + row p i).val
/-- Read the current item's width from the strided input rectangle. -/
def width (p : Fin 5 → Word w) (mem : Memory w) (i : Word w) : Word w :=
  mem (p 2 + index p i).val

/-- Store the current item's prefix offset and advance its bundle's total by the item's width. -/
def stepMemory (p : Fin 5 → Word w) (mem : Memory w) (i : Word w) : Memory w :=
  writeMemory (writeMemory mem (p 3 + index p i) (start p mem i))
    (p 4 + row p i) (start p mem i + width p mem i)

/-- One prefix-scan visit's ticks and probes, reading the width and old row total before
writing the item start and updated total. -/
def events (p : Fin 5 → Word w) (mem : Memory w) (i : Word w) : List (Event w) :=
  let total := p 4 + row p i
  List.replicate 9 .tick ++ [.read (p 2 + index p i) (width p mem i), .tick, .tick,
    .read total (mem total.val)] ++ List.replicate 7 .tick ++
    [.write (p 3 + index p i) (start p mem i), .tick,
     .write total (start p mem i + width p mem i), .tick]

/-- Natural prefix sum in row `b` of the sorted-width table. -/
def prefixSum (p : Fin 5 → Word w) (initial : Memory w) (b j : ℕ) : ℕ :=
  ∑ a ∈ Finset.range j, (initial ((p 2).val + b * (p 1).val + a)).val

/-- The three physical regions fit, and each pair is disjoint in either order. -/
structure Layout (p : Fin 5 → Word w) (B : ℕ) : Prop where
  positive : 0 < (p 0).val
  size_le_stride : (p 0).val ≤ (p 1).val
  widthsFit : (p 2).val + B * (p 1).val ≤ 2 ^ w
  startsFit : (p 3).val + B * (p 1).val ≤ 2 ^ w
  totalsFit : (p 4).val + B ≤ 2 ^ w
  widthsStarts : (p 2).val + B * (p 1).val ≤ (p 3).val ∨ (p 3).val + B * (p 1).val ≤ (p 2).val
  widthsTotals : (p 2).val + B * (p 1).val ≤ (p 4).val ∨ (p 4).val + B ≤ (p 2).val
  startsTotals : (p 3).val + B * (p 1).val ≤ (p 4).val ∨ (p 4).val + B ≤ (p 3).val

/-- The starts of all visited wires, and the latest nonempty prefix total
of each visited bundle, are stored. Every cell outside the writable rows
and the total column retains its initial value. -/
structure Saved (p : Fin 5 → Word w) (B t : ℕ) (initial mem : Memory w) : Prop where
  starts : ∀ b < B, ∀ j < (p 0).val, b * (p 0).val + j < t →
    (mem ((p 3).val + b * (p 1).val + j)).val = prefixSum p initial b j
  totals : ∀ b < B, ∀ q, 0 < q → q ≤ (p 0).val → b * (p 0).val + q ≤ t →
    (q = (p 0).val ∨ b * (p 0).val + q = t) →
    (mem ((p 4).val + b)).val = prefixSum p initial b q
  frame : ∀ addr,
    (∀ b < B, ∀ j < (p 0).val, addr ≠ (p 3).val + b * (p 1).val + j) →
    (∀ b < B, addr ≠ (p 4).val + b) → mem addr = initial addr


end CompressorRecords.BundlePrefixRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundlePrefixGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Field starts and totals in the two sorted rows of a packed bundle

Each prefix scan reads a fixed-size live row within a rectangle. The thick row
uses the old concatenation order, and the motif row uses the CD piece numbers.
Their two full scans run consecutively on the external width arrays produced by
scattering the original ports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundlePrefixGraph

open BurstRAM Compression Compression.PackingData BundleLists BundlePrefixRAM

variable {w : ℕ}

/-- Width, offset and total readbacks for a physical set of rows indexed by
a finite site type, each row indexed by a possibly different fiber type. -/
def Widths {B k : ℕ} {S : Type*} {F : S → Type*} (index : S ≃ Fin B)
    (number : ∀ b, F b ≃ Fin k) (width : ∀ b, F b → ℕ) (p : Fin 5 → Word w) (m : Memory w) :=
  ∀ b (i : Fin k), (m ((p 2).val+(index b).val*(p 1).val+i.val)).val = width b ((number b).symm i)

/-- Every live item in each bundle row stores the sum of widths of the items preceding it in
the given ordering. -/
def Starts {B k : ℕ} {S : Type*} {F : S → Type*} (index : S ≃ Fin B)
    (number : ∀ b, F b ≃ Fin k) (width : ∀ b, F b → ℕ) (p : Fin 5 → Word w) (m : Memory w) :=
  ∀ b (x : F b), (m ((p 3).val+(index b).val*(p 1).val+(number b x).val)).val =
    fieldStart (number b) (width b) x

/-- Static separation of a region from the two tables a prefix scan writes. -/
structure Outside (p : Fin 5 → Word w) (B base size : ℕ) : Prop where
  starts : BundleGather.separated base size (p 3).val (B*(p 1).val)
  totals : BundleGather.separated base size (p 4).val B

variable {V H Tag L : Type} {d c n A : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (site : Site V Tag L ≃ Fin n)
variable (old : Arc V H Tag L d c → ℕ)

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L] [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

variable (dd : P.ThickNumbering) (cd : P.BundleNumbering)

/-- Prefix parameters use the two halves of the sorted-width rectangle in
the same port order. Each scan may place its output tables independently. -/
structure RowLayout (s t u : Fin 5 → Word w) (A n d c : ℕ) : Prop where
  scatter : BundleWidthScatter.Layout s A n d c
  thick : BundlePrefixRAM.Layout t (n*d)
  motif : BundlePrefixRAM.Layout u (n*d)
  thickSize : (t 0).val = 2^c*d/4
  motifSize : (u 0).val = pieceCount d c
  thickStride : t 1 = s 3
  motifStride : u 1 = s 3
  thickBase : t 2 = s 4
  motifBase : (u 2).val = (s 4).val+(n*d)*(s 3).val
  keepMotif : Outside t (n*d) (u 2).val ((n*d)*(u 1).val)
  keepThick : Outside u (n*d) (t 2).val ((n*d)*(t 1).val)
  keepStarts : Outside u (n*d) (t 3).val ((n*d)*(t 1).val)
  keepTotals : Outside u (n*d) (t 4).val (n*d)

/-- Public words for a contiguous pair of start rectangles followed by the
two total columns. The input sorted-width rectangle stays at its original
base. The two modes use the same fixed worker. -/
def prefixPublic (s : Fin 5 → Word w) (B d c base : ℕ) (motif : Bool) : Fin 5 → Word w :=
  let block := B*(s 3).val
  let k := if motif then pieceCount d c else 2^c*d/4
  let widths := if motif then (s 4).val+block else (s 4).val
  let starts := if motif then base+block else base
  let totals := if motif then base+2*block+B else base+2*block
  ![Fin.ofNat _ k,s 3,Fin.ofNat _ widths,Fin.ofNat _ starts,Fin.ofNat _ totals]

end CompressorRecords.BundlePrefixGraph

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandWidths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simultaneous demand and thick-wire width columns

After the sorted-width scatter and the two old-field prefix scans, one native
balanced-piece scan materializes all AB widths. It preserves the sorted CD
widths, the original thick-wire widths, and the starts of both old field
families. Thus the AB and CD words for a single term share a bundle and rank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandWidths

open Compression Compression.PackingData BurstRAM PrimedStackRAM BundleLists
open BundlePrefixGraph (Widths Starts )

variable {w B : ℕ}

/-- An old rectangle lies outside each of the new AB output rectangles. -/
def Outside (p : Fin 5 → Word w) (B base length : ℕ) : Prop :=
  ∀ t : Fin 2, base+length ≤ (p (t.natAdd 3)).val ∨ (p (t.natAdd 3)).val + B*(p 1).val ≤ base

/-- Allocate two dense AB rectangles of equal extent, with the total column
already reserved at its supplied address. -/
def packedPublic (total : Word w) (B k start : ℕ) : Fin 5 → Word w :=
  ![Fin.ofNat _ k, Fin.ofNat _ k, total, Fin.ofNat _ start, Fin.ofNat _ (start+B*k)]

end CompressorRecords.DemandWidths

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceIndexedStarts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Public operands for the pair scan, including the four input columns and the base of the
output frames. -/
def pair (input : Fin 4 → Word w) (B : Word w) (m n : ℕ) : Fin 6 → Word w :=
  ![Fin.ofNat _ n,input 0,input 1,input 2,input 3,Fin.ofNat _ (B.val+m+n)]

/-- The input columns end before the workspace and its exclusive end fits in a machine word. -/
structure Space (input : Fin 4 → Word w) (B : Word w) (m n : ℕ) : Prop where
  fits : B.val+capacity m n < 2^w
  reads : ∀ i : Fin 4, (input i).val+(if i.val < 2 then m else n) ≤ B.val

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

/-- Four source columns are packed by a common bundle ordinal, with
independent row strides for the old thick and the AB fields. -/
def columns (thick ab : Fin 5 → Word w) (i : ℕ) : Fin 4 → Word w :=
  ![Fin.ofNat _ ((thick 3).val+i*(thick 1).val), Fin.ofNat _ ((thick 2).val+i*(thick 1).val),
    Fin.ofNat _ ((ab 4).val+i*(ab 1).val), Fin.ofNat _ ((ab 3).val+i*(ab 1).val)]

/-- The AB banks fit in machine addresses, the two row strides accommodate their field counts,
and all four input columns end before the banks. -/
structure Layout (thick ab : Fin 5 → Word w) (rows m n first : ℕ) : Prop where
  fits : first+rows*capacity m n < 2^w
  oldStride : m ≤ (thick 1).val
  newStride : n ≤ (ab 1).val
  oldWidths : (thick 2).val+rows*(thick 1).val ≤ first
  oldStarts : (thick 3).val+rows*(thick 1).val ≤ first
  newWidths : (ab 3).val+rows*(ab 1).val ≤ first
  newStarts : (ab 4).val+rows*(ab 1).val ≤ first

variable {thick ab : Fin 5 → Word w} {rows m n first : ℕ}
variable (L : Layout thick ab rows m n first)

include L

theorem columns_val (i : Fin rows) :
    let p := columns thick ab i.val
    (p 0).val = (thick 3).val+i.val*(thick 1).val ∧ (p 1).val = (thick 2).val+i.val*(thick 1).val ∧
    (p 2).val = (ab 4).val+i.val*(ab 1).val ∧ (p 3).val = (ab 3).val+i.val*(ab 1).val := by
  have := mul_step (stride := (thick 1).val) i.isLt
  have := mul_step (stride := (ab 1).val) i.isLt
  have := L.fits
  obtain ⟨_,_,_,h₀,h₁,h₂,h₃⟩ := L
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩

theorem before (i : Fin rows) (t : Fin 4) :
    ((columns thick ab i.val) t).val+(if t.val < 2 then m else n) ≤ first := by
  have := mul_step (stride := (thick 1).val) i.isLt
  have := mul_step (stride := (ab 1).val) i.isLt
  obtain ⟨h₀,h₁,h₂,h₃⟩ := columns_val L i
  obtain ⟨_,s₀,s₁,b₀,b₁,b₂,b₃⟩ := L
  fin_cases t
  · change ((columns thick ab i.val) 0).val+m ≤ first
    rw [h₀]; omega
  · change ((columns thick ab i.val) 1).val+m ≤ first
    rw [h₁]; omega
  · change ((columns thick ab i.val) 2).val+n ≤ first
    rw [h₂]; omega
  · change ((columns thick ab i.val) 3).val+n ≤ first
    rw [h₃]; omega

end CompressorRecords.ShrinkABSliceTable

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Indexed memory and complete greedy scans

The mutable assignments occupy one word per base vertex. Each fixed-stride
record following those cells contains the assignment's address, the address
of the next record, and the operand pointers read by the native visit. This
layout permits the same fixed instruction table to visit the entire base.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM Compression Compression.SlotGraph

variable {w N width : ℕ} {V A : Type*}

namespace WalkLayout

variable (L : WalkLayout w N width)

/-- Fields beyond the fixed-stride records retain their supplied values. -/
theorem initialMemory_after (ptrs : Fin N → List (Word w)) (outside : Memory w)
    {z : ℕ} (hz : L.limit ≤ z) : L.initialMemory ptrs outside z = outside z := by
  unfold limit at hz
  have hq : N ≤ (z - (L.origin + N)) / (2 + width) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  simp only [initialMemory, ite_eq_right (show ¬z < L.origin by omega),
    ite_eq_right (show ¬z < L.origin + N by omega), dite_eq_right hq.not_gt]

variable {d j : ℕ}

/-- Actual operand addresses of the color visit, in incidence order. -/
def colorOperands (L : WalkLayout w N (2 * d)) (G : SlotGraph V d) (order : V ≃ Fin N)
    (i : Fin N) : List (Word w) := (colorRows G (order.symm i) (L.label ∘ order)).flatten

end WalkLayout
end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyPrepare
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing a greedy vertex record in a fresh burst call

Eight header words in external memory identify the current level's mate,
displacement and assignment arrays, its first record, and the record stride.
One finite instruction table uses the persistent vertex index to initialize_
its label, write the two header fields and emit all operand rows. It returns
the next vertex index. The public slot-number table is independent of the
graph, the current level and the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression

variable {V : Type*} {N w width d : ℕ}

/-- Both directed mate arrays are outside the entire prepared directory. -/
def GraphOutside (L : WalkLayout w N width) (T : PortTables w) (order : V ≃ Fin N) : Prop :=
  ∀ e : V × Fin d, ∀ b ∈ [T.outgoing, T.incoming],
    (b + portNumber order e).val < L.origin ∨ L.limit ≤ (b + portNumber order e).val

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing and reading the current compressor level

The initializer derives both greedy operand directories from the evolving level's
forward and inverse mate arrays. The color reader follows label pointers. The tag
reader additionally uses the zero and outgoing displacement cells already present
in that level. These arrays may occur anywhere outside the current output region.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.WalkLayout

open BurstRAM Compression Compression.SlotGraph

variable {w N width d j : ℕ} {V : Type*}

/-- Existing immutable displacement data for the native tag pass. -/
structure OffsetData (L : WalkLayout w N width) (T : PortTables w) (order : V ≃ Fin N)
    (hw : j ≤ w) (τ : V × Fin d → BitWord j) (m : Memory w) : Prop where
  zero : m T.zero.val = 0
  zeroOutside : T.zero.val < L.origin ∨ L.limit ≤ T.zero.val
  displacement : ∀ e, m ((T.addresses order).displacement e).val = tagWord hw (τ e)
  displacementOutside : ∀ e : V × Fin d, let a := ((T.addresses order).displacement e).val
    a < L.origin ∨ L.limit ≤ a

end CompressorRecords.Greedy.WalkLayout

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedyLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem colorFits (origin n a w : ℕ) (npos : 0 < n) (room : greedyStop origin n a < 2 ^ w) :
    2 * 2 ^ a < 2 ^ w := by
  have h : 2 + 2 * 2 ^ a ≤ n * (2 + 2 * 2 ^ a) := Nat.le_mul_of_pos_left _ npos
  have := bounds origin n a
  unfold offsetBase at *
  omega

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Extract the packing-tag component of an outgoing base port's lane displacement for the
offset assignment. -/
def projectedTag (X : ShrinkingState a g) (e : X.Base × Fin (2 ^ a)) : BitWord (Shrink.J a) :=
  (packingFields a g (X.slots.displacement e)).2.2.1

namespace Run

variable {X : ShrinkingState a g}
  {origin : ℕ}
  {m : Memory w}

theorem address_label {n width : ℕ} (L : WalkLayout w n width) (i : Fin n) :
    CursorRAM.encode w L.origin + CursorRAM.encode w i.val = L.label i := Fin.ext (Nat.add_mod ..).symm

end Run

/-- Read a natural-number label from an indexed word of a greedy assignment column. -/
def column (m : Memory w) (base : Word w) (i : ℕ) : ℕ := (m (base + CursorRAM.encode w i).val).val

theorem greedyStop_eq (origin n a : ℕ) :
    greedyStop origin n a = origin + n * (6 + 3 * 2 ^ a + 4 * WalkLayout.tagCount (2 ^ a)) + 1 := by
  unfold greedyStop zeroCell shiftBase offsetBase
  ring

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scan classifying each old outgoing port

The old port's mate selects two of the six input addresses. During the scan
these addresses and their contents agree with their values in the initial
memory. Each old port receives a bucket and a sorting key in separate output
columns. A complete scan costs nine units per old port, including the call.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- The bucket and the sorting key, respectively, in the original port order. -/
def outAddr (p : Fin 11 → Word w) (t : Fin 2) (i : Word w) : ℕ :=
  (p (t.natAdd 9) + i).val

/-- Select the bucket word or the sort-key word produced by classifying an old outgoing port. -/
def field (p : Fin 11 → Word w) (m : Memory w) (i : Word w) : Fin 2 → Word w :=
  ![bucket p m i, key p m i]

/-- The six initial input addresses can overlap freely. Every output cell
has a unique port and column, disjoint from those input addresses. -/
structure Regions (p : Fin 11 → Word w) (snapshot : Memory w) (N : ℕ) : Prop where
  fits : N ≤ 2 ^ w
  unique : ∀ (t u : Fin 2) (i j : Word w), i.val < N → j.val < N →
    (outAddr p t i = outAddr p u j ↔ t = u ∧ i = j)
  inputs : ∀ (c : Fin 6) (t : Fin 2) (i j : Word w), i.val < N → j.val < N →
    (readAddress p snapshot i c).val ≠ outAddr p t j

/-- The report sequence in increasing old-position order. Every lookup is
expressed directly in the initial external memory. -/
def scanReports (p : Fin 11 → Word w) (snapshot : Memory w) (k : ℕ) : ℕ → List (Report w)
  | 0 => []
  | n+1 => ⟨events p snapshot (Fin.ofNat _ k), some (Fin.ofNat _ (k+1))⟩ ::
      scanReports p snapshot (k+1) n

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkMotifAbsolute
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute role-table identifiers in dense CD piece order

A source port gives its residual lane by division by the old degree and
reduction modulo the lane radix. Append this lane to its normalized CD key
and scatter the resulting word by classified owner and sorted rank. The
preceding rectangle receives the thick wires' auxiliary words. The CD
rectangle has one entry for every motif and no holes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.MotifAbsolute

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData
open BundleLists BundleKeys BundleWidthScatter

variable {w : ℕ}

/-- The first five parameters use the shared scatter layout. The last two
are the old degree and the residual-lane radix. -/
def columns (p : Fin 7 → Word w) : Fin 5 → Word w := fun t ↦ p (t.castAdd 2)

/-- Encode an old port's absolute identifier by appending its residual-lane digit to the
normalized key, using the old degree and lane radix. -/
def payload (p : Fin 7 → Word w) (i key : Word w) : Word w :=
  key*p 6 + BinaryOp.mod.eval (BinaryOp.div.eval i (p 5)) (p 6)

end CompressorRecords.MotifAbsolute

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

/-- The two source rectangles need room for their strides and the destination
needs two cells per motif. Either rectangle can precede or follow the output. -/
structure Layout (B Q : ℕ) (p : Fin 6 → Word w) : Prop where
  columns : (p 0).val = Q
  abStride : Q ≤ (p 1).val
  cdStride : Q ≤ (p 2).val
  abFit : (p 3).val+B*(p 1).val ≤ 2^w
  cdFit : (p 4).val+B*(p 2).val ≤ 2^w
  denseFit : (p 5).val+2*(B*Q) ≤ 2^w
  abApart : (p 3).val+B*(p 1).val ≤ (p 5).val ∨ (p 5).val+2*(B*Q) ≤ (p 3).val
  cdApart : (p 4).val+B*(p 2).val ≤ (p 5).val ∨ (p 5).val+2*(B*Q) ≤ (p 4).val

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

/-- The two rectangle heads and strides are the ones used by the prefix and
balanced-piece passes. The first word is the common number of CD ranks. -/
def operands (cdRows ab : Fin 5 → BurstRAM.Word w) (dense : BurstRAM.Word w) : Fin 6 → BurstRAM.Word w :=
  ![ab 0, ab 1, cdRows 1, ab 3, cdRows 2, dense]

end CompressorRecords.ShrinkTermInputs

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online row planners for the shrinking motif gather and selection

Both phases visit one row per CD occurrence. The packed AB width and offset
rectangles precede the dense pair array, followed by the selected term rows.
The sorted CD widths occupy the second half of the sorted-width rectangle.
The planner obtains its shape scalars and allocation heads from level expressions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermRecipe

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe Compression Compression.PackingData MotifConversion MotifGrid MotifBlocks
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.Compression.PackingData (pieces_arithmetic)

variable (a stride : ℕ) (I : Inputs)

variable {k : Type*} [_root_.Field k] {H' : ℝ} (F : FixedBlock k ShrinkMotif.demandSource ShrinkMotif.demandTarget
  ShrinkMotif.supply (realWidths ShrinkMotif.demandMass) (realWidths ShrinkMotif.supplyMass) (31/16) H')
variable (supply : Fin 8 ≃ Bool × Fin 4)

variable {a} {g w : ℕ} (X : State a (packingLaneBits a g))

variable (pub : Fin 5 → BurstRAM.Word w) (state : BurstRAM.Word w) (mem : Memory w)

/-- The input fields describe the current dyadic state and the already packed
source rectangle. The AB width rectangle starts at the supplied allocator cursor. -/
structure Describes (sorted : Fin 5 → BurstRAM.Word w) (abStart : ℕ) : Prop where
  vertices : I.vertices.eval pub state mem = (N X : BurstRAM.Word w)
  degree : I.degree.eval pub state mem = (2^a : ℕ)
  lanes : I.lanes.eval pub state mem = (2^(packingLaneBits a g) : ℕ)
  residual : I.residualLanes.eval pub state mem = (2^g : ℕ)
  sortedWidth : I.sortedWidth.eval pub state mem = sorted 4
  sortedStride : I.sortedStride.eval pub state mem = sorted 3
  abHead : I.abStart.eval pub state mem = (abStart : BurstRAM.Word w)

end CompressorRecords.ShrinkTermRecipe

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


section Readback

variable {step a shape origin} {g w : ℕ} (X : State a (packingLaneBits a g))
variable {pub : Fin 5 → Word w}
  {state : Word w}
  {m : Memory w}
  {start : ℕ}

local notation "ev" => Expr.eval pub state m

theorem eval_add (x y : Expr) : ev (x.add y) = ev x + ev y := rfl
theorem eval_mul (x y : Expr) : ev (x.mul y) = ev x * ev y := rfl
theorem eval_lit (k : ℕ) : ev (.lit k) = (k : Word w) := rfl

end Readback

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical immediate-preimage rows of a degree refresh

The promoted port keeps its old site ordinal. One reset call per site
writes its owner, the singleton list length and the old identifier in
the corresponding child row. The resulting tables feed the same traversal
reader as the shrinking placement tables. The scan initializes each live
cell explicitly, irrespective of its initial contents.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshPlacement

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

/-- Select the three destination heads from operand positions one, three and five of the
refresh placement packet. -/
def bank (p : Fin 6 → Word w) : Fin 3 → Word w := ![p 1,p 3,p 5]

/-- Word address of one site's entry in the selected owner, length or child array. -/
def cell (p : Fin 6 → Word w) (c : Fin 3) (i : Word w) : Word w := bank p c + i

/-- Value written for this site. The owner and sole child receive its ordinal, and the preimage
length receives one. -/
def value (c : Fin 3) (i : Word w) := if c = 1 then 1 else i

/-- Exact private ticks and three external writes that install the singleton preimage row at
cursor i. -/
def events (p : Fin 6 → Word w) (i : Word w) : List (Event w) :=
  [.tick,.tick,.tick,.tick,.write (cell p 0 i) i,.tick,.tick,.write (cell p 1 i) 1,
   .tick,.tick,.write (cell p 2 i) i,.tick]

/-- The placement worker's write trace and its returned successor cursor i+1. -/
def report (p : Fin 6 → Word w) (i : Word w) : Report w := ⟨events p i,some (i+1)⟩

/-- Consecutive placement reports for the indicated number of sites, starting at cursor k. -/
def log (p : Fin 6 → Word w) (k : ℕ) : ℕ → List (Report w)
  | 0 => []
  | n+1 => report p (Fin.ofNat _ k) :: log p (k+1) n

theorem bounds {p : Fin 6 → Word w} {N : ℕ} (reg : RowRegions p)
    (h₀ : (p 0).val = N) (h₂ : (p 2).val = N) (h₄ : (p 4).val = 1) (c : Fin 3) :
    (bank p c).val+N ≤ 2^w := by
  obtain ⟨hc,hr,hf⟩ := reg
  rw [h₀] at hc; rw [h₂] at hr; rw [h₂,h₄,Nat.mul_one] at hf
  fin_cases c
  · change (p 1).val+N ≤ _; omega
  · change (p 3).val+N ≤ _; omega
  · change (p 5).val+N ≤ _; omega

theorem cell_val {p : Fin 6 → Word w} {N : ℕ} (reg : RowRegions p)
    (h₀ : (p 0).val = N) (h₂ : (p 2).val = N) (h₄ : (p 4).val = 1)
    (c : Fin 3) (i : ℕ) (hi : i<N) :
    (cell p c (Fin.ofNat _ i)).val = (bank p c).val+i := by
  have h := bounds reg h₀ h₂ h₄ c
  rw [cell,Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^w),Nat.mod_eq_of_lt (by omega)]

theorem saved (p : Fin 6 → Word w) (m : Memory w) (i : Word w) (j : ℕ)
    (h : ∀ c, j ≠ (cell p c i).val) : after m (events p i) j = m j := by
  simp [after,events,update,writeMemory,h]

theorem preimage_singleton {N : ℕ} (hN : N ≤ 2^w) (v : Word w) (hv : v.val<N) :
    preimagePrefix id v N = [v] := by
  have mem (x : Word w) : x ∈ preimagePrefix id v N ↔ x=v := by
    rw [BundleLists.mem_preimagePrefix_iff _ _ _ _ hN]
    exact ⟨And.right,fun e ↦ ⟨e ▸ hv,e⟩⟩
  have pair := BundleLists.preimagePrefix_pairwise id v N hN
  cases h : preimagePrefix id v N with
  | nil => have hm := (mem v).2 rfl; simp [h] at hm
  | cons x xs =>
    have hx := (mem x).1 (by simp [h]); subst x
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hy := (mem y).1 (by simp [h]); subst y
      rw [h,List.pairwise_cons] at pair
      exact (lt_irrefl _ (pair.1 v (by simp))).elim

end CompressorRecords.RefreshPlacement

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

open Compression BurstRAM PrimedStackRAM
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (term stride : Word w)

/-- The chronological RAM reports for clearing the new sites' counts and collecting their
old-site preimages. -/
structure Passes (w : ℕ) where
  /-- Reports of the pass that zeros one preimage count per new site. -/
  clear : List (Report w)
  /-- Reports of the pass that appends each old site's identifier to its selected owner's
  preimage row. -/
  collect : List (Report w)

/-- The memory handed to the collection pass after the counts have been cleared. -/
def Passes.middle (p : Passes w) (m : Memory w) := after m (eventLog p.clear)
/-- The memory after the clearing and collection passes have both run. -/
def Passes.final (p : Passes w) (m : Memory w) := after (p.middle m) (eventLog p.collect)

end CompressorRecords.SelectedFinish

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkDemandFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retaining the sorted width and field-start rectangles

The dense demand array and term records can be allocated beyond the old
width tables. Any scan that preserves the preceding addresses then keeps
the six width and field-start columns required by the interval kernels.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkDemandFrame

open Compression Compression.PackingData BurstRAM

variable {w B k q : ℕ}

/-- The two old rectangles have their own strides. The balanced AB rectangle
has one live entry per CD rank. All six columns precede the scratch arena. -/
structure Before (B k q : ℕ) (thick cdRows ab : Fin 5 → BurstRAM.Word w) (head : ℕ) : Prop where
  thickRanks : k ≤ (thick 1).val
  cdRanks : q ≤ (cdRows 1).val
  abRanks : q ≤ (ab 1).val
  thickWidths : (thick 2).val+B*(thick 1).val ≤ head
  thickStarts : (thick 3).val+B*(thick 1).val ≤ head
  cdWidths : (cdRows 2).val+B*(cdRows 1).val ≤ head
  cdStarts : (cdRows 3).val+B*(cdRows 1).val ≤ head
  abWidths : (ab 3).val+B*(ab 1).val ≤ head
  abStarts : (ab 4).val+B*(ab 1).val ≤ head

end CompressorRecords.ShrinkDemandFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Allocation of the shrinking term phase

Following the sorted width and field-start tables, reserve a pair of
words per motif for the inputs and a strided row for each selected term.
One bound on the end of this last region certifies both native segments
and preservation of the six earlier columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermSelection

open BurstRAM Compression.PackingData

variable {w : ℕ}

theorem packed_arena (s : Fin 5 → BurstRAM.Word w) (B d c prefixHead termStride : ℕ)
    (live : pieceCount d c ≤ (s 3).val)
    (afterWidths : (s 4).val+2*(B*(s 3).val) ≤ prefixHead)
    (fits : prefixHead+2*(B*(s 3).val)+2*B+4*(B*pieceCount d c)+(B*pieceCount d c)*termStride < 2^w) :
    let Q := pieceCount d c
    let N := B*Q
    let t := BundlePrefixGraph.prefixPublic s B d c prefixHead false
    let u := BundlePrefixGraph.prefixPublic s B d c prefixHead true
    let abStart := prefixHead+2*(B*(s 3).val)+2*B
    let p := DemandWidths.packedPublic (t 4) B Q abStart
    let dense := Fin.ofNat (2^w) (abStart+2*N)
    let term := Fin.ofNat (2^w) (abStart+2*N+2*N)
    ShrinkDemandGather.Layout B Q (ShrinkTermInputs.operands u p dense) ∧
      ShrinkDemandFrame.Before B (2^c*d/4) Q t u p dense.val ∧
      dense.val+N*2 ≤ term.val ∧ term.val+N*termStride < 2^w := by
  intro Q N t u abStart p dense term
  let extent := B*(s 3).val
  change (s 4).val+2*extent ≤ prefixHead at afterWidths
  change abStart+4*N+N*termStride < 2^w at fits
  have ha : abStart = prefixHead+2*extent+2*B := rfl
  have hq : Q < 2^w := live.trans_lt (s 3).isLt
  have h₁ : (p 0).val = Q := Nat.mod_eq_of_lt hq
  have h₂ : (p 1).val = Q := Nat.mod_eq_of_lt hq
  have h₃ : (p 3).val = abStart := Nat.mod_eq_of_lt (by omega)
  have h₄ : (p 4).val = abStart+N := Nat.mod_eq_of_lt (by omega)
  have hd : dense.val = abStart+2*N := Nat.mod_eq_of_lt (by omega)
  have he : term.val = abStart+2*N+2*N := Nat.mod_eq_of_lt (by omega)
  have ht₁ : (t 1).val = (s 3).val := rfl
  have ht₂ : (t 2).val = (s 4).val := Nat.mod_eq_of_lt (s 4).isLt
  have ht₃ : (t 3).val = prefixHead := Nat.mod_eq_of_lt (show prefixHead < 2^w by omega)
  have hu₁ : (u 1).val = (s 3).val := rfl
  have hu₂ : (u 2).val = (s 4).val+extent := Nat.mod_eq_of_lt (show (s 4).val+extent < 2^w by omega)
  have hu₃ : (u 3).val = prefixHead+extent := Nat.mod_eq_of_lt (show prefixHead+extent < 2^w by omega)
  have hthick : 2^c*d/4 ≤ Q := by change _ ≤ 3*(2^c*d)/4; omega
  have oldFit : prefixHead+2*extent ≤ dense.val := by omega
  have hg₁ : (p 3).val+B*(p 1).val ≤ dense.val := by rw [h₂,h₃,hd]; change abStart+N ≤ _; omega
  have hg₂ : (u 2).val+B*(u 1).val ≤ dense.val := by rw [hu₂,hu₁]; change _ + extent ≤ _; omega
  have hdt : dense.val+2*N ≤ term.val := by omega
  have htf : term.val+N*termStride < 2^w := by omega
  refine ⟨⟨h₁,h₂.ge,hu₁ ▸ live,hg₁.trans dense.isLt.le,hg₂.trans dense.isLt.le,hdt.trans term.isLt.le,
    .inl hg₁,.inl hg₂⟩,⟨ht₁ ▸ hthick.trans live,hu₁ ▸ live,h₂.ge,?_,?_,hg₂,?_,hg₁,?_⟩,?_,htf⟩
  · rw [ht₂,ht₁]; change _+extent ≤ _; omega
  · rw [ht₃,ht₁]; change _+extent ≤ _; omega
  · rw [hu₃,hu₁]; change _+extent ≤ _; omega
  · rw [h₄,h₂,hd]; change abStart+N+N ≤ abStart+2*N; omega
  · simpa only [Nat.mul_comm N 2] using hdt

end CompressorRecords.ShrinkTermSelection

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidthState
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The selected shrinking state's canonical width column

The graph and slot order read by the width writer are those used in the
selected compression branch. The old-arc-indexed split words are mapped to
the outgoing ports of the next state in its stored base order.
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

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.instDecidableEqBase_p1
/-- The shared port lengths agree with the branch's own base and lane cardinals. -/
theorem next_counts :
    let s := levelShape (b := b) X
    let Y := X.shrinkNext B ready sel
    Fintype.card Y.Base*2^b=baseArcs s ∧ Fintype.card Y.Base*2^g*2^b=actualCount s := by
  intro s Y
  change Fintype.card (X.Base×BitWord (packingTagBits (2^a))) * 2^b = _ ∧
    Fintype.card (X.Base×BitWord (packingTagBits (2^a))) * 2^g * 2^b = _
  rw [Fintype.card_prod]
  have card := (Fintype.card_congr (bitWordFinEquiv (packingTagBits (2^a)))).trans (Fintype.card_fin _)
  rw [card]
  exact ⟨rfl,by change _ = (Fintype.card X.Base * (2^packingTagBits (2^a)*2^g))*2^b; ring⟩

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkLevelSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem positions_eq :
    Fintype.card X.Base*2^(packingLaneBits a g) = X.positions := by
  simp only [State.positions,Fintype.card_prod,Fintype.card_congr (bitWordFinEquiv
    (packingLaneBits a g)),Fintype.card_fin]

variable {k : Type*} [_root_.Field k]

theorem levelRate_le_tableFactor (S : BlockSchedule k) (i : Fin S.steps) :
    levelRate (S.degreeExponent i.castSucc) (S.degreeExponent i.succ) ≤ tableFactor S :=
  Finset.le_sup (f := fun j : Fin S.steps => levelRate (S.degreeExponent j.castSucc)
    (S.degreeExponent j.succ)) (Finset.mem_univ i)

end CompressorRecords.ShrinkLevelSpace

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockGroups
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Windows for source runs in the online descriptor script

Each native source trace occupies a contiguous range in the fixed block.
The windows identify the worker for each visit and its ordinal among all
the heterogeneous substeps. They can be applied to the source packets
without numbering the repeated instances of the same instruction table by hand.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockGroups

open PhaseRecipe BlockPlanner Compression

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

theorem split_groups (ls : List (List Visit)) (j : Fin ls.length) :
    ls.flatten = (ls.take j.val).flatten ++ ls[j.val] ++ (ls.drop (j.val+1)).flatten := by
  have split : ls = ls.take j.val ++ ls[j.val] :: ls.drop (j.val+1) := by
    simpa only [List.drop_eq_getElem_cons j.isLt] using (List.take_append_drop j.val ls).symm
  exact (congrArg List.flatten split).trans
    (by simp only [List.flatten_append,List.flatten_cons,List.append_assoc])

end CompressorRecords.BlockGroups

end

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

/-- One online script visit together with its source memory and native worker reports. -/
abbrev Packet (A : Script) (w : ℕ) := SourceWalk.Packet (Visit A w) w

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

variable {w : ℕ}
  {A : Script}
  {visits : List BlockPlanner.Visit}
variable (L : Layout) (base : Word w) (t : ℕ)

/-- Absolute calendar ordinal of a phase in block repetition `t`, including the initialization
prefix. -/
def ordinal (phase : Fin A.size) := A.initial.length+t*A.block.length+(phase.val-A.initial.length)

end CompressorRecords.BlockPlanner.Window

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPublishedHeadWindows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing consecutive header writes at their block ordinals

The emitted source reports determine both the frame at every intermediate
visit and the physical branch tapes. The global fixed catalog supplies a
uniform clock for the six-instruction publishers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PublishedHeads

open BurstRAM DescriptorSpace BlockPlanner PhaseRecipe SourceTransport Schedule
open scoped Fin.CommRing


variable {w N : ℕ}

/-- One publication visit per consecutive header field, using the corresponding right-hand-side
expression. -/
def fieldVisits (step offset : ℕ) (rhs : Fin N → Expr) : List Visit :=
  List.ofFn fun j ↦ publish (LevelFields.address step (offset+j.val)) (rhs j)

end CompressorRecords.PublishedHeads

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyVisitWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Planner visit implementing a greedy stage at the specified level and scratch origin. -/
def visit (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr) : Stage → BlockPlanner.Visit
  | .extract => GreedyLevelPlan.extractShifts shape step a origin
  | .zero => GreedyLevelPlan.publishZero shape step a origin
  | .colorPrepare => GreedyLevelPlan.colorPrepare shape step a origin
  | .colorRead => GreedyLevelPlan.colorRead step a origin
  | .tagPrepare => GreedyLevelPlan.tagPrepare shape step a origin
  | .tagRead => GreedyLevelPlan.tagRead step a origin

variable {w a g z : ℕ}
  {X : GreedyArena.ShrinkingState a g}
  {m : Memory w}

/-- Empty choice tapes for the deterministic greedy calls, with one tape per row visited by the
stage. -/
def choices (X : GreedyArena.ShrinkingState a g) : Stage → List (List Bool)
  | .extract => List.replicate (Fintype.card X.Base * 2^a) []
  | .zero => [[]]
  | _ => List.replicate (Fintype.card X.Base) []

end CompressorRecords.GreedyVisit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedStage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
open scoped Fin.CommRing Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))
variable (term stride selectors : Word w)
  (p₀ : Fin 14 → Word w)

/-- Report groups in actual execution order. -/
structure Passes (w : ℕ) where
  /-- The reports that accumulate the two layout scores and compare them to select a layout. -/
  scores : List (Report w)
  /-- The reports of placing old sites using the layout selected by the preceding score
  comparison. -/
  positions : List (Report w)
  /-- The reports that construct absolute A, B, D, and CD demand records from the selected
  placement and old incidence. -/
  roles : List (Report w)

/-- The memory containing the completed score accumulators and layout selection. -/
def Passes.afterScores (p : Passes w) (m : Memory w) := after m (eventLog p.scores)
/-- The memory handed to the role scan after writing the selected old-site placements. -/
def Passes.afterPositions (p : Passes w) (m : Memory w) := after (p.afterScores m) (eventLog p.positions)
/-- The memory after scoring, site placement, and absolute role construction in chronological
order. -/
def Passes.final (p : Passes w) (m : Memory w) := after (p.afterPositions m) (eventLog p.roles)
/-- Concatenate the score, position, and role reports in their execution order. -/
def Passes.all (p : Passes w) := (p.scores++p.positions)++p.roles

end CompressorRecords.SelectedStage

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCopyIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Copying the six incidence columns into the next level

The worker copies one external word per call. Each column starts at cursor zero
and stops after its populated rows. The three base columns therefore copy only
base ports, even when the actual columns have many more lane positions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CopyIncidence

open BurstRAM BurstRAM.PrivateRAM Compression PrimedStackRAM PhaseRecipe
open scoped Fin.CommRing

variable {w a l : ℕ}

/-- The scheduled worker that copies one external incidence word per call. -/
abbrev copyPass : Schedule.Pass := ⟨_,_,_,template LiveAuxiliaryHeaders.copyWord 7⟩

/-- The copy worker's public bank, containing zero followed by the source and destination
column bases. -/
def copyPublic (src dst : Word w) : Fin 3 → Word w := ![0, src, dst]

/-- The copy cursor adds a word offset to each array head. -/
def cell (base : Word w) (j : ℕ) : ℕ := (base + (j : Word w)).val

abbrev program (src dst : Word w) := (copyPass.table.instantiate w (copyPublic src dst)).program

/-- The report returned by the native one-word copy. -/
def row (src dst : Word w) (j : ℕ) (m : Memory w) : Report w :=
  (execute (program src dst) 12 ((program src dst).start (j : Word w)) m []).getD ⟨[],none⟩

/-- Chronological reports of one column, beginning at an arbitrary row. -/
def scan (src dst : Word w) : ℕ → ℕ → Memory w → List (Report w)
  | _, 0, _ => []
  | k, n+1, m =>
    let r := row src dst k m
    r :: scan src dst (k+1) n (after m r.events)

/-- The populated length of an incidence column, counting base ports for the first three
columns and actual ports for the other three. -/
def rows (X : State a l) (c : Fin 6) : ℕ :=
  if c.val < 3 then Fintype.card X.Base * 2^a else X.positions * 2^a

theorem actual_rows (X : State a l) :
    X.positions * 2^a = Fintype.card X.Base * 2^l * 2^a := by
  rw [State.positions,Fintype.card_prod,Fintype.card_congr (bitWordFinEquiv l),Fintype.card_fin]

theorem rows_le_slots (X : State a l) (c : Fin 6) : rows X c ≤ X.positions * 2^a := by
  unfold rows
  split
  · rw [actual_rows]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l))
  · exact le_rfl

end CompressorRecords.CopyIncidence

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

theorem addr_val (base i : ℕ) (fit : base+i < 2^w) :
    ((base : Word w)+(i : Word w)).val = base+i := by
  rw [← Nat.cast_add]
  exact Nat.mod_eq_of_lt fit

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPlacementTrace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packed placement arrays and the native degree - refresh trace

The owner, count and singleton preimage columns occupy three consecutive arrays.
Each source report writes the three cells of its ordinal and returns the next
ordinal. Thus a complete scan writes every address in the placement arena.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshPlacement

open BurstRAM SourceTransport
open scoped Fin.CommRing

/-- Sizes and addresses of the three packed placement columns. -/
def packed (w start N : ℕ) : Fin 6 → Word w :=
  ![N, start, N, (start + N : ℕ), 1, (start + 2 * N : ℕ)]

end CompressorRecords.RefreshPlacement

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLevelOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Slot of the elementary kernel in one block of the online calendar. -/
def PassOrigin.ordinal {a g b n : ℕ} {X : State a g} {p : StatePass R X b n} :
    PassOrigin B f hf p → ℕ
  | .shrink i .. => i.val
  | .refresh .. => S.steps

end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceProgress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local progress of the transposed AB scans

A bundle can be visited at a fixed count, interval or incidence ordinal
after any number of calls on other bundles. Its input fields and its own bank
suffice to continue the three stages from their verified prefixes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.IndexedStarts

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SliceRAM SliceSchedule

variable {w : ℕ}

/-- The address belongs to one bundle's contiguous bank for the given old and new field counts. -/
def BankAt (B : Word w) (m n x : ℕ) : Prop := B.val ≤ x ∧ x < B.val+capacity m n

/-- The first `k` words of this bundle's slice bank have been reset to zero. -/
def Cleared (B : Word w) (k : ℕ) (mem : Memory w) : Prop := ∀ i < k, mem (B.val+i) = 0

/-- For the first `k` old/new field pairs, memory records each intersection length and both
offsets whenever that length is positive. -/
structure Frames (B : Word w) (old new : List ℕ) (k : ℕ) (mem : Memory w) : Prop where
  lengths : ∀ j, j < k → (mem (B.val+old.length+new.length+3*j+2)).val = (sliceAt old new j).length
  offsets : ∀ j, j < k → 0 < (sliceAt old new j).length →
    (mem (B.val+old.length+new.length+3*j)).val = (sliceAt old new j).sourceOffset ∧
    (mem (B.val+old.length+new.length+3*j+1)).val = (sliceAt old new j).targetOffset

end CompressorRecords.IndexedStarts

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External accesses in the shrinking slot preparation and column copies

Every preparation call has one external write and no reads. Each copy call
reads one live source cell and writes the corresponding destination cell.
The resulting bounds apply to every individual source segment of the
twenty-two-visit program when the directory and output scans have their
respective event bounds.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords (addr_val)

variable {w : ℕ}

namespace CopyIncidence

open Compression

def copyEvents (src dst i : Word w) (m : Memory w) : List (Event w) :=
  [.tick,.tick,.tick,.tick,.tick,.read (src+i) (m (src+i).val),.tick,.tick,
    .write (dst+i) (m (src+i).val),.tick,.tick]

theorem column_val (base : Word w) (i : ℕ) (fit : base.val+i < 2^w) :
    (base+(i : Word w)).val = base.val+i := by
  have hb : (base.val : Word w) = base := Fin.ext (Nat.mod_eq_of_lt base.isLt)
  simpa only [hb] using addr_val (w := w) base.val i fit

end CopyIncidence

end CompressorRecords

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

open Compression BurstRAM ShrinkMotif
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))
variable (dense term stride selectors : Word w)
  (p₀ : Fin 14 → Word w)
variable (cap : ℕ)
  (before : Memory w)
  (terms : List (Report w))

/-- The post-term reports of this level, with both the selected layout and child lists. -/
structure Construction (w : ℕ) where
  /-- The score, placement, and role passes executed on the memory containing the admitted term
  rows. -/
  placed : SelectedStage.Passes w
  /-- The passes that clear and collect the child preimages of the chosen placement. -/
  children : SelectedFinish.Passes w

/-- The memory after applying the placement passes and then the child-preimage passes to the
term pass's output. -/
def Construction.final (r : Construction w) (m : Memory w) := r.children.final (r.placed.final m)

/-- The chronological reports of placement followed by the child-directory clearing and
collection scans. -/
def Construction.reports (r : Construction w) := r.placed.all ++ (r.children.clear ++ r.children.collect)

end CompressorRecords.ChosenGeometry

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

variable {N w p r k : ℕ}

/-- The setup expressions evaluate to the row's three pointers and the external header fits the
address space and records the payload length. For a nonempty slice, its two offset words
agree with the setup's orientation. -/
structure Row.Recorded (row : Row) (s : Setup) (pub : Fin 5 → Word w)
    (state : Word w) (mem : Memory w) : Prop where
  source : s.source.eval pub state mem = (row.source : Word w)
  destination : s.destination.eval pub state mem = (row.destination : Word w)
  frame : s.frame.eval pub state mem = (row.frame : Word w)
  frameFit : row.frame + 2 < 2 ^ w
  length : (mem (row.frame + 2)).val = row.bits.length
  offsets : 0 < row.bits.length → (mem row.frame).val =
      (if s.reverse then row.targetOffset else row.sourceOffset) ∧
    (mem (row.frame + 1)).val = (if s.reverse then row.sourceOffset else row.targetOffset)

end PairSimulation.ResidentColumn

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkOldHalfAddresses
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

namespace PairSimulation.ShrinkOldHalves

open Compression Compression.PackingData LocalHistory NodeArguments BurstRAM
open scoped Fin.CommRing

variable {a g w endAddr : ℕ} (X : State a (packingLaneBits a g))
local notation "P" => X.packingData
local notation "old" => X.packingData.oldWireNetwork X.packingWidth
local notation "I" => X.packingInputIso

/-- Packed position at the chosen end of the old directed arc. -/
noncomputable def position (e : (old).Edge) : Bool → (old).Site
  | false => sourcePosition e
  | true => sourcePosition ((P).actual e)

/-- The slot of this directed arc at the original child. At the incoming
end the forward incidence column gives the destination slot. -/
noncomputable def slot (e : (old).Edge) : Bool → Fin (2 ^ a)
  | false => ((I).edge e).2
  | true => (X.slots.actualGraph.target ((I).edge e)).2

/-- Private address of an old directed arc's chosen half, obtained from the corresponding old
site, its DFS node, and its oriented slot. -/
noncomputable def address (A : Arena) (nodes : X.network.Site → ℕ)
    (e : (old).Edge) (dir : Bool) : ℕ :=
  let u := (I).site (position X e dir)
  A.fieldAddress X u (nodes u) dir (slot X e dir)

/-- Independent word of the packed half-assignment. -/
noncomputable def halfWord (e : (old).Edge) : (dir : Bool) → (old).Half (position X e dir) →
    Fin (X.packingWidth e) → Bool
  | false, z => z.1 e rfl
  | true, z => z.2 e rfl

theorem incoming_congr {u : X.network.Site} (z : X.network.Half u)
    {e f : X.network.Edge} (he : e = f) (h : u = X.network.dst e) (h' : u = X.network.dst f) :
    List.ofFn (z.2 e h) = List.ofFn (z.2 f h') := by cases he; rfl


variable (layout : Bool)
local notation "Site" => Compression.Site X.Base (BitWord (packingTagBits (2 ^ a))) (BitWord g)

variable {A : Arena} {nodes : X.network.Site → ℕ} {priv : Word w → Word w}

/-- Select the A site at the source end of the AB demand and the B site at its target end. -/
noncomputable def abSite (m : (P).Motif) : Bool → Site
  | false => (P).roleA m
  | true => (P).roleB m

theorem abPlaced (m : (P).Motif) (dir : Bool) (t : (P).ThickFiber ((P).bundle m)) :
    abSite X m dir = (P).placement layout (position X t.1.1 dir) := by
  cases dir with
  | false => exact (congrArg Prod.fst t.2.symm).trans ((P).place_thick_source layout t.1).symm
  | true =>
    exact (congrArg (fun b ↦ ((P).siteGraph.target b).1) t.2.symm).trans
      ((P).place_thick_target layout t.1).symm

/-- Source or target bits to be copied by the AB slice loop, in original
thick-wire coordinates. -/
noncomputable def abData (m : (P).Motif) (dir : Bool)
    (x : (P).PlacedHalf X.packingWidth layout (abSite X m dir))
    (t : (P).ThickFiber ((P).bundle m)) : Fin (X.packingWidth t.1.1) → Bool :=
  halfWord X t.1.1 dir (x _ (abPlaced X layout m dir t))

/-- The unsplit C endpoint is incoming precisely when the old source is thick. -/
noncomputable def cDirection (m : (P).Motif) : Bool :=
  decide ((P).thick (sourcePosition m.1))

namespace Physical

open CompressorRecords CompressorRecords.PhaseRecipe BurstRAM.PrivateRAM
open CompressorRecords.PortRefresh.ArgumentAddress

/-- Divide an oriented port by the degree to recover its site ordinal, then assemble the node
address, arena, and width-prefix inputs for the field reader. -/
def Header.input (H : Header) (degree : ℕ) (port : Expr) : Input :=
  let ord := port.div (.lit degree)
  ⟨H.arenaBase, H.arenaStride, H.layerBase.add (H.layerStride.mul ord),
    ord, H.actualIn, H.width⟩

/-- Compute the pointer using only the row's old arc ID, stage pointers and
the fixed-degree prefix of actual widths. -/
def Header.field (H : Header) (degree : ℕ) (arc : Expr) (dir : Bool) : Expr :=
  let p := H.port arc dir
  PortRefresh.ArgumentAddress.field degree (H.input degree p) dir (p.mod (.lit degree))

variable (H : Header)
  (A : Arena)
variable (layer stride : ℕ) (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)

theorem target_port (e : (old).Edge) :
    (((I).site (position X e true)), slot X e true) =
      X.slots.actualGraph.target ((I).edge e) := Prod.ext ((I).dst e) rfl

theorem unpack (x d : Word w) (hi lo : ℕ)
    (h : x.val = hi * d.val + lo) (hl : lo < d.val) :
    (BinaryOp.div.eval x d).val = hi ∧ (BinaryOp.mod.eval x d).val = lo := by
  have q : x.val / d.val = hi := by
    rw [h, Nat.mul_comm hi, Nat.mul_add_div (Nat.zero_lt_of_lt hl),
      Nat.div_eq_of_lt hl, Nat.add_zero]
  exact ⟨(Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)).trans q,
    (Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt)).trans (h ▸ Nat.mul_add_mod_of_lt hl)⟩

theorem word_of_val {x : Word w} {n : ℕ} (h : x.val = n) : x = CursorRAM.encode w n := by
  subst n
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt).symm

end Physical

end PairSimulation.ShrinkOldHalves

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkABFrameAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical pointers for the AB operand copies

The resident map supplies its dense motif ordinal. Dividing this by the
number of AB pieces selects a thick-wire list, in the order actually written
by the preimage scan. Its old arc ID locates the independent child half. The
rank at that same ID selects the source-major slice frame in the bundle bank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkAB.Physical

open Compression Compression.PackingData CompressorRecords CompressorRecords.PhaseRecipe
open BurstRAM BurstRAM.PrivateRAM BundleLists ShrinkSliceArrays
open scoped Fin.CommRing

/-- Quotient of the dense motif ordinal by the fixed number of pieces in each bundle. -/
def Header.bundle (h : Header) (pieces : ℕ) := h.motif.div (.lit pieces)

/-- The row contains original old arc IDs in append order. -/
def Header.arc (h : Header) (pieces index : ℕ) : Expr :=
  .load ((h.lists.add ((h.bundle pieces).mul h.listStride)).add (.lit index))

/-- Address the three-word AB frame at the old arc's stored rank and the motif's piece number,
after the bundle's two width arrays. -/
def Header.frame (h : Header) (count pieces index : ℕ) : Expr :=
  let rank := Expr.load (h.rankBase.add (h.arc pieces index))
  let bank := h.banks.add ((h.bundle pieces).mul (.lit (IndexedStarts.capacity count pieces)))
  (bank.add (.lit (count + pieces))).add
    ((Expr.lit 3).mul ((rank.mul (.lit pieces)).add (h.piece pieces)))

variable {w a g : ℕ} (X : State a (packingLaneBits a g))

/-- Classical equality on old base vertices for the thick-arc fiber and its ordinal
enumeration. -/
noncomputable local instance instDecidableEqBase : DecidableEq X.Base := Classical.decEq _

variable (h : Header) (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)
variable (q : Fin 6 → Word w) (s : Fin 5 → Word w) (first dest : ℕ)

theorem of_val {x : Word w} {n : ℕ} (h : x.val = n) : x = CursorRAM.encode w n := by
  subst n
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt).symm

theorem unpack {x y : Word w} {u v : ℕ} (eqn : x.val = u * y.val + v) (lo : v < y.val) :
    (BinaryOp.div.eval x y).val = u ∧ (BinaryOp.mod.eval x y).val = v := by
  have q : x.val / y.val = u := by
    rw [eqn, Nat.mul_comm u, Nat.mul_add_div (Nat.zero_lt_of_lt lo),
      Nat.div_eq_of_lt lo, Nat.add_zero]
  exact ⟨(Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)).trans q,
    (Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt)).trans (eqn ▸ Nat.mul_add_mod_of_lt lo)⟩

variable {q s first dest}
variable (m : X.packingData.Motif)
variable (arcFit : Fintype.card X.Base * 2 ^ (packingLaneBits a g) * 2 ^ a ≤ 2 ^ w)
variable (bucketFit : (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a +
  (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a ≤ 2 ^ w)
variable (pieceFit : pieceCount (2 ^ a) (Shrink.colors a) < 2 ^ w)

variable (i : Fin (2 ^ (Shrink.colors a) * 2 ^ a / 4))

open _root_.OAI.Computability.VPVNP.CompressorRecords (row_fits)


variable {thick ab : Fin 5 → Word w}

theorem enc_add (x y : ℕ) : CursorRAM.encode w x + CursorRAM.encode w y =
    CursorRAM.encode w (x + y) := Fin.ext (Nat.add_mod x y _).symm

theorem enc_mul (x y : ℕ) : CursorRAM.encode w x * CursorRAM.encode w y =
    CursorRAM.encode w (x * y) := Fin.ext (Nat.mul_mod x y _).symm


/-- The static pointer program for one frame in the thick-wire row. -/
def Header.setup (H : Header) (degree oldCount pieceCount : ℕ) (dir : Bool) (idx : ℕ) :
    ResidentColumn.Setup :=
  ⟨H.oldHalf.field degree (H.arc pieceCount idx) dir, H.destination,
    H.frame oldCount pieceCount idx, false⟩

end PairSimulation.ShrinkAB.Physical

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCDFieldAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply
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

/-- Runtime operands for finding the CD demand's old arc and choosing the correct private half
at C or D. -/
structure Header where
  /-- The shared bundle lists, ranks, motif ordinal, and old half-wire geometry used by the CD
  lookup. -/
  fields : ShrinkAB.Physical.Header
  /-- Number of classified owner rows. Half this count is the displacement to the CD half of
  the row rectangle. -/
  owners : Expr
  /-- Head of the array of old-site thickness flags used to orient the two CD endpoints. -/
  thickness : Expr

/-- CD rows occupy the second half of the classified row rectangle. -/
def Header.row (H : Header) (pieces : ℕ) : Expr :=
  let b := (H.owners.div (.lit 2)).add (H.fields.bundle pieces)
  H.fields.lists.add (b.mul H.fields.listStride)

/-- Read an old arc ID at a fixed column of the selected bundle's CD row. -/
def Header.candidate (H : Header) (pieces index : ℕ) : Expr :=
  .load ((H.row pieces).add (.lit index))

/-- A nonzero modular difference divided by itself is one. A zero
difference divided by itself is zero, including at the largest word. -/
def equal (x y : Expr) : Expr :=
  let z := x.sub y
  (Expr.lit 1).sub (z.div z)

/-- Keep the candidate's arc ID exactly when its stored rank equals the motif's piece number,
and return zero otherwise. -/
def Header.select (H : Header) (pieces index : ℕ) : Expr :=
  let id := H.candidate pieces index
  let rank := Expr.load (H.fields.rankBase.add id)
  (equal rank (H.fields.piece pieces)).mul id

/-- Sum the rank-filtered CD row entries to recover the old arc ID at the selected piece. -/
def Header.arc (H : Header) (pieces : ℕ) : Expr :=
  PortRefresh.ArgumentAddress.sum ((List.finRange pieces).map fun i ↦ H.select pieces i.val)

/-- Read the thickness flag of the old source site, whose ordinal is the selected CD arc ID
divided by the old degree. -/
def Header.flag (H : Header) (degree pieces : ℕ) : Expr :=
  .load (H.thickness.add ((H.arc pieces).div (.lit degree)))

/-- C follows the incoming half when its old source is thick. D follows
the complementary half. Each source address uses the numbered child arena. -/
def Header.field (H : Header) (degree pieces : ℕ) (atD : Bool) : Expr :=
  let arc := H.arc pieces
  let flag := H.flag degree pieces
  let incoming := if atD then (Expr.lit 1).sub flag else flag
  let out := H.fields.oldHalf.field degree arc false
  let inc := H.fields.oldHalf.field degree arc true
  (incoming.mul inc).add (((Expr.lit 1).sub incoming).mul out)

variable {a g w : ℕ} (X : State a (packingLaneBits a g))
local notation "d" => 2 ^ a
local notation "bundles" => (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * d

/-- Classical equality of base vertices used in the classified CD fiber lookup. -/
noncomputable local instance instDecidableEqBase : DecidableEq X.Base := Classical.decEq _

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

include owners nrows twoFits in
theorem half_count :
    (H.owners.div (.lit 2)).eval pub state mem = CursorRAM.encode w bundles := by
  change Fin.ofNat _ ((H.owners.eval pub state mem).val / ((2 : Word w).val)) = _
  rw [owners, nrows, show (2 : Word w).val = 2 from Nat.mod_eq_of_lt twoFits]
  rw [← Nat.mul_two, Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem equal_eval (x y : Expr) :
    (equal x y).eval pub state mem =
      if x.eval pub state mem = y.eval pub state mem then 1 else 0 := by
  let z := x.eval pub state mem - y.eval pub state mem
  change 1 - (Fin.ofNat _ (z.val / z.val) : Word w) = _
  by_cases eqn : x.eval pub state mem = y.eval pub state mem
  · have hz : z = 0 := sub_eq_zero.mpr eqn
    simp [hz, eqn]
  · have hz : z ≠ 0 := fun h ↦ eqn (sub_eq_zero.mp h)
    have pos : 0 < z.val := Nat.pos_of_ne_zero (fun h ↦ hz (Fin.ext h))
    simp only [ite_eq_right eqn, Nat.div_self pos]
    exact sub_self _

theorem sum_eval (xs : List Expr) :
    (PortRefresh.ArgumentAddress.sum xs).eval pub state mem =
      (xs.map fun e ↦ e.eval pub state mem).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.eval pub state mem + (PortRefresh.ArgumentAddress.sum xs).eval pub state mem = _
    rw [ih]; rfl


namespace Published

/-- Read the external word at a fixed scalar offset from the runtime old-level header address. -/
def load (old : Expr) (offset : ℕ) : Expr := .load (old.add (.lit offset))

/-- Level header offsets 0, 1 and 2 give the old base, degree and lane counts.
The original bucket owner and appended-ID rectangles determine the count of
classified buckets and the preceding thickness column. -/
def header (a : ℕ) (old motif arenaBase arenaStride destination : Expr) : Header :=
  let oldSites := (load old 0).mul (load old 2)
  let oldSlots := oldSites.mul (load old 1)
  let owner := load old 44
  let ids := load old 46
  let child : ShrinkOldHalves.Physical.Header :=
    ⟨arenaBase, arenaStride, load old 14, load old 15, load old 57, load old 58, load old 59⟩
  let ab : ShrinkAB.Physical.Header :=
    ⟨child, motif, ids, .lit (ShrinkRankSpace.cap a), load old 45, load old 43, destination⟩
  ⟨ab, ids.sub (owner.add ((Expr.lit 2).mul oldSlots)), owner.sub ((Expr.lit 3).mul oldSites)⟩

end Published

end PairSimulation.ShrinkCD

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCallFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem cast_val (v : Word w) : (v.val : Word w) = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)

theorem word_of_val {v : Word w} {n : ℕ} (h : v.val = n) : v = (n : Word w) :=
  h ▸ (cast_val v).symm

end PairSimulation.ShrinkCallFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkOldTableTransfer
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
variable {mem out : Memory w}
  {origin : ℕ}
variable {D : ℕ → Prop}

noncomputable local instance instDecidableEqBase_1_p1 : DecidableEq X.Base := Classical.decEq _

theorem column_agree {base i : Word w} {length : ℕ}
    (fit : base.val + length ≤ 2 ^ w) (index : i.val < length)
    (agree : SourceTransport.Agree D mem out)
    (cells : ∀ z, base.val ≤ z → z < base.val + length → D z) :
    out (base + i).val = mem (base + i).val := by
  apply (agree _ _).symm
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  exact cells _ (Nat.le_add_right ..) (Nat.add_lt_add_left index _)

end PairSimulation.ShrinkCallHeader

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotCopyLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The native copy worker scans exactly the initialized part of each output column. -/
theorem shrink_rows (baseRows : Fintype.card Y.Base*2^a = baseArcs s)
    (laneRows : Fintype.card Y.Base*2^l*2^a = actualCount s) (c : Fin 6) :
    rows Y c = if c.val < 3 then baseArcs s else actualCount s := by
  simp only [rows, State.positions, Fintype.card_prod, Fintype.card_congr (bitWordFinEquiv l),
    Fintype.card_fin, baseRows, laneRows]

end CompressorRecords.CopyIncidence

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCallDemandCells
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The four demand endpoints of a resident shrinking map

The assembled AB word uses the demand-bit repartition of the old thick arcs.
The two unsplit CD endpoints remain in their old child packets. Reading these
four bit strings supplies exactly the local demand argument of the six-party
matrix; an endpoint absent at the chosen party has width zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkCallDemandCells

open Compression Compression.PackingData Compression.ShrinkMotif
open NetworkKernel BurstRAM MotifEntry CompressorRecords
open scoped Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

/-- Classical equality of base vertices for identifying the old sites assigned to each demand
endpoint. -/
noncomputable local instance instDecidableEqBase_r7b6507_1 : DecidableEq X.Base := Classical.decEq _
variable (layout : Bool) (m : X.packingData.Motif) (party : Fin 6)

theorem input_bits {n : ℕ} (bits : Fin n → Bool) (i : Fin n) :
    inputBits ((RAMSerialization.wordBits n).symm bits) i = bits i := by
  rw [inputBits, LiveHeader.testBit_wordBits, Equiv.apply_symm_apply]

end PairSimulation.ShrinkCallDemandCells

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Private argument addresses of surviving wire endpoints

A surviving row supplies the numerical port at its selected endpoint.
Division by the output degree recovers the site ordinal and remainder
recovers the slot. The private packet node is a separate runtime operand.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingAddress

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData
open CompressorRecords CompressorRecords.PhaseRecipe CompressorRecords.PortRefresh.ArgumentAddress
open ShrinkOldHalves.Physical _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingOperands NodeArguments
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkOldHalves.Physical (unpack)
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkOldHalves.Physical (word_of_val)

/-- Use the oriented port for both the site ordinal and the slot in the resident packet. -/
def field (degree : ℕ) (H : Header) (node : Expr) (dir : Bool) (port : Expr) : Expr :=
  let args := { H.input degree port with node := node }
  PortRefresh.ArgumentAddress.field degree args dir (port.mod (.lit degree))

end PairSimulation.ShrinkSurvivingAddress

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingPointers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Runtime pointers for surviving supply slices

The motif ordinal addresses a dense table of original CD arc numbers.
Recover the old base and lane, insert the role and subdivision digits, and
read the appropriate endpoint in the inverse sorted-field table. Removing
the direction digit gives the next state's actual port number.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingPointers

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData
open CompressorRecords CompressorRecords.PhaseRecipe CompressorRecords.ShrinkSliceSweep
open ShrinkSurvivingFrames
open scoped Fin.CommRing

variable {w : ℕ} (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)

/-- Insert the role and subdivision between the old CD base and its absolute lane. -/
def Inputs.arc (H : Inputs) (subdiv : Fin 4 → ℕ) (t : Fin 4) (j : Fin (subdiv t)) : Expr :=
  let abs := H.absolute
  let base := (abs.div H.lanes).add (H.oldBases.mul (.lit t.val))
  let key := (base.mul (.lit (∑ i, subdiv i))).add (.lit j.val)
  (key.mul H.lanes).add (abs.mod H.lanes)

/-- Read a sorted endpoint from the inverse table at the two-field arc address. -/
def Inputs.rect (H : Inputs) (subdiv : Fin 4 → ℕ) (t : Fin 4)
    (j : Fin (subdiv t)) (dir : Bool) : Expr :=
  let field := ((H.arc subdiv t j).mul (.lit 2)).add (.lit dir.toNat)
  .load (H.inverseHead.add field)

/-- The sorted rows interleave outgoing and incoming owners at each site. -/
def port (degree : ℕ) (rect : Expr) : Expr :=
  let site := (rect.div (.lit degree)).div (.lit 2)
  (site.mul (.lit degree)).add (rect.mod (.lit degree))

variable {pub state mem}

theorem eval_divmod (x y : Expr) {n d : ℕ} (hx : (x.eval pub state mem).val = n)
    (hy : (y.eval pub state mem).val = d) :
    (x.div y).eval pub state mem = ((n / d : ℕ) : Word w) ∧
      (x.mod y).eval pub state mem = ((n % d : ℕ) : Word w) := by
  change Fin.ofNat _ ((x.eval pub state mem).val / (y.eval pub state mem).val) = _ ∧
    Fin.ofNat _ ((x.eval pub state mem).val % (y.eval pub state mem).val) = _
  rw [hx, hy]
  exact ⟨rfl, rfl⟩

variable (H : Inputs)

/-- Removing the side bit from a represented sorted endpoint returns its
site-major slot ID. This calculation uses the actual word divisions. -/
theorem port_eval (rect : Expr) (degree site : ℕ) (side : Bool) (slot : Fin degree)
    (hd : degree < 2 ^ w) (htwo : 2 < 2 ^ w)
    (stored : (rect.eval pub state mem).val = (2 * site + side.toNat) * degree + slot.val) :
    (port degree rect).eval pub state mem = ((site * degree + slot.val : ℕ) : Word w) := by
  let owner := 2 * site + side.toNat
  have hlen : ((Expr.lit degree).eval pub state mem).val = degree := Nat.mod_eq_of_lt hd
  have ho : ((rect.div (.lit degree)).eval pub state mem).val = owner := by
    have hs := (eval_divmod rect (.lit degree) stored hlen).1
    have quotient : (owner * degree + slot.val) / degree = owner := by
      rw [Nat.mul_comm owner, Nat.mul_add_div (Nat.zero_lt_of_lt slot.isLt),
        Nat.div_eq_of_lt slot.isLt, Nat.add_zero]
    rw [show (rect.div (.lit degree)).eval pub state mem = _ from hs, quotient]
    exact Nat.mod_eq_of_lt (by
      have hle := Nat.div_le_self (owner * degree + slot.val) degree
      rw [quotient] at hle
      exact hle.trans_lt (stored ▸ (rect.eval pub state mem).isLt))
  have hmod := (eval_divmod rect (.lit degree) stored hlen).2
  have hs := (eval_divmod (rect.div (.lit degree)) (.lit 2) ho
    (show ((Expr.lit 2).eval pub state mem).val = 2 from Nat.mod_eq_of_lt htwo)).1
  have sideLt : side.toNat < 2 := by cases side <;> decide
  have quo : owner / 2 = site := by
    change (2 * site + side.toNat) / 2 = site
    rw [Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt sideLt, Nat.add_zero]
  rw [quo] at hs
  rw [Nat.mul_add_mod_of_lt slot.isLt] at hmod
  change ((rect.div (.lit degree)).div (.lit 2)).eval pub state mem * (degree : Word w) +
    (rect.mod (.lit degree)).eval pub state mem = _
  rw [hs, hmod, Nat.cast_add, Nat.cast_mul]


/-- Evaluate the physical inverse-table read from the two-component field address. -/
theorem rect_eval (subdiv : Fin 4 → ℕ) (t : Fin 4) (j : Fin (subdiv t)) (dir : Bool)
    (inverse arc : ℕ) (atBase : H.inverseHead.eval pub state mem = (inverse : Word w))
    (atArc : (H.arc subdiv t j).eval pub state mem = (arc : Word w))
    (fits : inverse + (2 * arc + dir.toNat) < 2 ^ w) :
    (H.rect subdiv t j dir).eval pub state mem = mem (inverse + (2 * arc + dir.toNat)) := by
  change mem (H.inverseHead.eval pub state mem +
    ((H.arc subdiv t j).eval pub state mem * (2 : Word w) + (dir.toNat : Word w))).val = _
  rw [atBase, atArc, ← Nat.cast_ofNat (R := Word w) (n := 2), ← Nat.cast_mul,
    ← Nat.cast_add, ← Nat.cast_add, mul_comm arc 2]
  congr 1
  exact Nat.mod_eq_of_lt fits

end PairSimulation.ShrinkSurvivingPointers

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingColumn
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gathering a surviving endpoint into the six-party map buffer

The linked column computes three pointers per subdivision. The inverse sorted
table supplies the native field's port. The row table supplies the frame.
The full column reads one resident packet and writes one complete supply word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingColumn

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData
open CompressorRecords CompressorRecords.PhaseRecipe CompressorRecords.ShrinkSliceSweep
open NodeArguments ShrinkSurvivingPointers _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingOperands ShrinkSurvivingFrames
open scoped Fin.CommRing

/-- Build the reverse-copy setup for one subdivision from its oriented port, resident packet
field, unsplit destination, and interval frame. -/
def Inputs.setup (H : Inputs) (degree : ℕ) (subdiv : Fin 4 → ℕ) (t : Fin 4) (dir : Bool)
    (j : Fin (subdiv t)) : ResidentColumn.Setup :=
  let endpoint := port degree (H.tables.rect subdiv t j dir)
  ⟨ShrinkSurvivingAddress.field degree H.half H.node dir endpoint, H.destination,
    H.tables.frame subdiv t j, true⟩

end PairSimulation.ShrinkSurvivingColumn

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingRect
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse slot-table lookup at a surviving subdivision

The inverse array published by the shrinking slot construction keeps the
orientation in the middle of each rectangular slot number. The site is the
absolute endpoint of the selected arc, including its remaining lane.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingRect

open BurstRAM Compression Compression.State Compression.PackingData Compression.ShrinkEnergy
open Compression.ShrinkMotif
open CompressorRecords CompressorRecords.Slots CompressorRecords.SlotLevel
open CompressorRecords.SlotSchedule CompressorRecords.ShrinkSlots
open CompressorRecords.PortRefresh.ArgumentAddress _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingOperands

variable {a b g w : ℕ} {δ : ℝ} (X : State a (packingLaneBits a g))
variable (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ) (layout : Bool)
variable (width : X.packingData.Motif → Fin 4 → ℕ)

noncomputable local instance instDecidableEqBase : DecidableEq X.Base := Classical.decEq _

end PairSimulation.ShrinkSurvivingRect

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingSelected
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Surviving slice pointers on the selected shrinking graph

The old header identifies the absolute CD array, the retained inverse slot
array and the dense interval banks. The next header supplies the incidence
and width columns of the private packet's state. Only the selected motif and
the private map-job addresses vary between visits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingSelected

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData Compression.ShrinkEnergy
open Compression.ShrinkMotif
open CompressorRecords CompressorRecords.PhaseRecipe CompressorRecords.SlotLevel
open CompressorRecords.ShrinkSlots CompressorRecords.PortRefresh.ArgumentAddress
open CompressorRecords.ShrinkSliceSweep
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingOperands ShrinkSurvivingPointers NodeArguments
open scoped Fin.CommRing

/-- Address lookup relative to a dynamic level-header pointer. -/
def cell (header : Expr) (offset : ℕ) : Expr := .load (header.add (.lit offset))

/-- Dynamic heads used by the selected output node. The old degree exponent
fixes the local packing radices. The input base count and the remaining lanes
are read from the header at runtime. -/
def inputs (a : ℕ) (level motif arena stride node dest : Expr) : ShrinkSurvivingColumn.Inputs :=
  let next := cell level 40
  let baseRadix := 2 ^ (packingTagBits (2 ^ a)) * (2 ^ a * (2 ^ (2 * 2 ^ a + 1) * 2 ^ a))
  let H : ShrinkSurvivingPointers.Inputs :=
    ⟨motif, cell level 39, cell level 41, cell level 3, (cell level 0).mul (.lit baseRadix),
      cell level 42⟩
  let half : ShrinkOldHalves.Physical.Header :=
    ⟨arena, stride, cell next 14, cell next 15, cell next 57, cell next 58, cell next 59⟩
  ⟨H, half, node, dest⟩

variable {a b g w : ℕ} {δ : ℝ} (X : State a (packingLaneBits a g))
variable (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ) (layout : Bool)
variable (width : X.packingData.Motif → Fin 4 → ℕ)

noncomputable local instance instDecidableEqBase : DecidableEq X.Base := Classical.decEq _

variable (H : ShrinkSurvivingPointers.Inputs)
variable (m : X.packingData.Motif) (t : Fin 4) (dir : Bool)
variable (j : Fin ((levelShape (b := b) X).subdivisions t))
variable {pub : Fin 5 → Word w} {state : Word w} {mem : Memory w}


theorem cell_eval (header : Expr) (n offset : ℕ)
    (word : header.eval pub state mem = (n : Word w)) (fit : n + offset < 2 ^ w) :
    (cell header offset).eval pub state mem = mem (n + offset) := by
  change mem (header.eval pub state mem + (offset : Word w)).val = _
  rw [word, ← Nat.cast_add, Fin.val_natCast, Nat.mod_eq_of_lt fit]

end PairSimulation.ShrinkSurvivingSelected

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkPartyNative
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing the selected resident shrinking-party columns

The packed old assignments determine each AB source bit, and one stored
parent packet supplies every incident surviving column. The selected row
allocation and ordered-slot table determine the pointer computations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkPartyNative

open BurstRAM BurstRAM.PrivateRAM Compression Compression.State Compression.PackingData
open Compression.ShrinkMotif Compression.ShrinkEnergy MotifBlocks MotifGrid MotifConversion
open CompressorRecords CompressorRecords.ShrinkSlots CompressorRecords.ShrinkSliceSweep
open CompressorRecords.PortRefresh.ArgumentAddress NodeArguments
open scoped Fin.CommRing

variable {a b g w : ℕ} {δ factor : ℝ} {K : Type*} [_root_.Field K]
variable (X : State a (packingLaneBits a g))
variable (F : FixedBlock K demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ) (sel : X.ShrinkSelection F)
variable (m : X.packingData.Motif) (party : Fin 6)

variable {X F ready sel m party}

def movedHalf {N : NetworkKernel.Network} {u v : N.Site} (h : u = v) (z : N.Half u) :
    N.Half v := ⟨fun e he ↦ z.1 e (h.trans he), fun e he ↦ z.2 e (h.trans he)⟩

end PairSimulation.ShrinkPartyNative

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

namespace CompressorRecords.ShrinkTermInputs

open BurstRAM Compression Compression.ShrinkMotif

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w a g : ℕ} (X : State a (packingLaneBits a g)) (start stride : ℕ)
variable {before out : Memory w}

noncomputable local instance captureBaseDecidable : DecidableEq X.Base := Classical.decEq _

end CompressorRecords.ShrinkTermInputs

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationScanTrace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def actualWidth (e : X.network.Edge) : ℕ := X.width ((e.1.1,e.2),e.1.2)

def scanWidth (i : Fin (edgeOrder X).length) := actualWidth X ((edgeOrder X).entries i)

end State

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCatalogRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native worker traffic at an actual compressor state

The greedy color and tag readers are charged per original base. Dense bundle
arrays are charged by the actual old-port count, and the refresh tie and supply
arrays by the counts of blocks, ports and expander arcs. The per-call caps
depend on the fixed degrees and tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CatalogRates

open BurstRAM Compression
variable {w : ℕ}

/-- The dimensions used by the selected shrinking workers, on the input state's actual
base enumeration and residual lanes. -/
def shrinkShape {a g : ℕ} (X : State a (packingLaneBits a g)) (subdiv : Fin 4 → ℕ)
    (newDegree : ℕ) : SlotLevel.Shape :=
  ⟨Fintype.card X.Base, 2^(Shrink.J a), 2^g, 2^a, Shrink.colors a, subdiv, newDegree⟩

end CompressorRecords.CatalogRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCopyGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packed copy geometry for a selected degree refresh

The scratch columns and canonical successor columns use the full number of
output slots as their common stride. Only the populated prefix of each
column participates in the copy. The first three prefixes end after the
base ports, and the last three include all residual lanes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.CopyGeometry

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry
open DescriptorSpace CopyIncidence

/-- The output allocation and the canonical successor have the same
column stride, and the scratch output fits before the successor arrays. -/
structure Packed {b l : ℕ} (Y : State b l) (P : Allocation.Plan) (L : Layout)
    (level : Fin L.levels) (w : ℕ) : Prop where
  slots : Y.positions * 2^b = P.capacity
  capacity : Y.positions * 2^b ≤ slotCapacity L
  apart : P.stop ≤ incidenceStart L level
  fit : endAddress L < 2^w
  lower : levelStart L 0 ≤ P.next

end CompressorRecords.PortRefresh.CopyGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshIncidenceWorkerSafety
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Per-call memory regions of refreshed incidence workers

The actual-slot worker reads the scratch directory, ROM or selected supplies
below the output incidence region. Its three writes are in the output
columns. The lane-zero base worker then uses one actual-output read and
three base-column writes inside that same region.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.IncidenceWorkerSafety

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry MotifConversion NewSlots Allocation SourceTransport

variable {w : ℕ}

section Slots

variable {a g a₀ dH t stride start : ℕ} {K : Type*} [_root_.Field K] {c₁ c₂ : ℝ}
  (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH)
  (hdH : 0 < dH) (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock K (expanderSupply E hdH conn) (2^a₀) c₁ c₂)
  (hd : dH+1 ≤ 2^a₀) (choice : DyadicRefreshChoice X E hdH conn F)

/-- Throughout one slot scan, the complete read interval still agrees with
the reference memory at the beginning of that scan. -/
def SlotInvariant (alloc : Allocation.Plan) (ref m : Memory w) : Prop := Agree (interval alloc.start alloc.next) ref m

open Schedule

end Slots

end CompressorRecords.PortRefresh.IncidenceWorkerSafety

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ReaderEnumeration
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def padded (L : ℕ) (j : J) :=
  parser.encode j ++ List.replicate (L-(parser.encode j).length) false

end OAI.Computability.MultitapeWeakETH.ReaderEnumeration
end

section
-- module Solutions.OAIQ684.VPVNP_PairTerminalPrefix
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {a g w : ℕ}

/-- The edge order used by both the terminal bit scan and the physical incidence directory. -/
abbrev arcCount (X : State a g) := (edgeOrder X).length

/-- Width of the final arc at this ordinal in the terminal prefix scan's physical order. -/
def width (X : State a g) (i : Fin (arcCount X)) := scanWidth X i

end PairSimulation.TerminalPrefix

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTerminalGatherGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Terminal site arguments from the shared final-arc array

The physical source of each outgoing field is its own port. Incoming fields
follow the actual inverse slot permutation. Both copies of a loop therefore
use the same shared payload, at their separate positions in the root argument.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TerminalGatherGeometry

open BurstRAM BurstRAM.PrivateRAM Compression CompressorRecords LocalHistory
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (actualWidth)

variable {a g w : ℕ} (X : State a g)

/-- Ordinal of an outgoing arc in the final shared scan. -/
abbrev number := (edgeOrder X).entries.symm

/-- Source arc underlying an endpoint slot. -/
def arc (v : X.network.Site) (dir : Bool) (j : Fin (2 ^ a)) : X.network.Edge :=
  if dir then X.slots.actualGraph.target.symm (v, j) else (v, j)

end PairSimulation.TerminalGatherGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Enumerating all shared payloads of a terminal graph on the decision tapes -/

namespace OAI.Computability.MultitapeWeakETH.TerminalWords

open IntegerMultiplication Code VPVNP Compression PairSimulation
open scoped Classical
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (zeros)

/-- The declared wire bits occupy the prefix; there is a unique valid suffix
at each candidate length. A short candidate is rejected even if all its bits are zero. -/
def unpack (q : Tally × Bits.Word) : Option Bits.Word :=
  let parts := cutLists q
  bif Iter.small q.swap then none
  else bif zeros parts.2 then some parts.1 else none

end OAI.Computability.MultitapeWeakETH.TerminalWords
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_OperandSpan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading native operand ranges from packed node arguments -/

namespace OAI.Computability.MultitapeWeakETH.OperandSpan

open IntegerMultiplication Code VPVNP BurstRAM Compression PairSimulation NodeArguments
open NativeGrid TerminalWords CompressorRecords
open scoped Fin.CommRing
noncomputable section


abbrev Input := (Bits.Word × Bits.Word) × Tally

end
end OAI.Computability.MultitapeWeakETH.OperandSpan
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshMapFrameFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native operand bases and lengths of the refresh motif

The same field descriptor table serves all promoted ports. Old demand endpoints read
their designated old slot, while new endpoints read the appropriate slice of the packed
external word. Supply endpoints read their designated expander slot. Lengths select the
payload part of the incident fields using the port computed from the current site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.MapFrameFields

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open PhaseRecipe NewSlots OperandInputs PairSimulation PairSimulation.NodeArguments MapLookup RefreshMapOperands
open MotifSelector MotifConversion SpectralGeometry
open scoped Fin.CommRing

variable {D d₀ dH t bits : ℕ}

/-- Local base pointer of a map-row field. The table uses the fixed reverse incidence
of a supply and the stored segment offset at either end of an external demand. -/
def base (P : SlotGraph (Fin D) dH) (hd : dH+1 ≤ d₀) (I : Input) : FieldId D dH → Expr
  | .inl (false,e) => ArgumentAddress.fieldStatic I.child (!e.1) (tieTarget e)
  | .inl (true,e) =>
    let loc := ArgumentAddress.fieldStatic I.parent (!e.1) (refreshSlots hd (.inl 0))
    let index := ArgumentSite.segment D I.parent.siteOrd (.lit (tieSource e).val)
    loc.add (.load ((if !e.1 then I.offIn else I.offOut).add index))
  | .inr (false,e) => ArgumentAddress.fieldStatic I.parent false (refreshSlots hd (.inr (.inl e.2)))
  | .inr (true,e) => ArgumentAddress.fieldStatic I.parent true (refreshSlots hd (.inr (.inl (P.target e).2)))

/-- Recover the stored demand width or chosen supply payload for a fixed motif role.
The grid and repetition headers precede the payload vector. -/
def storedWidth (ties : Fin t ≃ Tie D) (stride : ℕ) (I : Input) : FieldId D dH → Expr
  | .inl (_,e) =>
    let b := ArgumentSite.blockIndex D I.parent.siteOrd I.lanes
    .load ((I.demandBase.add (b.mul (.lit t))).add (.lit (ties.symm e).val))
  | .inr (_,e) =>
    let b := ArgumentSite.blockIndex D I.parent.siteOrd I.lanes
    .load ((I.termBase.add (b.mul (.lit stride))).add (.lit (2+e.1.val*dH+e.2.val)))

section Selected

variable {k : Type}
  [_root_.Field k]
  {S : BlockSchedule k}
  (B : S.Templates)
  {g : ℕ}
  (X : State S.portExponent (S.portExponent+g))
  (choice : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _) (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
  (p : (X.Base × BitWord g) × Fin (2^S.portExponent))
  (A : Arena)
  (child parent : ℕ)
  (ties : Fin t ≃ Tie (2^S.portExponent))
  (start stride : ℕ)
  (pub : Fin 5 → W bits)
  (state : W bits)
  (m : Memory bits)
  (I : Input)

local notation "D" => 2^S.portExponent
local notation "H" => 2^S.expanderExponent

/-- The demand width or supply payload width of a field before restriction to the runtime port. -/
def nominal (d : Tie D → ℕ) (v : Fin D × Fin H → ℕ) : FieldId D H → ℕ
  | .inl (_,e) => d e
  | .inr (_,e) => v e

end Selected
end CompressorRecords.PortRefresh.MapFrameFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RefreshRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the refresh width table and its two packet reads -/

namespace OAI.Computability.MultitapeWeakETH.RefreshOperands

open IntegerMultiplication Code VPVNP BurstRAM CompressorRecords PhaseRecipe Compression
open Compression.Refresh PortRefresh OperandInputs StackInterpreter NativeGrid TerminalWords

open scoped Fin.CommRing
noncomputable section
variable {A : Type} [Codec A]

/-- A memory context, level pointer, public words, independent child and parent
packets, and a unary bound on the individual widths. -/
abbrev Query (A : Type) := ((A × Bits.Word) × Bank) × (Bits.Word × Bits.Word) × Tally

variable (read : A × Bits.Word → Bits.Word) (hr : Poly read)

def finitePort (a : ℕ) (bs : Bits.Word) : Label (Fin (2^a)) :=
  Iter.pick ⟨0⟩ (List.ofFn (Label.mk (Q:=Fin (2^a))),capped (bs,tally (2^a)))

end
end OAI.Computability.MultitapeWeakETH.RefreshOperands
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenWidth
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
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

open BurstRAM PrivateRAM CompressorRecords ShrinkSliceArrays
open scoped Fin.CommRing

variable {w p r k : ℕ}

/-- Word address of the selected term record. The quotient of the dense hidden ID by four
selects the motif ordinal in the strided term array. -/
def rowBase (termBase termStride id : Word w) : Word w :=
  termBase + BinaryOp.div.eval id 4 * termStride

/-- Payload offset among the eight role coordinates of a term. It takes the role from the ID
modulo four and chooses the four-role half opposite the surviving layout. -/
def coordinate (layout id : Word w) : Word w :=
  (1-layout) * 4 + BinaryOp.mod.eval id 4

variable {M : Machine w p r k} {pc : Fin 18 → Fin p} {reg : Fin 10 ↪ Fin r} {done : Fin p}

/-- Decode the motif ordinal in the dense field ID. -/
theorem rowBase_eq (id : Word w) (termBase stride ordinal : ℕ) (t : Fin 4)
    (hid : id.val = ordinal*4+t.val) (h4 : 4 < 2^w) :
    rowBase (termBase : Word w) (stride : Word w) id = ((termBase+ordinal*stride : ℕ) : Word w) := by
  have div : BinaryOp.div.eval id 4 = (ordinal : Word w) := by
    change Fin.ofNat _ (id.val/(4 : Word w).val) = _
    rw [show (4 : Word w).val = 4 from Nat.mod_eq_of_lt h4, hid,
      show (ordinal*4+t.val)/4 = ordinal by have := t.isLt; omega]
    rfl
  simp only [rowBase, div, Nat.cast_add, Nat.cast_mul]

/-- Decode the role and switch to the hidden half of the eight payload words. -/
theorem coordinate_eq (id : Word w) (layout : Bool) (ordinal : ℕ) (t : Fin 4)
    (hid : id.val = ordinal*4+t.val) (h4 : 4 < 2^w) :
    coordinate (layout.toNat : Word w) id = (((!layout).toNat*4+t.val : ℕ) : Word w) := by
  have role : BinaryOp.mod.eval id 4 = (t.val : Word w) := by
    change Fin.ofNat _ (id.val%(4 : Word w).val) = _
    rw [show (4 : Word w).val = 4 from Nat.mod_eq_of_lt h4, hid,
      show (ordinal*4+t.val)%4 = t.val by have := t.isLt; omega]
    rfl
  simp only [coordinate, role, Nat.cast_add, Nat.cast_mul]
  cases layout <;> simp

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

/-- Word zero names the owner and word one indexes the owner's row. -/
def countExpr : Expr := .load ((Expr.header 31).add (.publicWord 0))

def idExpr (stride : ℕ) : Expr :=
  .load (((Expr.header 32).add ((Expr.publicWord 0).mul (.lit stride))).add (.publicWord 1))

def widthExpr (stride selectors : ℕ) : Expr :=
  let id := idExpr stride
  let base := (Expr.header 36).add ((id.div (.lit 4)).mul (.header 37))
  let coord := (((Expr.lit 1).sub (.header 38)).mul (.lit 4)).add (id.mod (.lit 4))
  (Expr.load ((base.add (.lit 2)).add coord)).add
    ((Expr.load (base.add (.lit 1))).mul (.lit selectors))

abbrev regime (X : Type) [Codec X] : Regime X := ⟨size,send,Dom.base _⟩

end
end OAI.Computability.MultitapeWeakETH.ShrinkHidden
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenParser
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem bounded_encode {width : ℕ} (x : Fin (2 ^ width)) :
    (ChoiceReader.bounded width (2 ^ width) le_rfl).encode x = List.ofFn (RAMSerialization.wordBits _ x) := by
  change BurstRAM.wordBits (Fin.ofNat (2 ^ width) x.val) = BurstRAM.wordBits x
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

end PairSimulation.ShrinkHiddenSlots

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkMapRecord
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Demand and payload records of a resident shrinking map -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open VPVNP BurstRAM BurstRAM.PrivateRAM Compression Compression.ShrinkMotif
open CompressorRecords DescriptorSpace PhaseRecipe PairSimulation MapResidentRows
open scoped Classical Fin.CommRing
noncomputable section

/-- The selected owner row lists motif-party pairs in directory order. -/
def key (a : ℕ) : Expr :=
  .load (((Expr.header 35).add ((Expr.publicWord 0).mul (.lit (capacity a)))).add (.publicWord 1))

def party (a : ℕ) := (key a).mod (.lit 6)
def ordinal (a : ℕ) := (key a).div (.lit 6)

/-- The demand and payload expressions only need the public level header and motif ordinal. -/
def inputs (a : ℕ) : ShrinkCallFields.Inputs :=
  ⟨.state,ordinal a,.lit 0,.lit 0,.lit 0,.lit 0,fun _ => .lit 0⟩

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkDemandAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Old demand addresses for child packets indexed by site ordinal -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open VPVNP BurstRAM BurstRAM.PrivateRAM Compression Compression.ShrinkMotif
open CompressorRecords DescriptorSpace PhaseRecipe PairSimulation MapResidentRows NodeArguments
open scoped Classical Fin.CommRing
noncomputable section

/-- Each old site gets room for both directions of at most n slots of width at most n. -/
def packetStride : Expr := ((Expr.lit 2).mul (.header 17)).mul (.header 17)

/-- The private arguments use consecutive site ordinals. All external rank and
incidence pointers still come from the selected old-level header. -/
def demandHeader (a : ℕ) : ShrinkCD.Header :=
  let H := ShrinkCD.Published.header a .state (ordinal a) (.lit 0) packetStride (.lit 0)
  { H with fields := { H.fields with oldHalf := { H.fields.oldHalf with
      layerBase := .lit 0, layerStride := .lit 1 } } }

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenTypedDecode
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty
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

def fieldRows {n : ℕ} (key width : Fin n → ℕ) (x : (j : Fin n) → Word (width j)) :=
  List.ofFn fun j => (key j, List.ofFn (RAMSerialization.wordBits _ (x j)))

theorem fieldRows_cons {n : ℕ} (key width : Fin (n+1) → ℕ) (x : (j : Fin (n+1)) → Word (width j)) :
    fieldRows key width x = (key 0, List.ofFn (RAMSerialization.wordBits _ (x 0))) ::
      fieldRows (fun j => key j.succ) (fun j => width j.succ) (fun j => x j.succ) :=
  List.ofFn_succ

/-- Split a stream into an ordered vector of full-width words. -/
theorem decode_fields (n : ℕ) (key width : Fin n → ℕ) (x : (j : Fin n) → Word (width j))
    (bs : List Bool) (enough : (stream (fieldRows key width x)).length ≤ bs.length) :
    ∃ y : (j : Fin n) → Word (width j),
      decode (fieldRows key width x) bs =
        (fieldRows key width y, bs.drop (stream (fieldRows key width x)).length) ∧
      bs = stream (fieldRows key width y) ++ bs.drop (stream (fieldRows key width x)).length := by
  induction n generalizing bs with
  | zero => exact ⟨x,rfl,rfl⟩
  | succ n ih =>
    let rest := fieldRows (fun j : Fin n => key j.succ) (fun j => width j.succ) (fun j => x j.succ)
    have len : (stream (fieldRows key width x)).length = width 0 + (stream rest).length := by
      rw [fieldRows_cons]
      simp only [stream, List.flatMap_cons, List.length_append, List.length_ofFn, rest]
    have hw : width 0 ≤ bs.length := (Nat.le_add_right _ _).trans (len ▸ enough)
    obtain ⟨ys, decoded, part⟩ := ih (fun j => key j.succ) (fun j => width j.succ) (fun j => x j.succ)
      (bs.drop (width 0)) (by rw [len] at enough; simp [rest] at enough ⊢; omega)
    let bits : Fin (width 0) → Bool := fun j => bs[j.val]'(j.isLt.trans_le hw)
    have head : List.ofFn bits = bs.take (width 0) := by
      apply List.ext_getElem (by simp [hw])
      intros
      simp [bits]
    let y (j : Fin (n+1)) : Word (width j) := Fin.cases ((RAMSerialization.wordBits _).symm bits) ys j
    have newHead : List.ofFn (RAMSerialization.wordBits _ (y 0)) = bs.take (width 0) :=
      (congrArg List.ofFn ((RAMSerialization.wordBits _).apply_symm_apply bits)).trans head
    refine ⟨y, ?_, ?_⟩
    · rw [len, fieldRows_cons key width x, fieldRows_cons key width y, decode, List.length_ofFn, decoded, newHead]
      simp only [List.drop_drop]
      rfl
    · rw [len, fieldRows_cons key width y]
      change bs = List.ofFn (RAMSerialization.wordBits _ (y 0)) ++
        stream (fieldRows (fun j => key j.succ) (fun j => width j.succ) ys) ++ _
      rw [newHead, List.append_assoc, ← List.drop_drop, ← part, List.take_append_drop]

theorem decode_order {U : Type} (o : Order U) (key width : U → ℕ)
    (x : (e : U) → Word (width e)) (bs : List Bool) :
    let fields := fun (z : (e : U) → Word (width e)) =>
      fieldRows (fun j => key (o.entries j)) (fun j => width (o.entries j)) (fun j => z (o.entries j))
    (stream (fields x)).length ≤ bs.length →
      ∃ z, decode (fields x) bs = (fields z, bs.drop (stream (fields x)).length) ∧
        bs = stream (fields z) ++ bs.drop (stream (fields x)).length := by
  intro fields enough
  obtain ⟨y,decoded,part⟩ := decode_fields o.length (fun j => key (o.entries j))
    (fun j => width (o.entries j)) (fun j => x (o.entries j)) bs enough
  let F := fun e => Word (width e)
  let z := Equiv.piCongrLeft F o.entries y
  have write : fields z = fieldRows (fun j => key (o.entries j)) (fun j => width (o.entries j)) y := by
    apply congrArg List.ofFn
    funext j
    exact congrArg (fun t => (key (o.entries j), List.ofFn (RAMSerialization.wordBits _ t)))
      (Equiv.piCongrLeft_apply_apply F o.entries y j)
  exact ⟨z, write.symm ▸ decoded, write.symm ▸ part⟩

end PairSimulation.ShrinkHiddenSlots

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SliceLookup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pointwise simulation of an interval copy on the operand tapes -/

namespace OAI.Computability.MultitapeWeakETH.SliceLookup

open IntegerMultiplication Code Carry Staff Strip VPVNP BurstRAM PairSimulation NativeGrid
open scoped Fin.CommRing
noncomputable section

/-- Three binary words give the first source and destination addresses and
the length of the copied interval. The last word is the queried address. -/
abbrev Input := ((Bits.Word × Bits.Word) × Bits.Word) × Bits.Word

def locate (q : Input) : Option Bits.Word :=
  let src := Bits.value q.1.1.1
  let dst := Bits.value q.1.1.2
  let len := Bits.value q.1.2
  let addr := Bits.value q.2
  if addr < dst then none else if addr < dst+len then
    some (Bits.short q.2.length (src + (addr-dst))) else none

abbrev regime : Regime Input := ⟨size,send,Dom.base _⟩

theorem branch {f g : Input → Option Bits.Word} {p : Input → Prop} [DecidablePred p]
    (c : Classified regime p) (hf : Poly f) (hg : Poly g) : Poly (fun q => if p q then f q else g q) := by
  obtain ⟨test,cost,correct⟩ := c
  convert Poly.choose (show Poly test from cost) hf hg using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  cases h : test q <;> simp_all

theorem locate_poly : Poly locate := by
  have fig (f : Input → Bits.Word) (h : Poly f) : Figure regime (fun q => Bits.value (f q)) := ⟨f,h,fun _ => rfl⟩
  have src := fig (fun q => q.1.1.1) (by fun_prop)
  have dst := fig (fun q => q.1.1.2) (by fun_prop)
  have len := fig (fun q => q.1.2) (by fun_prop)
  have addr := fig Prod.snd Easy.snd.poly
  have width : Realizes regime (fun q => q.2.length) := by
    change Poly (fun q : Input => tally q.2.length)
    convert (Easy.ruler (Easy.snd (X:=(Bits.Word × Bits.Word) × Bits.Word) (Y:=Bits.Word))).poly using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    rw [← ruler_length q.2,recover_tally]
  have source := (src.added (addr.subtracted dst)).write width
  exact branch (addr.compare_ dst) (Code.Poly.const none) (branch (addr.compare_ (dst.added len))
    ((show Code.Poly _ from source).compose Easy.some.poly) (Code.Poly.const none))

end
end OAI.Computability.MultitapeWeakETH.SliceLookup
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

/-- The two offset fields exchange roles for a reversed copy. -/
def frameWord (s : Setup) (offset : ℕ) : Expr := .load (s.frame.add (.lit offset))

def startExpr (s : Setup) := s.source.add (frameWord s (if s.reverse then 1 else 0))
def targetExpr (s : Setup) := s.destination.add (frameWord s (if s.reverse then 0 else 1))

variable {D : Type} [Codec D] (eval : Expr → D → Bits.Word) (ep : ∀ e, Poly (eval e))
  (read prior : D × Bits.Word → Bool)

def hit (s : Setup) (q : D × Bits.Word) :=
  locate (((eval (startExpr s) q.1,eval (targetExpr s) q.1),eval (frameWord s 2) q.1),q.2)

def overlay (s : Setup) (q : D × Bits.Word) :=
  (hit eval s q).elim (prior q) (fun p => read (q.1,p))

variable {w : ℕ}
  (ctx : D)
  (p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  (state : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  (m : Memory w)
variable (ev : ∀ e, eval e ctx = wordBits (e.eval p state m))

/-- The list is fixed by the block schedule. Its indices are compiled into a
finite composition of tape programs, with the last writer taking precedence. -/
def column {N : ℕ} (setups : Fin N → Setup) (indices : List (Fin N)) :=
  indices.foldl (fun prev i => overlay eval read prev (setups i)) prior

end
end OAI.Computability.MultitapeWeakETH.SliceLookup
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkSharedTape
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a selected shrinking map's shared hidden wire by its dense ID -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NativeGrid CompressorRecords ShrinkHistoryRows
open DescriptorSpace PhaseRecipe MapResidentRows
open scoped Classical Fin.CommRing
noncomputable section

def sharedKey (a : ℕ) (t : Fin 4) := ((ordinal a).mul (.lit 4)).add (.lit t.val)

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkSupplyFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Subdivision records for the surviving supply at a selected map -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open VPVNP BurstRAM BurstRAM.PrivateRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NodeArguments CompressorRecords
open DescriptorSpace PhaseRecipe MapResidentRows ShrinkSlots ShrinkSliceSweep
open scoped Classical Fin.CommRing
noncomputable section

/-- The current output packet is read at node zero of its own argument tape. -/
def supplyHeader (a : ℕ) := ShrinkSurvivingSelected.inputs a .state (ordinal a) (.lit 0) packetStride (.lit 0) (.lit 0)

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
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

variable {R : Type*} [CommRing R]

theorem entry_count {L : Type} [Fintype L] [DecidableEq L] {n : ℕ} (κ : L → R)
    (idx : Option (Fin n → L)) (x : (entryWitness κ idx).Choice) (l : L) :
    (entryWitness κ idx).exponents x l = ((idx.map List.ofFn).getD []).count l := by
  cases idx with
  | none => exact x.elim
  | some seq =>
    have count := PrivateLabels.count_entry seq (Fintype.equivFin L) l
    rw [List.count_map_of_injective _ _ (Fintype.equivFin L).injective] at count
    exact count.symm

variable {K : Type*}
  [_root_.Field K]
  {S : BlockSchedule K}
  (B : S.Templates)
  (f : B.Entry → R)
  (hf : B.IsSolution f)
  (i : Fin S.steps)
  {g : ℕ}
  (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g))
  (sel : X.ShrinkSelection B.shrink)

noncomputable local instance countsBase : DecidableEq X.Base := Classical.decEq _

theorem count_flatten {L : Type} [DecidableEq L] (rows : List (List L)) (l : L) :
    rows.flatten.count l = (rows.map fun r => r.count l).sum := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatten_cons, List.count_append, ih, List.map_cons, List.sum_cons]

end PairSimulation.ShrinkRole.MapWitness

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ResidentResults
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Acceptance and labels of the ordered list of resident map results -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP Compression Compression.ShrinkMotif PairSimulation
open LocalHistory CompressorRecords MapResidentRows MotifGrid MotifBlocks MotifConversion
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] Compression.PackingData.shrinkTermLayout
set_option allowUnsafeReducibility true in
def rowsAt {A : Type} (n : ℕ) (run : A × Tally → Option (List Tally)) (q : A) :=
  List.ofFn fun i : Fin n => run (q,tally i.val)

theorem rowsAt_poly {A : Type} [Codec A] (n : ℕ) (run : A × Tally → Option (List Tally)) (cost : Poly run) :
    Poly (rowsAt n run) := by
  have build (js : List (Fin n)) : Poly (fun q : A => js.map (fun i => run (q,tally i.val))) := by
    induction js with
    | nil => exact Code.Poly.const []
    | cons j js ih => exact ((((Poly.identity.pair (Code.Poly.const (tally j.val))).compose cost).pair ih).compose Easy.cons.poly)
  unfold rowsAt
  simp only [List.ofFn_eq_map]
  exact build (List.finRange n)

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkMapEntry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running a selected resident shrinking map with its incident bit fields -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open CompressorRecords DescriptorSpace PhaseRecipe PairSimulation MapResidentRows
open StackInterpreter MotifGrid MotifBlocks MotifConversion LocalHistory NativeGrid TerminalWords
open scoped Classical Fin.CommRing
noncomputable section

def label (bs : Bits.Word) : Label (Fin 6) :=
  Iter.pick ⟨0⟩ (List.ofFn (Label.mk (Q:=Fin 6)),capped (bs,tally 6))

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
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

abbrev tapeReg (X : Type) [Codec X] : Regime X := ⟨size,send,Dom.base _⟩

def clockWord (K D : ℕ) (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) := tally (K*(w.length+1)^D+1)

def initial_image {r s l : ℕ} (P : BitProgram.Program r s l) (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) := image (BitProgram.initial P w)

attribute [local irreducible] SubexpNormalizationProgram.program

end
end OAI.Computability.MultitapeWeakETH.SparsePreparation
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparseNode
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

abbrev Request := _root_.OAI.Computability.IntegerMultiplication.Bits.Word × _root_.OAI.Computability.IntegerMultiplication.Bits.Word

end
end OAI.Computability.MultitapeWeakETH.SparsePreparation
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchBanks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Four physical banks in an original switch's half-wire packet -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open IntegerMultiplication Code VPVNP Compression PairSimulation NearSquareRoot.Benes
noncomputable section

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (ha : 2 ≤ 2^a)
variable (v : site m g)
variable (h : (state stages a g l).network.Half v)

theorem fieldWidth (dir : Bool) (j : Fin (2^a)) :
    (state stages a g l).halfWidth v dir j = if j.val < 2 then 2^l else 0 := by cases dir <;> rfl

theorem usedWidth (dir port : Bool) :
    (state stages a g l).halfWidth v dir (selected ha port) = 2^l := by
  rw [fieldWidth]
  cases port <;> simp [selected]

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TraceNetwork
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypePin _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeRaw _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The network of consecutive block uses in a fixed schedule

A key can denote a tape block or the boundary controller. Each stage lists
the keys it touches. One wire goes from a key's producer to its next
consumer. Initial values enter the first use through the local relation.
The ambient address space can be infinite.
-/

namespace OAI.Computability.MultitapeWeakETH.TraceNetwork

open scoped Classical
noncomputable section

variable {I : Type} {V n b : ℕ} (touch : Fin V → Finset I)

namespace Edge
variable {touch}
theorem at_src (e : Edge touch) : e.key ∈ touch e.src :=
  (uses_time ..).mp (((BlockHistory.previous_eq_some _).mp e.previous).2.1)

end Edge

variable (width : I → ℕ) (input output : Fin (n ⌈/⌉ b) ↪ Fin V)

local notation "G" => network touch width input output
local notation "E" => Equiv.symm (edgeEquiv touch)

variable (init : (i : I) → Word (width i)) (legal : Stage touch width input output)

/-- The table for a stage enforces the selected stage rule, the initial value at
first use and both endpoints of every consecutive-use wire. -/
def tables : (G).Relation := fun v labels x out =>
  ∃ before after : Local touch width v, legal v before after x out ∧
    (∀ k, prev touch v.val k.val = none → before k = init k.val) ∧
    (∀ (e : Fin (G).edges) (hd : (G).dst e = v),
      labels ⟨e,Or.inr hd⟩ = before ⟨(E e).key,hd ▸ (E e).at_dst⟩) ∧
    (∀ (e : Fin (G).edges) (hs : (G).src e = v),
      labels ⟨e,Or.inl hs⟩ = after ⟨(E e).key,hs ▸ (E e).at_src⟩)

/-- Supply a block at any time, including keys outside the finite schedule. -/
def memory (after : Values touch width) (t : ℕ) (i : I) : Word (width i) :=
  if h : ∃ u : Fin V, prev touch t i = some u.val then
    after h.choose ⟨i,(uses_time ..).mp (((BlockHistory.previous_eq_some _).mp h.choose_spec).2.1)⟩
  else init i

end
end OAI.Computability.MultitapeWeakETH.TraceNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_VariableInput
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the variable count and constructing the dyadic reciprocal sparsification budget -/

namespace OAI.Computability.MultitapeWeakETH.SparsePreparation

open IntegerMultiplication Code Bits Strip Staff Carry
open Algorithms.SubexponentialSAT
open scoped Classical
noncomputable section

abbrev Scan := Bool × Tally × _root_.OAI.Computability.IntegerMultiplication.Bits.Word

def advance (p : Scan × Bool) : Scan :=
  let st := p.1
  bif st.1 then
    bif p.2 then (true,()::st.2.1,st.2.2) else (false,st.2.1,st.2.2)
  else (false,st.2.1,st.2.2 ++ [p.2])

def scanning (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) (st : Scan) := w.foldl (fun s b => advance (s,b)) st

def header (w : _root_.OAI.Computability.IntegerMultiplication.Bits.Word) : Tally × _root_.OAI.Computability.IntegerMultiplication.Bits.Word := (scanning w (true,[],[])).2

end
end OAI.Computability.MultitapeWeakETH.SparsePreparation
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshDiagonalFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native setup of the two diagonal comparisons at a refresh site

The six computed registers contain both old half-wire intervals and both starts in the
parent's external bundles. All offsets come from the constructed segment tables. The
expression program hands control directly to the linked comparison code.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.DiagonalFrame

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open PhaseRecipe NewSlots PairSimulation NodeArguments RefreshMapOperands OperandInputs
open scoped Fin.CommRing

variable {a b g dH w pcs regs params d₀ : ℕ}

/-- Computes the old outgoing and incoming interval endpoints and the corresponding segment
starts in the new external half-wires. -/
def fields (degree : ℕ) (external : Fin d₀) (I : OperandInputs.Input) : Fin 6 → Expr :=
  let z := I.parent.siteOrd
  let slot := ArgumentSite.portIndex degree z I.lanes
  let idx := ArgumentSite.diagonal degree z I.lanes
  let oldOut := ArgumentAddress.field degree I.child false slot
  let oldIn := ArgumentAddress.field degree I.child true slot
  let extOut := ArgumentAddress.fieldStatic I.parent false external
  let extIn := ArgumentAddress.fieldStatic I.parent true external
  ![oldOut,oldOut.add (.load (I.widthOut.add idx)),extOut.add (.load (I.offOut.add idx)),
    oldIn,oldIn.add (.load (I.widthIn.add idx)),extIn.add (.load (I.offIn.add idx))]

end CompressorRecords.PortRefresh.DiagonalFrame

end VPVNP
end Computability
end OAI
end


