-- Prove2me | Definitions.hex_18.hex_58.Def_OAIQ684E002
-- name    : OAIQ684E002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T16:49:43.743774+00:00
-- url     : https://prove2.me/theorems/18587248-b024-5007-87f4-23df5d3cf7f9
-- title:
--   Definitions bundle OAIQ684E002 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1230 declarations of OpenAI's Lean: 799 definitions, 96 inductive types or structures, 55 instances and 280 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.CNFNetwork.Key`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck.Row`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck.check`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.endKeys`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.joinKeys`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.occurrences`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.realSlot`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.siteKeys`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.slots`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.stages`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.sumKey`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.wireKeys`, `OAI.Computability.MultitapeWeakETH.CallProgram.Phase`, `OAI.Computability.MultitapeWeakETH.CoarseTraceBound`, `OAI.Computability.MultitapeWeakETH.DecisionTapes.Agrees`, `OAI.Computability.MultitapeWeakETH.DecisionTapes.code`, `OAI.Computability.MultitapeWeakETH.DecisionTapes.live`, `OAI.Computability.MultitapeWeakETH.DecisionTapes.machine`, `OAI.Computability.MultitapeWeakETH.DecisionTapes.move`, `OAI.Computability.MultitapeWeakETH.DecisionTapes.observe`, `OAI.Computability.MultitapeWeakETH.DecisionTapes.start`, `OAI.Computability.MultitapeWeakETH.Difference.chunk`, `OAI.Computability.MultitapeWeakETH.Difference.correction`, `OAI.Computability.MultitapeWeakETH.Difference.maskFor`, `OAI.Computability.MultitapeWeakETH.Difference.message`, `OAI.Computability.MultitapeWeakETH.Difference.unpack`, `OAI.Computability.MultitapeWeakETH.DyadicBudget.index`, `OAI.Computability.MultitapeWeakETH.Eligible`, `OAI.Computability.MultitapeWeakETH.FieldTableBound`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.Aux`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.Block`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.Core`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.CoreMessage`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.Message`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.Pin`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.ProcessorRule`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.Raw`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.Site`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.Varying`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.Wire` and 855 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `DepthThree_MachineBasic`, `DepthThree_MultiTapeMachine`, `KMedian_Expanders_Cayley`, `KMedian_Expanders_Cloud`, `KMedian_Expanders_ExpanderFamily`, `KMedian_Expanders_GraphProducts`, `KMedian_Expanders_GraphRelabel`, `KMedian_Expanders_L2`, `KMedian_Expanders_PortWalk`, `KMedian_Expanders_Rademacher`, `KMedian_Expanders_SpectralWalk`, `KMedian_Expanders_WalkMoments`, `KMedian_Expanders_Walsh`, `KMedian_PCP_Boundary`, `KMedian_PCP_FiniteTest`, `KMedian_PCP_Hadamard`, `KMedian_PCP_QuadraticEncoding`, `MatrixMultiplication_Entropy_ComplexConditionalPrefixWords`, `MatrixMultiplication_Entropy_ComplexConditionalTypeCounting`, `MatrixMultiplication_Entropy_ComplexEntropyContinuity`, `MatrixMultiplication_Entropy_ComplexFiniteEntropy`, `MatrixMultiplication_Entropy_ComplexHierarchyEntropy`, `MatrixMultiplication_Entropy_ComplexHierarchySeparationRates`, `MatrixMultiplication_Entropy_ConditionalRateBridge`, `MatrixMultiplication_Separation_ComplexHierarchyTypeCounting`, `MatrixMultiplication_Separation_ComplexLabelHierarchySeparation`, `MatrixMultiplication_Separation_ComplexRationalTypes`, `MatrixMultiplication_Separation_ComplexStageHierarchyResources`, `MatrixMultiplication_Separation_ComplexTypeCounting`, `MatrixMultiplication_Tensor_ComplexFactorialLogBounds`, `MultitapeWeakETH_BinaryDisplay`, `MultitapeWeakETH_BitRates`, `MultitapeWeakETH_BlockSubtraction`, `MultitapeWeakETH_BoundedSweep`, `MultitapeWeakETH_CNFVolume`, `MultitapeWeakETH_CallProgram`, `MultitapeWeakETH_Capacity`, `MultitapeWeakETH_CoarseTrace`, `MultitapeWeakETH_ColorRate`, `MultitapeWeakETH_CorrectedDisplay`, `MultitapeWeakETH_Deadline`, `MultitapeWeakETH_DecisionTapes`, `MultitapeWeakETH_EntryProgram`, `MultitapeWeakETH_ExternalRoot`, `MultitapeWeakETH_FieldColumns`, `MultitapeWeakETH_FieldTables`, `MultitapeWeakETH_FoldedDisplay`, `MultitapeWeakETH_FoldedNetwork`, `MultitapeWeakETH_FoldedSlices`, `MultitapeWeakETH_FormulaRanks`, `MultitapeWeakETH_FormulaSwitchProgram`, `MultitapeWeakETH_FourCopyTensor`, `MultitapeWeakETH_FrameDecoding`, `MultitapeWeakETH_FrameProgram`, `MultitapeWeakETH_Grouping`, `MultitapeWeakETH_IncidenceRouting`, `MultitapeWeakETH_InputBlocks`, `MultitapeWeakETH_InputCharge`, `MultitapeWeakETH_IntegralSums`, `MultitapeWeakETH_LeafSyntax`, `MultitapeWeakETH_MaskCharge`, `MultitapeWeakETH_MaskEntropy`, `MultitapeWeakETH_MotifArguments`, `MultitapeWeakETH_MotifBuffers`, `MultitapeWeakETH_MotifPorts`, `MultitapeWeakETH_MotifSupply`, `MultitapeWeakETH_Normalization`, `MultitapeWeakETH_Overlay`, `MultitapeWeakETH_PackedFormula`, `MultitapeWeakETH_PackedSwitches`, `MultitapeWeakETH_Payload`, `MultitapeWeakETH_PhysicalBlocks`, `MultitapeWeakETH_PhysicalEpoch`, `MultitapeWeakETH_PhysicalHistory`, `MultitapeWeakETH_PinBudget`, `MultitapeWeakETH_Processor`, `MultitapeWeakETH_ProcessorWires`, `MultitapeWeakETH_ReaderEnumeration`, `MultitapeWeakETH_ResidueFold`, `MultitapeWeakETH_RetainedSupply`, `MultitapeWeakETH_ShiftLaw`, `MultitapeWeakETH_ShrinkHiddenCapacity`, `MultitapeWeakETH_SiteCheck`, `MultitapeWeakETH_SparseClock`, `MultitapeWeakETH_StackDecision`, `MultitapeWeakETH_Supply`, `MultitapeWeakETH_SwitchChecks`, `MultitapeWeakETH_SwitchColumn`, `MultitapeWeakETH_SwitchFlow`, `MultitapeWeakETH_SwitchPayloads`, `MultitapeWeakETH_SyntaxLists`, `MultitapeWeakETH_SyntaxSort`, `MultitapeWeakETH_TablePipeline`, `MultitapeWeakETH_Tables`, `MultitapeWeakETH_TemplateArithmetic`, `MultitapeWeakETH_Terminals`, `MultitapeWeakETH_Trace`, `MultitapeWeakETH_TraceNetwork`, `MultitapeWeakETH_TracePaths`, `MultitapeWeakETH_TraceSchedule`, `MultitapeWeakETH_TraceTables`, `MultitapeWeakETH_Valuation`, `MultitapeWeakETH_VariableClock`, `MultitapeWeakETH_VariableSetup`, `MultitapeWeakETH_VolumeGrid`, `MultitapeWeakETH_WitnessWalk`, `NearSquareRoot_CRTControlledBenes`, `NearSquareRoot_CRTControlledBenesRead`, `NearSquareRoot_CRTControlledBenesRun`, `NearSquareRoot_CRTControlledBenesSplit`, `NearSquareRoot_PrecisionChirpSumProgram`, `NearSquareRoot_PrecisionChirpTable`, `NearSquareRoot_PrecisionGrid`, `NearSquareRoot_PrecisionGridStream`, `RamseyFive_Entropy_Law`, `RamseyFive_Entropy_Map`, `VPVNP_Barycenter`, `VPVNP_Classes`, `VPVNP_CloudReplacement`, `VPVNP_CompressionHistory`, `VPVNP_CompressionParameters`, `VPVNP_CompressionSchedule`, `VPVNP_CompressorBlockIndex`, `VPVNP_CompressorBlockMetadata`, `VPVNP_CompressorBundleRankLayout`, `VPVNP_CompressorCatalogRates`, `VPVNP_CompressorChoiceGrid`, `VPVNP_CompressorChoiceRAM`, `VPVNP_CompressorExecutionCalendar`, `VPVNP_CompressorFlatRowOperands`, `VPVNP_CompressorGreedyPrepareHeaderAccess`, `VPVNP_CompressorGreedyVisitWalk`, `VPVNP_CompressorNativePassRates`, `VPVNP_CompressorPassTimeline`, `VPVNP_CompressorPayloadWrite`, `VPVNP_CompressorPublishedHeadsRun`, `VPVNP_CompressorRecordChoices`, `VPVNP_CompressorRecordFrame`, `VPVNP_CompressorRecordGreedy`, `VPVNP_CompressorRecordGreedyInit`, `VPVNP_CompressorRecordGreedySlots`, `VPVNP_CompressorRecordGreedyWalk`, `VPVNP_CompressorRecordRefresh`, `VPVNP_CompressorRecordRefreshAllocation`, `VPVNP_CompressorRecordRefreshArgumentAddress`, `VPVNP_CompressorRecordRefreshNewSlots`, `VPVNP_CompressorRecordRefreshOldWidths`, `VPVNP_CompressorRecordRefreshPrepareAllocation`, `VPVNP_CompressorRecordSlices`, `VPVNP_CompressorRecordSlots`, `VPVNP_CompressorRecordsABWidths`, `VPVNP_CompressorRecordsBundleGather`, `VPVNP_CompressorRecordsBundleKeys`, `VPVNP_CompressorRecordsBundleRAM`, `VPVNP_CompressorRecordsController`, `VPVNP_CompressorRecordsCopyIncidence`, `VPVNP_CompressorRecordsCursorCapacity`, `VPVNP_CompressorRecordsCursorWords`, `VPVNP_CompressorRecordsDemandRAM`, `VPVNP_CompressorRecordsDemandScan`, `VPVNP_CompressorRecordsLevelCalendar`, `VPVNP_CompressorRecordsOnline`, `VPVNP_CompressorRecordsRowRecipe`, `VPVNP_CompressorRecordsSchedule`, `VPVNP_CompressorRecordsSelectedScore`, `VPVNP_CompressorRecordsShrink`, `VPVNP_CompressorRecordsShrinkGreedyLayout`, `VPVNP_CompressorRecordsShrinkHistory`, `VPVNP_CompressorRecordsShrinkPreimages`, `VPVNP_CompressorRecordsShrinkRAM`, `VPVNP_CompressorRecordsShrinkRankSpace`, `VPVNP_CompressorRecordsShrinkScan`, `VPVNP_CompressorRefreshFrontFrame`, `VPVNP_CompressorRefreshIncidenceWorkerSafety`, `VPVNP_CompressorRefreshLevelRecipe`, `VPVNP_CompressorRefreshTermDataFrame`, `VPVNP_CompressorScheduledSliceRates`, `VPVNP_CompressorShrinkABSliceRecipe`, `VPVNP_CompressorShrinkABSliceTable`, `VPVNP_CompressorShrinkBundlePackets`, `VPVNP_CompressorShrinkBundlePlan`, `VPVNP_CompressorShrinkBundleWalk`, `VPVNP_CompressorShrinkDemandGather`, `VPVNP_CompressorShrinkGeometryCharge`, `VPVNP_CompressorShrinkKernelSlices`, `VPVNP_CompressorShrinkLevelSpace`, `VPVNP_CompressorShrinkOutputAllocation`, `VPVNP_CompressorShrinkResidentCosts`, `VPVNP_CompressorShrinkResidentHeaders`, `VPVNP_CompressorShrinkResidentLayout`, `VPVNP_CompressorShrinkResidentOwners`, `VPVNP_CompressorShrinkResidentPackets`, `VPVNP_CompressorShrinkScheduledRun`, `VPVNP_CompressorShrinkScoreBounds`, `VPVNP_CompressorShrinkScoreVisits`, `VPVNP_CompressorShrinkScoreWalk`, `VPVNP_CompressorShrinkSelectedEmission`, `VPVNP_CompressorShrinkSetupFootprint`, `VPVNP_CompressorShrinkSliceSweep`, `VPVNP_CompressorShrinkSlotFixedOperands`, `VPVNP_CompressorShrinkSlotPlan`, `VPVNP_CompressorShrinkSlotScheduledRuns`, `VPVNP_CompressorShrinkTermPackets`, `VPVNP_CompressorSliceAdjacency`, `VPVNP_CompressorSliceIndexedStarts`, `VPVNP_CompressorSliceSchedule`, `VPVNP_CompressorSlotAddresses`, `VPVNP_CompressorSlotBaseLookup`, `VPVNP_CompressorSlotFillFootprint`, `VPVNP_CompressorSlotLevel`, `VPVNP_CompressorSlotLevelRecipe`, `VPVNP_CompressorSlotOrder`, `VPVNP_CompressorSlotOutputLayout`, `VPVNP_CompressorSlotOutputRecipe`, `VPVNP_CompressorSlotOwnerDecode`, `VPVNP_CompressorSlotOwnerFootprint`, `VPVNP_CompressorSlotOwners`, `VPVNP_CompressorSlotSchedule`, `VPVNP_CompressorSlotWidthScan`, `VPVNP_CompressorSurvivingCells`, `VPVNP_CompressorTermWorker`, `VPVNP_CompressorTermWorkerScan`, `VPVNP_CompressorTimelineDepth`, `VPVNP_ConfigurationClosure`, `VPVNP_CouplingAmplification`, `VPVNP_CrossingCard`, `VPVNP_CrossingPlacement`, `VPVNP_CubeExclusion`, `VPVNP_CursorBounds`, `VPVNP_CursorNetwork`, `VPVNP_CursorPadding`, `VPVNP_CursorRouting`, `VPVNP_DegreeRefresh`, `VPVNP_DegreeRefreshActualStep`, `VPVNP_DegreeRefreshKernel`, `VPVNP_DegreeRefreshMotif`, `VPVNP_DegreeRefreshPayloads`, `VPVNP_DegreeRefreshStep`, `VPVNP_DegreeRefreshWidths`, `VPVNP_Diagonal`, `VPVNP_ExtensionAmplification`, `VPVNP_ExteriorLevelRates`, `VPVNP_ExteriorLevels`, `VPVNP_GeneratorProducts`, `VPVNP_LaneReindex`, `VPVNP_LayerWalk`, `VPVNP_LiveHeaderBounded`, `VPVNP_LiveHeaderExpressions`, `VPVNP_LiveNominationSweep`, `VPVNP_LivePublicExpr`, `VPVNP_MarkedEndpointOperation`, `VPVNP_MarkedPowers`, `VPVNP_MarkedSplitBound`, `VPVNP_MarkedSplitIdentity`, `VPVNP_MarkedTensor`, `VPVNP_MatrixWire`, `VPVNP_MidpointUnion`, `VPVNP_MotifAdmission`, `VPVNP_MotifEntry`, `VPVNP_MotifEntryWitness`, `VPVNP_MotifGrid`, `VPVNP_NetworkMonomials`, `VPVNP_NormRigidity`, `VPVNP_PairNodeArguments`, `VPVNP_PairNodeChildSlots`, `VPVNP_PairPendingArguments`, `VPVNP_PairResidentFrameColumn`, `VPVNP_PairShrinkCallFields`, `VPVNP_PairShrinkHiddenDecode`, `VPVNP_PairShrinkHiddenGuess`, `VPVNP_PairShrinkHiddenParser`, `VPVNP_PairShrinkHiddenStep`, `VPVNP_PairShrinkSurvivingOperands`, `VPVNP_PairSimulationAssembly`, `VPVNP_PairSimulationEndpointBits`, `VPVNP_PairSimulationFinalBits`, `VPVNP_PairSimulationHistory`, `VPVNP_PairSimulationLeafArena`, `VPVNP_PairSimulationLeafStartup`, `VPVNP_PairSimulationMapCallArg`, `VPVNP_PairSimulationMapLookup`, `VPVNP_PairSimulationNodeFieldSpace`, `VPVNP_PairSimulationSelectorRow`, `VPVNP_PairTraversalNativeRows`, `VPVNP_PairTraversalRoles`, `VPVNP_PairTraversalRows`, `VPVNP_PolynomialBounds`, `VPVNP_PortMatching`, `VPVNP_PrimedCounterGuessWord`, `VPVNP_PrimedInputRAMChoices`, `VPVNP_PrimedInputRAMExecution`, `VPVNP_PrimedInputRAMFlow`, `VPVNP_RAMBuckets`, `VPVNP_RAMLayout`, `VPVNP_RAMParameters`, `VPVNP_RAMProcessorCreditPorts`, `VPVNP_RAMProcessorSiteTestsWord`, `VPVNP_RAMSiteBounds`, `VPVNP_RAMSiteInput`, `VPVNP_RAMSortCompareCost`, `VPVNP_RAMSortReplay`, `VPVNP_RAMTapeChargesControl`, `VPVNP_RAMTapeISAPrepare`, `VPVNP_RAMTapeInputParameters`, `VPVNP_RAMTapeInputParametersFromSize`, `VPVNP_RAMTapeInputParametersWidth`, `VPVNP_RAMTapeInputPorts`, `VPVNP_RAMTapePhysicalInput`, `VPVNP_RAMTapeProcessorPublic`, `VPVNP_RAMTapePublicExprCompiler`, `VPVNP_RAMTapePublicExprVector`, `VPVNP_RAMTapeRecordWord`, `VPVNP_RAMTapeSiteCutBank`, `VPVNP_RAMTapeSitePostBank`, `VPVNP_RAMTapeSortCompareBits`, `VPVNP_RAMTapeSortLayerRowsPorts`, `VPVNP_RAMTapeSortOffsetsCode`, `VPVNP_RAMTapeSortOneStagePorts`, `VPVNP_RAMTapeSortRowAddress`, `VPVNP_RAMTapeSortRowPorts`, `VPVNP_RAMTapeSortSchedule`, `VPVNP_RAMTapeSortStages`, `VPVNP_RAMTapeSuccessors`, `VPVNP_RAMTapeValidatorSetup`, `VPVNP_RAMTapeWordOperands`, `VPVNP_RefreshHistory`, `VPVNP_SectorSpeeds`, `VPVNP_ShiftedBlockCuts`, `VPVNP_ShiftedBlocks`, `VPVNP_ShiftedCrossing`, `VPVNP_ShiftedFactorization`, `VPVNP_ShiftedPairing`, `VPVNP_ShiftedReadout`, `VPVNP_ShrinkEnergy`, `VPVNP_SlotDemandSlices`, `VPVNP_SlotRegularization`, `VPVNP_SpectralCompactGap`, `VPVNP_SpectralGeometry`, `VPVNP_SpectralLocalization`, `VPVNP_SpectralLocalizationRational`, `VPVNP_SpectralLocalizationRing`, `VPVNP_SpectralMatching`, `VPVNP_SpectralMidpointTower`, `VPVNP_SpectralPolynomialBound`, `VPVNP_SpectralSectorMap`, `VPVNP_SpectralSeparation`, `VPVNP_SpectralStateHom`, `VPVNP_SpectralStates`, `VPVNP_SpectralTangent`, `VPVNP_SpectralTangentRay`, `VPVNP_SplitWireExtension`, `VPVNP_StarGrowth`, `VPVNP_StateCount`, `VPVNP_TwoMarkedSplit`, `VPVNP_TwoMarkedTransport`, `VPVNP_WalkEnergy`, `VPVNP_WireCoupling`, `VPVNP_WireGeodesic`, `VPVNP_WireTensor`.
--
--   **Imports.** It imports the published bundles `Def_DepthThree`, `Def_OAIIntMulTapeModel` and `Def_OAIIntMulTapes`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E003` and `OAIQ684E004`; the statement `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.rawRate_le`; the proof of `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.rawRate_le`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra at commit 3344da5

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Expect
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
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Torsor.Defs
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
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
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
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Defs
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
import Mathlib.Data.Fin.Rev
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
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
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
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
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
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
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
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Init
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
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
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Basic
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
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
import Mathlib.RingTheory.Ideal.Quotient.Basic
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
import Mathlib.Tactic.Choose
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_69.hex_93.Def_DepthThree
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes

section
-- module Solutions.OAIQ684.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h

/-- Mathlib's newer `TensorProduct.inductionOn` (no `zero` case: it is the `tmul` case at
`0 ⊗ₜ 0`); ours has only `TensorProduct.induction_on`, which asks for one. Not named
`TensorProduct.inductionOn`: inside `namespace OAI` that would make `open TensorProduct` open
`OAI.TensorProduct` instead of Mathlib's. -/
@[elab_as_elim]
theorem tensorInductionOn {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : TensorProduct R M N → Prop} (z : TensorProduct R M N)
    (tmul : ∀ x y, motive (TensorProduct.tmul R x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add
/-- Mathlib's newer case names for `FreeGroup.induction_on` (`one`, where ours says `C1`). -/
@[elab_as_elim]
theorem freeGroupInductionOn {α : Type*} {C : FreeGroup α → Prop} (z : FreeGroup α) (one : C 1)
    (of : ∀ x, C (FreeGroup.of x)) (inv_of : ∀ x, C (FreeGroup.of x) → C (FreeGroup.of x)⁻¹)
    (mul : ∀ x y, C x → C y → C (x * y)) : C z :=
  FreeGroup.induction_on z one of inv_of mul
/-- The first projection of a probability measure on a product: found by instance search in d13f23b
(total `Measure.map`), here a measurable map. -/
instance isProbabilityMeasure_map_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.fst) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
instance isProbabilityMeasure_map_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.snd) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
instance isProbabilityMeasure_map_subtype_val {α : Type*} [MeasurableSpace α] {p : α → Prop}
    {μ : MeasureTheory.Measure {a // p a}} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Subtype.val) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
/-- Mathlib d13f23b's `YoungDiagram.card_transpose`. -/
@[simp]
theorem _root_.YoungDiagram.card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  unfold YoungDiagram.card
  apply Finset.card_bij (fun c _ => c.swap)
  · intro c hc
    have : c ∈ μ.transpose := hc
    rw [YoungDiagram.mem_transpose] at this
    exact this
  · intro a _ b _ h
    simpa using h
  · intro b hb
    refine ⟨b.swap, ?_, by simp⟩
    show b.swap ∈ μ.transpose
    rw [YoungDiagram.mem_transpose]
    simpa using hb
/-- For a measurable equivalence `e`, `IsProbabilityMeasure (μ.map e)` is found by instance search
(Mathlib d13f23b finds it for every map `f`: there `Measure.map` of a non-measurable map is a Dirac
mass, here it is `0`, so only the measurable case can be shimmed). -/
instance isProbabilityMeasure_map_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ]
    (e : α ≃ᵐ β) : MeasureTheory.IsProbabilityMeasure (μ.map e) :=
  MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
/-- `simp` closes `2 ≤ ∞` in `WithTop ℕ∞` (the smoothness order) in Mathlib d13f23b; ours has the
lemma only for `1` and casts (AffineBernstein, `isSymmSndFDerivAt (by simp)`, 2026-10-26). -/
@[simp]
theorem ofNat_le_infty (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  ENat.LEInfty.out
section Y
instance closedSubmoduleNormedAddCommGroup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedAddCommGroup K :=
  inferInstanceAs (NormedAddCommGroup K.toSubmodule)
instance closedSubmoduleNormedSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedSpace 𝕜 K :=
  inferInstanceAs (NormedSpace 𝕜 K.toSubmodule)
instance closedSubmoduleInner {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : InnerProductSpace 𝕜 K :=
  inferInstanceAs (InnerProductSpace 𝕜 K.toSubmodule)
end Y

/-- The underlying ⋆-subalgebra of a von Neumann algebra is norm closed, found by instance search in
d13f23b (Kadison similarity, oaiq-075). -/
instance vonNeumannToStarSubalgebraIsClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : VonNeumannAlgebra H) : IsClosed (P.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  have := Set.isClosed_centralizer (Set.centralizer (P.carrier))
  rw [P.centralizer_centralizer'] at this
  exact this
/-- A closed non-unital ⋆-subalgebra of a C⋆-algebra is star ordered (d13f23b's `Subtype.starOrderedRing` is an
instance for every closed non-unital ⋆-subalgebra class; OpenAI's projection corners rely on it, q360). -/
instance nonUnitalStarSubalgebraStarOrderedRing {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)] : StarOrderedRing S := by
  refine StarOrderedRing.of_nonneg_iff' (fun {a b} h c => ?_) (fun {s} => ?_)
  · show ((c : A) + (a : A)) ≤ (c : A) + (b : A)
    exact add_le_add le_rfl (show (a : A) ≤ (b : A) from h)
  · constructor
    · intro hs
      have hs' : (0 : A) ≤ (s : A) := hs
      have hmem : CFC.sqrt (s : A) ∈ S := by
        rw [CFC.sqrt_eq_real_sqrt _ hs']
        exact cfcₙ_mem (𝕜 := ℝ) (𝕜' := ℂ) (s := S) _ s.property
      refine ⟨⟨CFC.sqrt (s : A), hmem⟩, Subtype.ext ?_⟩
      show (s : A) = star (CFC.sqrt (s : A)) * CFC.sqrt (s : A)
      rw [CFC.sqrt_nonneg _ |>.isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hs']
    · rintro ⟨t, rfl⟩
      show (0 : A) ≤ star (t : A) * (t : A)
      exact star_mul_self_nonneg _
/-- A closed commutative ⋆-subalgebra of a C⋆-algebra is a commutative C⋆-algebra, found by instance search
in d13f23b (Kadison similarity, oaiq-075). A def, made a local instance by the port only in modules naming
`CommCStarAlgebra` or `IsMulCommutative` (`oaiport.comm_cstar_line`): as a global instance it made `whnf` time out in
FactorGeneration modules with their own `CStarAlgebra` instances on a subalgebra (oaiq-122). -/
@[reducible]
noncomputable def starSubalgebraCommCStarAlgebra {B : Type*} [CStarAlgebra B] (A : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] [IsMulCommutative A] : CommCStarAlgebra A :=
  { StarSubalgebra.cstarAlgebra A with
    mul_comm := fun a b => IsMulCommutative.is_comm.comm a b }
/-- Mathlib d13f23b's `MeasurableSpace Circle` (Mathlib.MeasureTheory.Group.Circle): the subtype structure. A def,
turned on as a local instance in the modules that use the characters `𝐞`/`fourierChar`/`probChar` (q141). -/
@[reducible] def circleMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype (· ∈ Submonoid.unitSphere ℂ)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ684.DepthThree_MachineBasic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

universe uDepth1 uDepth2 uDepth3 uDepth4 uDepth5 uDepth6 uDepth7 uDepth8 uDepth9 uDepth10 uDepth11 uDepth12

namespace DepthThreeLowerBound

@[simp] theorem runSteps_zero {S : Type uDepth1} (step : S → Option S) (c : Option S) :
    runSteps step 0 c = c := rfl

structure FiniteMachine where
  Γ : Type
  [alphabetInhabited : Inhabited Γ]
  [alphabetFinite : Fintype Γ]
  Λ : Type
  [stateInhabited : Inhabited Λ]
  [stateFinite : Fintype Λ]
  inputSymbol : Bool → Γ
  input_injective : Function.Injective inputSymbol
  input_ne_blank : ∀ b, inputSymbol b ≠ default
  code : Turing.TM0.Machine Γ Λ
  accept : Λ → Bool

attribute [instance] FiniteMachine.alphabetInhabited FiniteMachine.alphabetFinite
  FiniteMachine.stateInhabited FiniteMachine.stateFinite

end DepthThreeLowerBound

end OAI
end

section
-- module Solutions.OAIQ684.DepthThree_MultiTapeMachine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

universe uDepth1 uDepth2 uDepth3 uDepth4 uDepth5 uDepth6 uDepth7 uDepth8 uDepth9

namespace DepthThreeLowerBound

deriving instance DecidableEq, Inhabited for HeadMove

instance instFintypeHeadMove : Fintype HeadMove where
  elems := { .left, .stay, .right }
  complete := by
    intro m
    cases m <;> simp

@[simp] theorem HeadMove.apply_left {Γ : Type uDepth1} [Inhabited Γ] (t : Turing.Tape Γ) :
    HeadMove.left.apply t = t.move Turing.Dir.left := rfl

@[simp] theorem HeadMove.apply_stay {Γ : Type uDepth2} [Inhabited Γ] (t : Turing.Tape Γ) :
    HeadMove.stay.apply t = t := rfl

@[simp] theorem HeadMove.apply_right {Γ : Type uDepth3} [Inhabited Γ] (t : Turing.Tape Γ) :
    HeadMove.right.apply t = t.move Turing.Dir.right := rfl

@[simp] theorem multiTapeStep_eq_none_iff {K : Type uDepth7} {Γ : Type uDepth8} {Q : Type uDepth9} [Inhabited Γ]
    (code : MultiTapeCode K Γ Q) (c : MultiTapeCfg K Γ Q) :
    multiTapeStep code c = none ↔ code c.q (fun k => (c.tapes k).head) = none := by
  unfold multiTapeStep
  cases h : code c.q (fun k => (c.tapes k).head) <;> simp

namespace FiniteMultiTapeMachine

@[simp] theorem init_q (M : FiniteMultiTapeMachine) (input : List Bool) :
    (M.init input).q = M.initialState := rfl

@[simp] theorem init_inputTape (M : FiniteMultiTapeMachine) (input : List Bool) :
    (M.init input).tapes M.inputTape = Turing.Tape.mk₁ (input.map M.inputSymbol) := by
  simp [init]

end FiniteMultiTapeMachine

end DepthThreeLowerBound

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_PortWalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPPortWalk

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

structure PortGraph (V D : Type) where
  rotate : V × D ≃ V × D
  involutive : Function.Involutive rotate

namespace PortGraph
variable {V D : Type} (G : PortGraph V D)
def step (v : V) (d : D) : V := (G.rotate (v,d)).1
def back (v : V) (d : D) : D := (G.rotate (v,d)).2

@[simp] theorem rotate_step_back (v : V) (d : D) :
    G.rotate (G.step v d, G.back v d) = (v,d) := G.involutive (v,d)
@[simp] theorem step_back (v : V) (d : D) :
    G.step (G.step v d) (G.back v d) = v := congrArg Prod.fst (G.rotate_step_back v d)
@[simp] theorem back_back (v : V) (d : D) :
    G.back (G.step v d) (G.back v d) = d := congrArg Prod.snd (G.rotate_step_back v d)

def trace : (n : ℕ) → V → (Fin n → D) → Fin (n+1) → V
  | 0, v, _ => fun _ => v
  | n+1, v, c => Fin.cases v (trace n (G.step v (c 0)) (fun i => c i.succ))

@[simp] theorem trace_zero (n : ℕ) (v : V) (c : Fin n → D) : G.trace n v c 0 = v := by
  cases n <;> rfl

@[simp] theorem trace_succ (n : ℕ) (v : V) (c : Fin (n+1) → D) (i : Fin (n+1)) :
    G.trace (n+1) v c i.succ = G.trace n (G.step v (c 0)) (fun j => c j.succ) i := rfl

end PortGraph
end MetricKMedian.PCP

end Inline_PCPPortWalk

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_PCP_FiniteTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPFiniteTest

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

noncomputable def testRate {S : Type} [Fintype S] (reject : S → Prop) : ℝ := by
  classical
  exact 𝔼 s, if reject s then 1 else 0

section Rates
variable {S T : Type} [Fintype S] [Fintype T]

theorem testRate_congr {p q : S → Prop} (h : ∀ s, p s ↔ q s) : testRate p = testRate q := by
  classical
  apply expect_congr rfl
  intro s _
  simp only [h s]

theorem testRate_true [Nonempty S] : testRate (fun _ : S => True) = 1 := by
  classical
  simp [testRate]

theorem testRate_complement (p : S → Prop) [Nonempty S] :
    testRate p + testRate (fun s => ¬ p s) = 1 := by
  classical
  unfold testRate
  rw [← expect_add_distrib]
  convert Fintype.expect_one (ι := S) (M := ℝ) using 1
  all_goals try with_reducible_and_instances rfl
  apply expect_congr rfl
  intro s _
  by_cases hp : p s <;> simp [hp]

theorem testRate_equiv (e : S ≃ T) (p : T → Prop) :
    testRate (fun s => p (e s)) = testRate p := by
  classical
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

end Rates

end MetricKMedian.PCP

end Inline_PCPFiniteTest

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_SpectralWalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPSpectralWalk

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

section FiniteEnergy
variable {S T : Type} [Fintype S] [Fintype T]

theorem expect_prod (f : S × T → ℝ) :
    (𝔼 p, f p) = 𝔼 s, 𝔼 t, f (s,t) := by
  rw [← univ_product_univ, expect_product]

noncomputable def energy (f : S → ℝ) : ℝ := 𝔼 s, f s ^ 2
noncomputable def pairing (f g : S → ℝ) : ℝ := 𝔼 s, f s * g s

end FiniteEnergy

namespace PortGraph
variable {V D : Type} [Fintype V] [Fintype D] [Nonempty D]
variable (G : PortGraph V D)

noncomputable def adjacency (f : V → ℝ) (v : V) : ℝ := 𝔼 d, f (G.step v d)

def Contracts (ρ : ℝ) : Prop :=
  ∀ f : V → ℝ, (𝔼 v, f v) = 0 → energy (G.adjacency f) ≤ ρ^2 * energy f

noncomputable def propagate : ℕ → (V → ℝ) → V → ℝ
  | 0, f => f
  | n+1, f => G.adjacency (propagate n f)

omit [Fintype V] [Nonempty D] in
@[simp] theorem propagate_zero (f : V → ℝ) : G.propagate 0 f = f := rfl
omit [Fintype V] [Nonempty D] in
@[simp] theorem propagate_succ (n : ℕ) (f : V → ℝ) :
    G.propagate (n+1) f = G.adjacency (G.propagate n f) := rfl

end PortGraph
end MetricKMedian.PCP

end Inline_PCPSpectralWalk

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_PCP_Hadamard
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPHadamard

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

abbrev Bit := ZMod 2
abbrev BitVector (V : Type) := V → Bit

theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  have hlt := ZMod.val_lt b
  have hb : b.val = 0 ∨ b.val = 1 := by omega
  rcases hb with hb | hb
  · left; apply ZMod.val_injective 2; simpa using hb
  · right; apply ZMod.val_injective 2; change b.val = 1; exact hb

theorem bit_add_one_ne_zero (b : Bit) : b + 1 ≠ 0 ↔ b = 0 := by
  rcases bit_cases b with rfl | rfl <;> decide

section Balance
variable {G : Type} [AddCommGroup G] [Fintype G]

theorem linear_nonzero_rate (g : G →+ Bit) (z : G) (hz : g z ≠ 0) :
    testRate (fun x => g x ≠ 0) = 1/2 := by
  have hg : g z = 1 := (bit_cases (g z)).resolve_left hz
  have he := testRate_equiv (Equiv.addRight z) (fun x => g x ≠ 0)
  have hc : testRate (fun x => g (x + z) ≠ 0) =
      testRate (fun x => ¬ (g x ≠ 0)) := by
    apply testRate_congr
    intro x
    simp only [map_add, hg, bit_add_one_ne_zero, not_not]
  have hcomp := testRate_complement (fun x => g x ≠ 0)
  change testRate (fun x => g (x + z) ≠ 0) = _ at he
  linarith

end Balance

section Vectors
variable {V W : Type} [Fintype V] [Fintype W]

def dot (x y : BitVector V) : Bit := ∑ i, x i * y i

@[simp] theorem dot_add_left (x y z : BitVector V) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, add_mul, sum_add_distrib]
@[simp] theorem dot_add_right (x y z : BitVector V) : dot x (y+z) = dot x y + dot x z := by
  simp [dot, mul_add, sum_add_distrib]
@[simp] theorem dot_zero_left (x : BitVector V) : dot 0 x = 0 := by simp [dot]
@[simp] theorem dot_zero_right (x : BitVector V) : dot x 0 = 0 := by simp [dot]

def dotHom (x : BitVector V) : BitVector V →+ Bit where
  toFun := dot x
  map_zero' := dot_zero_right x
  map_add' := dot_add_right x

end Vectors
end MetricKMedian.PCP

end Inline_PCPHadamard

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_PCP_QuadraticEncoding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPQuadraticEncoding

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

section Algebra
variable {I T : Type} [Fintype I] [Fintype T]

@[simp] theorem dot_sum (a : BitVector I) (x : T → BitVector I) :
    dot a (∑ t, x t) = ∑ t, dot a (x t) := map_sum (dotHom a) _ _

@[simp] theorem dot_smul (a x : BitVector I) (c : Bit) :
    dot a (c • x) = c * dot a x := ZMod.map_smul (dotHom a) c x

end Algebra

namespace RelationEncoding
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

abbrev Variable (I A : Type) := I ⊕ A

def witness (label : A → BitVector I) (a : A) : BitVector (Variable I A) :=
  Sum.elim (label a) (Pi.single a 1)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[simp] theorem witness_left (label : A → BitVector I) (a : A) (i : I) :
    witness label a (.inl i) = label a i := rfl

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[simp] theorem witness_right (label : A → BitVector I) (a b : A) :
    witness label a (.inr b) = if b = a then 1 else 0 := by
  simp [witness, Pi.single_apply]

end RelationEncoding
end MetricKMedian.PCP

end Inline_PCPQuadraticEncoding

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_PCP_Boundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPBoundary

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

section Code
variable {I : Type} [Fintype I] [DecidableEq I]

@[simp] theorem dot_single (a : BitVector I) (i : I) :
    dot a (Pi.single i 1) = a i := by
  simp [dot, Pi.single_apply, mul_ite]

end Code

end MetricKMedian.PCP

end Inline_PCPBoundary

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_Walsh
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPWalsh

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

namespace Walsh
noncomputable def sign (b : Bit) : ℝ := if b=0 then 1 else -1
@[simp] lemma sign_zero : sign 0=1 := by simp [sign]
@[simp] lemma sign_one : sign 1= -1 := by norm_num [sign]
lemma sign_cases (b : Bit) : sign b=1 ∨ sign b= -1 := by
  rcases bit_cases b with rfl | rfl <;> simp
@[simp] lemma sign_sq (b : Bit) : sign b ^ 2=1 := by
  rcases sign_cases b with h | h <;> rw [h] <;> norm_num

variable {I : Type} [Fintype I]
noncomputable def character (b x : BitVector I) : ℝ := sign (dot b x)
@[simp] lemma character_zero (x : BitVector I) : character 0 x=1 := by simp [character]
@[simp] lemma character_sq (b x : BitVector I) : character b x^2=1 := by simp [character]
lemma character_cases (b x : BitVector I) : character b x=1 ∨ character b x= -1 := sign_cases _

variable [DecidableEq I]

noncomputable def coefficient (f : BitVector I → ℝ) (b : BitVector I) : ℝ :=
  pairing f (character b)

@[simp] lemma coefficient_zero (f : BitVector I → ℝ) : coefficient f 0=𝔼 x, f x := by
  simp [coefficient,pairing]

end Walsh
end MetricKMedian.PCP

end Inline_PCPWalsh

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_Cayley
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPCayley

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

namespace Walsh
variable {I D : Type} [Fintype I] [DecidableEq I]

def cayleyRotate (g : D → BitVector I) (p : BitVector I × D) : BitVector I × D :=
  (p.1+g p.2,p.2)
omit [Fintype I] [DecidableEq I] in
lemma cayleyRotate_involutive (g : D → BitVector I) : Function.Involutive (cayleyRotate g) := by
  rintro ⟨v,d⟩
  unfold cayleyRotate
  congr 1
  have hg : g d+g d=0 := funext (fun i => CharTwo.add_self_eq_zero (g d i))
  rw [add_assoc,hg,add_zero]

def cayley (g : D → BitVector I) : PortGraph (BitVector I) D where
  rotate := { toFun := cayleyRotate g
              invFun := cayleyRotate g
              left_inv := cayleyRotate_involutive g
              right_inv := cayleyRotate_involutive g }
  involutive := cayleyRotate_involutive g

omit [Fintype I] [DecidableEq I] in
@[simp] lemma cayley_step (g : D → BitVector I) (v : BitVector I) (d : D) :
    (cayley g).step v d=v+g d := rfl

variable [Fintype D] [Nonempty D]
noncomputable def bias (g : D → BitVector I) (b : BitVector I) : ℝ := 𝔼 d, character b (g d)

end Walsh
end MetricKMedian.PCP

end Inline_PCPCayley

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_GraphProducts
attribute [-simp] _root_.OAI.MetricKMedian.PCP.Walsh.cayley_step
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPGraphProducts

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

namespace PortGraph
variable {V D S : Type}

def squareRotate (G : PortGraph V D) (p : V × (D × D)) : V × (D × D) :=
  (G.step (G.step p.1 p.2.1) p.2.2,
   (G.back (G.step p.1 p.2.1) p.2.2,G.back p.1 p.2.1))

lemma squareRotate_involutive (G : PortGraph V D) : Function.Involutive (squareRotate G) := by
  rintro ⟨v,d,e⟩
  simp only [squareRotate,step_back,back_back]

def square (G : PortGraph V D) : PortGraph V (D × D) where
  rotate := { toFun := squareRotate G
              invFun := squareRotate G
              left_inv := squareRotate_involutive G
              right_inv := squareRotate_involutive G }
  involutive := squareRotate_involutive G

@[simp] lemma square_step (G : PortGraph V D) (v : V) (de : D × D) :
    G.square.step v de=G.step (G.step v de.1) de.2 := rfl

variable [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]

def zigzagRotate (G : PortGraph V D) (H : PortGraph D S)
    (p : (V × D) × (S × S)) : (V × D) × (S × S) :=
  ((G.step p.1.1 (H.step p.1.2 p.2.1),
    H.step (G.back p.1.1 (H.step p.1.2 p.2.1)) p.2.2),
   (H.back (G.back p.1.1 (H.step p.1.2 p.2.1)) p.2.2,H.back p.1.2 p.2.1))

omit [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]

lemma zigzagRotate_involutive (G : PortGraph V D) (H : PortGraph D S) :
    Function.Involutive (zigzagRotate G H) := by
  rintro ⟨⟨v,d⟩,s,t⟩
  simp only [zigzagRotate,step_back,back_back]

def zigzag (G : PortGraph V D) (H : PortGraph D S) : PortGraph (V × D) (S × S) where
  rotate := { toFun := zigzagRotate G H
              invFun := zigzagRotate G H
              left_inv := zigzagRotate_involutive G H
              right_inv := zigzagRotate_involutive G H }
  involutive := zigzagRotate_involutive G H

@[simp] lemma zigzag_step (G : PortGraph V D) (H : PortGraph D S) (v : V × D) (s : S × S) :
    (G.zigzag H).step v s=(G.step v.1 (H.step v.2 s.1),
      H.step (G.back v.1 (H.step v.2 s.1)) s.2) := rfl

variable [Fintype S] [Nonempty S]

noncomputable def cloud (H : PortGraph D S) (f : V × D → ℝ) : V × D → ℝ :=
  fun p => H.adjacency (fun d => f (p.1,d)) p.2
noncomputable def permute (G : PortGraph V D) (f : V × D → ℝ) : V × D → ℝ :=
  fun p => f (G.rotate p)

end PortGraph
end MetricKMedian.PCP

end Inline_PCPGraphProducts

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_L2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPL2

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

section
variable {S : Type} [Fintype S]

noncomputable def l2 (f : S → ℝ) : ℝ := Real.sqrt (energy f)

end

end MetricKMedian.PCP

end Inline_PCPL2

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_Cloud
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPCloud

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

namespace PortGraph
variable {V D S : Type} [Fintype V] [Fintype D] [Nonempty D]
  [Fintype S] [Nonempty S]

noncomputable def average (f : V × D → ℝ) : V → ℝ := fun v => 𝔼 d, f (v,d)
def lift (f : V → ℝ) : V × D → ℝ := fun p => f p.1
noncomputable def residual (f : V × D → ℝ) : V × D → ℝ := fun p => f p-lift (average f) p

end PortGraph
end MetricKMedian.PCP

end Inline_PCPCloud

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_GraphRelabel
attribute [-simp] _root_.OAI.MetricKMedian.PCP.PortGraph.square_step _root_.OAI.MetricKMedian.PCP.PortGraph.zigzag_step _root_.OAI.MetricKMedian.PCP.Walsh.cayley_step
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPGraphRelabel

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

namespace PortGraph
variable {V D W E : Type}

def relabel (G : PortGraph V D) (e : V ≃ W) (d : D ≃ E) : PortGraph W E where
  rotate := ((Equiv.prodCongr e d).symm.trans G.rotate).trans (Equiv.prodCongr e d)
  involutive p := by
    change (Equiv.prodCongr e d) (G.rotate ((Equiv.prodCongr e d).symm
      ((Equiv.prodCongr e d) (G.rotate ((Equiv.prodCongr e d).symm p)))))=p
    rw [Equiv.symm_apply_apply,G.involutive,Equiv.apply_symm_apply]

@[simp] lemma relabel_step (G : PortGraph V D) (e : V ≃ W) (d : D ≃ E) (v : W) (s : E) :
    (G.relabel e d).step v s=e (G.step (e.symm v) (d.symm s)) := rfl

end PortGraph
end MetricKMedian.PCP

end Inline_PCPGraphRelabel

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_WalkMoments
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPWalkMoments

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

variable {D : Type} [Fintype D]

theorem expect_word_succ (n : ℕ) (f : (Fin (n+1) → D) → ℝ) :
    (𝔼 c, f c) = 𝔼 d : D, 𝔼 c : Fin n → D, f (Fin.cons d c) := by
  have h := Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n+1) => D))
    (fun p : D × (Fin n → D) => f (Fin.cons p.1 p.2)) f (fun _ => rfl)
  rw [← h, expect_prod]

end MetricKMedian.PCP

end Inline_PCPWalkMoments

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_Rademacher
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPRademacher

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

namespace Rademacher
variable {S : Type} [Fintype S] [Nonempty S] (f : S → ℝ)
variable (hf : ∀ x, f x = 1 ∨ f x = -1) (hmean : (𝔼 x, f x)=0)

include hf hmean in
lemma expect_apply (H : ℝ → ℝ) : (𝔼 x, H (f x)) = (H 1 + H (-1))/2 := by
  have he (x : S) : H (f x) = (1+f x)/2*H 1+(1-f x)/2*H (-1) := by
    rcases hf x with h | h <;> rw [h] <;> ring
  simp_rw [he]
  rw [expect_add_distrib, ← expect_mul, ← expect_mul, ← Finset.expect_div,
    ← Finset.expect_div, expect_add_distrib, expect_sub_distrib, hmean]
  simp only [Fintype.expect_const]
  ring

def wordSum (n : ℕ) (c : Fin n → S) : ℝ := ∑ i, f (c i)
noncomputable def moment (n k : ℕ) : ℝ := 𝔼 c : Fin n → S, wordSum f n c ^ k

omit [Fintype S] [Nonempty S] in
lemma wordSum_cons (n : ℕ) (x : S) (c : Fin n → S) :
    wordSum f (n+1) (Fin.cons x c) = f x + wordSum f n c := by
  simp [wordSum, Fin.sum_univ_succ]

include hf hmean

lemma moment_succ (n k : ℕ) : moment f (n+1) k =
    𝔼 c : Fin n → S, ((wordSum f n c+1)^k+(wordSum f n c-1)^k)/2 := by
  unfold moment
  rw [expect_word_succ, expect_comm]
  apply expect_congr rfl
  intro c _
  simp_rw [wordSum_cons, add_comm (f _) (wordSum f n c)]
  simpa only [sub_eq_add_neg] using expect_apply f hf hmean (fun z => (wordSum f n c+z)^k)

lemma moment2_succ (n : ℕ) : moment f (n+1) 2 = moment f n 2 + 1 := by
  rw [moment_succ f hf hmean]
  have he (s : ℝ) : ((s+1)^2+(s-1)^2)/2=s^2+1 := by ring
  simp_rw [he]
  rw [expect_add_distrib, Fintype.expect_const]
  rfl

lemma moment4_succ (n : ℕ) : moment f (n+1) 4 = moment f n 4 + 6*moment f n 2 + 1 := by
  rw [moment_succ f hf hmean]
  have he (s : ℝ) : ((s+1)^4+(s-1)^4)/2=s^4+6*s^2+1 := by ring
  simp_rw [he]
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect, Fintype.expect_const]
  rfl

lemma moment6_succ (n : ℕ) : moment f (n+1) 6 =
    moment f n 6 + 15*moment f n 4 + 15*moment f n 2 + 1 := by
  rw [moment_succ f hf hmean]
  have he (s : ℝ) : ((s+1)^6+(s-1)^6)/2=s^6+15*s^4+15*s^2+1 := by ring
  simp_rw [he]
  simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const, moment]

lemma moment8_succ (n : ℕ) : moment f (n+1) 8 =
    moment f n 8 + 28*moment f n 6 + 70*moment f n 4 + 28*moment f n 2 + 1 := by
  rw [moment_succ f hf hmean]
  have he (s : ℝ) : ((s+1)^8+(s-1)^8)/2=s^8+28*s^6+70*s^4+28*s^2+1 := by ring
  simp_rw [he]
  simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const, moment]

lemma moment10_succ (n : ℕ) : moment f (n+1) 10 =
    moment f n 10 + 45*moment f n 8 + 210*moment f n 6 + 210*moment f n 4 +
      45*moment f n 2 + 1 := by
  rw [moment_succ f hf hmean]
  have he (s : ℝ) : ((s+1)^10+(s-1)^10)/2=
      s^10+45*s^8+210*s^6+210*s^4+45*s^2+1 := by ring
  simp_rw [he]
  simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const, moment]

theorem moments_bound (n : ℕ) :
    moment f n 2 ≤ n ∧ moment f n 4 ≤ 3*(n:ℝ)^2 ∧
    moment f n 6 ≤ 15*(n:ℝ)^3 ∧ moment f n 8 ≤ 105*(n:ℝ)^4 ∧
    moment f n 10 ≤ 945*(n:ℝ)^5 := by
  induction n with
  | zero => simp [moment,wordSum]
  | succ n ih =>
    rcases ih with ⟨h2,h4,h6,h8,h10⟩
    rw [moment2_succ f hf hmean, moment4_succ f hf hmean,
      moment6_succ f hf hmean, moment8_succ f hf hmean, moment10_succ f hf hmean]
    push_cast
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have hn2 : (0:ℝ) ≤ (n:ℝ)^2 := sq_nonneg _
    have hn3 : (0:ℝ) ≤ (n:ℝ)^3 := pow_nonneg hn _
    constructor
    · linarith
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor
    · nlinarith
    · nlinarith

end Rademacher
end MetricKMedian.PCP

end Inline_PCPRademacher

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_ExpanderFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPExpanderFamily

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

namespace ExpanderFamily

abbrev SmallPort := Fin (2^44)
abbrev Degree := SmallPort × SmallPort
abbrev Branch := Degree × Degree

def growth : ℕ := (2^44)^4

noncomputable def baseVertexEquiv : BitVector (Fin 176) ≃ Branch :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Fintype.card_prod]
    norm_num)

def Vertex : ℕ → Type
  | 0 => Unit
  | n+1 => Vertex n × Branch

instance vertexFintype : (n : ℕ) → Fintype (Vertex n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := vertexFintype n; inferInstanceAs (Fintype (Vertex n × Branch))

instance vertexNonempty : (n : ℕ) → Nonempty (Vertex n)
  | 0 => inferInstanceAs (Nonempty Unit)
  | n+1 => letI := vertexNonempty n; inferInstanceAs (Nonempty (Vertex n × Branch))

def level (n : ℕ) : ℕ := Nat.log growth (n+1)+1

end ExpanderFamily
end MetricKMedian.PCP

end Inline_PCPExpanderFamily

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ComplexFiniteEntropy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

noncomputable section

namespace MatrixMultiplication.Foundation

open scoped BigOperators

def entropyTerm (p : ℝ) : ℝ := -p * Real.log p

def finiteEntropy {A : Type*} [Fintype A] (p : A → ℝ) : ℝ := ∑ a, entropyTerm (p a)

@[simp] theorem entropyTerm_zero : entropyTerm 0 = 0 := by simp [entropyTerm]

structure FiniteLaw (A : Type*) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace FiniteLaw

variable {A B : Type*} [Fintype A] [Fintype B]

def map (p : FiniteLaw A) (f : A → B) : FiniteLaw B := by
  classical
  exact
    { mass := fun b => ∑ a, if f a = b then p.mass a else 0
      nonneg := fun b => Finset.sum_nonneg fun a _ => by
        split_ifs
        · exact p.nonneg a
        · exact le_rfl
      total := by
        rw [Finset.sum_comm]
        simpa using p.total }

@[simp] theorem map_mass [DecidableEq B] (p : FiniteLaw A) (f : A → B) (b : B) :
    (p.map f).mass b = ∑ a, if f a = b then p.mass a else 0 := by
  classical
  dsimp only [map]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a = b <;> simp only [h, ite_true, if_true, ite_false, if_false]

def joint (p : FiniteLaw A) (q : A → FiniteLaw B) : FiniteLaw (A × B) where
  mass ab := p.mass ab.1 * (q ab.1).mass ab.2
  nonneg ab := mul_nonneg (p.nonneg ab.1) ((q ab.1).nonneg ab.2)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, (q _).total, p.total]

def conditional (p : FiniteLaw A) (f : A → B) (b : B) : FiniteLaw A := by
  classical
  exact if hzero : (p.map f).mass b = 0 then p else
    { mass := fun a => (if f a = b then p.mass a else 0) / (p.map f).mass b
      nonneg := fun a => div_nonneg
        (by split_ifs; exact p.nonneg a; exact le_rfl) ((p.map f).nonneg b)
      total := by
        rw [← Finset.sum_div, ← map_mass p f b, div_self hzero] }

end FiniteLaw
end MatrixMultiplication.Foundation

end

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ComplexEntropyContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

noncomputable section

open scoped Topology
open Filter

namespace MatrixMultiplication.Foundation

@[simp] theorem entropyTerm_one : entropyTerm 1 = 0 := by simp [entropyTerm]

@[fun_prop] theorem continuous_entropyTerm : Continuous entropyTerm :=
  Real.continuous_negMulLog

@[fun_prop] theorem continuous_finiteEntropy {A : Type*} [Fintype A] :
    Continuous (finiteEntropy : (A → ℝ) → ℝ) := by
  unfold finiteEntropy
  exact continuous_finsetSum _ fun value _ =>
    continuous_entropyTerm.comp (continuous_apply value)

namespace FiniteLaw

variable {A : Type*} [Fintype A]

def uniform (A : Type*) [Fintype A] [Nonempty A] : FiniteLaw A where
  mass _a := (Fintype.card A : ℝ)⁻¹
  nonneg _a := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have hn : (Fintype.card A : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card A)).ne'
    simp [Finset.sum_const, nsmul_eq_mul, hn]

@[simp] theorem uniform_mass [Nonempty A] (a : A) :
    (uniform A).mass a = (Fintype.card A : ℝ)⁻¹ := rfl

end FiniteLaw
end MatrixMultiplication.Foundation

end

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Separation_ComplexRationalTypes
attribute [-simp] _root_.OAI.MatrixMultiplication.Foundation.FiniteLaw.uniform_mass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite type counts, hierarchy separation and tensor execution bounds. -/

namespace MatrixMultiplication.Foundation

open scoped BigOperators

structure RationalLaw (A : Type*) [Fintype A] where
  mass : A → ℚ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace RationalLaw

variable {A B : Type*} [Fintype A] [Fintype B]

def toFiniteLaw (p : RationalLaw A) : FiniteLaw A where
  mass a := p.mass a
  nonneg a := by exact_mod_cast p.nonneg a
  total := by exact_mod_cast p.total

@[simp] theorem toFiniteLaw_mass (p : RationalLaw A) (a : A) :
    p.toFiniteLaw.mass a = (p.mass a : ℝ) := rfl

end RationalLaw

end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Separation_ComplexTypeCounting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite type counts, hierarchy separation and tensor execution bounds. -/

namespace MatrixMultiplication.Foundation

open scoped BigOperators

variable {A I J : Type*} [Fintype A] [DecidableEq A] [Fintype I] [Fintype J]
  [DecidableEq I]

def wordPopulation (w : I → A) (a : A) : ℕ := Fintype.card {i // w i = a}

omit [DecidableEq I] in
theorem wordPopulation_sum (w : I → A) :
    ∑ a, wordPopulation w a = Fintype.card I := by
  simpa [wordPopulation] using Fintype.card_congr (Equiv.sigmaFiberEquiv w)

omit [Fintype A] [DecidableEq I] in
theorem wordPopulation_reindex (w : I → A) (e : J ≃ I) (a : A) :
    wordPopulation (w ∘ e) a = wordPopulation w a :=
  Fintype.card_congr (Equiv.subtypeEquiv e fun _ => Iff.rfl)

abbrev ExactWords (counts : A → ℕ) :=
  {w : Fin (∑ a, counts a) → A // ∀ a, wordPopulation w a = counts a}

theorem wordPopulation_sigma_fst (counts : A → ℕ) (a : A) :
    wordPopulation (fun i : Σ b, Fin (counts b) => i.1) a = counts a := by
  let e : {i : Σ b, Fin (counts b) // i.1 = a} ≃ Fin (counts a) :=
    { toFun := fun i => i.property ▸ i.val.2
      invFun := fun i => ⟨⟨a, i⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨b, i⟩, h⟩
        cases h
        rfl
      right_inv := by intro i; rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem exactWords_nonempty (counts : A → ℕ) : Nonempty (ExactWords counts) := by
  classical
  let e : Fin (∑ a, counts a) ≃ (Σ a, Fin (counts a)) :=
    Fintype.equivOfCardEq (by simp)
  refine ⟨⟨(fun i : Σ a, Fin (counts a) => i.1) ∘ e, ?_⟩⟩
  intro a
  rw [wordPopulation_reindex, wordPopulation_sigma_fst]

omit [Fintype A] [DecidableEq I] in
theorem samePopulation_iff_permutation (w v : I → A) :
    (∀ a, wordPopulation v a = wordPopulation w a) ↔
      ∃ e : Equiv.Perm I, w ∘ e = v := by
  classical
  constructor
  · intro h
    let es : ∀ a, {i // v i = a} ≃ {i // w i = a} :=
      fun a => Fintype.equivOfCardEq (h a)
    refine ⟨Equiv.ofFiberEquiv es, ?_⟩
    funext i
    exact Equiv.ofFiberEquiv_map es i
  · rintro ⟨e, rfl⟩ a
    exact wordPopulation_reindex w e a

theorem samePopulation_card_mul (w : I → A) :
    Fintype.card {v : I → A // ∀ a, wordPopulation v a = wordPopulation w a} *
      (∏ a, (wordPopulation w a).factorial) = (Fintype.card I).factorial := by
  classical
  let G := DomMulAct (Equiv.Perm I)
  let : Fintype G := Fintype.ofEquiv (Equiv.Perm I) DomMulAct.mk
  let eOrbit : {v : I → A // ∀ a, wordPopulation v a = wordPopulation w a} ≃
      MulAction.orbit G w :=
    Equiv.subtypeEquivRight fun v => by
      rw [samePopulation_iff_permutation, MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨e, he⟩
        exact ⟨DomMulAct.mk e, he⟩
      · rintro ⟨g, hg⟩
        exact ⟨DomMulAct.mk.symm g, hg⟩
  let eStab : MulAction.stabilizer G w ≃
      {e : Equiv.Perm I // w ∘ e = w} :=
    Equiv.subtypeEquiv DomMulAct.mk.symm fun _ => DomMulAct.mem_stabilizer_iff
  have hstab : Fintype.card (MulAction.stabilizer G w) =
      ∏ a, (wordPopulation w a).factorial := by
    rw [Fintype.card_congr eStab]
    exact DomMulAct.stabilizer_card w
  have hgroup : Fintype.card G = (Fintype.card I).factorial :=
    (Fintype.card_congr DomMulAct.mk.symm).trans Fintype.card_perm
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G w
  rw [← Fintype.card_congr eOrbit, hstab, hgroup] at h
  exact h

theorem exactWords_card (counts : A → ℕ) :
    Fintype.card (ExactWords counts) = Nat.multinomial Finset.univ counts := by
  classical
  obtain ⟨w⟩ := exactWords_nonempty counts
  let e : ExactWords counts ≃
      {v : Fin (∑ a, counts a) → A // ∀ a,
        wordPopulation v a = wordPopulation w.val a} :=
    Equiv.subtypeEquivRight fun v => by simp only [w.property]
  have h := samePopulation_card_mul w.val
  rw [← Fintype.card_congr e] at h
  simp only [w.property, Fintype.card_fin] at h
  exact Nat.eq_div_of_mul_eq_left
    (ne_of_gt (Nat.prod_factorial_pos Finset.univ counts)) h

end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Tensor_ComplexFactorialLogBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite coefficient tensors and their algebraic transformations. -/

namespace MatrixMultiplication.Foundation

open Filter
open scoped Topology

noncomputable def factorialLogRemainder (n : ℕ) : ℝ :=
  Real.log (Nat.factorial n : ℝ) - ((n : ℝ) * Real.log n - n)

@[simp] theorem factorialLogRemainder_zero : factorialLogRemainder 0 = 0 := by
  simp [factorialLogRemainder]

end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ComplexConditionalTypeCounting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

namespace MatrixMultiplication.Foundation

open scoped BigOperators

variable {A B I : Type*} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]

abbrev PopulationWords (I : Type*) [Fintype I] (counts : A → ℕ) :=
  {w : I → A // ∀ a, wordPopulation w a = counts a}

noncomputable def populationWordsEquiv (counts : A → ℕ)
    (h : Fintype.card I = ∑ a, counts a) : PopulationWords I counts ≃ ExactWords counts := by
  let e : I ≃ Fin (∑ a, counts a) := Fintype.equivFinOfCardEq h
  exact
    { toFun := fun w =>
        ⟨w.val ∘ e.symm, fun a => (wordPopulation_reindex w.val e.symm a).trans (w.property a)⟩
      invFun := fun w =>
        ⟨w.val ∘ e, fun a => (wordPopulation_reindex w.val e a).trans (w.property a)⟩
      left_inv := by
        intro w
        apply Subtype.ext
        funext i
        simp
      right_inv := by
        intro w
        apply Subtype.ext
        funext i
        simp }

theorem populationWords_card (counts : A → ℕ)
    (h : Fintype.card I = ∑ a, counts a) :
    Fintype.card (PopulationWords I counts) = Nat.multinomial Finset.univ counts := by
  rw [Fintype.card_congr (populationWordsEquiv counts h), exactWords_card]

abbrev ConditionalWords (w : I → A) (counts : A → B → ℕ) :=
  {r : I → B // ∀ a b, Fintype.card {i // w i = a ∧ r i = b} = counts a b}

def fiberWordEquiv (w : I → A) : (I → B) ≃ (∀ a, {i // w i = a} → B) where
  toFun r _ i := r i.val
  invFun r i := r (w i) ⟨i, rfl⟩
  left_inv _ := rfl
  right_inv := by
    intro r
    funext a i
    rcases i with ⟨i, hi⟩
    cases hi
    rfl

omit [Fintype A] [Fintype B] [DecidableEq I] in
theorem wordPopulation_fiber (w : I → A) (r : I → B) (a : A) (b : B) :
    wordPopulation (fun i : {i // w i = a} => r i.val) b =
      Fintype.card {i // w i = a ∧ r i = b} :=
  Fintype.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun i => w i = a) (fun i => r i = b))

def conditionalWordsEquiv (w : I → A) (counts : A → B → ℕ) :
    ConditionalWords w counts ≃ ∀ a, PopulationWords {i // w i = a} (counts a) := by
  let e : ConditionalWords w counts ≃
      {r : ∀ a, {i // w i = a} → B // ∀ a b, wordPopulation (r a) b = counts a b} :=
    Equiv.subtypeEquiv (fiberWordEquiv w) fun r => by
      change (∀ a b, Fintype.card {i // w i = a ∧ r i = b} = counts a b) ↔
        ∀ a b, wordPopulation (fun i : {i // w i = a} => r i.val) b = counts a b
      simp only [wordPopulation_fiber]
  exact e.trans (Equiv.subtypePiEquivPi
    (β := fun a : A => {i // w i = a} → B)
    (p := fun a r => ∀ b, wordPopulation r b = counts a b))

theorem conditionalWords_card (w : I → A) (counts : A → B → ℕ)
    (h : ∀ a, wordPopulation w a = ∑ b, counts a b) :
    Fintype.card (ConditionalWords w counts) =
      ∏ a, Nat.multinomial Finset.univ (counts a) := by
  rw [Fintype.card_congr (conditionalWordsEquiv w counts), Fintype.card_pi]
  exact Finset.prod_congr rfl fun a _ => populationWords_card (counts a) (h a)

end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ComplexHierarchyEntropy
attribute [-simp] _root_.OAI.MatrixMultiplication.Foundation.FiniteLaw.uniform_mass _root_.OAI.MatrixMultiplication.Foundation.RationalLaw.toFiniteLaw_mass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

namespace MatrixMultiplication.Foundation

open scoped BigOperators

universe u v

noncomputable section

def LabelRecord (Label : ℕ → Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => LabelRecord Label n × Label n

instance labelRecordFintype (Label : ℕ → Type u) [∀ n, Fintype (Label n)] :
    (n : ℕ) → Fintype (LabelRecord Label n)
  | 0 => by
      change Fintype PUnit
      infer_instance
  | n + 1 => by
      letI := labelRecordFintype Label n
      change Fintype (LabelRecord Label n × Label n)
      infer_instance

def labelRecordOf {A : Type v} {Label : ℕ → Type u}
    (labels : ∀ n, A → Label n) : (n : ℕ) → A → LabelRecord Label n
  | 0, _ => PUnit.unit
  | n + 1, a => (labelRecordOf labels n a, labels n a)

structure FiniteLabelHierarchy (Label : ℕ → Type u) [∀ n, Fintype (Label n)]
    (depth : ℕ) where
  conditional : ∀ n, n < depth → LabelRecord Label n → FiniteLaw (Label n)

namespace FiniteLabelHierarchy

variable {Label : ℕ → Type u} [∀ n, Fintype (Label n)] {depth : ℕ}

def prefixLaw (h : FiniteLabelHierarchy Label depth) :
    (n : ℕ) → n ≤ depth → FiniteLaw (LabelRecord Label n)
  | 0, _ =>
      { mass := fun _ => 1
        nonneg := fun _ => zero_le_one
        total := by
          classical
          refine Finset.sum_eq_single_of_mem (PUnit.unit : LabelRecord Label 0)
            (Finset.mem_univ _) ?_
          intro r _ hr
          cases r
          exact (hr rfl).elim }
  | n + 1, hn =>
      (h.prefixLaw n (Nat.le_of_succ_le hn)).joint
        (h.conditional n (Nat.lt_of_succ_le hn))

@[simp] theorem prefixLaw_zero_mass (h : FiniteLabelHierarchy Label depth)
    (hn : 0 ≤ depth) (r : LabelRecord Label 0) :
    (h.prefixLaw 0 hn).mass r = 1 := rfl

@[simp] theorem prefixLaw_succ (h : FiniteLabelHierarchy Label depth)
    (n : ℕ) (hn : n + 1 ≤ depth) :
    h.prefixLaw (n + 1) hn =
      (h.prefixLaw n (Nat.le_of_succ_le hn)).joint
        (h.conditional n (Nat.lt_of_succ_le hn)) := rfl

@[simp] theorem prefixLaw_succ_mass (h : FiniteLabelHierarchy Label depth)
    (n : ℕ) (hn : n + 1 ≤ depth) (r : LabelRecord Label n) (s : Label n) :
    (h.prefixLaw (n + 1) hn).mass (r, s) =
      (h.prefixLaw n (Nat.le_of_succ_le hn)).mass r *
        (h.conditional n (Nat.lt_of_succ_le hn) r).mass s := rfl

def refinementEntropy (h : FiniteLabelHierarchy Label depth) (n : ℕ) : ℝ :=
  if hn : n < depth then
    ∑ r, (h.prefixLaw n (Nat.le_of_lt hn)).mass r *
      finiteEntropy (h.conditional n hn r).mass
  else 0

end FiniteLabelHierarchy

end
end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Separation_ComplexHierarchyTypeCounting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite type counts, hierarchy separation and tensor execution bounds. -/

noncomputable section

namespace MatrixMultiplication.Foundation

open scoped BigOperators

universe u v

def pushforwardCounts {A B : Type*} [Fintype A]
    (counts : A → ℕ) (label : A → B) (b : B) : ℕ := by
  classical
  exact ∑ a, if label a = b then counts a else 0

theorem pushforwardCounts_apply {A B : Type*} [Fintype A]
    (counts : A → ℕ) (label : A → B) (hinjective : Function.Injective label)
    (a : A) : pushforwardCounts counts label (label a) = counts a := by
  classical
  simp [pushforwardCounts, hinjective.eq_iff]

theorem pushforwardCounts_sum_pair {A B C : Type*}
    [Fintype A] [Fintype C] (counts : A → ℕ)
    (coarse : A → B) (fine : A → C) (b : B) :
    (∑ c, pushforwardCounts counts (fun a => (coarse a, fine a)) (b, c)) =
      pushforwardCounts counts coarse b := by
  classical
  unfold pushforwardCounts
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hab : coarse a = b
  · simp [Prod.mk.injEq, hab]
  · simp [Prod.mk.injEq, hab]

namespace LabelHierarchyCounts

variable {Label : ℕ → Type u} [∀ n, Fintype (Label n)]

def refinementCount (counts : ∀ n, LabelRecord Label n → ℕ) (n : ℕ) : ℕ :=
  ∏ r : LabelRecord Label n,
    Nat.multinomial Finset.univ (fun s : Label n => counts (n + 1) (r, s))

def sourcePrefixCounts {A : Type v} [Fintype A] (counts : A → ℕ)
    (labels : ∀ n, A → Label n) (n : ℕ) : LabelRecord Label n → ℕ :=
  pushforwardCounts counts (labelRecordOf labels n)

theorem sourcePrefixCounts_compatible {A : Type v} [Fintype A]
    (counts : A → ℕ) (labels : ∀ n, A → Label n) (n : ℕ)
    (r : LabelRecord Label n) :
    sourcePrefixCounts counts labels n r =
      ∑ s : Label n, sourcePrefixCounts counts labels (n + 1) (r, s) :=
  (pushforwardCounts_sum_pair counts (labelRecordOf labels n) (labels n) r).symm

end LabelHierarchyCounts
end MatrixMultiplication.Foundation

end

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Separation_ComplexLabelHierarchySeparation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite type counts, hierarchy separation and tensor execution bounds. -/

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace LabelHierarchySeparation

section ExactPools

variable {X Y Z Prefix Label : Type*} [DecidableEq Label]

noncomputable def poolEnumeration (pool : Prefix → Finset Label) (k : ℕ)
    (counts : ∀ p, (pool p).card = k) : ∀ p, ↥(pool p) ≃ Fin k :=
  fun p => Finset.equivFinOfCardEq (counts p)

end ExactPools

end LabelHierarchySeparation
end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ComplexHierarchySeparationRates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

noncomputable section

namespace MatrixMultiplication.Foundation

open Filter
open scoped BigOperators Topology

namespace HierarchySeparationRates

universe u v w

def populationEntropyRate {B : Type*} [Fintype B] (counts : B → ℕ) : ℝ :=
  (∑ b, counts b : ℕ) *
    finiteEntropy (fun b => (counts b : ℝ) / (∑ b, counts b : ℕ))

section FinitePools

variable {I : Type u} [Fintype I] {Alphabet : I → Type v}
  [∀ i, Fintype (Alphabet i)]

def poolTypeCount (counts : ∀ i, Alphabet i → ℕ) (i : I) (t : ℕ) : ℕ :=
  Nat.multinomial Finset.univ (fun b => t * counts i b)

def poolEntropyTotal (counts : ∀ i, Alphabet i → ℕ) : ℝ :=
  ∑ i, populationEntropyRate (counts i)

def pairingProduct (counts : ∀ i, Alphabet i → ℕ) (t : ℕ) : ℕ :=
  ∏ i, poolTypeCount counts i t

end FinitePools

end HierarchySeparationRates
end MatrixMultiplication.Foundation

end

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Separation_ComplexStageHierarchyResources
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite type counts, hierarchy separation and tensor execution bounds. -/

noncomputable section

namespace MatrixMultiplication.Foundation.StageHierarchyResources

open Filter HierarchySeparationRates LabelHierarchyCounts
open scoped BigOperators Topology

universe u v

local instance (priority := low) instDecidableEq_solutions {B : Type*} : DecidableEq B := Classical.decEq B

variable {A : Type u} [Fintype A] {Label : ℕ → Type v}
  [∀ n, Fintype (Label n)]

def stageRefinementCount (counts : A → ℕ) (labels : ∀ n, A → Label n)
    (n t : ℕ) : ℕ :=
  refinementCount (sourcePrefixCounts (fun a => t * counts a) labels) n

def stageNodeCounts (counts : A → ℕ) (labels : ∀ n, A → Label n) (n : ℕ)
    (r : LabelRecord Label n) (s : Label n) : ℕ :=
  sourcePrefixCounts counts labels (n + 1) (r, s)

theorem stageConditionalWords_card {Position : Type*} [Fintype Position]
    (counts : A → ℕ) (labels : ∀ n, A → Label n) (n t : ℕ)
    (w : Position → LabelRecord Label n)
    (hword : ∀ r, wordPopulation w r = sourcePrefixCounts (fun a => t * counts a) labels n r) :
    Fintype.card (ConditionalWords w
      (fun r s => sourcePrefixCounts (fun a => t * counts a) labels (n + 1) (r, s))) =
      stageRefinementCount counts labels n t := by
  exact conditionalWords_card w
    (fun r s => sourcePrefixCounts (fun a => t * counts a) labels (n + 1) (r, s))
    (fun r => (hword r).trans
      (sourcePrefixCounts_compatible (fun a => t * counts a) labels n r))

theorem stageConditionalPool_card {Position : Type*} [Fintype Position]
    (counts : A → ℕ) (labels : ∀ n, A → Label n) (n t : ℕ)
    (w : Position → LabelRecord Label n)
    (hword : ∀ r, wordPopulation w r = sourcePrefixCounts (fun a => t * counts a) labels n r) :
    (Finset.univ.filter (fun fine : Position → Label n =>
      ∀ r s, Fintype.card {i // w i = r ∧ fine i = s} =
        sourcePrefixCounts (fun a => t * counts a) labels (n + 1) (r, s))).card =
      stageRefinementCount counts labels n t := by
  simpa only [ConditionalWords, Fintype.card_subtype] using
    stageConditionalWords_card counts labels n t w hword

def stageEntropyRate (counts : A → ℕ) (labels : ∀ n, A → Label n) (n : ℕ) : ℝ :=
  poolEntropyTotal (stageNodeCounts counts labels n)

end MatrixMultiplication.Foundation.StageHierarchyResources

end

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ComplexConditionalPrefixWords
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

noncomputable section

namespace MatrixMultiplication.Foundation.ConditionalPrefixWords

open LabelHierarchyCounts StageHierarchyResources
open scoped BigOperators

universe u v w

local instance (priority := low) instDecidableEq_solutions {B : Type*} : DecidableEq B := Classical.decEq B

instance labelRecordZero_subsingleton {Label : ℕ → Type v} :
    Subsingleton (LabelRecord Label 0) := by
  change Subsingleton PUnit
  infer_instance

theorem population_fst {B C Position : Type*}
    [Fintype B] [Fintype C] [Fintype Position]
    (word : Position → B × C) (b : B) :
    wordPopulation (fun i => (word i).1) b = ∑ c, wordPopulation word (b, c) := by
  calc
    wordPopulation (fun i => (word i).1) b =
        ∑ c, wordPopulation (fun i : {i // (word i).1 = b} => (word i.val).2) c :=
      (wordPopulation_sum _).symm
    _ = ∑ c, Fintype.card {i // (word i).1 = b ∧ (word i).2 = c} := by
      apply Finset.sum_congr rfl
      intro c hc
      exact wordPopulation_fiber (fun i => (word i).1) (fun i => (word i).2) b c
    _ = ∑ c, wordPopulation word (b, c) := by
      apply Finset.sum_congr rfl
      intro c hc
      simp only [wordPopulation, Prod.ext_iff]

variable {A : Type u} [Fintype A] {Label : ℕ → Type v}
  [∀ n, Fintype (Label n)]

abbrev ExactPrefix (counts : A → ℕ) (labels : ∀ n, A → Label n) (n t : ℕ)
    (Position : Type w) [Fintype Position] :=
  PopulationWords Position (sourcePrefixCounts (fun a => t * counts a) labels n)

variable {Position : Type w} [Fintype Position]
variable {counts : A → ℕ} {labels : ∀ n, A → Label n} {n t : ℕ}

abbrev conditionalPool (old : ExactPrefix counts labels n t Position) :=
  ConditionalWords old.val
    (fun r s => sourcePrefixCounts (fun a => t * counts a) labels (n + 1) (r, s))

def conditionalFinset (old : ExactPrefix counts labels n t Position) :
    Finset (Position → Label n) :=
  Finset.univ.filter (fun fine => ∀ r s,
    Fintype.card {i // old.val i = r ∧ fine i = s} =
      sourcePrefixCounts (fun a => t * counts a) labels (n + 1) (r, s))

@[simp] theorem mem_conditionalFinset (old : ExactPrefix counts labels n t Position)
    (fine : Position → Label n) :
    fine ∈ conditionalFinset old ↔ ∀ r s,
      Fintype.card {i // old.val i = r ∧ fine i = s} =
        sourcePrefixCounts (fun a => t * counts a) labels (n + 1) (r, s) := by
  simp only [conditionalFinset, Finset.mem_filter, Finset.mem_univ, true_and]

def conditionalFinsetEquiv (old : ExactPrefix counts labels n t Position) :
    ↥(conditionalFinset old) ≃ conditionalPool old :=
  Equiv.subtypeEquivRight (fun fine => mem_conditionalFinset old fine)

theorem conditionalFinset_card (old : ExactPrefix counts labels n t Position) :
    (conditionalFinset old).card = stageRefinementCount counts labels n t :=
  stageConditionalPool_card counts labels n t old.val old.property

def conditionalFinsetEquivFin (old : ExactPrefix counts labels n t Position) :
    ↥(conditionalFinset old) ≃ Fin (stageRefinementCount counts labels n t) :=
  LabelHierarchySeparation.poolEnumeration
    (fun previous : ExactPrefix counts labels n t Position => conditionalFinset previous)
    (stageRefinementCount counts labels n t) (fun previous => conditionalFinset_card previous) old

def conditionalPoolEquivFin (old : ExactPrefix counts labels n t Position) :
    conditionalPool old ≃ Fin (stageRefinementCount counts labels n t) :=
  (conditionalFinsetEquiv old).symm.trans (conditionalFinsetEquivFin old)

@[simp] theorem decodedFine_eq_geometryDecode (old : ExactPrefix counts labels n t Position)
    (code : Fin (stageRefinementCount counts labels n t)) :
    ((conditionalPoolEquivFin old).symm code).val =
      ((LabelHierarchySeparation.poolEnumeration
        (fun previous : ExactPrefix counts labels n t Position => conditionalFinset previous)
        (stageRefinementCount counts labels n t)
        (fun previous => conditionalFinset_card previous) old).symm code).val := rfl

def appendPrefix (old : ExactPrefix counts labels n t Position) (fine : conditionalPool old) :
    ExactPrefix counts labels (n + 1) t Position := by
  classical
  refine ⟨fun i => (old.val i, fine.val i), ?_⟩
  rintro ⟨r, s⟩
  refine Eq.trans ?_ (fine.property r s)
  unfold wordPopulation
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun i => Prod.ext_iff)

omit [∀ n, Fintype (Label n)] in
@[simp] theorem appendPrefix_val (old : ExactPrefix counts labels n t Position)
    (fine : conditionalPool old) (i : Position) :
    (appendPrefix old fine).val i = (old.val i, fine.val i) := rfl

def oldPrefix (next : ExactPrefix counts labels (n + 1) t Position) :
    ExactPrefix counts labels n t Position := by
  classical
  refine ⟨fun i => (next.val i).1, ?_⟩
  intro r
  calc
    wordPopulation (fun i => (next.val i).1) r =
        ∑ s : Label n, wordPopulation next.val (r, s) := by
      have h := population_fst next.val r
      refine h.trans ?_
      apply Finset.sum_congr rfl
      intro s hs
      unfold wordPopulation
      exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
    _ = ∑ s : Label n,
        sourcePrefixCounts (fun a => t * counts a) labels (n + 1) (r, s) := by
      apply Finset.sum_congr rfl
      intro s hs
      exact next.property (r, s)
    _ = sourcePrefixCounts (fun a => t * counts a) labels n r :=
      (sourcePrefixCounts_compatible (fun a => t * counts a) labels n r).symm

@[simp] theorem oldPrefix_val (next : ExactPrefix counts labels (n + 1) t Position)
    (i : Position) : (oldPrefix next).val i = (next.val i).1 := rfl

def finePrefix (next : ExactPrefix counts labels (n + 1) t Position) :
    conditionalPool (oldPrefix next) := by
  classical
  refine ⟨fun i => (next.val i).2, ?_⟩
  intro r s
  refine Eq.trans ?_ (next.property (r, s))
  unfold wordPopulation
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun i => by
    change ((next.val i).1 = r ∧ (next.val i).2 = s) ↔ next.val i = (r, s)
    constructor
    · rintro ⟨hfst, hsnd⟩
      exact Prod.ext hfst hsnd
    · intro h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)

@[simp] theorem finePrefix_val (next : ExactPrefix counts labels (n + 1) t Position)
    (i : Position) : (finePrefix next).val i = (next.val i).2 := rfl

@[simp] theorem oldPrefix_appendPrefix (old : ExactPrefix counts labels n t Position)
    (fine : conditionalPool old) : oldPrefix (appendPrefix old fine) = old := by
  apply Subtype.ext
  rfl

def nextPrefixSigmaEquiv (counts : A → ℕ) (labels : ∀ n, A → Label n) (n t : ℕ)
    (Position : Type w) [Fintype Position] :
    ExactPrefix counts labels (n + 1) t Position ≃
      Σ old : ExactPrefix counts labels n t Position, conditionalPool old where
  toFun next := ⟨oldPrefix next, finePrefix next⟩
  invFun p := appendPrefix p.1 p.2
  left_inv next := by
    apply Subtype.ext
    funext i
    rfl
  right_inv := by
    rintro ⟨⟨old, ho⟩, ⟨fine, hf⟩⟩
    rfl

def nextPrefixEquiv (counts : A → ℕ) (labels : ∀ n, A → Label n) (n t : ℕ)
    (Position : Type w) [Fintype Position] :
    ExactPrefix counts labels (n + 1) t Position ≃
      ExactPrefix counts labels n t Position × Fin (stageRefinementCount counts labels n t) :=
  (nextPrefixSigmaEquiv counts labels n t Position).trans
    (Equiv.sigmaEquivProdOfEquiv (fun old => conditionalPoolEquivFin old))

def appendCode (old : ExactPrefix counts labels n t Position)
    (code : Fin (stageRefinementCount counts labels n t)) :
    ExactPrefix counts labels (n + 1) t Position :=
  appendPrefix old ((conditionalPoolEquivFin old).symm code)

@[simp] theorem appendCode_val (old : ExactPrefix counts labels n t Position)
    (code : Fin (stageRefinementCount counts labels n t)) (i : Position) :
    (appendCode old code).val i =
      (old.val i, ((conditionalPoolEquivFin old).symm code).val i) := rfl

@[simp] theorem nextPrefixEquiv_symm_apply
    (old : ExactPrefix counts labels n t Position)
    (code : Fin (stageRefinementCount counts labels n t)) :
    (nextPrefixEquiv counts labels n t Position).symm (old, code) = appendCode old code := rfl

@[simp] theorem nextPrefixEquiv_appendCode
    (old : ExactPrefix counts labels n t Position)
    (code : Fin (stageRefinementCount counts labels n t)) :
    nextPrefixEquiv counts labels n t Position (appendCode old code) = (old, code) :=
  (nextPrefixEquiv counts labels n t Position).apply_symm_apply (old, code)

end MatrixMultiplication.Foundation.ConditionalPrefixWords

end

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ConditionalRateBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite entropy, rate estimates and ordered asymptotic limits. -/

noncomputable section

namespace MatrixMultiplication.ConditionalLabels

open MatrixMultiplication.Foundation Filter StageHierarchyResources HierarchySeparationRates
open LabelHierarchyCounts
open scoped BigOperators Topology Classical

universe u v
variable {A : Type u} [Fintype A] {Label : ℕ → Type v}
  [∀ n, Fintype (Label n)]

def normalizedCountLaw (counts : A → ℕ) (hD : 0 < ∑ a, counts a) : FiniteLaw A where
  mass a := (counts a : ℝ) / (∑ b, counts b : ℕ)
  nonneg a := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  total := by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD))

@[simp] theorem normalizedCountLaw_mass (counts : A → ℕ)
    (hD : 0 < ∑ a, counts a) (a : A) :
    (normalizedCountLaw counts hD).mass a =
      (counts a : ℝ) / (∑ b, counts b : ℕ) := rfl

end MatrixMultiplication.ConditionalLabels

end

end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Tables
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite programmable relations and the outstanding table and trace bounds -/

namespace OAI.Computability.MultitapeWeakETH

/-- Block zero contains the least significant bits of the big-endian word. -/
def block {n : ℕ} (b : ℕ) (i : Fin n) := (n - 1 - i.val) / b

structure Network (n b : ℕ) where
  vertices : ℕ
  edges : ℕ
  src : Fin edges → Fin vertices
  dst : Fin edges → Fin vertices
  width : Fin edges → ℕ
  input : Fin (n ⌈/⌉ b) ↪ Fin vertices
  output : Fin (n ⌈/⌉ b) ↪ Fin vertices

namespace Network

variable {n b : ℕ} (G : Network n b)

def degree (v : Fin G.vertices) : ℕ :=
  (Finset.univ.filter fun e => G.src e = v).card +
  (Finset.univ.filter fun e => G.dst e = v).card

def Bounded (D : ℕ) := (∀ v, G.degree v ≤ D) ∧ ∀ e, G.width e ≤ D * b

def localBits (terminal : Fin (n ⌈/⌉ b) ↪ Fin G.vertices) (v : Fin G.vertices) :=
  { i : Fin n // ∃ j, j.val = block b i ∧ terminal j = v }

/-- A local relation sees only incident labels and bits attached to its vertex.
The two ends of a loop receive the same edge label. -/
abbrev Relation := ∀ v : Fin G.vertices,
  ((e : { e // G.src e = v ∨ G.dst e = v }) → Word (G.width e.val)) →
  (G.localBits G.input v → Bool) → (G.localBits G.output v → Bool) → Prop

def Attains (tables : G.Relation) (x out : Word n) : Prop :=
  ∃ labels : (e : Fin G.edges) → Word (G.width e), ∀ v,
    tables v (fun e => labels e.val) (fun i => x i.val) (fun i => out i.val)

def Good (tables : Word n → G.Relation) (x y : Word n) : Prop :=
  ∃ out, G.Attains (tables y) x out ∧ (∀ other, G.Attains (tables y) x other → other = out) ∧
    100 * errors out (lowProduct x y) ≤ n

end Network

noncomputable def entropyBits (e : ℝ) := Real.binEntropy e / Real.log 2

/-- The char-zero relation-network specialization of Theorem 2.2(1), with
the odd multiplier equal to one and a fixed strict density margin. -/
def PartialTableBound : Prop := ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ,
  ∀ n b, 0 < b → m₀ ≤ n ⌈/⌉ b → ∀ G : Network n b, G.Bounded D →
    ∀ tables : Word n → G.Relation,
      (2 : ℝ)^(-(11/1000 : ℝ) * n) ≤ density (G.Good tables) →
        c * scale (n ⌈/⌉ b) ≤ G.vertices

def retained (M : Machine) (n T : ℕ) : Prop :=
  (∃ seed, threshold n ≤ accurateDensity M n T seed) ∨
    (Sound M ∧ threshold n ≤ nondetDensity M n T)

/-- Lemma 2.3 specialized to length-(sqrt n + 1) epochs. The trace-count
loss is still present in the density exponent and the constants precede the cutoff. -/
def CoarseTraceBound : Prop := ∀ M : Machine, ∃ D A : ℕ, 0 < A ∧ ∃ n₀ : ℕ,
  ∀ n ≥ n₀, ∀ T, retained M n T →
    let b := n.sqrt + 1
    ∃ G : Network n b, G.Bounded D ∧ (G.vertices : ℝ) * b ≤ A * ((b : ℝ) + T + n) ∧
      ∃ tables : Word n → G.Relation,
        (2 : ℝ)^(-(n : ℝ)/100 - A * (1 + (T : ℝ)/b)) ≤ density (G.Good tables)

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FieldTables
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Computability.MultitapeWeakETH.Network

variable {n b : ℕ} (G : Network n b)

abbrev View (v : Fin G.vertices) :=
  ((e : { e // G.src e = v ∨ G.dst e = v }) → Word (G.width e.val)) ×
  (G.localBits G.input v → Bool) × (G.localBits G.output v → Bool)

abbrev Labels := (e : Fin G.edges) → Word (G.width e)

def view (ext : Word n × Word n) (labels : G.Labels) (v : Fin G.vertices) : G.View v :=
  ⟨fun e => labels e.val, fun i => ext.1 i.val, fun i => ext.2 i.val⟩

noncomputable def contract {K : Type*} [CommSemiring K] (table : (v : Fin G.vertices) → G.View v → K)
    (x z : Word n) : K := ∑ s, ∏ v, table v (G.view (x,z) s v)

end OAI.Computability.MultitapeWeakETH.Network

namespace OAI.Computability.MultitapeWeakETH

/-- Singleton nonzero output support for one fixed input. -/
def Network.FieldGood {n b : ℕ} (G : Network n b) {K : Type*} [Field K]
    (tables : Word n → (v : Fin G.vertices) → G.View v → K) (x y : Word n) : Prop :=
  ∃ out, (∃ c : K, c ≠ 0 ∧ ∀ z, G.contract (tables y) x z = if z = out then c else 0) ∧
    100 * errors out (lowProduct x y) ≤ n

/-- The field-valued multiplication case at the numerical parameters used
by the tape lower bound. Its graph and terminal order are common to all columns. -/
def FieldTableBound (K : Type*) [Field K] : Prop := ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ,
  ∀ n b, 0 < b → m₀ ≤ n ⌈/⌉ b → ∀ G : Network n b, G.Bounded D →
    ∀ tables : Word n → (v : Fin G.vertices) → G.View v → K,
      (2 : ℝ)^(-(11/1000 : ℝ) * n) ≤ density (G.FieldGood tables) →
        c * scale (n ⌈/⌉ b) ≤ G.vertices

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.VPVNP_WireTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multipartite tensors and local restrictions

Finite coefficient arrays implement the restriction preorder of Section 2 of
*VP and VNP differ over every field*. Each party has its own finite basis. A
local restriction independently applies one matrix at each party. The ordinary
sum of arrays in the same bases differs from the direct sum, which uses separate
local coordinate blocks at every party.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w w'


universe z

namespace WireTensor

variable {k J R : Type*} [CommSemiring k] [Fintype J] [Fintype R]

/-- The extra edge in `Option R` carries the factorization index. -/
def cutBasis (B : R → Type z) (K : Type z) : Option R → Type z
  | none => K
  | some r => B r

instance cutBasisFintype (B : R → Type z) (K : Type z) [∀ r, Fintype (B r)] [Fintype K]
    (e : Option R) : Fintype (cutBasis B K e) := by
  cases e with
  | none => exact inferInstanceAs (Fintype K)
  | some r => exact inferInstanceAs (Fintype (B r))

/-- The terminals feed into the center on their own side. The remaining edge
carries the common matrix-factorization index from the first center to the second. -/
def cutSource (place : R → J) (center : Bool → J) : Option R → J
  | none => center false
  | some r => place r

/-- Send each routed wire to the center on its selected side of the cut, and the auxiliary wire
to the true-side center. -/
def cutTarget (side : R → Bool) (center : Bool → J) : Option R → J
  | none => center true
  | some r => center (side r)

def cutBasisEquiv (B : R → Type z) (K : Type z) :
    K × ((r : R) → B r) ≃ ((e : Option R) → cutBasis B K e) where
  toFun p | none => p.1 | some r => p.2 r
  invFun x := (x none, fun r ↦ x (some r))
  left_inv _ := rfl
  right_inv x := by funext e; cases e <;> rfl

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FoldedNetwork
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common supply graph for the shifted four-column tables

The four original table factors at the same vertex are grouped at one site.
Their internal wires are independent. Each low-end block has a processor for
two subtractions. The borrow wire out of the last block returns to block zero
where its value is discarded and the input borrows are set to zero. This keeps a uniform pair of borrow ports even for a
one-block word. A folded edge carries two difference blocks to one terminal.
-/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open Finset
open scoped Classical
noncomputable section

variable {n b N : ℕ} (G : Network n b)

abbrev Site (N : ℕ) := Fin G.vertices ⊕ Fin (n ⌈/⌉ b) ⊕ Fin N
abbrev Wire := (Fin 4 × Fin G.edges) ⊕ (Fin 4 × Fin (n ⌈/⌉ b)) ⊕ Fin (n ⌈/⌉ b) ⊕ Fin (n ⌈/⌉ b)

def original (v : Fin G.vertices) : Site G N := Sum.inl v
def processor (i : Fin (n ⌈/⌉ b)) : Site G N := Sum.inr (Sum.inl i)
def terminal (i : Fin N) : Site G N := Sum.inr (Sum.inr i)

def src : Wire G → Site G N
  | .inl (_,e) => original G (G.src e)
  | .inr (.inl (_,j)) => original G (G.output j)
  | .inr (.inr (.inl j)) | .inr (.inr (.inr j)) => processor G j

def dst [NeZero N] : Wire G → Site G N
  | .inl (_,e) => original G (G.dst e)
  | .inr (.inl (_,j)) => processor G j
  | .inr (.inr (.inl j)) => processor G (finRotate _ j)
  | .inr (.inr (.inr j)) => terminal G (Fin.ofNat N j.val)

def width : Wire G → ℕ
  | .inl (_,e) => G.width e
  | .inr (.inl _) => b
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 2*b

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FourCopyTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Contraction of the independently weighted copies on one set of sites -/

namespace OAI.Computability.MultitapeWeakETH.Network

open VPVNP.WireTensor Finset
open scoped Classical
noncomputable section

variable {n b : ℕ} (G : Network n b)

def blockIndex (hb : 0 < b) (i : Fin n) : Fin (n ⌈/⌉ b) :=
  ⟨block b i,(Nat.div_lt_iff_lt_mul hb).mpr (by
    rw [mul_comm]
    exact lt_of_lt_of_le (by omega : n-1-i.val < n) ((ceilDiv_le_iff_le_mul hb).mp le_rfl))⟩

/-- Reading each bit at its owner reconstructs a word, even when its last
block is short. Grouping by vertices neither duplicates nor loses a bit. -/
def terminalWords (hb : 0 < b) (terminal : Fin (n ⌈/⌉ b) ↪ Fin G.vertices) :
    Word n ≃ ((v : Fin G.vertices) → G.localBits terminal v → Bool) where
  toFun w _ i := w i.val
  invFun parts i := parts (terminal (blockIndex hb i)) ⟨i,⟨blockIndex hb i,rfl,rfl⟩⟩
  left_inv _ := rfl
  right_inv parts := by
    funext v i
    obtain ⟨i,⟨j,hj,hv⟩⟩ := i
    have eq : j = blockIndex hb i := Fin.ext hj
    subst j
    subst v
    rfl

variable {K R : Type} [Field K] [Fintype R]

abbrev parallelSrc (e : R × Fin G.edges) := G.src e.2
abbrev parallelDst (e : R × Fin G.edges) := G.dst e.2

def assignmentEquiv :
    ((e : R × Fin G.edges) → Word (G.width e.2)) ≃ (R → G.Labels) where
  toFun z r e := z (r,e)
  invFun z e := z e.1 e.2
  left_inv _ := rfl
  right_inv _ := rfl

end
end OAI.Computability.MultitapeWeakETH.Network
end

section
-- module Solutions.OAIQ684.VPVNP_RAMLayout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The communication fields of the RAM transcript

Lemma 10.1 of *VP and VNP differ over every field* uses two successor fields and
two fields for each cross-site sorting layer. We number the layers in phase order,
with decreasing stride within each phase. A field bit has a contiguous local
offset and either a unique matching bit at another site or a prescribed zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMLayout

/-- In phase `h + phase + 1` of an array with `2^h` positions per site,
the cross-site strides decrease from `2^(h+phase)` to `2^h`. -/
@[ext] structure Layer (d : ℕ) where
  /-- Zero-based phase of the cross-site sorting network, below the number of site-index bits. -/
  phase : ℕ
  /-- Zero-based step in a sorting phase, ranging from zero through the phase number in
  decreasing stride order. -/
  step : ℕ
  phase_lt : phase < d
  step_le : step ≤ phase
  deriving DecidableEq

end RAMLayout

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMBuckets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Partitioning RAM calls by cumulative cost

In Lemma 10.1 of *VP and VNP differ over every field*, the site of a call is
determined by its starting cost. A call costs one plus its number of external
probes. The construction below preserves the full sequence of calls, so calls
with identical costs but different nondeterministic choices remain distinct.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBuckets

variable {Call : Type*}

/-- Cost of a contiguous sequence of calls. -/
def cost (probes : Call → ℕ) : List Call → ℕ
  | [] => 0
  | a :: xs => (1 + probes a) + cost probes xs

@[simp] theorem cost_append (probes : Call → ℕ) (xs ys : List Call) :
    cost probes (xs ++ ys) = cost probes xs + cost probes ys := by
  induction xs with
  | nil => simp [cost]
  | cons a xs ih => simp [cost, ih, Nat.add_assoc]

@[simp] theorem cost_eq_zero_iff (probes : Call → ℕ) (xs : List Call) :
    cost probes xs = 0 ↔ xs = [] := by
  cases xs <;> simp [cost]

/-- One record is emitted per probe, independently of its kind and value. -/
def probeCount (probes : Call → ℕ) : List Call → ℕ
  | [] => 0
  | a :: xs => probes a + probeCount probes xs

end RAMBuckets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BlockSubtraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Low-end block arithmetic for the folded difference processors

The verified VPVNP word-RAM subtraction scan emits the modular difference
least significant bit first. Splitting that scan at arbitrary block boundaries
passes just one Boolean borrow. The final partial block needs no padding.
-/

namespace OAI.Computability.MultitapeWeakETH

open IntegerMultiplication VPVNP

namespace Difference

def chunk (start size : ℕ) (xs : List Bool) := (xs.drop start).take size

end Difference
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Valuation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The valuation penalty in the four-column argument -/

namespace OAI.Computability.MultitapeWeakETH

open scoped BigOperators

/-- Count zero bits starting at the low end of the word, capped at its width. -/
def trailing : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => if x%2 = 0 then trailing n (x/2) + 1 else 0

@[simp] theorem trailing_zero (n : ℕ) : trailing n 0 = n := by
  induction n <;> simp [trailing, *]

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Payload
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the two shifted copies of the common payload -/

namespace OAI.Computability.MultitapeWeakETH

open scoped BigOperators Fin.NatCast Fin.CommRing

/-- Odd multiplication on the low L bits permutes the payloads. -/
noncomputable def oddMultiplier (L d : ℕ) (odd : Odd d) : Fin (2^L) ≃ Fin (2^L) :=
  Equiv.ofBijective (fun x => ⟨(d*x.val)%(2^L),Nat.mod_lt _ (by positivity)⟩)
    (Finite.injective_iff_bijective.mp (by
      intro x y h
      apply Fin.ext
      have eq : d*x.val ≡ d*y.val [MOD 2^L] := congrArg Fin.val h
      exact (eq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr odd).pow_left L).gcd_eq_one).eq_of_lt_of_lt
        x.isLt y.isLt))

/-- Split an n-bit word into its high and low parts, indexed from the
least significant end. -/
def joinPayload (n L : ℕ) (fits : L ≤ n) :
    Fin (2^(n-L)) × Fin (2^L) ≃ Fin (2^n) :=
  finProdFinEquiv.trans (finCongr (by rw [← pow_add,Nat.sub_add_cancel fits]))

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Terminals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The terminal law of a folded pair of differences -/

namespace OAI.Computability.MultitapeWeakETH

open scoped BigOperators

/-- Split a payload whose length is a multiple of Nb into full periods,
rotate a period by the starting bit, and take its block index. -/
def foldedTerminal {q N b : ℕ} [NeZero N] [NeZero b] (s : ℕ) (j : Fin (q*(N*b))) : Fin N :=
  (finProdFinEquiv.symm ((finProdFinEquiv.symm j).2 + Fin.ofNat (N*b) s)).1

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Processor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local correction, borrow propagation and folded payload coordinates -/

namespace OAI.Computability.MultitapeWeakETH.Difference

open VPVNP
open scoped Classical
noncomputable section

/-- A physical block message is low bit first. Missing high bits are zero. -/
def message (b j : ℕ) (xs : List Bool) : Word b :=
  fun r => xs[j*b+r.val]?.getD false

def unpack (n j : ℕ) {b : ℕ} (bits : Word b) : List Bool :=
  (List.ofFn bits).take (n-j*b)

/-- The local mask corrects an approximate word back to the exact product. -/
def correction {b : ℕ} (raw mask : Word b) : Word b := fun r => raw r ^^ mask r

def maskFor {b : ℕ} (raw target : Word b) : Word b := fun r => raw r ^^ target r

@[simp] theorem correction_mask {b : ℕ} (raw target : Word b) :
    correction raw (maskFor raw target) = target := by
  funext r
  cases hr : raw r <;> cases ht : target r <;> simp [correction,maskFor,hr,ht]

end
end OAI.Computability.MultitapeWeakETH.Difference
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TablePipeline
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Composing field tables with auxiliary processor wires

The old graph and its additional wires share sites. Summing the intermediate
output indices at each site gives a single table on the union of the wires.
This allows the known singleton slices to be substituted before summing
the borrow and folded-output labels.
-/

namespace OAI.Computability.MultitapeWeakETH.TablePipeline

open VPVNP.WireTensor Finset
open scoped Classical
noncomputable section

variable {K J E H : Type} [Field K] [Fintype J] [Fintype E] [Fintype H]
    (a b : E → J) (c d : H → J) (U : E → Type) (W : H → Type)
    [∀ e, Fintype (U e)] [∀ h, Fintype (W h)]

def Alphabet : E ⊕ H → Type := Sum.elim U W
instance instFintypeAlphabet (e : E ⊕ H) : Fintype (Alphabet U W e) :=
  match e with | .inl i => inferInstanceAs (Fintype (U i)) | .inr i => inferInstanceAs (Fintype (W i))

def splitLabels :
    ((e : E ⊕ H) → Alphabet U W e) ≃ ((h : H) → W h) × ((e : E) → U e) where
  toFun s := (fun h => s (.inr h),fun e => s (.inl e))
  invFun s e := match e with | .inl i => s.2 i | .inr i => s.1 i
  left_inv s := by funext e; cases e <;> rfl
  right_inv _ := rfl

end
end OAI.Computability.MultitapeWeakETH.TablePipeline
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ProcessorWires
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Determinism of the folded network's auxiliary processor wires -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open VPVNP.WireTensor
open scoped Classical
noncomputable section

variable {n b N : ℕ} [NeZero N] (G : Network n b)
abbrev Block (n b : ℕ) := Fin (n ⌈/⌉ b)
abbrev Aux (n b : ℕ) := (Fin 4 × Block n b) ⊕ Block n b ⊕ Block n b

def auxSrc (e : Aux n b) : Site G N := src G (.inr e)
def auxDst (e : Aux n b) : Site G N := dst G (.inr e)
def Message : Aux n b → Type
  | .inl _ => Word b
  | .inr (.inl _) => Bool → Bool
  | .inr (.inr _) => Bool → Word b

instance instFintypeMessage (e : Aux n b) : Fintype (Message e) := by
  rcases e with _ | _ | _ <;> unfold Message <;> infer_instance

/-- The original site encodes its four raw output blocks. Each processor
receives the four blocks and one borrow per subtraction. -/
def ProcessorRule := Block n b → (Fin 4 → Word b) → (Bool → Bool) → (Bool → Word b) × (Bool → Bool)

variable {K : Type} [Field K]

/-- Place the explicit raw, borrow and difference values on the auxiliary wires. -/
def assignment (emit : Fin 4 → Block n b → Word b) (carry : Block n b → Bool → Bool)
    (diff : Block n b → Bool → Word b) : (e : Aux n b) → Message e
  | .inl (r,j) => emit r j
  | .inr (.inl j) => carry j
  | .inr (.inr j) => diff j

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FoldedSlices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Original column tensors inside the common folded graph -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open VPVNP.WireTensor Finset
open scoped Classical
noncomputable section

variable {n b N : ℕ} (G : Network n b) {K : Type} [Field K]

abbrev Core := Fin 4 × Fin G.edges
def coreSrc (e : Core G) : Site G N := original G (G.src e.2)
def coreDst (e : Core G) : Site G N := original G (G.dst e.2)
abbrev CoreMessage (e : Core G) := Word (G.width e.2)

def Raw : Site G N → Type
  | .inl v => Fin 4 → G.localBits G.output v → Bool
  | .inr _ => Unit

instance instFintypeRaw (v : Site G N) : Fintype (Raw G v) := by
  cases v <;> unfold Raw Network.localBits <;> infer_instance

/-- Each original site receives only its local input indices. Each processor
receives only its four error masks. -/
def Pin : Site G N → Type
  | .inl v => G.localBits G.input v → Bool
  | .inr (.inl _) => Fin 4 → Word b
  | .inr (.inr _) => Unit

instance instFintypePin (v : Site G N) : Fintype (Pin G v) := by
  rcases v with _ | _ | _ <;> unfold Pin <;> first | infer_instance | unfold Network.localBits; infer_instance

def pinFor (x : Word n) (masks : Fin 4 → Block n b → Word b) : (v : Site G N) → Pin G v
  | .inl _ => fun i => x i.val
  | .inr (.inl j) => fun r => masks r j
  | .inr (.inr _) => ()

def rawFor (z : Fin 4 → Word n) : (v : Site G N) → Raw G v
  | .inl _ => fun r i => z r i.val
  | .inr _ => ()

def indexOf (hb : 0 < b) (i : Fin n) : Block n b :=
  ⟨i.val/b,(Nat.div_lt_iff_lt_mul hb).mpr (by
    rw [mul_comm]
    exact i.isLt.trans_le ((ceilDiv_le_iff_le_mul hb).mp le_rfl))⟩

theorem blockOwner (hb : 0 < b) (j : Block n b) (r : Fin b) (h : j.val*b+r.val < n) :
    block b ((⟨j.val*b+r.val,h⟩ : Fin n).rev) = j.val := by
  simp only [block,Fin.val_rev]
  rw [show n-1-(n-(j.val*b+r.val+1)) = j.val*b+r.val by omega,
    Nat.mul_comm j.val b,Nat.mul_add_div hb,Nat.div_eq_of_lt r.isLt,Nat.add_zero]

/-- Only the owner of j sends block j. The zero padding has no extra
degrees of freedom in the contraction sum. -/
def send (hb : 0 < b) (v : Fin G.vertices) (ext : Fin 4 → G.localBits G.output v → Bool)
    (r : Fin 4) (j : Block n b) : Word b := fun i =>
  if h : v = G.output j ∧ j.val*b+i.val < n then
    ext r ⟨(⟨_,h.2⟩ : Fin n).rev,⟨j,(blockOwner hb j i h.2).symm,h.1.symm⟩⟩
  else false

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FoldedDisplay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A pinned four-column tensor with two folded copies of its payload -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open VPVNP.WireTensor Finset
open scoped Classical
noncomputable section
variable {n b N L : ℕ} [NeZero N] {K : Type} [Field K] (G : Network n b)

def column (lane right : Bool) : Fin 4 :=
  if lane then (if right then 3 else 2) else (if right then 1 else 0)

def localEmit (hb : 0 < b) (v : Site G N) (ext : Raw G v) : Fin 4 → Block n b → Word b :=
  match v with
  | .inl v => send G hb v ext
  | .inr _ => fun _ _ _ => false

def localMasks (v : Site G N) (p : Pin G v) : Fin 4 → Word b :=
  match v with
  | .inr (.inl _) => p
  | _ => fun _ _ => false

def destination (hb : 0 < b) (i : Fin n) : Site G N :=
  auxDst G (.inr (.inr (indexOf hb i)))

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CorrectedDisplay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Corrected singleton slices display the shifted payload at both endpoints -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open VPVNP VPVNP.WireTensor
open scoped Classical
noncomputable section

variable {n b N L : ℕ} [NeZero N] (G : Network n b) {K : Type} [Field K]

def difference (target : Fin 4 → Fin (2^n)) (lane : Bool) :=
  target (column lane false) - target (column lane true)

def position (s : ℕ) (fits : s+L ≤ n) (j : Fin L) : Fin n := ⟨s+j.val,by have := j.isLt; omega⟩

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BinaryDisplay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing the corrected display into its common binary supply -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open VPVNP.WireTensor Finset
open scoped Classical
noncomputable section
variable {n b N : ℕ} [NeZero N] (G : Network n b) {K : Type} [Field K]

theorem alphabet_card (e : Wire G) :
    Fintype.card (TablePipeline.Alphabet (CoreMessage G) Message e) = 2^width G e := by
  rw [← Nat.card_eq_fintype_card]
  rcases e with ⟨i,e⟩ | ⟨i,j⟩ | j | j <;>
    simp [TablePipeline.Alphabet,CoreMessage,Message,width,Word,pow_mul,mul_comm]

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ColorRate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Independent binary label rates for a source of prescribed type -/

namespace OAI.Computability.MultitapeWeakETH

open MatrixMultiplication MatrixMultiplication.Foundation
open ConditionalPrefixWords StageHierarchyResources LabelHierarchyCounts
open Filter
open scoped BigOperators Topology Classical

/-- Removing two rounded-up logarithms reserves a factor of r². -/
def colorBits (M r : ℕ) := Nat.log 2 M - 2*(Nat.log 2 r+1)

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Grouping
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Regrouping a restriction along an arbitrary placement of its parties -/

namespace OAI.Computability.MultitapeWeakETH

open VPVNP.WireTensor Finset
open scoped Classical BigOperators

variable {K V J : Type} [Field K] [Fintype V] [Fintype J]

def groupBasisEquiv (f : V → J) (B : V → Type*) :
    ((j : J) → (v : V) → j = f v → B v) ≃ ((v : V) → B v) where
  toFun x v := x (f v) v rfl
  invFun x _ v _ := x v
  left_inv x := by funext j v eq; subst j; rfl
  right_inv _ := rfl

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.VPVNP_WireGeodesic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fractional points in the spectral wire geometry

Corollary 2.5 and Section 4 of *VP and VNP differ over every field* use
the metric characterization of a point at a specified fraction along a
segment. The six-point transport inequality makes such a point unique in a
metric space and controls its dependence on both endpoints.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor

variable {X : Type*} [PseudoMetricSpace X]

/-- The two endpoint distances specifying a fractional point. -/
def AtFraction (x y : X) (t : ℝ) (z : X) : Prop :=
  dist x z = t * dist x y ∧ dist z y = (1-t) * dist x y

/-- Every pair admits an interpolating point at each fraction. -/
def HasFractions (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (x y : X) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ z, AtFraction x y t z

/-- Equation (2.2), controlling interpolation along two segments. -/
def FractionTransport (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ {a b c d x y : X} {t : ℝ}, 0 ≤ t → t ≤ 1 → AtFraction a b t x → AtFraction c d t y →
    dist x y ≤ (1-t) * dist a c + t * dist b d

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BitRates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The individual and total rates of the retained payload bits -/

namespace OAI.Computability.MultitapeWeakETH

open Finset MatrixMultiplication.Foundation
open scoped BigOperators Classical
noncomputable section

variable {A : Type} [Fintype A] {L : ℕ}

def payloadLabels (word : A → Fin (2^L)) (i : ℕ) (x : A) : Bool := (word x).val.testBit i

end
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BoundedSweep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A charged physical fold over a list of binary records -/

namespace OAI.Computability.MultitapeWeakETH

abbrev SweepRow {I A : Type} (records : I → List A) :=
  {q : A × List A × I // q.1 :: q.2.1 <:+ records q.2.2}

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.VPVNP_PortMatching
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matching ports with prescribed transition counts

In the replacement construction of Section 5.3 of *VP and VNP differ over
every field*, vertex `v` gets `Q` ports. Its ports are indexed by a
destination `w` and an arc number in `Fin (a v w)`. Reversing an arc
keeps this number, so symmetry of the multiplicity matrix gives an
involution, with the ports for self-transitions fixed individually.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : ℕ}

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The replacement puts the graph on `K` inside each cloud and adds `h`
copies of each port's matching arc. -/
def replacementArcs (H : K → K → ℕ) (σ : Equiv.Perm (V × K)) (h : ℕ)
    (p q : V × K) : ℕ :=
  (if q.1 = p.1 then H p.2 q.2 else 0) + (if q = σ p then h else 0)

/-- The final graph in Section 5.3 takes each old edge across the two layers
and adds `b` vertical arcs at each vertex. -/
def layerArcs (G : V → V → ℕ) (b : ℕ) (p q : V × Bool) : ℕ :=
  if q.2 = !p.2 then G p.1 q.1 + (if q.1 = p.1 then b else 0) else 0

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FormulaRanks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Naming finite formula objects by a scan of their syntax keys -/

namespace OAI.Computability.MultitapeWeakETH.FormulaRanks

open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] (key : α ↪ List ℕ)

def earlier (a : α) := Finset.univ.filter (fun x => key x < key a)

theorem strict {x y : α} (h : key x < key y) : earlier key x ⊂ earlier key y := by
  constructor
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp ha).2 h⟩
  · intro sub
    have e := sub (show x ∈ earlier key y by simpa [earlier] using h)
    simp [earlier] at e

/-- The ordinal is the number of smaller keys. Its inverse recovers the unique
object of that rank from any complete duplicate-free listing. -/
def ordinal : α ≃ Fin (Fintype.card α) := by
  let f (a : α) : Fin (Fintype.card α) := ⟨(earlier key a).card,by
    apply lt_of_lt_of_le (Finset.card_lt_card ?_) (le_refl _ : Finset.univ.card ≤ _)
    exact ⟨Finset.subset_univ _,fun h => by
      have := h (Finset.mem_univ a)
      simp [earlier] at this⟩⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun x y eq => ?_,by simp⟩
  apply key.injective
  apply le_antisymm <;> by_contra! h
  · exact (Finset.card_lt_card (strict key h)).ne (congrArg Fin.val eq).symm
  · exact (Finset.card_lt_card (strict key h)).ne (congrArg Fin.val eq)

end
end OAI.Computability.MultitapeWeakETH.FormulaRanks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CNFVolume
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Degree and sparse volume of the formula network -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open Finset
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}

theorem one_fiber {A B : Type} [Fintype A] (f : A → B) (inj : Function.Injective f) (v : B) :
    (univ.filter fun i => f i = v).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  exact inj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordOperands
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading register, public-word and fixed-literal operands

A finite-state scan copies one bit per source cell, restoring the original
word and overwriting the destination. Its finite output transition may copy
the input bits unchanged, or ignore them and emit the low bits of a fixed
literal. In the latter case the source supplies only the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Operand

variable {A : Type*}

/-- Output bit list and final finite state obtained by applying the operand transformation once
per input bit. -/
def emitted (step : A → Bool → Bool × A) : A → List Bool → List Bool × A
  | a, [] => ([], a)
  | a, b :: xs =>
    let (out, next) := step a b
    let (rest, final) := emitted step next xs
    (out :: rest, final)

end TapeWord.Operand

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISAPrepare
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling the deterministic work of every RAM instruction

Each fixed instruction selects one finite stack routine. Register operands are
copied before overwriting a destination. Conditional branches leave one test
bit. Operations handled by the outer call controller return immediately.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord

variable {v w p r k : ℕ}

/-- The dispatch bound is independent of register values, addresses, and
private branch choices. Each private load may inspect every prior write. -/
def prepareBound (width writes : ℕ) := 100 * (width + 1)^2 * (writes + 1)

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenes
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

abbrev Word (d : ℕ) := Fin d → Bool

/-- Flip a head bit according to the tail of the address. -/
def port {A : Type*} (c : A → Bool) : Equiv.Perm (Bool × A) where
  toFun x := (x.1 ^^ c x.2, x.2)
  invFun x := (x.1 ^^ c x.2, x.2)
  left_inv x := by rcases x with ⟨b,x⟩; simp
  right_inv x := by rcases x with ⟨b,x⟩; simp

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesSplit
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

abbrev consPort {d : ℕ} : Bool × Word d ≃ Word (d+1) :=
  Fin.consEquiv (fun _ : Fin (d+1) => Bool)

def portGraph {d : ℕ} (p : Equiv.Perm (Bool × Word d)) (x : Bool × Word d) :
    List Bool × List Bool :=
  (x.1 :: List.ofFn x.2, (p x).1 :: List.ofFn (p x).2)

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesRun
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

/-- Apply the left stages in ascending depth and the right stages in descending depth. -/
def runDepths (stage : Bool → ℕ → List Bool → List Bool) (d : ℕ) (x : List Bool) : List Bool :=
  let stages := List.range d
  stages.reverse.foldl (fun x j => stage true j x)
    (stages.foldl (fun x j => stage false j x) x)

/-- Width-uniform sequence of input and output switch layers. -/
def executionOrder (d : ℕ) : List (Bool × ℕ) :=
  (List.range d).map (false, ·) ++ (List.range d).reverse.map (true, ·)

@[simp] theorem executionOrder_length (d : ℕ) : (executionOrder d).length = 2*d := by
  simp [executionOrder,two_mul]

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IncidenceRouting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing the incidences of a trivalent formula network

A site owns four addresses with the same prefix. The ends of every wire
occupy distinct ports, even for loops. Exchanging the ends is one permutation
of all addresses, to which the verified Beneš table compiler applies.
-/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open NearSquareRoot.Benes Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

def sumKey {A B : Type} (f : A ↪ List ℕ) (g : B ↪ List ℕ) : A ⊕ B ↪ List ℕ where
  toFun := Sum.elim (fun x => 0 :: f x) (fun y => 1 :: g y)
  inj' := by
    rintro (x|y) (x'|y') eq <;> simp_all [f.injective.eq_iff,g.injective.eq_iff]

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchFlow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unique Boolean flows through the successive stages of a permutation -/

namespace OAI.Computability.MultitapeWeakETH.SwitchFlow

open NearSquareRoot.Benes
open scoped Classical

variable {m : ℕ} {A : Type} (p : Fin (m+1) → Equiv.Perm A)

/-- The permutation from the input bank to the input of a given stage. -/
def partialPerm : (i : Fin (m+1)) → Equiv.Perm A :=
  Fin.induction (Equiv.refl _) fun i previous => previous.trans (p i.castSucc)

def finish := (partialPerm p (Fin.last m)).trans (p (Fin.last m))

/-- At every interior interface the received bit is forwarded. The final
stage has external output, which is read at the same physical sites as input. -/
def Continuous (z : Fin (m+1) → A → Bool) :=
  ∀ (i : Fin m) (x : A), z i.succ (p i.castSucc x) = z i.castSucc x

def lift (input : A → Bool) (i : Fin (m+1)) : A → Bool := input ∘ (partialPerm p i).symm

theorem lift_continuous (input : A → Bool) : Continuous p (lift p input) := by
  intro i x
  simp [lift,partialPerm]

theorem continuous_eq {z : Fin (m+1) → A → Bool} (h : Continuous p z) :
    z = lift p (z 0) := by
  funext i x
  induction i using Fin.induction generalizing x with
  | zero => simp [lift,partialPerm]
  | succ i ih =>
    have eq := h i ((p i.castSucc).symm x)
    rw [Equiv.apply_symm_apply] at eq
    rw [eq,ih]
    simp [lift,partialPerm]

end OAI.Computability.MultitapeWeakETH.SwitchFlow
end

section
-- module Solutions.OAIQ684.VPVNP_Barycenter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Barycenters in the spectral wire geometry

Section 5.3 of *VP and VNP differ over every field* smooths a configuration by
taking barycenters along the rows of a stochastic matrix. In a complete space
satisfying the CAT(0) inequality (4.2), every finite probability distribution
admits a barycenter with the squared-distance variance bound used in that step.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

open Filter Topology

/-- The squared-distance form (4.2) of the CAT(0) geodesic inequality. The
point at fraction `t` along `xy` satisfies the bound for every test point. -/
def HasCATZeroSegments (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (x y : X) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ w : X, ∀ z : X,
    dist z w ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
      t * (1 - t) * dist x y ^ 2

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

/-- The mean squared distance to a finite distribution of points. -/
noncomputable def weightedSquaredDistance (mass : ι → ℝ) (points : ι → X) (z : X) : ℝ :=
  ∑ i, mass i * dist (points i) z ^ 2

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WalkEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Barycentric smoothing of a finite walk

Section 5.3 of *VP and VNP differ over every field* bounds the squared-distance
Poincaré constant of the Cesàro average of powers of a lazy walk. All energies
here multiply the paper's averages by the number of vertices. This common
factor cancels in the Poincaré inequality.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace X]

/-- Row `i`'s mean squared distance from the previous configuration to its new center. -/
noncomputable def rowVariance (A : Matrix ι ι ℝ) (x : ℕ → ι → X) (h : ℕ) (i : ι) : ℝ :=
  ∑ j, A i j * dist (x h j) (x (h + 1) i) ^ 2

noncomputable def accumulatedVariance (A : Matrix ι ι ℝ) (x : ℕ → ι → X) : ℕ → ι → ℝ
  | 0, _ => 0
  | h + 1, i => rowVariance A x h i + ∑ j, A i j * accumulatedVariance A x h j

/-- Add a one-half probability of staying at the current vertex. -/
noncomputable def lazyWalk (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ ((if i = j then 1 else 0) + P i j) / 2

/-- Uniform mixture of lengths from one to `t`, inclusive. -/
noncomputable def cesaroWalk (A : Matrix ι ι ℝ) (t : ℕ) : Matrix ι ι ℝ :=
  fun i j ↦ (∑ h ∈ Finset.range t, (A ^ (h + 1)) i j) / t

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefresh
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Energy of the degree-restoring step

Section 7.3 of *VP and VNP differ over every field* concatenates all the old
wires over one base arc and replaces the segment ties in each block of ports
by a term of a fixed expander motif. There are two internal ties per ordered
pair of distinct ports. The external widths cost at most `d₀ L`; across all
blocks the internal demands cost at most `2 L`. The comparison constant
`2 γ d₀ / dH` for the metric motif is independent of the order of the block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.DegreeRefresh

open SpectralGeometry

variable {B : Type*} [Fintype B] {D dH : ℕ}

/-- Old wires indexed in source-port order, before their concatenation. -/
abbrev Widths (B : Type*) (D : ℕ) := (B × Fin D) → Fin D → ℕ

/-- The width found at a destination block, incoming slot and destination port. -/
def incoming (target : Equiv.Perm (B × Fin D)) (lane : B × Fin D → Equiv.Perm (Fin D))
    (w : Widths B D) (e : B × Fin D) (j : Fin D) : ℕ :=
  w (target.symm e) ((lane (target.symm e)).symm j)

/-- Squared-width energy of the old network. -/
noncomputable def oldEnergy (p : ℝ) (w : Widths B D) : ℝ :=
  ∑ e, ∑ i, (w e i : ℝ) ^ 2 / p

/-- Squared-width energy of the concatenated external payloads. -/
noncomputable def externalEnergy (p' : ℝ) (w : Widths B D) : ℝ :=
  ∑ e, ((∑ i, w e i : ℕ) : ℝ) ^ 2 / p'

/-- Reindexing the old energy at its incoming half-wires counts every width once. -/
theorem oldEnergy_incoming (target : Equiv.Perm (B × Fin D))
    (lane : B × Fin D → Equiv.Perm (Fin D)) (w : Widths B D) (p : ℝ) :
    oldEnergy p (incoming target lane w) = oldEnergy p w := by
  unfold oldEnergy incoming
  calc
    _ = ∑ e, ∑ j, (w (target.symm e) j : ℝ) ^ 2 / p :=
      Finset.sum_congr rfl fun e _ ↦ (lane (target.symm e)).symm.sum_comp _
    _ = _ := target.symm.sum_comp (fun e ↦ ∑ i, (w e i : ℝ) ^ 2 / p)

theorem offDiagonal_le (f : Fin D × Fin D → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (∑ u : {q : Fin D × Fin D // q.1 ≠ q.2}, f u.val) ≤ ∑ q, f q := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun q : Fin D × Fin D ↦ q.1 ≠ q.2) f
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun u _ ↦ hf u.val)).trans_eq h

/-- Cauchy–Schwarz bounds the external energy after concatenating the `D`
segments of each bundle, using `D p = d₀ p'`. -/
theorem externalEnergy_le (w : Widths B D) {p p' d₀ : ℝ}
    (hp : 0 < p) (hp' : 0 < p') (hmass : (D : ℝ) * p = d₀ * p') :
    externalEnergy p' w ≤ d₀ * oldEnergy p w := by
  unfold externalEnergy oldEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin D ↦ (1 : ℝ)) (fun i ↦ (w e i : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  rw [Nat.cast_sum]
  apply (div_le_iff₀ hp').mpr
  calc
    _ ≤ (D : ℝ) * ∑ i, (w e i : ℝ) ^ 2 := h
    _ = _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      field_simp [hp.ne']
      linarith only [congrArg (fun z : ℝ ↦ z * ∑ i, (w e i : ℝ) ^ 2) hmass]

end Compression.DegreeRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshWidths
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Widths on the refreshed slots

Each port has one concatenated external field, one field per internal expander
arc, and zero bits on every padding arc. This module charges the resulting
actual slots in the paper's normalization and derives the bound (7.3) from
the internal motif's bound with masses divided by the old arc mass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.DegreeRefresh

variable {B : Type*} [Fintype B] {D dH d₀ : ℕ}

/-- Energy of the expander slots in a single block. -/
noncomputable def internalEnergy (p' : ℝ) (s : Fin D × Fin dH → ℕ) : ℝ :=
  ∑ e, (s e : ℝ) ^ 2 / p'

section ActualSlots

variable {V H L : Type*}

/-- Group actual refreshed slots by their block and port, followed by their
outgoing slot number. -/
def refreshedCoordinates : (((V × Fin D) × Fin d₀) × L) ≃ (((V × L) × Fin D) × Fin d₀) where
  toFun p := (((p.1.1.1,p.2),p.1.1.2),p.1.2)
  invFun p := (((p.1.1.1,p.1.2),p.2),p.1.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

end ActualSlots

end Compression.DegreeRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshPayloads
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared payloads of the refreshed graph

The summation over the actual arcs in (7.1) is equivalent to choosing the
external strings and a separate internal expander assignment in each block.
Every padding arc carries the unique string of length zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

variable {V L : Type*} {D dH d₀ : ℕ}

/-- A refreshed outgoing arc consists of a base port, a remaining lane, and
one of the new degree-`d₀` slots. -/
abbrev ActualArc (V L : Type*) (D d₀ : ℕ) := ((V × Fin D) × L) × Fin d₀

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact external-wire contraction in the degree refresh

Section 7.3 of *VP and VNP differ over every field* consumes one port index
per lane and concatenates all port payloads on each old base arc in source
port order. At each block, outgoing and incoming half-wires are tied to their
segments of the appropriate external wires. Summing the external payloads
restores the old network coefficient for every assignment of its half-wires.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

variable {B H L V : Type*} {d : ℕ}

variable (R : Type*) [CommSemiring R]

/-- A segment tie has coefficient one exactly when its two words agree. -/
noncomputable def segmentTest {α : Type*} (a b : α) : R :=
  by classical exact if a = b then 1 else 0

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshMotif
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The internal demand tensor of a degree refresh

In Section 7.3 of *VP and VNP differ over every field*, the nonlocal segment
ties in one block form two copies of the directed complete graph on the
ports, with its loops removed. The omitted ties are diagonal checks performed
locally. The remaining ties are evaluated on the binary wire basis used in
Theorem 6.1. An ordinary sum identity for this motif thus substitutes directly
into the external-wire contraction.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

open WireTensor DegreeRefresh

variable {B R : Type*} {d : ℕ}

variable [CommSemiring R] [Fintype B]

def diagEquiv (d : ℕ) :
    Fin d ≃ {q : Fin d × Fin d // ¬q.1 ≠ q.2} where
  toFun i := ⟨(i,i), by simp⟩
  invFun q := q.val.1
  left_inv _ := rfl
  right_inv q := Subtype.ext (Prod.ext rfl (not_not.mp q.property))

theorem splitPortProduct (f : Fin d → Fin d → R) :
    (∏ j, ∏ p, f p j) =
      (∏ i, f i i) * ∏ q : {q : Fin d × Fin d // q.1 ≠ q.2}, f q.val.1 q.val.2 := by
  let F (q : Fin d × Fin d) := f q.1 q.2
  calc
    _ = ∏ q, F q := by rw [Fintype.prod_prod_type, Finset.prod_comm]
    _ = _ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun q : Fin d × Fin d ↦ q.1 ≠ q.2) F, mul_comm]
      exact congrArg (· * _) ((diagEquiv d).prod_comp (fun q ↦ F q.val)).symm

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshStep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The degree refresh as a placed wire-kernel step

In Section 7.3, each old position becomes a port of its block. Its vertex
factor stays whole at that port. The local map reads the outgoing external
word, the incoming word in source-segment order, and the selected supply
half-wires. All padding wires have their unique zero-bit payload.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

open WireTensor

variable {B S : Type} {d : ℕ} [Fintype B] [Fintype S]

/-- External slots, one copy of the supply edges per block, and cyclic padding slots. -/
abbrev OutputEdge (B S : Type) (d pad : ℕ) :=
  (B × Fin d) ⊕ ((B × S) ⊕ ((B × Fin d) × Fin pad))

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshActualStep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The degree refresh on the actual lifted slots

The blockwise contraction uses source-port order within each bundle. The
isomorphisms below restore the original and refreshed slot coordinates,
including their lane translations, without identifying parallel arcs. The
actual widths are those charged to equation (7.3).
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

variable {V H L : Type} {D dH d₀ : ℕ}

/-- Old positions in bundle coordinates have their original port as the
last component, separate from the remaining lane. -/
def originalSites (port : H ≃ Fin D) : (V × L) × Fin D ≃ V × (H × L) where
  toFun p := (p.1.1,port.symm p.2,p.1.2)
  invFun p := ((p.1,p.2.2),port p.2.1)
  left_inv _ := by simp
  right_inv _ := by simp

variable [Fintype V]
  [Fintype H]
  [Fintype L]
  [AddCommGroup H]
  [AddCommGroup L]
  (port : H ≃ Fin D)
  (w : (V × Fin D) × (H × L) → ℕ)

/-- Promote the port to part of the new base vertex while retaining the
remaining lane. -/
def promotedSites : (V × L) × Fin D ≃ (V × Fin D) × L where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

open WireTensor

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionHistory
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

/-- The field and map occurrences of a kernel at one site, with their bit lengths
and monomial degree bounds. Occurrences can have equal lengths or identical values. -/
structure SiteRecords where
  /-- Finite index type of individual bit-field occurrences recorded for a kernel at one output
  site. -/
  Field : Type
  fieldFintype : Fintype Field
  /-- Length in bits of each recorded field occurrence at the site. -/
  width : Field → ℕ
  /-- Finite index type of local map occurrences recorded for a kernel at one output site. -/
  Map : Type
  mapFintype : Fintype Map
  /-- Monomial degree bound attached to each recorded local map occurrence, controlling its
  individual entries. -/
  degree : Map → ℕ

attribute [instance] SiteRecords.fieldFintype SiteRecords.mapFintype

/-- Count the vertex itself and all its immediate map and field occurrences. -/
def SiteRecords.count (r : SiteRecords) : ℕ := 1 + Fintype.card r.Map + Fintype.card r.Field

/-- The largest field length or degree of an individual map entry at this site. -/
noncomputable def SiteRecords.largest (r : SiteRecords) : ℕ :=
  max (Finset.univ.sup r.width) (Finset.univ.sup r.degree)

theorem SiteRecords.width_le_largest (r : SiteRecords) (f : r.Field) : r.width f ≤ r.largest :=
  (Finset.le_sup (f := r.width) (Finset.mem_univ f)).trans (le_max_left _ _)

theorem SiteRecords.degree_le_largest (r : SiteRecords) (j : r.Map) : r.degree j ≤ r.largest :=
  (Finset.le_sup (f := r.degree) (Finset.mem_univ j)).trans (le_max_right _ _)

variable {k : Type*}

namespace TermChain

/-- The next length bound includes every field and degree at every output site. -/
noncomputable def largest {V : Type} [Fintype V] (rec : V → SiteRecords) : ℕ :=
  Finset.univ.sup fun v => (rec v).largest

end TermChain
end NetworkKernel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PackedSwitches
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A packed Beneš stage as a lifted slot graph

A full address consists of a processor lane and a local offset. At a fixed
stage the switch can change at most one lane coordinate. Two outgoing slots
carry all addresses from a given lane. Additional ports have width zero.
-/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open NearSquareRoot.Benes VPVNP VPVNP.Compression
open scoped Classical
noncomputable section

def bit (b : Bool) : ZMod 2 := finTwoEquiv.symm b

theorem bit_flip (b : Bool) :
    bit (!b) = bit b+1 := by cases b <;> decide

variable {m a g l : ℕ}

def selected (ha : 2 ≤ 2^a) (b : Bool) : Fin (2^a) :=
  if b then ⟨1,by omega⟩ else ⟨0,by omega⟩

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchPayloads
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Encoding independent stage registers in the actual lifted wire payloads -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open NearSquareRoot.Benes VPVNP VPVNP.Compression VPVNP.NetworkKernel
open scoped Classical
noncomputable section

variable {m a g l : ℕ}
  (stages : Fin (m+2) → Bool × ℕ)
  (ha : 2 ≤ 2^a)

abbrev Registers (m g l : ℕ) := Fin (m+2) → _root_.OAI.Computability.NearSquareRoot.Benes.Word (g+l) → Bool

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchChecks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local checks on the packed lifted graph and their unique extensions -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open NearSquareRoot.Benes VPVNP VPVNP.Compression VPVNP.NetworkKernel
open scoped Classical
noncomputable section

variable {m a g l : ℕ}
  (stages : Fin (m+2) → Bool × ℕ)
  (ha : 2 ≤ 2^a)

theorem prev_succ (i : Fin (m+1)) : (finRotate _).symm i.succ = i.castSucc :=
  (finRotate _).symm_apply_eq.mpr (finRotate_of_lt i.isLt).symm

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PackedFormula
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realization of the formula count on a state of the iterated compressor -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open NearSquareRoot.Benes VPVNP VPVNP.Compression
open PackedSwitches Finset
open scoped Classical
noncomputable section

def stages (d : ℕ) (hd : 1 ≤ d) (i : Fin (2*d-2+2)) : Bool × ℕ :=
  (executionOrder d)[i.val]'(by rw [executionOrder_length]; omega)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedy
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

variable {w : ℕ}

/-- Successive candidates produced by the fixed number of complete row passes. -/
def climb (forbidden : List ℕ) : ℕ → ℕ → ℕ
  | 0, start => start
  | steps + 1, start =>
    climb forbidden steps (if start ∈ forbidden then start + 1 else start)

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedySlots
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

open Compression

variable {w : ℕ}

variable {V : Type*} {d : ℕ}

/-- Direction then local port, with both incidences even on a parallel edge. -/
def incidences (d : ℕ) : List (Bool × Fin d) := [true, false] ×ˢ List.finRange d

@[simp] theorem incidences_length (d : ℕ) : (incidences d).length = 2 * d := by
  simp [incidences, two_mul]

/-- Enumerate zero and all the outgoing tag increments, with multiplicities. -/
def increments (d : ℕ) : List (Option (Fin d)) := none :: (List.finRange d).map some

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyInit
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

open Compression

variable {V : Type*} {N w d : ℕ}

/-- Operand address formulas sharing the single mate lookup in one row. -/
inductive Operand (d : ℕ) where
  | zero
  | arc
  | increment (remote : Bool) (port : Fin d)
  | neighborLabel

def localIncrement (remote : Bool) : Option (Fin d) → Operand d
  | none => .zero
  | some i => .increment remote i

/-- The ordered incidence and operand lists used to initialize_ one vertex's greedy record. -/
abbrev OperandRows (d : ℕ) := List ((Bool × Fin d) × List (Operand d))


/-- The two vertex programs use the exact exclusion order of the greedy reader. -/
def colorOperandRows (d : ℕ) : OperandRows d :=
  (incidences d).map (fun t => (t, [.neighborLabel]))

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMSortReplay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local replay of the distributed sorting layers

A site keeps its current records and reads the matching site's send field
only at a cross-site stride. The local check at every such layer compares
its outgoing field with its own pre-comparison block. For a fixed input all
send fields are uniquely determined by these checks, and the final records
at each site agree with the globally addressed bitonic network.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- One comparator layer in an array with `2^b` positions. -/
@[ext] structure Stage (b : ℕ) where
  /-- Bitonic merge phase exponent, whose bit in the global wire index selects the comparison
  direction. -/
  phase : ℕ
  /-- Bit position toggled in the wire index to find its comparator partner in this layer. -/
  stride : ℕ
  stride_lt : stride < phase
  phase_le : phase ≤ b
  deriving DecidableEq

end RAMSort

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CursorRouting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing the transcript fields on the cursor graph

In §12 of *VP and VNP differ over every field*, each site address traverses the cursor cycle
once per message system. It flips the current bit exactly when the system's mask specifies
that bit. At intermediate cursors every field comes from a unique sender. Unused arcs are
clamped, used arcs carry equal payloads at consecutive positions, and the returning arc
supplies the receiving validator. These local checks preserve the contraction exactly.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CursorRouting

/-- A binary word of width `D` used to address a site. -/
abbrev Site (D : ℕ) := Fin (2 ^ D)

variable {D : ℕ}

def bitMask (j : Fin D) : Site D :=
  ⟨2 ^ j.val, Nat.pow_lt_pow_right (by decide) j.isLt⟩

/-- One arc of the cursor graph, either staying at `x` or flipping bit `j`. -/
def stepSite (j : Fin D) (flip : Bool) (x : Site D) : Site D :=
  if flip then x ^^^ bitMask j else x

@[simp] theorem stepSite_false (j : Fin D) (x : Site D) : stepSite j false x = x := rfl

theorem stepSite_true_val (j : Fin D) (x : Site D) :
    (stepSite j true x).val = x.val ^^^ 2 ^ j.val := by
  change (x ^^^ bitMask j).val = _
  rw [Fin.xor_val, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow x.isLt (bitMask j).isLt)]
  rfl

end CursorRouting

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CursorNetwork
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local vertex factors of the cursor network

Section 12 gives each mask system a field on each of the two outgoing arcs.
At a nonzero cursor its local factor tests the routing equalities. At cursor
zero it also evaluates the site's validator on the selected outgoing and
returning fields. These factors accept arbitrary independent half-wire
indices, as required by the substitutions in (12.2).
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CursorNetwork

open CursorRouting NetworkKernel

/-- A cursor position, consisting of the current mask-bit index and the site occupied at that
index. -/
abbrev Position (D : ℕ) := Fin D × Site D
/-- A directed cursor arc indexed by the current bit position, sending site, and decision to
flip that bit. -/
abbrev Arc (D : ℕ) := Fin D × Site D × Bool

variable {D : ℕ} {S : Type} [Fintype S] [NeZero D]

/-- The head of an arc after advancing the cursor and applying its bit choice. -/
def head (e : Arc D) : Position D := (finRotate D e.1, stepSite e.1 e.2.2 e.2.1)

omit [NeZero D] in
theorem step_involutive (j : Fin D) (side : Bool) (x : Site D) :
    stepSite j side (stepSite j side x) = x := by
  cases side with
  | false => rfl
  | true => exact Fin.ext (by simp [stepSite_true_val])

/-- Source of the unique incoming arc with the prescribed choice. -/
def incomingArc (v : Position D) (side : Bool) : Arc D :=
  let prev := (finRotate D).symm v.1
  (prev, stepSite prev side v.2, side)

@[simp] theorem head_incomingArc (v : Position D) (side : Bool) :
    head (incomingArc v side) = v := by simp [head, incomingArc, step_involutive]

@[simp] theorem incomingArc_head (e : Arc D) :
    incomingArc (head e) e.2.2 = e := by simp [head, incomingArc, step_involutive]

end CursorNetwork

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CursorPadding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Zero-width parallel slots of the cursor network

Section 12 pads the two original arcs to the compressor's prescribed degree
by making extra copies of the no-flip arc. Each copy carries a singleton
alphabet. Distinct copies retain distinct slot numbers at both endpoints.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CursorNetwork

open CursorRouting NetworkKernel

variable {S : Type} [Fintype S] {D p : ℕ}

variable {bits : S → ℕ}

/-- The first two slot numbers are the stay and flip arcs; padding follows them. -/
def paddingSlots (p : ℕ) : Bool ⊕ Fin p ≃ Fin (2 + p) :=
  (finTwoEquiv.symm.sumCongr (Equiv.refl _)).trans finSumFinEquiv

/-- Only the original flip arc changes the current address bit. -/
def slotSide {p : ℕ} (i : Fin (2 + p)) : Bool :=
  ((paddingSlots p).symm i).elim id (fun _ ↦ false)

@[simp] theorem slotSide_real (p : ℕ) (b : Bool) :
    slotSide (paddingSlots p (.inl b)) = b := by simp [slotSide]

@[simp] theorem slotSide_pad (u : Fin p) :
    slotSide (paddingSlots p (.inr u)) = false := by simp [slotSide]

theorem rotate_ne_self (hD : 1 < D) (j : Fin D) : finRotate D j ≠ j := by
  have : NeZero D := ⟨by omega⟩
  rw [finRotate_apply]
  intro h
  have hz : (1 : Fin D) = 0 := add_left_cancel (a := j) (show j + 1 = j + 0 by simpa using h)
  have := congrArg Fin.val hz
  simp [Nat.mod_eq_of_lt hD] at this

end CursorNetwork

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rounded compression and bucket exponents

Section 9.1 of *VP and VNP differ over every field* chooses the number of
compressor blocks and the sizes of the live and virtual transcript buckets
by rounding multiples of the binary logarithm of the input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- Binary exponent of a transcript bucket. -/
noncomputable def bucketExponent (x : ℝ) (n : ℕ) : ℕ := ⌈x * Real.logb 2 n⌉₊

/-- The virtual network uses buckets of size `K′`. -/
noncomputable def virtualBucket (n : ℕ) : ℕ := 2 ^ bucketExponent (1 / 4) n

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMSiteInput
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Input string of a live or primed site

Section 9.2 uses a literal self-delimiting program prefix, the site's address,
four header bits, its incident communication bits, and zeros. The full string
is an input to the coefficient machine. The prescribed header word and address
are recovered from exactly the fields that appear on its input tape.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM.ProcessorInput

open RAMLayout

variable {d H w n : ℕ}

/-- Four header bits for a site, in the order group index, advice, incoming cut, and outgoing
cut. -/
abbrev Header := Fin 4 → Bool

end BurstRAM.ProcessorInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMSiteBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Processor strings and counters at large lengths

The logarithmic address and quartic word width can be fixed before selecting
a successful circuit length. The shared messages fit in the processor input
under the live bucket's strictly sublinear growth. The same word width holds
every counter bounded by a fixed polynomial in the input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open Filter RAMLayout

theorem polynomial_lt_wordModulus {n r a : ℕ} (hn : 0 < n) (hr : n.log2 ≤ r) (ha : a ≤ r+1) :
    n^a < 2^((r+10)^4) := by
  have h := (Nat.log2_lt hn.ne').mp (Nat.lt_succ_self n.log2)
  have he : (n.log2+1)*a < (r+10)^4 := by
    have hle := Nat.mul_le_mul (Nat.succ_le_succ hr) ha
    have hsq : (r+1)^2 < (r+10)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    have hsq' : (r+1)*(r+1) < (r+10)^2 := by simpa only [pow_two] using hsq
    exact lt_of_le_of_lt hle (hsq'.trans_le
      (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)))
  exact (Nat.pow_le_pow_left h.le a).trans_lt (by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) he)

/-- Any fixed power eventually fits a word, uniformly in all address
widths at least `log₂ n`. -/
theorem eventually_polynomial_lt_wordModulus (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r, n.log2 ≤ r → n^a < 2^((r+10)^4) := by
  filter_upwards [eventually_ge_atTop (2^a)] with n hn
  have hn0 : 0 < n := (Nat.two_pow_pos _).trans_le hn
  intro r hr
  apply polynomial_lt_wordModulus hn0 hr
  have := (Nat.le_log2 hn0.ne').mpr hn
  omega

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer computations of the transcript parameters

The prescribed rational multiples of the binary logarithm can be rounded
using only integer powers and integer logarithms. In particular a processor
need not compute any real-valued function to determine its field widths.
The virtual site count is the least power of two satisfying the budget
inequality of Section 11.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

/-- Ceiling of a nonnegative rational multiple of `log₂ n` computed over
integers. For fixed numerator and positive denominator the powers have
`O(log n)` bits. -/
def roundedUp (p q n : ℕ) : ℕ := Nat.clog (2^q) (n^p)

/-- The rounding of the live address width from §9.1. -/
def addressWidth (B n : ℕ) : ℕ := B * Nat.clog 2 n

theorem log2_le_addressWidth {B : ℕ} (hB : 1 ≤ B) (n : ℕ) : n.log2 ≤ addressWidth B n := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_le_clog 2 n).trans (Nat.le_mul_of_pos_left _ hB)

/-- Binary site count for the virtual group in §11. -/
def virtualSiteExponent (r n : ℕ) : ℕ :=
  Nat.clog 2 (2^r * n * Nat.clog 2 n) - roundedUp 1 4 n

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CursorBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size of the routed network before compression

In §§11–12 of *VP and VNP differ over every field*, the virtual group uses the least
power-of-two site count that accommodates the pair parser's budget. One circuit of
cursor positions routes each message, with separate fields for each mask. These exact
choices give the position and maximum-width bounds needed in equation (12.1).
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CursorBounds

open VPVNP.Compression

/-- The live processor address length in Section 9.1. -/
abbrev addressBits := BurstRAM.addressWidth

/-- Live processors indexed by their binary addresses. -/
def processorCount (B n : ℕ) : ℕ := 2 ^ addressBits B n

/-- The least binary virtual address length giving enough bucket slots. -/
def virtualBits (B n : ℕ) : ℕ := BurstRAM.virtualSiteExponent (addressBits B n) n

/-- The virtual word length is inherited from the live RAM. -/
def wordBits (B n : ℕ) : ℕ := (addressBits B n + 10) ^ 4

/-- Count the actual processor-cursor positions in the graph of §12. -/
noncomputable def initialPositions (B n : ℕ) : ℕ :=
  2 ^ virtualBits B n * virtualBits B n

end CursorBounds

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCursorWords
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact binary arithmetic of a level-zero descriptor visit

Decode the three mixed-radix quotients of the persistent row. The two integer
divisions of the slot gate select respectively the flip slot and the genuine
payload slots. Splitting the one-bit mask by the low-block radix gives the
base translation and the remaining-lane displacement in the cursor state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CursorRAM

open BurstRAM CursorNetwork

variable {w : ℕ}

theorem packed_lt {v x m n : ℕ} (hv : v < m) (hx : x < n) : v*n + x < m*n := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hv)
  rw [Nat.succ_mul] at h
  omega

end CompressorRecords.CursorRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_Classes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Nonuniform arithmetic complexity classes

A family is indexed by its length. Its variables may be any finite type at that length.
The bounds are asymptotic, with an exponent and a leading constant independent of the
length. Circuits compute formal polynomials, and only Boolean witness variables are
specialized to field elements in the definition of VNP.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

/-- There are fixed natural numbers `A`, `d` and `N` such that `f n ≤ A * n^d` for every `n ≥
N`. -/
def PolynomiallyBounded (f : ℕ → ℕ) : Prop :=
  ∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PolynomialBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closure properties of nonuniform polynomial bounds

The index of a p-projection may revisit small lengths infinitely often. A global
bound by a power of `n + 1` handles those lengths when composing two indices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

theorem const (c : ℕ) : PolynomiallyBounded (fun _ => c) :=
  ⟨c, 0, 0, fun _ _ => by simp⟩

theorem id : PolynomiallyBounded (fun n => n) :=
  ⟨1, 1, 0, fun _ _ => by simp⟩

theorem add (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n + g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A + B, max a b, max 1 (max N M), fun n hn => ?_⟩
  have hn₁ : 1 ≤ n := (le_max_left ..).trans hn
  have hN : N ≤ n := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hM : M ≤ n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · exact (hA n hN).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_left ..)))
  · exact (hB n hM).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_right ..)))

theorem mul (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n * g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A * B, a + b, max N M, fun n hn => ?_⟩
  calc
    f n * g n ≤ (A * n ^ a) * (B * n ^ b) :=
      Nat.mul_le_mul (hA n ((le_max_left ..).trans hn)) (hB n ((le_max_right ..).trans hn))
    _ = (A * B) * n ^ (a + b) := by rw [pow_add]; ac_rfl

theorem pow (hf : PolynomiallyBounded f) (b : ℕ) :
    PolynomiallyBounded (fun n => f n ^ b) := by
  obtain ⟨A, a, N, hA⟩ := hf
  exact ⟨A ^ b, a * b, N, fun n hn =>
    by simpa only [mul_pow, pow_mul] using Nat.pow_le_pow_left (hA n hn) b⟩

end PolynomiallyBounded

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCursorCapacity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word space for initializing the cursor records

At fixed degree, the number of rows is polynomial in the input length and
independent of where the physical address is split into base and lane blocks.
The same word accommodates the initial width, the six arrays and a timestamp
for every probe of the scan. A polynomially bounded starting offset can be
chosen before the eventual length threshold.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CursorRAM

open CursorBounds Filter

/-- A fixed polynomially bounded natural address fits strictly below the word modulus. -/
theorem eventual_word_room (B : ℕ) (hB : 1 ≤ B) {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) : ∀ᶠ n : ℕ in atTop, f n < 2 ^ wordBits B n := by
  obtain ⟨A,d,N,h⟩ := hf
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop A,
    BurstRAM.eventually_polynomial_lt_wordModulus (d+1)] with n hn hA hp
  apply lt_of_le_of_lt ((h n hn).trans (Nat.mul_le_mul_right (n^d) hA))
  rw [← pow_succ']
  exact hp (addressBits B n) (BurstRAM.log2_le_addressWidth hB n)

end CompressorRecords.CursorRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading a descriptor frame into native registers

The compressor's component templates have finite parameter banks. At call
entry a fixed prelude_ reads the bank from consecutive external words. The
relocated body executes each original public-word instruction as a register
copy, so repeated accesses to a parameter inside a long private computation
require no additional probes. The bank is a snapshot taken before the body.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Frame

open BurstRAM
open scoped Fin.CommRing

variable {p r k w : ℕ}

/-- Program-counter count for the frame-loading prelude_ and relocated body, with four
instructions per parameter. -/
abbrev PCs (p k : ℕ) := k*4+p
/-- Register count for the framed body, its parameter cache, and the temporary frame-address
register. -/
abbrev Regs (r k : ℕ) := r+(k+1)

/-- Four prelude_ labels per frame word and one label for each original instruction. -/
def labels (p k : ℕ) : (Fin k × Fin 4) ⊕ Fin p ≃ Fin (PCs p k) :=
  (finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv

/-- Program counter for a specified parameter and one of its four loading instructions. -/
def prePC (p : ℕ) (j : Fin k) (phase : Fin 4) := labels p k (.inl (j,phase))
/-- Relocated program counter of an original body instruction, following the frame-loading
prelude_. -/
def bodyPC (k : ℕ) (i : Fin p) := labels p k (.inr i)

/-- Embed a body register into the leading bank of the framed machine. -/
def ordinary (k : ℕ) (i : Fin r) : Fin (Regs r k) := i.castAdd (k+1)
/-- Cache register holding the selected public parameter throughout the body execution. -/
def cacheReg (r : ℕ) (j : Fin k) : Fin (Regs r k) := j.castSucc.natAdd r
/-- Temporary register used to address external parameter words during frame loading. -/
def addressReg (r k : ℕ) : Fin (Regs r k) := (Fin.last k).natAdd r

theorem update_left {m n : ℕ} {α : Type*} (f : Fin m → α) (g : Fin n → α) (i : Fin m)
    (v : α) :
    Function.update (Fin.append f g) (i.castAdd n) v = Fin.append (Function.update f i v) g := by
  funext t
  cases t using Fin.addCases with
  | left j => by_cases hj : j = i <;> simp [Function.update, hj]
  | right j =>
    have h : j.natAdd m ≠ i.castAdd n := fun e ↦ by have := congrArg Fin.val e; simp at this; omega
    simp [Function.update_of_ne h]

theorem update_right {m n : ℕ} {α : Type*} (f : Fin m → α) (g : Fin n → α) (i : Fin n)
    (v : α) :
    Function.update (Fin.append f g) (i.natAdd m) v = Fin.append f (Function.update g i v) := by
  funext t
  cases t using Fin.addCases with
  | left j =>
    have h : j.castAdd n ≠ i.natAdd m := fun e ↦ by have := congrArg Fin.val e; simp at this; omega
    simp [Function.update_of_ne h]
  | right j => by_cases hj : j = i <;> simp [Function.update, hj]

end CompressorRecords.Frame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsController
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

open BurstRAM
open scoped Fin.CommRing

variable {w : ℕ}

/-- Number of controller instruction addresses, including six load-and-store instructions for
each of the stop word and padded operand slots. -/
abbrev PCs (g : ℕ) := 21 + (g+1)*6
/-- Number of controller registers, including a snapshot register for the stop word and each
padded public operand. -/
abbrev Regs (g : ℕ) := 10 + (g+1)

abbrev Label (g : ℕ) := Fin 21 ⊕ (Fin (g+1) × Fin 6)
def labels (g : ℕ) : Label g ≃ Fin (PCs g) :=
  ((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv

def head (g : ℕ) (i : Fin 21) := labels g (.inl i)
def slot {g : ℕ} (j : Fin (g+1)) (i : Fin 6) := labels g (.inr (j,i))
def reg (g : ℕ) (i : Fin 10) : Fin (Regs g) := i.castAdd (g+1)
def bank {g : ℕ} (j : Fin (g+1)) : Fin (Regs g) := j.natAdd 10
def storePC (g i : ℕ) := if h : i < g+1 then slot ⟨i,h⟩ 3 else head g 17
def loadPC (g i : ℕ) := if h : i < g+1 then slot ⟨i,h⟩ 0 else storePC g 0
def width (g : ℕ) := Nat.clog 2 (g+4)

theorem literal_fit (g i : ℕ) (hi : i < g+4) : i < 2^width g :=
  hi.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem update_left {a b : ℕ} {α : Type*} (l : Fin a → α) (r : Fin b → α)
    (i : Fin a) (v : α) :
    Function.update (Fin.append l r) (i.castAdd b) v = Fin.append (Function.update l i v) r := by
  funext t
  cases t using Fin.addCases with
  | left j => by_cases h : j = i <;> simp [Function.update, h]
  | right j =>
    have h : j.natAdd a ≠ i.castAdd b := fun e ↦ by have := congrArg Fin.val e; simp at this; omega
    simp [Function.update_of_ne h]

theorem update_right {a b : ℕ} {α : Type*} (l : Fin a → α) (r : Fin b → α)
    (i : Fin b) (v : α) :
    Function.update (Fin.append l r) (i.natAdd a) v = Fin.append l (Function.update r i v) := by
  funext t
  cases t using Fin.addCases with
  | left j =>
    have h : j.castAdd b ≠ i.natAdd a := fun e ↦ by have := congrArg Fin.val e; simp at this; omega
    simp [Function.update_of_ne h]
  | right j => by_cases h : j = i <;> simp [Function.update, h]

end CompressorRecords.Controller

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveHeaderBounded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A public cursor bound for a native stage

Three local instructions compare the persistent cursor with a public capacity.
Below that capacity the original table runs. At or above it the stage accepts,
so the enclosing stage linker can hand control to the next table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveHeaderBounded

open BurstRAM

variable {p r k w : ℕ}

def regs (r : ℕ) : Fin r ↪ Fin (r+2) := ⟨Fin.castAdd 2, Fin.castAdd_injective r 2⟩

def cursorReg (r : ℕ) : Fin (r+2) := (0 : Fin 2).natAdd r
def boundReg (r : ℕ) : Fin (r+2) := (1 : Fin 2).natAdd r

def pre (p : ℕ) (i : Fin 4) := i.castAdd p
def body (i : Fin p) := i.natAdd 4

theorem cursor_ne_bound : cursorReg r ≠ boundReg r := by
  intro he
  have := congrArg Fin.val he
  simp [cursorReg, boundReg] at this

end LiveHeaderBounded

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSchedule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed dispatcher for the compressor descriptor passes

The controller occupies tag zero. A worker has a finite native table and
its own public parameter format. On each worker call the active frame
supplies an exclusive cursor bound followed by the parameters. At the
bound the stage linker writes tag zero and returns to the controller. Thus
level counts and pass repetitions change memory and cursors while the
dispatcher table is fixed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule

open BurstRAM
open scoped Fin.CommRing

variable {w d p r : ℕ}

/-- The bounded-table library numbers its exclusive stop last. A directory
frame places it first, followed by the worker's original public words. -/
def field {k : ℕ} : Fin (k+1) → Fin (k+1) := Fin.lastCases 0 Fin.succ

end CompressorRecords.Schedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotRegularization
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

/-- Number each endpoint fiber by its ID order. -/
def numberFiber [Fintype E] [LinearOrder E] [DecidableEq B]
    (endpoint : E → B) (h : ∀ b, Fintype.card {e // endpoint e = b} = k) : E ≃ B × Fin k :=
  (Equiv.sigmaFiberEquiv endpoint).symm.trans (Equiv.sigmaEquivProdOfEquiv
    fun b ↦ (Fintype.orderIsoFinOfCardEq {e // endpoint e = b} (h b)).symm.toEquiv)

theorem numberFiber_rank [Fintype E] [LinearOrder E] [DecidableEq B]
    (endpoint : E → B) (h : ∀ b, Fintype.card {e // endpoint e = b} = k)
    (e : E) (ids : Finset E) (hids : ∀ a, a ∈ ids ↔ endpoint a = endpoint e) :
    ((numberFiber endpoint h e).2 : ℕ) = (ids.filter (· < e)).card := by
  let F := {a // endpoint a = endpoint e}
  let label := (Fintype.orderIsoFinOfCardEq F (h (endpoint e))).symm
  let a₀ : F := ⟨e, rfl⟩
  let smaller := label.toEquiv.subtypeEquiv (p := fun a : F ↦ a < a₀)
    (q := fun i : Fin k ↦ (i : ℕ) < (label a₀).val) (fun a ↦ by
      change a < a₀ ↔ label a < label a₀
      simp)
  let members : {a : F // a < a₀} ≃ (ids.filter (· < e)) := {
    toFun := fun a ↦ ⟨a.1.1, Finset.mem_filter.mpr ⟨(hids _).mpr a.1.2, a.2⟩⟩
    invFun := fun a ↦ ⟨⟨a.1, (hids _).mp (Finset.mem_filter.mp a.2).1⟩,
      (Finset.mem_filter.mp a.2).2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  change (label a₀).val = _
  rw [← Fintype.card_fin_lt_of_le (label a₀).isLt.le, ← Fintype.card_congr smaller,
    Fintype.card_congr members, Fintype.card_coe]

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotDemandSlices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Copy descriptors for the packed demand words

Appendix E constructs the fields of a kernel before choosing wire bits. For
an AB demand, intersecting the old and new intervals in the concatenated
bundle gives three integers: a source offset, a destination offset and a
length. The results below identify these descriptors with the exact bit
bijection used in the coefficient identity.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

/-- Starting position of a field in an ordered concatenation. -/
def fieldStart {A : Type*} {n : ℕ} (order : A ≃ Fin n) (w : A → ℕ) (a : A) : ℕ :=
  ∑ i : Fin (order a), w (order.symm (Fin.castLE (order a).isLt.le i))

/-- The contiguous piece copied from one old field into one demand field. -/
structure CopySlice where
  /-- Starting bit offset within the source field for this copy. -/
  sourceOffset : ℕ
  /-- Starting bit offset within the target field for the same copied interval. -/
  targetOffset : ℕ
  /-- Number of consecutive bits copied from the source offset to the target offset. -/
  length : ℕ

/-- The shared interval starts at the larger start and ends at the smaller
end. Truncated subtraction gives length zero for disjoint or empty fields. -/
def copySlice (s ns t nt : ℕ) : CopySlice where
  sourceOffset := max s t - s
  targetOffset := max s t - t
  length := min (s + ns) (t + nt) - max s t

theorem copySlice_spec (s ns t nt : ℕ) (i : Fin ns) (j : Fin nt) :
    s + i = t + j ↔ ∃ k < (copySlice s ns t nt).length,
      (i : ℕ) = (copySlice s ns t nt).sourceOffset + k ∧
      (j : ℕ) = (copySlice s ns t nt).targetOffset + k := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [copySlice]
  constructor
  · intro he
    exact ⟨s + i - max s t, by omega, by omega, by omega⟩
  · rintro ⟨k,_,h₁,h₂⟩
    omega

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordSlices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interval records for the compressor

Appendix E scans the widths in each of two ordered concatenations, then
intersects their fields in absolute coordinates. The output records name a
source and a target field and give their respective offsets and common length.
These computations never enumerate the individual bits of a payload.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open Compression.PackingData

/-- Position and extent of one field in an ordered concatenation. -/
structure Field where
  /-- Ordinal of this field within its ordered concatenation. -/
  index : ℕ
  /-- First absolute bit position of the field in the concatenation. -/
  start : ℕ
  /-- Number of consecutive bit positions belonging to the field. -/
  width : ℕ
  deriving DecidableEq

/-- The prefix scan assigns absolute starts and consecutive field numbers. -/
def fieldsFrom (index start : ℕ) : List ℕ → List Field
  | [] => []
  | w :: ws => ⟨index, start, w⟩ :: fieldsFrom (index + 1) (start + w) ws

@[simp] theorem fieldsFrom_length (ws : List ℕ) (index start : ℕ) :
    (fieldsFrom index start ws).length = ws.length := by
  induction ws generalizing index start <;> simp [fieldsFrom, *]

/-- Each entry retains the two field references along with the three words
describing the contiguous copy. -/
structure SliceRecord where
  /-- The field in the source concatenation from which the intersection is copied. -/
  source : Field
  /-- The field in the target concatenation that receives the intersection. -/
  target : Field
  /-- The source offset, target offset, and length of the overlapping bit interval. -/
  slice : CopySlice

/-- One comparison of field endpoints. Empty intersections generate no copy. -/
def intersectFields (pair : Field × Field) : Option SliceRecord :=
  let s := pair.1
  let t := pair.2
  let slice := copySlice s.start s.width t.start t.width
  if slice.length = 0 then none else some ⟨s, t, slice⟩

/-- The widths supplied to the descriptor scan by a numbered bundle. -/
def orderedWidths {A : Type*} {n : ℕ} (order : A ≃ Fin n) (w : A → ℕ) : List ℕ :=
  List.ofFn fun i => w (order.symm i)

/-- Construct a field from its ordinal in the supplied order, the prefix width before it, and
its own width. -/
def numberedField {A : Type*} {n : ℕ} (order : A ≃ Fin n) (w : A → ℕ) (a : A) : Field :=
  ⟨(order a).val, fieldStart order w a, w a⟩

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefresh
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
variable (port : H ≃ Fin D)
  (w : (V × Fin D) × (H × L) → ℕ)

variable (hD : 1 < D)
  (hd : dH + 1 ≤ d₀)

/-- Both numbered endpoints of one refreshed arc. Widths may vary across lanes and terms. -/
structure NewSlot (V L : Type*) (D d₀ : ℕ) where
  /-- Source site and outgoing slot number of a refreshed actual arc. -/
  src : ActualArc V L D d₀
  /-- Destination site and incoming slot number of the same refreshed arc. -/
  dst : ActualArc V L D d₀
  /-- Number of bits carried by this refreshed external, expander, or padding arc. -/
  width : ℕ

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralLocalizationRational
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational scalars in the localization of a spectral semiring

In characteristic zero the images of the positive natural numbers become
units when we invert the nonzero elements of the semiring. This supplies the
rational scalar action used in the algebraic separation argument. Clearing
denominators then writes each nonnegative rational as a ratio of naturals.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- A commutative ring in which positive natural numbers are units is a
rational algebra by the universal property of the localization of `ℤ`. -/
@[instance_reducible]
noncomputable def ratAlgebraOfUnits (A : Type*) [CommRing A]
    (hunit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A)) : Algebra ℚ A := by
  refine (IsLocalization.lift (S := ℚ) (M := Submonoid.pos ℤ)
    (g := Int.castRingHom A) ?_).toAlgebra
  intro x
  have hx : 0 < x.val := x.property
  have hnat := hunit x.val.toNat (by omega)
  change IsUnit (x.val : A)
  rwa [← Int.cast_natCast, Int.toNat_of_nonneg hx.le] at hnat

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LayerWalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loop removal at bounded Poincaré cost

Section 5.3 of *VP and VNP differ over every field* removes loops from a
regular graph by doubling its vertex set. Each step moves to the opposite
layer, choosing equally between an old edge and a vertical edge.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {V X : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]

/-- The transition matrix of the loopless double cover. -/
noncomputable def layerWalk (P : Matrix V V ℝ) : Matrix (V × Bool) (V × Bool) ℝ :=
  fun p q ↦ if q.2 = !p.2 then (P p.1 q.1 + (if q.1 = p.1 then 1 else 0)) / 2 else 0

noncomputable def crossEnergy (P : Matrix V V ℝ) (x : V × Bool → X) (i : Bool) : ℝ :=
  ∑ v, ∑ w, P v w * dist (x (w, !i)) (x (v, i)) ^ 2

noncomputable def verticalEnergy (x : V × Bool → X) : ℝ :=
  ∑ v, dist (x (v, true)) (x (v, false)) ^ 2

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifGrid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational width grids for a fixed wire motif

In Theorem 6.1 of *VP and VNP differ over every field*, the spectral distances
on the demand and supply edges obey a weighted quadratic inequality. The
width grids below work simultaneously for every distance pattern satisfying
that inequality. All entries have one common denominator.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifGrid

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- One finite box of vectors on a common rational mesh. -/
noncomputable def boxGrid (B : ℕ) (K : I → ℝ) : Finset (I → ℚ) := by
  classical
  exact Finset.univ.image (fun f : (i : I) → Fin (⌈(B : ℝ) * K i⌉₊ + 1) ↦
    fun i ↦ (f i).val / (B : ℚ))

end MotifGrid

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralCompactGap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compactness margins for spectral comparison and exact extension

Appendix A.1 turns a pointwise strict comparison into a single integer
margin. In the proof of Theorem 2.4, failure to match every prescribed
generator yields a finite set of generators and a single multiplicative
margin, in one of the two ratio directions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Set

/-- Monotone semiring homomorphisms, viewed in the ambient space of
real-valued functions on the restriction semiring. -/
def spectrumValues (S : Type*) [CommSemiring S] [Preorder S] : Set (S → ℝ) :=
  {g | ∃ F : S →+* ℝ, Monotone F ∧ ⇑F = g}

theorem spectrumValues_isClosed (S : Type*) [CommSemiring S] [Preorder S] :
    IsClosed (spectrumValues S) := by
  have heq : spectrumValues S = {g : S → ℝ | g 0 = 0 ∧ g 1 = 1 ∧
      (∀ x y, g (x+y) = g x + g y) ∧ (∀ x y, g (x*y) = g x * g y) ∧
      (∀ x y, x ≤ y → g x ≤ g y)} := by
    ext g
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact ⟨F.map_zero, F.map_one, F.map_add, F.map_mul, fun _ _ h => hF h⟩
    · rintro ⟨h₀, h₁, hAdd, hMul, hOrder⟩
      let F : S →+* ℝ :=
        { toFun := g
          map_zero' := h₀
          map_one' := h₁
          map_add' := hAdd
          map_mul' := hMul }
      exact ⟨F, fun _ _ h => hOrder _ _ h, rfl⟩
  rw [heq]
  simp only [ofPred_and, ofPred_forall]
  exact (isClosed_eq (continuous_apply 0) continuous_const).inter <|
    (isClosed_eq (continuous_apply 1) continuous_const).inter <|
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
      (continuous_apply (x+y)) ((continuous_apply x).add (continuous_apply y))).inter <|
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
      (continuous_apply (x*y)) ((continuous_apply x).mul (continuous_apply y))).inter <|
    isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun (_ : x ≤ y) =>
      isClosed_le (continuous_apply x) (continuous_apply y)

/-- A uniform integer margin for strict comparison over a compact spectrum,
with the topology of pointwise convergence. -/
theorem compact_strict_comparison_margin {S : Type*} {K : Set (S → ℝ)}
    (hK : IsCompact K) {X Y : S} (h : ∀ F ∈ K, F X < F Y) :
    ∃ b : ℕ, ∀ F ∈ K, ((b : ℝ) + 1) * F X < (b : ℝ) * F Y := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, by simp⟩
  let r (F : S → ℝ) := F X / (F Y - F X)
  have hc : ContinuousOn r K := (continuous_apply X).continuousOn.div
    ((continuous_apply Y).sub (continuous_apply X)).continuousOn
    (fun F hF => (sub_pos.mpr (h F hF)).ne')
  obtain ⟨G, _, hG⟩ := hK.exists_isMaxOn hne hc
  obtain ⟨b, hb⟩ := exists_nat_gt (r G)
  refine ⟨b, fun F hF => ?_⟩
  have hlt : r F < b := (hG hF).trans_lt hb
  have hb' := (div_lt_iff₀ (sub_pos.mpr (h F hF))).mp hlt
  linarith

/-- A finite set of generators detects every failure to match the target
values with a uniform relative gap. It can include any specified generators. -/
theorem compact_finite_generator_gap {ι Ω : Type*} [TopologicalSpace Ω] {K : Set Ω}
    (hK : IsCompact K) (value : ι → Ω → ℝ) (target : ι → ℝ)
    (hc : ∀ i, Continuous (value i)) (ht : ∀ i, 0 < target i)
    (hv : ∀ x ∈ K, ∀ i, 0 < value i x)
    (hmismatch : ∀ x ∈ K, ∃ i, value i x ≠ target i)
    (required : Finset ι) :
    ∃ G : Finset ι, required ⊆ G ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ∃ i ∈ G, 1 + δ ≤ value i x / target i ∨ 1 + δ ≤ target i / value i x := by
  classical
  let I := ι × {δ : ℝ // 0 < δ}
  let U (p : I) := {x | (1 + p.2.val) * target p.1 < value p.1 x} ∪
    {x | (1 + p.2.val) * value p.1 x < target p.1}
  have hopen (p : I) : IsOpen (U p) :=
    (isOpen_lt continuous_const (hc p.1)).union
      (isOpen_lt (continuous_const.mul (hc p.1)) continuous_const)
  have hcover : K ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨i, hi⟩ := hmismatch x hx
    rcases lt_or_gt_of_ne hi with h | h
    · have hr : 1 < target i / value i x := (one_lt_div (hv x hx i)).mpr h
      obtain ⟨c, hc₁, hc₂⟩ := exists_between hr
      refine mem_iUnion.mpr ⟨(i, ⟨c - 1, sub_pos.mpr hc₁⟩), Or.inr ?_⟩
      change (1 + (c - 1)) * value i x < target i
      simpa using (lt_div_iff₀ (hv x hx i)).mp hc₂
    · have hr : 1 < value i x / target i := (one_lt_div (ht i)).mpr h
      obtain ⟨c, hc₁, hc₂⟩ := exists_between hr
      refine mem_iUnion.mpr ⟨(i, ⟨c - 1, sub_pos.mpr hc₁⟩), Or.inl ?_⟩
      change (1 + (c - 1)) * target i < value i x
      simpa using (lt_div_iff₀ (ht i)).mp hc₂
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hopen hcover
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have : K = ∅ := by simpa using hs
    exact ⟨required, Finset.Subset.refl _, 1, by norm_num, by simp [this]⟩
  let δ := s.inf' hne fun p => p.2.val
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun p _ => p.2.property
  refine ⟨required ∪ s.image Prod.fst, Finset.subset_union_left, δ, hδ, fun x hx => ?_⟩
  obtain ⟨p, hp, hxU⟩ := mem_iUnion₂.mp (hs hx)
  have hδp : δ ≤ p.2.val := Finset.inf'_le _ hp
  refine ⟨p.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), ?_⟩
  rcases hxU with h | h
  · exact Or.inl ((add_le_add_right hδp 1).trans ((lt_div_iff₀ (ht p.1)).mpr h).le)
  · exact Or.inr ((add_le_add_right hδp 1).trans ((lt_div_iff₀ (hv x hx p.1)).mpr h).le)

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralLocalizationRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Additive group completion for the spectral localization

We pass from a commutative semiring to a ring by forming formal differences.
Multiplication extends by additivity in each variable, even when addition in
the original semiring is noncancellative.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

noncomputable section

/-- The additive Grothendieck group of a semiring, equipped below with the induced ring structure. -/
def G (S : Type*) [CommSemiring S] := Algebra.GrothendieckAddGroup S
deriving AddCommGroup

variable {S : Type*} [CommSemiring S]

abbrev incl : S →+ G S := Algebra.GrothendieckAddGroup.of

theorem exists_sub_incl (z : G S) : ∃ a b : S, z = incl a - incl b := by
  obtain ⟨⟨a, b⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid S)).surj z
  exact ⟨a, b, eq_sub_iff_add_eq.mpr h⟩

def lift {A : Type*} [AddCommGroup A] (f : S →+ A) : G S →+ A :=
  Algebra.GrothendieckAddGroup.lift f

theorem lift_incl {A : Type*} [AddCommGroup A] (f : S →+ A) (x : S) :
    lift f (incl x) = f x :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f) x

def product : G S →+ G S →+ G S :=
  lift (lift ((AddMonoidHom.mul : S →+ S →+ S).compr₂ incl)).flip

theorem product_incl (a b : S) : product (incl a) (incl b) = incl (a * b) := by
  unfold product
  rw [lift_incl]
  change lift ((AddMonoidHom.mul : S →+ S →+ S).compr₂ incl) (incl b) a = _
  rw [lift_incl]
  exact congrArg incl (mul_comm b a)

instance instCommRingG : CommRing (G S) where
  __ := (inferInstance : AddCommGroup (G S))
  mul := fun a b => product a b
  one := incl 1
  zero_mul a := DFunLike.congr_fun (map_zero product) a
  mul_zero a := map_zero (product a)
  left_distrib a b c := map_add (product a) b c
  right_distrib a b c := DFunLike.congr_fun (map_add product a b) c
  one_mul x := by
    change product (incl (1 : S)) x = x
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    simp only [map_sub, product_incl, one_mul]
  mul_one x := by
    change product x (incl (1 : S)) = x
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    simp only [map_sub, AddMonoidHom.sub_apply, product_incl, mul_one]
  mul_comm x y := by
    change product x y = product y x
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    obtain ⟨c, d, rfl⟩ := exists_sub_incl y
    simp only [map_sub, AddMonoidHom.sub_apply, product_incl, mul_comm a, mul_comm b]
    abel
  mul_assoc x y z := by
    change product (product x y) z = product x (product y z)
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    obtain ⟨c, d, rfl⟩ := exists_sub_incl y
    obtain ⟨e, f, rfl⟩ := exists_sub_incl z
    simp only [map_sub, AddMonoidHom.sub_apply, product_incl, mul_assoc]

/-- The canonical semiring homomorphism to the ring of differences. -/
def toG : S →+* G S where
  __ := incl
  map_one' := rfl
  map_mul' a b := (product_incl a b).symm

/-- Two generators agree exactly when adding a common semiring element makes them equal. -/
theorem toG_eq_iff (a b : S) : toG a = toG b ↔ ∃ w : S, a + w = b + w := by
  change AddLocalization.addMonoidOf ⊤ a = AddLocalization.addMonoidOf ⊤ b ↔ _
  rw [AddSubmonoid.LocalizationMap.eq_iff_exists]
  simp [add_comm a, add_comm b]

/-- Every element of the completion is a difference of two generators. -/
theorem exists_sub (z : G S) : ∃ a b : S, z = toG a - toG b := exists_sub_incl z

instance instCountableG [Countable S] : Countable (G S) := by
  apply Function.Surjective.countable (f := fun p : S × S => toG p.1 - toG p.2)
  intro z
  obtain ⟨a, b, h⟩ := exists_sub z
  exact ⟨(a, b), h.symm⟩

end

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralLocalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clearing spectral comparison in the tensor semiring

The denominators in Appendix A.1 are images of nonzero tensors, even if their
images in the group completion are zero divisors. Equality after localization
first supplies a multiplicative factor and then a common additive term. Both
are elements of the original semiring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

noncomputable section

/-- The multiplicative system in the ring of formal differences. For a tensor
semiring without zero divisors it is exactly the image of the nonzero tensors. -/
def denominators (S : Type*) [CommSemiring S] : Submonoid (G S) :=
  (nonZeroDivisors S).map toG.toMonoidHom

/-- Ring of formal differences localized at the images of the non-zero-divisors of the
semiring. -/
abbrev A (S : Type*) [CommSemiring S] := Localization (denominators S)

variable {S : Type*} [CommSemiring S]

/-- The canonical map to the ring in which every nonzero tensor is invertible. -/
def toA : S →+* A S := (algebraMap (G S) (A S)).comp toG

instance instCountableA [Countable S] : Countable (A S) :=
  (IsLocalization.mk'_surjective (denominators S) (S := A S)).countable

variable [NoZeroDivisors S]

theorem toA_isUnit {s : S} (hs : s ≠ 0) : IsUnit (toA s) :=
  IsLocalization.map_units (M := denominators S) (A S)
    ⟨toG s, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hs)⟩

instance instAlgebraRatAOfCharZero [CharZero S] : Algebra ℚ (A S) :=
  ratAlgebraOfUnits _ fun n hn => by
    simpa only [map_natCast] using toA_isUnit (S := S) (Nat.cast_ne_zero.mpr hn)

/-- The inverse of the image of a nonzero tensor, chosen as the fraction with
numerator one. -/
def fractionInverse (s : S) (hs : s ≠ 0) : A S :=
  IsLocalization.mk' (A S) (1 : G S)
    (⟨toG s, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hs)⟩ :
      denominators S)

theorem fraction_inverse_spec (s : S) (hs : s ≠ 0) :
    fractionInverse s hs * toA s = 1 := by
  unfold fractionInverse toA
  rw [RingHom.comp_apply]
  simpa only [map_one] using IsLocalization.mk'_spec (A S) (1 : G S)
    (⟨toG s, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hs)⟩ :
      denominators S)

omit [NoZeroDivisors S] in
theorem one_add_ne_zero_of_rank (rank : S →+* ℕ) (s : S) : 1 + s ≠ 0 := by
  intro he
  have h := congrArg rank he
  simp only [map_add, map_one, map_zero] at h
  omega

variable [Nontrivial S]

/-- A localized element has one denominator and a difference of two original
semiring elements as numerator. -/
theorem exists_fraction (x : A S) :
    ∃ a b s : S, s ≠ 0 ∧ x * toA s = toA a - toA b := by
  obtain ⟨⟨g, ⟨m, hm⟩⟩, h⟩ := IsLocalization.surj (denominators S) x
  obtain ⟨s, hs, rfl⟩ : ∃ s : S, s ∈ nonZeroDivisors S ∧ toG s = m := hm
  obtain ⟨a,b,rfl⟩ := exists_sub g
  exact ⟨a,b,s, mem_nonZeroDivisors_iff_ne_zero.mp hs, by simpa only [toA, RingHom.comp_apply,
    map_sub] using h⟩

/-- Clearing an equality of images in the localized completion produces both
a common nonzero factor and a common summand in the original semiring. -/
theorem toA_eq_iff (a b : S) : toA a = toA b ↔
    ∃ c : S, c ≠ 0 ∧ ∃ w : S, c*a + w = c*b + w := by
  change algebraMap (G S) (A S) (toG a) = algebraMap (G S) (A S) (toG b) ↔ _
  rw [IsLocalization.eq_iff_exists (denominators S)]
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    obtain ⟨c,hc,rfl⟩ : ∃ c : S, c ∈ nonZeroDivisors S ∧ toG c = m := hm
    refine ⟨c, mem_nonZeroDivisors_iff_ne_zero.mp hc, (toG_eq_iff _ _).mp ?_⟩
    simpa only [map_mul] using h
  · rintro ⟨c,hc,w,hw⟩
    refine ⟨⟨toG c, Submonoid.mem_map_of_mem toG.toMonoidHom (mem_nonZeroDivisors_of_ne_zero hc)⟩, ?_⟩
    simpa only [map_mul] using (toG_eq_iff _ _).mpr ⟨w,hw⟩

end

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralSeparation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separation by a rational-linear state

Appendix A.1 of *VP and VNP differ over every field* works with a rational cone
in the localized tensor algebra. For a vector `z` outside the cone, adjoining
`-z` preserves exclusion of the negative order unit. A positive extension from
the rational order-unit line to the whole space then has value at most zero at `z`.

The scalar coefficients of the linear maps are rational. Their values lie in
`ℝ`, where the supremum needed to choose a value in a new direction exists.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Set Submodule

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- Extend a positive rational-linear functional in one new direction. -/
theorem rational_extension_step (s : PointedCone ℚ E) (f : E →ₗ.[ℚ] ℝ)
    (nonneg : ∀ x : f.domain, (x : E) ∈ s → 0 ≤ f x)
    (dense : ∀ y, ∃ x : f.domain, (x : E) + y ∈ s) (hdom : f.domain ≠ ⊤) :
    ∃ g, f < g ∧ ∀ x : g.domain, (x : E) ∈ s → 0 ≤ g x := by
  obtain ⟨y, _, hy⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hdom)
  let lows : Set ℝ := {u | ∃ a : f.domain, (a : E) + y ∈ s ∧ u = -f a}
  have compat (a b : f.domain) (ha : (a : E) + y ∈ s) (hb : (b : E) - y ∈ s) :
      -f a ≤ f b := by
    have hab : ((a + b : f.domain) : E) ∈ s := by
      have h := s.add_mem ha hb
      rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero] at h
      exact h
    exact neg_le_iff_add_nonneg.mpr (by simpa only [f.map_add, add_comm] using nonneg _ hab)
  have upper (b : f.domain) (hb : (b : E) - y ∈ s) : f b ∈ upperBounds lows := by
    rintro _ ⟨a, ha, rfl⟩
    exact compat a b ha hb
  obtain ⟨b, hb⟩ := dense (-y)
  have bound : BddAbove lows := ⟨f b, upper b (by simpa only [sub_eq_add_neg] using hb)⟩
  obtain ⟨a, ha⟩ := dense y
  have inhabited : lows.Nonempty := ⟨-f a, a, ha, rfl⟩
  let c := sSup lows
  have lower_value (x : f.domain) (hx : (x : E) + y ∈ s) : 0 ≤ f x + c :=
    neg_le_iff_add_nonneg'.mp (le_csSup bound ⟨x, hx, rfl⟩)
  have upper_value (x : f.domain) (hx : (x : E) - y ∈ s) : 0 ≤ f x - c :=
    sub_nonneg.mpr (csSup_le inhabited (upper x hx))
  refine ⟨f.supSpanSingleton y c hy, lt_of_le_of_ne (f.left_le_sup _ _) ?_, ?_⟩
  · intro heq
    apply hy
    rw [heq, LinearPMap.domain_supSpanSingleton]
    exact mem_sup_right (mem_span_singleton_self _)
  · rintro ⟨z, hz⟩ hcone
    obtain ⟨x, hx, z', hz', rfl⟩ := mem_sup.mp hz
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hz'
    change x + r • y ∈ s at hcone
    rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx, RingHom.id_apply]
    let u : f.domain := ⟨x, hx⟩
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · let t := -r
      have ht : 0 < t := neg_pos.mpr hr
      have ht' : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
      have hnorm : ((t⁻¹ • u : f.domain) : E) - y ∈ s := by
        apply (s.smul_mem_iff ht).mp
        simpa only [Submodule.coe_smul, smul_sub, smul_smul, ht', one_smul, t, neg_smul,
          sub_neg_eq_add] using hcone
      have hval := smul_nonneg ht.le (upper_value (t⁻¹ • u) hnorm)
      simpa only [smul_sub, f.map_smul, RingHom.id_apply, smul_smul, ht', one_smul, t, neg_smul,
        sub_neg_eq_add] using hval
    · simpa only [zero_smul, add_zero] using
        (nonneg u (by simpa only [zero_smul, add_zero] using hcone))
    · have hr' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
      have hnorm : ((r⁻¹ • u : f.domain) : E) + y ∈ s := by
        apply (s.smul_mem_iff hr).mp
        simpa only [Submodule.coe_smul, smul_add, smul_smul, hr', one_smul] using hcone
      have hval := smul_nonneg hr.le (lower_value (r⁻¹ • u) hnorm)
      simpa only [smul_add, f.map_smul, RingHom.id_apply, smul_smul, hr', one_smul] using hval

/-- An increasing chain of positive partial functionals is positive on the union
of its domains. -/
theorem chain_positive (P : PointedCone ℚ E) (c : Set (E →ₗ.[ℚ] ℝ))
    (hne : c.Nonempty) (hc : DirectedOn (· ≤ ·) c)
    (hpos : ∀ p ∈ c, ∀ x : p.domain, (x : E) ∈ P → 0 ≤ p x) :
    ∀ x : (LinearPMap.sSup c hc).domain, (x : E) ∈ P → 0 ≤ LinearPMap.sSup c hc x := by
  rintro ⟨x, hx⟩ hPx
  obtain ⟨p, hpc, hpx⟩ := (LinearPMap.mem_domain_sSup_iff hne hc).mp hx
  rw [LinearPMap.sSup_apply hc hpc ⟨x, hpx⟩]
  exact hpos p hpc ⟨x, hpx⟩ hPx

/-- A real-valued positive functional on a rational subspace extends whenever
the subspace contains a translate of every vector into the cone. -/
theorem rational_riesz_extension (P : PointedCone ℚ E) (p : E →ₗ.[ℚ] ℝ)
    (hp : ∀ x : p.domain, (x : E) ∈ P → 0 ≤ p x)
    (hdense : ∀ y : E, ∃ x : p.domain, (x : E) + y ∈ P) :
    ∃ f : E →ₗ[ℚ] ℝ, (∀ x : p.domain, f x = p x) ∧ ∀ x ∈ P, 0 ≤ f x := by
  let positive := {q : E →ₗ.[ℚ] ℝ | ∀ x : q.domain, (x : E) ∈ P → 0 ≤ q x}
  have hub : ∀ c ⊆ positive, IsChain (· ≤ ·) c → ∀ q ∈ c,
      ∃ b ∈ positive, ∀ r ∈ c, r ≤ b := by
    intro c hsub hchain q hqc
    refine ⟨LinearPMap.sSup c hchain.directedOn, ?_, fun _ hr => LinearPMap.le_sSup _ hr⟩
    exact chain_positive P c ⟨q, hqc⟩ hchain.directedOn fun _ hr => hsub hr
  obtain ⟨q, hpq, hq, hmax⟩ := zorn_le_nonempty₀ positive hub p hp
  have htop : q.domain = ⊤ := by
    by_contra hproper
    have hcofinal (y : E) : ∃ x : q.domain, (x : E) + y ∈ P := by
      obtain ⟨x, hx⟩ := hdense y
      exact ⟨⟨x, hpq.1 x.property⟩, hx⟩
    obtain ⟨r, hqr, hr⟩ := rational_extension_step P q hq hcofinal hproper
    exact hqr.not_ge (hmax hr hqr.le)
  let inc : E →ₗ[ℚ] q.domain := LinearMap.id.codRestrict q.domain (fun x => htop ▸ trivial)
  refine ⟨q.toFun.comp inc, ?_, ?_⟩
  · intro x
    exact (hpq.2 (y := inc (x : E)) rfl).symm
  · intro x hx
    exact hq (inc x) hx

theorem mem_hull_singleton_q {z y : E} :
    y ∈ PointedCone.hull ℚ {z} ↔ ∃ r : ℚ, 0 ≤ r ∧ r • z = y := by
  rw [PointedCone.hull, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, h⟩
    exact ⟨r, r.2, h⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨⟨r, hr⟩, h⟩

/-- The cone obtained by adjoining the ray generated by `-z` to `P`. -/
def augmentCone (P : PointedCone ℚ E) (z : E) : PointedCone ℚ E :=
  P ⊔ PointedCone.hull ℚ {-z}

theorem le_augmentCone (P : PointedCone ℚ E) (z : E) : P ≤ augmentCone P z :=
  le_sup_left

theorem neg_mem_augmentCone (P : PointedCone ℚ E) (z : E) : -z ∈ augmentCone P z :=
  (show PointedCone.hull ℚ {-z} ≤ augmentCone P z from le_sup_right)
    (PointedCone.subset_hull (Set.mem_singleton (-z)))

theorem mem_augmentCone_iff {P : PointedCone ℚ E} {z x : E} :
    x ∈ augmentCone P z ↔ ∃ p ∈ P, ∃ r : ℚ, 0 ≤ r ∧ p - r • z = x := by
  rw [augmentCone, Submodule.mem_sup]
  constructor
  · rintro ⟨p, hp, y, hy, h⟩
    obtain ⟨r, hr, rfl⟩ := mem_hull_singleton_q.mp hy
    exact ⟨p, hp, r, hr, by simpa [sub_eq_add_neg] using h⟩
  · rintro ⟨p, hp, r, hr, rfl⟩
    exact ⟨p, hp, r • (-z), mem_hull_singleton_q.mpr ⟨r, hr, rfl⟩,
      by simp [sub_eq_add_neg]⟩

/-- If `z` lies outside the cone, adjoining `-z` still excludes the negative order unit. -/
theorem neg_notMem_augmentCone {P : PointedCone ℚ E} {e z : E}
    (he : e ∈ P) (hne : -e ∉ P) (hz : z ∉ P) : -e ∉ augmentCone P z := by
  intro h
  obtain ⟨p, hp, r, hr, hrepr⟩ := mem_augmentCone_iff.mp h
  rcases eq_or_lt_of_le hr with hzero | hpos
  · subst r
    simp only [zero_smul, sub_zero] at hrepr
    exact hne (hrepr ▸ hp)
  · have hrz : r • z = p + e := by
      rw [sub_eq_iff_eq_add] at hrepr
      rw [hrepr]
      simp [add_comm]
    apply hz
    apply (PointedCone.smul_mem_iff P hpos).mp
    exact hrz ▸ P.add_mem hp he

/-- The functional on the order-unit line sends a rational multiple of the unit
to its coefficient. Cone positivity and the order-unit property make this line
a suitable initial domain for positive extension. -/
theorem exists_orderUnitLine (P : PointedCone ℚ E) (e : E)
    (hne : -e ∉ P) (horder : ∀ y : E, ∃ n : ℕ, n • e + y ∈ P) :
    ∃ f : E →ₗ.[ℚ] ℝ, ∃ he : e ∈ f.domain,
      f ⟨e, he⟩ = 1 ∧
      (∀ x : f.domain, (x : E) ∈ P → 0 ≤ f x) ∧
      ∀ y : E, ∃ x : f.domain, (x : E) + y ∈ P := by
  have h0 : e ≠ 0 := by
    rintro rfl
    exact hne (by simpa only [neg_zero] using P.zero_mem)
  let f : E →ₗ.[ℚ] ℝ := LinearPMap.mkSpanSingleton e 1 h0
  have he : e ∈ f.domain := Submodule.mem_span_singleton_self e
  refine ⟨f, he, LinearPMap.mkSpanSingleton_apply ℚ ℚ h0 1, ?_, ?_⟩
  · rintro ⟨x, hx⟩ hP
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hr : 0 ≤ r := by
      by_contra! hneg
      apply hne
      have hsc : 0 ≤ -r⁻¹ := neg_nonneg.mpr (inv_nonpos.mpr hneg.le)
      have hs := P.smul_mem hsc hP
      simpa [smul_smul, neg_mul, inv_mul_cancel₀ hneg.ne] using hs
    change 0 ≤ LinearPMap.mkSpanSingleton' e (1 : ℝ) _ ⟨r • e, hx⟩
    rw [LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, Rat.smul_def, mul_one]
    exact_mod_cast hr
  · intro y
    obtain ⟨n, hn⟩ := horder y
    exact ⟨⟨n • e, f.domain.nsmul_mem he n⟩, hn⟩

/-- A vector outside the rational order-unit cone admits a normalized
nonnegative functional whose value on the vector is at most zero. -/
theorem separate_order_unit (P : PointedCone ℚ E) (e z : E) (he : e ∈ P)
    (hneg : -e ∉ P) (horder : ∀ x : E, ∃ n : ℕ, n • e + x ∈ P) (hz : z ∉ P) :
    ∃ f : E →ₗ[ℚ] ℝ, f e = 1 ∧ (∀ x ∈ P, 0 ≤ f x) ∧ f z ≤ 0 := by
  let Q := augmentCone P z
  have hQneg : -e ∉ Q := neg_notMem_augmentCone he hneg hz
  have hQorder (x : E) : ∃ n : ℕ, n • e + x ∈ Q := by
    obtain ⟨n, hn⟩ := horder x
    exact ⟨n, le_augmentCone P z hn⟩
  obtain ⟨p, hep, hpone, hppos, hpdense⟩ := exists_orderUnitLine Q e hQneg hQorder
  obtain ⟨f, hfp, hfpos⟩ := rational_riesz_extension Q p hppos hpdense
  have hfe : f e = 1 := (hfp ⟨e, hep⟩).trans hpone
  refine ⟨f, hfe, fun x hx => hfpos x (le_augmentCone P z hx), ?_⟩
  simpa only [map_neg, neg_nonneg] using hfpos (-z) (neg_mem_augmentCone P z)

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralStates
attribute [-instance] _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extreme positive states in spectral comparison

In Appendix A.1 the localization has an order unit. Its rational-linear
positive functionals normalized at the unit form a compact subset of the
space of real-valued functions, with the topology of pointwise convergence.
An extreme such functional is multiplicative on the tensor generators.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Set

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Real-valued rational-linear functionals normalized to one at the unit and nonnegative on
the specified cone. -/
def states (P : PointedCone ℚ A) : Set (A → ℝ) :=
  {f | f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧
    (∀ (r : ℚ) x, f (r • x) = r • f x) ∧ ∀ x ∈ P, 0 ≤ f x}

/-- The rational-linear map underlying a normalized positive state on the cone. -/
def stateLinearMap {P : PointedCone ℚ A} {f : A → ℝ} (hf : f ∈ states P) : A →ₗ[ℚ] ℝ where
  toFun := f
  map_add' := hf.2.1
  map_smul' := hf.2.2.1

theorem states_isClosed (P : PointedCone ℚ A) : IsClosed (states P) := by
  unfold states
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_eq (continuous_apply 1) continuous_const).inter ?_
  refine (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
    (continuous_apply (x + y)) (by fun_prop)).inter ?_
  refine (isClosed_iInter fun (r : ℚ) => isClosed_iInter fun (x : A) =>
    isClosed_eq (continuous_apply (r • x)) (by fun_prop)).inter ?_
  exact isClosed_iInter fun (x : A) => isClosed_iInter fun (_ : x ∈ P) =>
    isClosed_le continuous_const (continuous_apply x)

theorem states_isCompact (P : PointedCone ℚ A)
    (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P) : IsCompact (states P) := by
  choose bound hb using orderUnit
  refine (isCompact_univ_pi fun (x : A) =>
    isCompact_Icc (a := -(bound x : ℝ)) (b := (bound (-x) : ℝ))).of_isClosed_subset
    (states_isClosed P) ?_
  intro f hf x _
  let L := stateLinearMap hf
  have h1 : L 1 = 1 := hf.1
  have hpos (a : A) : 0 ≤ L (bound a • (1 : A) + a) := hf.2.2.2 _ (hb a)
  have hlo := hpos x
  have hhi := hpos (-x)
  simp only [map_add, map_neg] at hlo hhi
  rw [map_nsmul L, h1, nsmul_eq_mul, mul_one] at hlo hhi
  change -(bound x : ℝ) ≤ L x ∧ L x ≤ bound (-x)
  constructor <;> linarith

/-- A minimizing face contains a state extreme in the original set. -/
theorem exists_extreme_state_le (P : PointedCone ℚ A)
    (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P)
    (z : A) {f₀ : A → ℝ} (hf₀ : f₀ ∈ states P) :
    ∃ f ∈ (states P).extremePoints ℝ, f z ≤ f₀ z := by
  let s := states P
  let face := {f ∈ s | ∀ g ∈ s, -g z ≤ -f z}
  have exposed : IsExposed ℝ s face := fun _ => ⟨-ContinuousLinearMap.proj z, rfl⟩
  have comp := states_isCompact P orderUnit
  obtain ⟨g, hg, hmax⟩ := comp.exists_isMaxOn ⟨f₀, hf₀⟩ (continuous_apply z).neg.continuousOn
  obtain ⟨f, h⟩ := (exposed.isCompact comp).extremePoints_nonempty ⟨g, hg, hmax⟩
  exact ⟨f, exposed.isExtreme.extremePoints_subset_extremePoints h,
    neg_le_neg_iff.mp (h.1.2 _ hf₀)⟩

theorem reweighted_state {P : PointedCone ℚ A} {f : A → ℝ} (hf : f ∈ states P)
    (u : A) (hu : 0 < f u) (hstable : ∀ x ∈ P, u * x ∈ P) :
    (fun x => f (u * x) / f u) ∈ states P := by
  refine ⟨by simp [hu.ne'], fun x y => ?_, fun r x => ?_, fun x hx => ?_⟩
  · dsimp only
    rw [mul_add, hf.2.1, add_div]
  · dsimp only
    rw [mul_smul_comm, hf.2.2.1]
    simp [Rat.smul_def, mul_div_assoc]
  · exact div_nonneg (hf.2.2.2 _ (hstable x hx)) hu.le

/-- Splitting the unit into two positive multipliers makes both reweighted
states coincide with an extreme state. This is the multiplicativity step of A.1. -/
theorem extreme_state_mul_of_split {P : PointedCone ℚ A} {f : A → ℝ}
    (he : f ∈ (states P).extremePoints ℝ) {u v : A} (huv : u + v = 1)
    (hu : 0 < f u) (hv : 0 < f v)
    (su : ∀ x ∈ P, u * x ∈ P) (sv : ∀ x ∈ P, v * x ∈ P) :
    (∀ x, f (u*x) = f u * f x) ∧ ∀ x, f (v*x) = f v * f x := by
  let g := fun x => f (u*x) / f u
  let h := fun x => f (v*x) / f v
  have hf := he.1
  have hg : g ∈ states P := reweighted_state hf u hu su
  have hh : h ∈ states P := reweighted_state hf v hv sv
  have hseg : f ∈ openSegment ℝ g h := by
    refine ⟨f u, f v, hu, hv, by rw [← hf.2.1, huv, hf.1], ?_⟩
    funext x
    change f u * (f (u*x) / f u) + f v * (f (v*x) / f v) = f x
    rw [mul_div_cancel₀ _ hu.ne', mul_div_cancel₀ _ hv.ne', ← hf.2.1, ← add_mul, huv, one_mul]
  have fg := (mem_extremePoints_iff_left.mp he).2 _ hg _ hh hseg
  have fh := (mem_extremePoints_iff_left.mp he).2 _ hh _ hg ((openSegment_symm ℝ g h) ▸ hseg)
  constructor
  · intro x
    have hx : f (u*x) / f u = f x := congrFun fg x
    exact (div_eq_iff hu.ne').mp hx |>.trans (mul_comm _ _)
  · intro x
    have hx : f (v*x) / f v = f x := congrFun fh x
    exact (div_eq_iff hv.ne').mp hx |>.trans (mul_comm _ _)

/-- If `v*s=u`, the split proves multiplicativity on the original element `s`. -/
theorem extreme_state_mul_generator {P : PointedCone ℚ A} {f : A → ℝ}
    (he : f ∈ (states P).extremePoints ℝ) {s u v : A} (huv : u+v=1) (hs : v*s=u)
    (hu : 0 < f u) (hv : 0 < f v)
    (su : ∀ x ∈ P, u*x ∈ P) (sv : ∀ x ∈ P, v*x ∈ P) (x : A) :
    f (s*x) = f s * f x := by
  obtain ⟨hmulu, hmulv⟩ := extreme_state_mul_of_split he huv hu hv su sv
  apply mul_left_cancel₀ hv.ne'
  rw [← hmulv, ← mul_assoc v s x, hs, hmulu, ← mul_assoc, ← hmulv, hs]

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralStateHom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiplicativity of extreme states on tensor fractions

In Appendix A.1 the reciprocal of `1 + s` splits the normalized unit into
two positive summands. Extremality makes each summand act multiplicatively.
Restricting the resulting state to the original semiring gives a spectral point.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- A unit whose multiplication preserves an order-unit cone has strictly
positive value at every normalized positive state. -/
theorem state_pos_of_unit_multiplier {P : PointedCone ℚ A} {f : A → ℝ}
    (hf : f ∈ states P) (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P)
    {v : A} (hv : IsUnit v) (hstable : ∀ x ∈ P, v * x ∈ P) : 0 < f v := by
  obtain ⟨w, hw⟩ := hv.exists_right_inv
  obtain ⟨n, hn⟩ := orderUnit (-w)
  have hp := hstable _ hn
  simp only [mul_add, mul_smul_comm, mul_one, mul_neg, hw] at hp
  let L := stateLinearMap hf
  have h1 : L 1 = 1 := hf.1
  have hval : 0 ≤ L (n • v + -(1 : A)) := hf.2.2.2 _ hp
  simp only [map_add, map_neg, map_nsmul, h1] at hval
  rw [nsmul_eq_mul] at hval
  change 0 < L v
  by_contra! h
  have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) h
  linarith

/-- A tensor unit acts multiplicatively on every extreme state when it and
the reciprocal of its sum with the unit preserve the cone. -/
theorem extreme_state_mul_of_unit_denominator {P : PointedCone ℚ A} {f : A → ℝ}
    (he : f ∈ (states P).extremePoints ℝ)
    (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P)
    {s v : A} (hs : IsUnit s) (hden : v * (1 + s) = 1)
    (ss : ∀ x ∈ P, s * x ∈ P) (sv : ∀ x ∈ P, v * x ∈ P) (x : A) :
    f (s * x) = f s * f x := by
  have hv : IsUnit v := .of_mul_eq_one _ hden
  have su (y : A) (hy : y ∈ P) : (v * s) * y ∈ P := by
    rw [mul_assoc]
    exact sv _ (ss _ hy)
  apply extreme_state_mul_generator he (u := v * s) (v := v) _ rfl
    (state_pos_of_unit_multiplier he.1 orderUnit (hv.mul hs) su)
    (state_pos_of_unit_multiplier he.1 orderUnit hv sv) su sv x
  simpa only [mul_add, mul_one, add_comm v] using hden

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifAdmission
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer admission tests for a fixed rational wire motif

Theorem 6.1 of *VP and VNP differ over every field* selects a demand grid
point and a block repetition count from the input widths. The outer supply
index is admitted by testing a rational quadratic bound. Clearing the fixed
mass denominators gives integer algorithms for all three operations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifAdmission

open MotifGrid

variable {I : Type*} [Fintype I]

/-- Quadratically bounded operands have bit length at most a constant plus
twice the binary logarithm of the input width. -/
theorem operand_bits_le (a K M : ℕ) (ha : a ≤ K * (M + 1) ^ 2) :
    a.size ≤ K.size + 2 * Nat.clog 2 (M + 1) := by
  apply Nat.size_le.mpr
  rw [pow_add, Nat.mul_comm 2, pow_mul]
  apply ha.trans_lt
  exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (Nat.lt_size_self K)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 2) (by positivity) (by positivity)

end MotifAdmission

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifEntry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the entries of a grouped motif map

For the construction on page 21, the input at a party is a collection of
incident bit strings. Read their common selector sequence, check its full
width vector, then use each copy's demand and supply fields to look up one
parameter. The output list records multiplicities in the resulting monomial.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifEntry

/-- Binary digits are numbered from the least significant end. -/
def inputBits {w : ℕ} (x : Fin (2 ^ w)) (i : Fin w) : Bool := x.val.testBit i.val

/-- Probe one position, returning a zero bit outside the supplied string. -/
def paddedBit {w : ℕ} (bits : Fin w → Bool) (pos : ℕ) : Bool :=
  if h : pos < w then bits ⟨pos, h⟩ else false

@[simp] theorem paddedBit_inputBits {w : ℕ} (x : Fin (2 ^ w)) (pos : ℕ) :
    paddedBit (inputBits x) pos = x.val.testBit pos := by
  by_cases h : pos < w
  · simp [paddedBit, inputBits, h]
  · have hx : x.val < 2 ^ pos := x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [paddedBit, h, Nat.testBit_eq_false_of_lt hx]

/-- Read consecutive bits by incrementing the probe position and combining
each bit with the remaining high part by one shift and one addition. -/
def readField {w : ℕ} (bits : Fin w → Bool) (off : ℕ) : ℕ → ℕ
  | 0 => 0
  | a + 1 => (paddedBit bits off).toNat + 2 * readField bits (off + 1) a

theorem testBit_toNat_eq (n pos : ℕ) :
    (n.testBit pos).toNat = n / 2 ^ pos % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : n / 2 ^ pos % 2 = 1
  · simp [h]
  · have hz : n / 2 ^ pos % 2 = 0 := by omega
    simp [hz]

/-- Decoding from the bit oracle gives the same digit as division and
remainder, even if the requested field is wholly or partly in the padding. -/
theorem readField_inputBits {w : ℕ} (x : Fin (2 ^ w)) (off a : ℕ) :
    readField (inputBits x) off a = (x.val / 2 ^ off) % 2 ^ a := by
  induction a generalizing off with
  | zero => simp [readField, Nat.mod_one]
  | succ a ih =>
    rw [readField, paddedBit_inputBits, testBit_toNat_eq, ih, pow_succ' 2 a,
      Nat.mod_mul, Nat.div_div_eq_div_mul, pow_succ 2 off]

/-- The decoded value of an arbitrary field fits in the field width. -/
theorem readField_lt {w : ℕ} (bits : Fin w → Bool) (off a : ℕ) :
    readField bits off a < 2 ^ a := by
  induction a generalizing off with
  | zero => simp [readField]
  | succ a ih =>
    have hh := ih (off + 1)
    rw [readField, pow_succ]
    cases paddedBit bits off <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- A typed field, suitable for indexing the table of a fixed base motif. -/
def fieldIndex {w : ℕ} (bits : Fin w → Bool) (off a : ℕ) : Fin (2 ^ a) :=
  ⟨readField bits off a, readField_lt bits off a⟩

/-- Record each probe and the fixed operations in the recursion.
Each nonempty field iteration pays for the width test, one padded probe,
the position increment, low-bit conversion, doubling, and addition. -/
def meteredField {w : ℕ} (bits : Fin w → Bool) (off : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | a + 1 =>
    let hi := meteredField bits (off + 1) a
    ((paddedBit bits off).toNat + 2 * hi.1, 6 + hi.2)

theorem meteredField_spec {w : ℕ} (bits : Fin w → Bool) (off a : ℕ) :
    meteredField bits off a = (readField bits off a, 6 * a + 1) := by
  induction a generalizing off with
  | zero => simp [meteredField, readField]
  | succ a ih =>
    simp only [meteredField, ih, readField, Nat.mul_succ]
    congr 1
    omega


/-- The low bits of a supply coordinate are its payload. -/
def payloadBits {u bits v : ℕ} (x : Fin (v + u * bits) → Bool) : Fin v → Bool :=
  fun i => x (Fin.castLE (Nat.le_add_right _ _) i)

/-- Scan the widths preceding a copy to find the start of its payload field. -/
def offset {u : ℕ} (w : Fin u → ℕ) (i : Fin u) : ℕ :=
  ∑ t : Fin i.val, w (Fin.castLE i.isLt.le t)

variable {J E S V : Type*} {C : J → Type*} {bits u : ℕ}

variable [DecidableEq J] [Fintype E]

/-- Local demand inputs with one bit string on each incident half-wire. -/
abbrev DemandBits {D : Type*} (src dst : D → J) (b : D → ℕ) (j : J) :=
  ((e : D) → j = src e → Fin (b e) → Bool) × ((e : D) → j = dst e → Fin (b e) → Bool)

section Work

/-- Walk through the copies in order. A cons iteration charges the index step
and the result-list cons in addition to the computed entry's own work. -/
def scanCopies {A : Type*} : {u : ℕ} → (Fin u → A × ℕ) → List A × ℕ
  | 0, _ => ([], 1)
  | _ + 1, f =>
    let head := f 0
    let tail := scanCopies (fun i => f i.succ)
    (head.1 :: tail.1, head.2 + tail.2 + 2)

theorem scanCopies_spec {A : Type*} {u : ℕ} (f : Fin u → A × ℕ) :
    (scanCopies f).1 = List.ofFn (fun i => (f i).1) ∧
      (scanCopies f).2 = (∑ i, (f i).2) + 2 * u + 1 := by
  induction u with
  | zero => simp [scanCopies]
  | succ u ih =>
    obtain ⟨ho, hw⟩ := ih (fun i => f i.succ)
    simp only [scanCopies, List.ofFn_succ, ho, hw, Fin.sum_univ_succ, Nat.mul_succ]
    constructor
    · trivial
    · omega

/-- Scan prior selector entries to find one payload offset. A width read and
addition are charged at each iteration along with the index increment. -/
def widthPrefix : {n : ℕ} → (Fin n → ℕ) → ℕ × ℕ
  | 0, _ => (0, 1)
  | _ + 1, w =>
    let tail := widthPrefix (fun i => w i.succ)
    (w 0 + tail.1, 3 + tail.2)

theorem widthPrefix_spec {n : ℕ} (w : Fin n → ℕ) :
    widthPrefix w = (∑ i, w i, 3 * n + 1) := by
  induction n with
  | zero => simp [widthPrefix]
  | succ n ih =>
    simp only [widthPrefix, ih, Fin.sum_univ_succ, Nat.mul_succ, Prod.mk.injEq, true_and]
    omega

/-- Count the code-table comparisons until the first match. -/
def tableLookup {S : Type*} (p : S → Bool) : List S → Option S × ℕ
  | [] => (none, 1)
  | s :: ss =>
    if p s then (some s, 2) else
      let rest := tableLookup p ss
      (rest.1, 2 + rest.2)

theorem tableLookup_spec {S : Type*} (p : S → Bool) (ss : List S) :
    (tableLookup p ss).1 = ss.find? p ∧ (tableLookup p ss).2 ≤ 2 * ss.length + 1 := by
  induction ss with
  | nil => simp [tableLookup]
  | cons s ss ih =>
    cases hs : p s <;>
      simp only [tableLookup, hs, Bool.false_eq_true, ↓reduceIte, List.find?_cons,
        List.length_cons, ih.1, true_and, Nat.mul_succ]
    all_goals omega

/-- Build a random-access array once. Count the indexed writes and the
iterations of the construction loop, besides each cell's own operations. -/
def arrayRun {A : Type*} {n : ℕ} (f : Fin n → A × ℕ) : (Fin n → A) × ℕ :=
  let a := Vector.ofFn f
  (fun i => a[i.val].1, (∑ i : Fin n, a[i.val].2) + 2*n+1)

theorem arrayRun_spec {A : Type*} {n : ℕ} (f : Fin n → A × ℕ) :
    arrayRun f = (fun i => (f i).1, (∑ i, (f i).2) + 2*n+1) := by simp [arrayRun]

/-- Scan both ends of the fixed edge list. Each incident port supplies its
input to the given field operation. Charge the loop, the endpoint tests, and
writing the results to the party's local table. -/
def portRun {I : Type*} [Fintype I] (src dst : I → J) {A B : I → Type*} (j : J)
    (f : ∀ e, A e → B e × ℕ)
    (x : ((e : I) → j = src e → A e) × ((e : I) → j = dst e → A e)) :
    (((e : I) → j = src e → B e) × ((e : I) → j = dst e → B e)) × ℕ :=
  ((fun e h => (f e (x.1 e h)).1, fun e h => (f e (x.2 e h)).1),
    ∑ e, ((if h : j = src e then (f e (x.1 e h)).2 else 0) +
          (if h : j = dst e then (f e (x.2 e h)).2 else 0) + 5))

/-- Compute and compare every edge's total width, including edges not
incident to the party. -/
def totalRun (w : S → E → ℕ) (v : E → ℕ) (θ : Fin u → S) : Bool × ℕ :=
  let totals := fun e => widthPrefix (fun i => w (θ i) e)
  (decide (∀ e, v e = (totals e).1), ∑ e, ((totals e).2+3))

end Work

end MotifEntry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LaneReindex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relabeling the binary lanes of a wire network

The compression steps split the current lane into fresh port or packing
coordinates and the remaining lane. An additive equivalence on lanes
transports every base displacement, and its inverse recovers each original
width. This gives a network isomorphism and preserves the wire energy.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open NetworkKernel Refresh

variable {V A B : Type} {d : ℕ} [AddCommGroup A] [AddCommGroup B]

/-- A wire keeps the width at its original outgoing slot and lane. -/
def relaneWidths (e : A ≃+ B) (w : (V × Fin d) × A → ℕ) (p : (V × Fin d) × B) : ℕ :=
  w (p.1,e.symm p.2)

variable [Fintype V] [Fintype A] [Fintype B]

/-- The lane coordinate change preserves the number of positions. -/
theorem relane_card_sites (e : A ≃+ B) : Fintype.card (V × B) = Fintype.card (V × A) :=
  Fintype.card_congr ((Equiv.refl V).prodCongr e.symm.toEquiv)

/-- Every sum over wire widths is preserved, in particular the sum of
squared widths divided by the common arc mass. -/
theorem relane_sum_widths (e : A ≃+ B) (w : (V × Fin d) × A → ℕ)
    {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    (∑ p, f (relaneWidths e w p)) = ∑ p, f (w p) :=
  ((Equiv.refl (V × Fin d)).prodCongr e.symm.toEquiv).sum_comp (fun p => f (w p))

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshOldWidths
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

namespace Compression

def digits : List (ZMod 2) → ℕ
  | [] => 0
  | b :: bs => b.val * 2 ^ bs.length + digits bs

theorem digits_append (u v : List (ZMod 2)) :
    digits (u ++ v) = digits u * 2 ^ v.length + digits v := by
  induction u with
  | nil => simp [digits]
  | cons b u ih => simp only [List.cons_append, digits, List.length_append, pow_add, ih] <;> ring

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Energy of the surviving wires in a shrinking step

Section 7.2 of *VP and VNP differ over every field* applies the six-party
identity separately at each motif, then chooses one layout for the entire
list of terms. The chosen layout retains at most half the total supply
energy. Subdivision into the graph's integral slots incurs the multiplicative
mass loss and a rounding error of at most one quarter per slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.ShrinkEnergy

variable {M T : Type*} [Fintype M] [Fintype T]

/-- A common quadratic error coefficient for all position counts, widths and
term lists at the fixed old and new degrees. `Q` is the number of AB pieces. -/
noncomputable def roundingConstant (d d' Q : ℕ) (H C α : ℝ) (m : T → ℕ) : ℝ :=
  ((H * (Q : ℝ) * (3 / 4) + max C 0) * (d : ℝ) ^ 2) / (2 * α) +
    ((d : ℝ) * d' * ∑ e, (m e : ℝ)) / 4

theorem errors_quadratic (d d' Q : ℕ) (H C α : ℝ) (m : T → ℕ)
    (n sites bundles motifs : ℕ) (hsites : sites ≤ n) (hbundles : bundles ≤ n * d)
    (hmotifs : motifs ≤ n * d) (hH : 0 ≤ H) (hα : 0 < α) :
    let p := (1 : ℝ) / ((n : ℝ) * d)
    let p' := (1 : ℝ) / ((sites : ℝ) * d')
    (H * (bundles * (Q : ℝ) / (4 * (p / 3))) + motifs * C / p) / (2 * α) +
      motifs * (∑ e, (m e : ℝ)) / (4 * p') ≤ roundingConstant d d' Q H C α m * n ^ 2 := by
  intro p p'
  have hB : (bundles : ℝ) ≤ (n : ℝ) * d := by exact_mod_cast hbundles
  have hM : (motifs : ℝ) ≤ (n : ℝ) * d := by exact_mod_cast hmotifs
  have hS : (sites : ℝ) ≤ n := by exact_mod_cast hsites
  have hm0 : 0 ≤ ∑ e, (m e : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hb : (bundles : ℝ) * Q / (4 * (p / 3)) ≤ ((n : ℝ) * d) * Q * ((n : ℝ) * d) * (3 / 4) := by
    calc
      _ = (bundles : ℝ) * Q * ((n : ℝ) * d) * (3 / 4) := by
        simp only [p, div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
        ring
      _ ≤ _ := by gcongr
  have hc : (motifs : ℝ) * C / p ≤ ((n : ℝ) * d) * max C 0 * ((n : ℝ) * d) := by
    rw [show (motifs : ℝ) * C / p = (motifs : ℝ) * C * ((n : ℝ) * d) by
      dsimp only [p]; rw [div_div_eq_mul_div, div_one]]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (le_max_left C 0) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hM (le_max_right C 0))
  have hslots : (motifs : ℝ) * (∑ e, (m e : ℝ)) / (4 * p') ≤
      (((n : ℝ) * d) * (∑ e, (m e : ℝ)) * ((n : ℝ) * d')) / 4 := by
    rw [show (4 : ℝ) * p' = 4 / ((sites : ℝ) * d') by dsimp [p']; ring, div_div_eq_mul_div]
    gcongr
  refine (add_le_add (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hb hH) hc)
    (by positivity)) hslots).trans_eq ?_
  unfold roundingConstant
  ring

end Compression.ShrinkEnergy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrink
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

/-- Concatenate a most-significant field and a low binary field. -/
def join (g x y : ℕ) := x * 2 ^ g + y

/-- The four natural-number fields obtained by decoding an old site for the shrinking placement
scan. -/
structure Fields where
  /-- The index of the old base vertex whose greedy color and offset are consulted. -/
  base : ℕ
  /-- The old site's color mask, tested at its base vertex's assigned color to determine
  thickness. -/
  mask : ℕ
  /-- The old site's slot label, used to look up the mate and displacement at its base port. -/
  slot : ℕ
  /-- The combined tag and residual-lane bits, kept together when applying the greedy offset
  and the arc displacement. -/
  low : ℕ

/-- The concatenated tag and residual lane occupy the least significant bits. -/
def decode (a c lowBits i : ℕ) : Fields :=
  let v := i / 2^lowBits
  let b := v / 2^a
  ⟨b / 2^c, b % 2^c, v % 2^a, i % 2^lowBits⟩

/-- The packed site, bundle endpoints, assigned port, thickness, and layout-dependent owner
calculated for one old position. -/
structure Row (α : Type) where
  /-- The packed index obtained by retaining the old position's base, tag, and residual lane. -/
  packed : α
  /-- The bundle's source site A, obtained by applying the base vertex's greedy offset to the
  low lane bits. -/
  source : α
  /-- The bundle's target site B, obtained from the base mate and the displaced source lane. -/
  target : α
  /-- The bundle's outgoing port, combining its source-site index with the old slot label. -/
  assigned : α
  /-- Whether the bit at the old base vertex's greedy color is set in this position's mask. -/
  thick : Bool
  /-- The packed owner of the old position, using the packed site for a thick position and the
  chosen bundle endpoint for a thin one. -/
  owner : α
  deriving DecidableEq

/-- Four source columns and a layout bit determine the records for this position. -/
def row (a c j g : ℕ) (layout : Bool) (color offset mate displacement : ℕ → ℕ)
    (i : ℕ) : Row ℕ :=
  let f := decode a c (j+g) i
  let e := f.base * 2^a + f.slot
  let thick := f.mask.testBit (c-1-color f.base)
  let laneA := f.low ^^^ (offset f.base * 2^g)
  let A := join (j+g) f.base laneA
  let B := join (j+g) (mate e / 2^a) (laneA ^^^ (displacement e % 2^(j+g)))
  let packed := join (j+g) f.base f.low
  ⟨packed,A,B,A*2^a + f.slot,thick,if thick then packed else if layout then B else A⟩

variable {V : Type} {n a g : ℕ}
/-- The number of greedy colors for the old graph, twice its degree plus one. -/
abbrev colors (a : ℕ) := 2 * 2^a + 1

end CompressorRecords.Shrink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleKeys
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

/-- The two bundle arrays are adjacent. A CD wire belongs to its thin endpoint,
with the source used when both endpoints are thin. -/
def numericBucket (numBundles degree srcOwner srcAssigned dstAssigned slot : ℕ)
    (srcThick dstThick : Bool) : ℕ :=
  if srcThick && dstThick then srcOwner*degree+slot
  else numBundles + (if srcThick then dstAssigned else srcAssigned)

/-- The thick-wire key uses the two suppressed source fields. The motif key
includes the normalized source base, tag and physical outgoing slot. -/
def numericKey (degree tagCount colorCount base tag slot mask label : ℕ) (both : Bool) : ℕ :=
  let thick := mask*degree+label
  if both then thick else (((base*tagCount+tag)*degree+slot)*colorCount+mask)*degree+label

variable {V : Type} {n a g : ℕ}
variable (order : V ≃ Fin n)

/-- Look up the independently stored source and destination placement records. -/
def bucketFromRows (num degree port : ℕ) (src dst : Shrink.Row ℕ) : ℕ :=
  numericBucket num degree src.owner src.assigned dst.assigned port src.thick dst.thick

end CompressorRecords.BundleKeys

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkRAM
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

open BurstRAM

variable {w : ℕ}

/-- The four entries of a shrinking placement row, parameterized by the type used to represent
their values. -/
structure Outputs (α : Type) where
  /-- Packed site to which the chosen layout assigns the old position. -/
  owner : α
  /-- Thickness flag obtained from the old position's color mask at the base vertex's greedy
  color. -/
  thick : α
  /-- Outgoing port index of the assigned bundle, encoding its source site and slot. -/
  assigned : α
  /-- Packed target site of the assigned bundle. -/
  target : α

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleRAM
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

open BurstRAM

variable {w : ℕ}

/-- The mixed-radix source fields recovered from an old outgoing-port number to compute its
bundle and sorting key. -/
structure Digits (α : Type) where
  /-- The original base-site index remaining after the lane fields have been divided out. -/
  base : α
  /-- The source tag digit extracted after discarding the residual lane coordinate. -/
  tag : α
  /-- The outgoing port's slot within the old site. -/
  slot : α
  /-- The source mask digit used in both the thick-wire and CD sort keys. -/
  mask : α
  /-- The source slot-label digit, the least significant field of the within-bundle sorting
  key. -/
  label : α

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkScan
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

open BurstRAM

variable {w : ℕ}

/-- Numerical order of output columns, in the order in which they are written. -/
def Outputs.field {α : Type} (out : Outputs α) (t : Fin 4) : α :=
  ![out.owner, out.thick, out.assigned, out.target] t

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsRowRecipe
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing a compressor worker row from a live level header

A recipe is a finite straight-line word program. It may read a public word,
the current level pointer carried in persistent state, or external memory
through any computed address. Its assignments finish before it writes the
destination row, so its values describe the input memory even when a row
overlaps cells used to compute it. Two additional registers hold the output
cursor and the constant one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RowRecipe

open BurstRAM
open scoped Fin.CommRing

variable {r k g w : ℕ}

theorem update_left {a b : ℕ} {α : Type*} (l : Fin a → α) (h : Fin b → α)
    (i : Fin a) (v : α) :
    Function.update (Fin.append l h) (i.castAdd b) v = Fin.append (Function.update l i v) h := by
  funext t
  cases t using Fin.addCases with
  | left j => by_cases e : j = i <;> simp [Function.update, e]
  | right j =>
    have e : j.natAdd a ≠ i.castAdd b := fun eqn ↦ by have := congrArg Fin.val eqn; simp at this; omega
    simp [Function.update_of_ne e]

theorem update_right {a b : ℕ} {α : Type*} (l : Fin a → α) (h : Fin b → α)
    (i : Fin b) (v : α) :
    Function.update (Fin.append l h) (i.natAdd a) v = Fin.append l (Function.update h i v) := by
  funext t
  cases t using Fin.addCases with
  | left j =>
    have e : j.castAdd b ≠ i.natAdd a := fun eqn ↦ by have := congrArg Fin.val eqn; simp at this; omega
    simp [Function.update_of_ne e]
  | right j => by_cases e : j = i <;> simp [Function.update, e]

end CompressorRecords.RowRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ConfigurationClosure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closure of finite wire configurations under coordinatewise limits

Any assignment of the finite label set to ambient parties factors through a
surjection onto a numbered set of used parties. Their numbering may vary, but
there are only finitely many possible numbers and maps. Separating the used
parties from their complement allows the spectrum to be normalized on them.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open Filter Set
open scoped Topology

abbrev PartyPattern (ι : Type*) [Fintype ι] :=
  (n : Fin (Fintype.card ι + 1)) × {f : ι → Fin n.val // Function.Surjective f}

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MidpointUnion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distances in the union of midpoint extensions

The finite stages in Corollary 2.5 preserve distances between parties
that have already appeared. The distance of two points in the union can
therefore be read at their first common stage. A single later stage suffices
to realize the entire distance matrix of a finite tuple.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {X : Type*}

/-- Read a distance at the first stage containing both arguments. -/
def unionDist (birth : X → ℕ) (d : ℕ → X → X → ℝ) (x y : X) : ℝ :=
  d (max (birth x) (birth y)) x y

/-- Each stage containing both points gives the distance in the union. -/
theorem unionDist_eq_stage {birth : X → ℕ} {d : ℕ → X → X → ℝ}
    (stable : ∀ n x y, birth x ≤ n → birth y ≤ n → d (n + 1) x y = d n x y)
    {n : ℕ} {x y : X} (hx : birth x ≤ n) (hy : birth y ≤ n) :
    unionDist birth d x y = d n x y := by
  have hn := max_le hx hy
  clear hx hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => rfl
  | succ m ih =>
    exact ih.trans (stable _ x y (by omega) (by omega)).symm

/-- The stage distances give a pseudometric on the union. The triangle
inequality can be checked in any stage containing the three points. -/
@[instance_reducible] noncomputable def unionPseudoMetric (birth : X → ℕ) (d : ℕ → X → X → ℝ)
    (stable : ∀ n x y, birth x ≤ n → birth y ≤ n → d (n + 1) x y = d n x y)
    (self : ∀ n x, d n x x = 0) (comm : ∀ n x y, d n x y = d n y x)
    (triangle : ∀ n x y z, d n x z ≤ d n x y + d n y z) : PseudoMetricSpace X where
  dist := unionDist birth d
  dist_self x := self _ x
  dist_comm x y := by
    simp only [unionDist, max_comm (birth y) (birth x)]
    exact comm _ _ _
  dist_triangle x y z := by
    let n := max (birth x) (max (birth y) (birth z))
    have hx : birth x ≤ n := le_max_left _ _
    have hy : birth y ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have hz : birth z ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    rw [unionDist_eq_stage stable hx hz, unionDist_eq_stage stable hx hy, unionDist_eq_stage stable hy hz]
    exact triangle n x y z

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MatrixWire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrix restrictions of a wire

A wire carries the summation index of a matrix factorization between its two
endpoints. Taking the rows or the columns as the factorization index bounds
the wire dimension by either local dimension in the split-star construction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

variable {k J I K Z : Type*} [Fintype I] [Fintype K] [Fintype Z]

def wireEndpoints (a b : J) (Z : Type*) :
    (Z × Z) ≃ ((j : J) → (j = a → Z) × (j = b → Z)) where
  toFun p _ := (fun _ ↦ p.1, fun _ ↦ p.2)
  invFun x := ((x a).1 rfl, (x b).2 rfl)
  left_inv _ := rfl
  right_inv x := by
    funext j
    apply Prod.ext <;> funext h <;> subst j <;> rfl

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_GeneratorProducts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Products of old and added generators in the exact extension proof

The monomials in Theorem 2.4 have arbitrarily many embedded old factors
and either one star generator or two split wires. Multiplicativity folds
all the old factors into one embedded product. The common-exponent
monomial retains both required wires with equal multiplicities.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {A B ι E : Type*} [CommMonoid A] [CommMonoid B]

/-- Separate the finite product into its old factors and its added factors.
The two groups can have different, individually prescribed exponents. -/
theorem fold_generatorProduct (φ : A →* B) (old : ι → A) (extra : E → B)
    (s : Finset (ι ⊕ E)) (p : ι ⊕ E → ℕ) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) extra i) ^ p i =
      φ (∏ j ∈ s.toLeft, old j ^ p (.inl j)) * ∏ j ∈ s.toRight, extra j ^ p (.inr j) := by
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [Sum.elim_inl, Function.comp_apply, Sum.elim_inr, map_prod, map_pow]

/-- A monomial of finite support contains every extra generator to its
prescribed power. Exponents outside its support contribute units. -/
theorem fold_generatorMonomial [Fintype E] (φ : A →* B) (old : ι → A) (extra : E → B)
    (d : (ι ⊕ E) →₀ ℕ) :
    d.prod (fun i n ↦ (Sum.elim (φ ∘ old) extra i) ^ n) =
      φ (∏ j ∈ d.support.toLeft, old j ^ d (.inl j)) * ∏ j, extra j ^ d (.inr j) := by
  classical
  rw [Finsupp.prod, fold_generatorProduct]
  congr 1
  apply Finset.prod_subset (Finset.subset_univ _)
  intro j _ hj
  have h : d (.inr j) = 0 := Finsupp.notMem_support_iff.mp (fun h ↦ hj (Finset.mem_toRight.mpr h))
  simp [h]

/-- If all extra generators are required, each appears exactly `e` times
in the reference monomial. -/
theorem fold_generatorBalanced [Fintype E] (φ : A →* B) (old : ι → A) (extra : E → B)
    (s : Finset (ι ⊕ E)) (e : ℕ) (hs : ∀ j, Sum.inr j ∈ s) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) extra i) ^ e =
      φ (∏ j ∈ s.toLeft, old j ^ e) * ∏ j, extra j ^ e := by
  have hall : s.toRight = Finset.univ :=
    Finset.eq_univ_of_forall (fun j ↦ Finset.mem_toRight.mpr (hs j))
  simpa only [hall] using fold_generatorProduct φ old extra s (fun _ ↦ e)

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ExtensionAmplification
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite amplification for exact spectral extension

In Theorem 2.4 of *VP and VNP differ over every field*, a uniform multiplicative
discrepancy on a finite list of generators is amplified by doubling or removing
one exponent of a balanced product. Positive integer coefficients make the
resulting variants dominate the balanced product at every competing spectral
point, while their total target value is less than half its scaled target.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- Either double or remove one exponent of the balanced product. -/
def amplificationExponent {ι : Type*} [DecidableEq ι] (e : ℕ) (j : ι × Bool) (i : ι) : ℕ :=
  if i = j.1 then (if j.2 then 2 * e else 0) else e

noncomputable def variantFactor {ι : Type*} (e : ℕ) (j : ι × Bool) (f : ι → ℝ) : ℝ :=
  if j.2 then f j.1 ^ e else (f j.1 ^ e)⁻¹

theorem variantFactor_pos {ι : Type*} (e : ℕ) (j : ι × Bool)
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) : 0 < variantFactor e j f := by
  dsimp [variantFactor]
  split
  · exact pow_pos (hf _) _
  · exact inv_pos.mpr (pow_pos (hf _) _)

theorem variantProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ℕ) (j : ι × Bool)
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    (∏ i, f i ^ amplificationExponent e j i) = (∏ i, f i ^ e) * variantFactor e j f := by
  calc
    _ = ∏ i, f i ^ e * (if i = j.1 then variantFactor e j f else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = j.1
      · subst i
        cases hj : j.2 <;> simp [amplificationExponent, variantFactor, hj, two_mul, pow_add,
          (hf j.1).ne']
      · simp [amplificationExponent, hi]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp

theorem variantFactor_gap {ι : Type*} (f v : ι → ℝ)
    (hf : ∀ i, 0 < f i)
    (δ : ℝ) (hδ : 0 < δ) (e : ℕ) (B : ℝ) (he : B < (1 + δ) ^ e)
    (i : ι) (hi : 1 + δ ≤ v i / f i ∨ 1 + δ ≤ f i / v i) :
    ∃ j : ι × Bool, B * variantFactor e j f < variantFactor e j v := by
  rcases hi with hi | hi
  · refine ⟨(i, true), ?_⟩
    have h := he.trans_le (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + δ) hi e)
    rw [div_pow] at h
    exact (lt_div_iff₀ (pow_pos (hf i) e)).mp h
  · refine ⟨(i, false), ?_⟩
    have h := he.trans_le (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + δ) hi e)
    rw [div_pow] at h
    change B * (f i ^ e)⁻¹ < (v i ^ e)⁻¹
    rw [← div_eq_mul_inv, div_lt_iff₀ (pow_pos (hf i) e), inv_mul_eq_div]
    exact h

/-- Integer amplification multiplicities with a common scale for finitely many positive weights. -/
theorem amplificationWeights {J : Type*} [Fintype J] (a : J → ℝ) (ha : ∀ j, 0 < a j)
    (t : ℝ) (ht : 0 < t) :
    ∃ L : ℕ, ∃ c : J → ℕ, 0 < L ∧ (∀ j, 0 < c j) ∧
      ∀ j, (L : ℝ) * t < (c j : ℝ) * a j ∧ (c j : ℝ) * a j < (L : ℝ) * (2 * t) := by
  classical
  obtain ⟨L, hL⟩ := exists_nat_gt ((∑ j, a j) / t)
  have hsum : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => (ha j).le
  have hLpos : 0 < (L : ℝ) := (div_nonneg hsum ht.le).trans_lt hL
  have hscale : ∑ j, a j < (L : ℝ) * t := (div_lt_iff₀ ht).mp hL
  refine ⟨L, fun j => ⌊(L : ℝ) * t / a j⌋₊ + 1, by exact_mod_cast hLpos,
    fun j => Nat.succ_pos _, fun j => ?_⟩
  push_cast
  have hj : a j < (L : ℝ) * t :=
    (Finset.single_le_sum (fun k _ => (ha k).le) (Finset.mem_univ j)).trans_lt hscale
  constructor
  · exact (div_lt_iff₀ (ha j)).mp (Nat.lt_floor_add_one _)
  · have hfloor := Nat.floor_le (div_nonneg (mul_nonneg hLpos.le ht.le) (ha j).le)
    have hprod := (le_div_iff₀ (ha j)).mp hfloor
    linarith

/-- A single balanced monomial and positive integer multiples of its variants
separate the target profile from every profile with a uniform multiplicative gap. -/
theorem finiteProfileAmplification {ι H : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (f : ι → ℝ) (v : H → ι → ℝ) (hf : ∀ i, 0 < f i) (hv : ∀ h i, 0 < v h i)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ h, ∃ i, 1 + δ ≤ v h i / f i ∨ 1 + δ ≤ f i / v h i) :
    ∃ e L : ℕ, ∃ c : ι × Bool → ℕ, 0 < e ∧ 0 < L ∧ (∀ j, 0 < c j) ∧
      (∀ h, ∃ j, (L : ℝ) * (∏ i, v h i ^ e) <
        (c j : ℝ) * (∏ i, v h i ^ amplificationExponent e j i)) ∧
      (∑ j, (c j : ℝ) * (∏ i, f i ^ amplificationExponent e j i)) <
        (L : ℝ) * (∏ i, f i ^ e) / 2 := by
  let B : ℝ := 8 * Fintype.card ι
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hs : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hB : 1 ≤ B := by dsimp [B] <;> linarith
  have hBpos : 0 < B := by linarith
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt B (by linarith : 1 < 1 + δ)
  have hep : 0 < e := Nat.pos_of_ne_zero fun h => by
    subst e
    exact (not_lt_of_ge hB) (by simpa using he)
  obtain ⟨L, c, hL, hc, hscale⟩ := amplificationWeights (fun j : ι × Bool => variantFactor e j f)
    (fun j => variantFactor_pos e j f hf) B⁻¹ (inv_pos.mpr hBpos)
  refine ⟨e, L, c, hep, hL, hc, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := hgap h
    obtain ⟨j, hj⟩ := variantFactor_gap f (v h) hf δ hδ e B he i hi
    refine ⟨j, ?_⟩
    have hcj : (0 : ℝ) < c j := by exact_mod_cast hc j
    have hfactor : (L : ℝ) < (c j : ℝ) * variantFactor e j (v h) :=
      calc
        (L : ℝ) = ((L : ℝ) * B⁻¹) * B := by simp [hBpos.ne']
        _ < ((c j : ℝ) * variantFactor e j f) * B := mul_lt_mul_of_pos_right (hscale j).1 hBpos
        _ = (c j : ℝ) * (B * variantFactor e j f) := by ring
        _ < _ := mul_lt_mul_of_pos_left hj hcj
    rw [variantProduct e j (v h) (hv h), mul_left_comm (c j : ℝ)]
    simpa only [mul_comm (L : ℝ)] using
      mul_lt_mul_of_pos_left hfactor (Finset.prod_pos fun i _ => pow_pos (hv h i) e)
  · have hsum : (∑ j, (c j : ℝ) * variantFactor e j f) < (L : ℝ) / 2 := calc
      _ < ∑ _j : ι × Bool, (L : ℝ) * (2 * B⁻¹) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => (hscale j).2
      _ = (L : ℝ) / 2 := by
        simp [Fintype.card_prod, B, nsmul_eq_mul]
        field_simp
        norm_num
    calc
      _ = (∑ j, (c j : ℝ) * variantFactor e j f) * (∏ i, f i ^ e) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [variantProduct e j f hf]
        ring
      _ < ((L : ℝ) / 2) * (∏ i, f i ^ e) :=
        mul_lt_mul_of_pos_right hsum (Finset.prod_pos fun i _ => pow_pos (hf i) e)
      _ = _ := by ring

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralPolynomialBound
attribute [-instance] _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Contraction bounds for polynomials in tensor generators

In Theorem 2.4 of *VP and VNP differ over every field*, a contraction of
each monomial in the generators satisfies its own target bound. Expanding
the direct sums and tensor powers on the right of the comparison gives a
polynomial with natural coefficients. Subadditivity and the bound for
copies extend the monomial estimates to this whole polynomial.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- A subadditive function with a bound on copies respects the target
bound for every natural-coefficient polynomial in the generators, provided
it respects the bound on each coefficient-one monomial. -/
theorem polynomial_target_bound {ι S : Type*} [CommSemiring S]
    (Φ : S → ℝ) (G : ι → S) (target : ι → ℝ)
    (hadd : ∀ x y, Φ (x + y) ≤ Φ x + Φ y)
    (hcopies : ∀ (n : ℕ) (x : S), Φ ((n : S) * x) ≤ (n : ℝ) * Φ x)
    (hmonomial : ∀ d : ι →₀ ℕ,
      Φ (d.prod fun i k => G i ^ k) ≤ d.prod fun i k => target i ^ k)
    (p : MvPolynomial ι ℕ) :
    Φ (MvPolynomial.aeval G p) ≤ MvPolynomial.aeval target p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d n =>
    simp only [MvPolynomial.aeval_monomial]
    exact (hcopies n _).trans (mul_le_mul_of_nonneg_left (hmonomial d) n.cast_nonneg)
  | add p q hp hq =>
    simp only [map_add]
    exact (hadd _ _).trans (add_le_add hp hq)

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StarGrowth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Growth of contractions of a powered star

Section 2.3 of *VP and VNP differ over every field* computes the exponential
rate of the supremum of the values of contractions at a new party. A tensor
with local widths indexed by `h` fits into `u*m` copies of the width profile
exactly `u*m/h` times, using natural-number division.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Topology

/-- Any fixed multiplicative loss disappears after taking the `m`-th root. It is
sufficient for the power estimate to hold on an unbounded set of integers. -/
theorem limit_le_of_half_power_bound {C : ℕ → ℝ} {L B K f : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hK : 0 < K)
    (hC : ∀ᶠ m in atTop, 0 ≤ C m)
    (hlim : Tendsto (fun m : ℕ ↦ C m ^ (m : ℝ)⁻¹) atTop (𝓝 f))
    (hbound : ∃ᶠ m in atTop, L ^ m * (C m / 2) ≤ K * B ^ m) : L * f ≤ B := by
  have hrec : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2K : 0 < 2 * K := by positivity
  have hscale : Tendsto (fun m : ℕ ↦ (2 * K) ^ (m : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using tendsto_const_nhds.rpow hrec (Or.inl h2K.ne')
  have hright : Tendsto (fun m : ℕ ↦ (2 * K) ^ (m : ℝ)⁻¹ * B) atTop (𝓝 B) := by
    simpa only [one_mul] using hscale.mul_const B
  apply le_of_tendsto_of_tendsto_of_frequently (hlim.const_mul L) hright
  apply (hbound.and_eventually (hC.and (eventually_gt_atTop (0 : ℕ)))).mono
  rintro m ⟨hm, hCm, hpos⟩
  have hprod : L ^ m * C m ≤ (2 * K) * B ^ m := by linarith
  have hroot := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hL m) hCm) hprod
    (inv_nonneg.mpr (Nat.cast_nonneg m : 0 ≤ (m : ℝ)))
  simpa only [Real.mul_rpow (pow_nonneg hL m) hCm,
    Real.mul_rpow h2K.le (pow_nonneg hB m), Real.pow_rpow_inv_natCast hL hpos.ne',
    Real.pow_rpow_inv_natCast hB hpos.ne'] using hroot

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralMatching
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matching the prescribed generator values in an exact extension

Section 2.3 uses a compactness argument to test a finite list of generators.
If every spectral point misses a target, one polynomial supply dominates the
balanced monomial at every spectral point. Its contraction bound contradicts
the exponential growth of contractions of that monomial.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Topology

variable {S ι : Type*} [CommSemiring S] [Preorder S]

/-- A comparison between all powers bounds their contracted growth. The supply
is evaluated as a polynomial in the chosen generators, so its monomial bounds
apply even to covectors acting jointly on all factors. -/
theorem contraction_budget_of_power_comparison
    (G : ι → S) (target : ι → ℝ) (Φ : S → ℝ)
    (hmono : Monotone Φ) (hnonneg : ∀ x, 0 ≤ Φ x)
    (hcopies : ∀ (n : ℕ) x, Φ ((n : S) * x) = (n : ℝ) * Φ x)
    (hpoly : ∀ P : MvPolynomial ι ℕ,
      Φ (P.eval₂ (Nat.castRingHom S) G) ≤ P.eval₂ (Nat.castRingHom ℝ) target)
    (M : S) (f : ℝ) (L K : ℕ) (hK : 0 < K) (P : MvPolynomial ι ℕ)
    (hlim : Tendsto (fun m : ℕ => (Φ (M ^ m)) ^ (m : ℝ)⁻¹) atTop (𝓝 f))
    (hcompare : ∀ m : ℕ, ((L : S) * M) ^ m ≤ (K : S) * (P.eval₂ (Nat.castRingHom S) G) ^ m) :
    (L : ℝ) * f ≤ P.eval₂ (Nat.castRingHom ℝ) target := by
  have hbudget : 0 ≤ P.eval₂ (Nat.castRingHom ℝ) target :=
    (hnonneg _).trans (hpoly P)
  apply limit_le_of_half_power_bound (Nat.cast_nonneg L) hbudget
    (Nat.cast_pos.mpr hK) (Filter.Eventually.of_forall fun m => hnonneg (M ^ m)) hlim
  apply Filter.Frequently.of_forall
  intro m
  have hp : Φ (P.eval₂ (Nat.castRingHom S) G ^ m) ≤ P.eval₂ (Nat.castRingHom ℝ) target ^ m := by
    simpa only [MvPolynomial.eval₂_pow] using hpoly (P ^ m)
  have h := hmono (hcompare m)
  rw [mul_pow, ← Nat.cast_pow, hcopies, hcopies, Nat.cast_pow] at h
  calc
    (L : ℝ) ^ m * (Φ (M ^ m) / 2) ≤ (L : ℝ) ^ m * Φ (M ^ m) :=
      mul_le_mul_of_nonneg_left (by linarith [hnonneg (M ^ m)]) (by positivity)
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg K))

noncomputable def variantSupply {ι : Type*} (s : Finset ι) [DecidableEq s] (e : ℕ) (c : s × Bool → ℕ) :
    MvPolynomial ι ℕ :=
  ∑ j, (c j : MvPolynomial ι ℕ) * ∏ i : s, MvPolynomial.X (i : ι) ^ amplificationExponent e j i

theorem eval_variantSupply {ι R : Type*} [CommSemiring R] (g : ι → R)
    (s : Finset ι) [DecidableEq s] (e : ℕ) (c : s × Bool → ℕ) :
    (variantSupply s e c).eval₂ (Nat.castRingHom R) g =
      ∑ j, (c j : R) * ∏ i : s, g i ^ amplificationExponent e j i := by
  simp [variantSupply]

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SplitWireExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prescribing both distances to a new party

For the two new generators of Theorem 2.4(1), the contraction supremum of
any monomial is at most its prescribed value. Equal exponents on the two
new generators give equality at every power.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor.SpectralPoint

open Filter
open scoped Topology

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

noncomputable def splitWireTarget (l₁ l₂ : ℝ) (i : Bool) : ℝ :=
  (2 : ℝ) ^ (if i then l₂ else l₁)

theorem splitWireTarget_mul (l₁ l₂ : ℝ) (u v : ℕ) :
    splitWireTarget l₁ l₂ false ^ u * splitWireTarget l₁ l₂ true ^ v =
      (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  simp only [splitWireTarget, Bool.false_eq_true, ↓reduceIte]
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_add (by norm_num)]
  congr 1
  ring

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralMidpointTower
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The countable union of finite spectral midpoint extensions

For Corollary 2.5, retain the original parties and index the new parties by
their creation times. A pair is scheduled at arbitrarily late stages, so a
stage at which both parties already exist adds their midpoint. Old distances
are preserved at every subsequent stage. Every finite list therefore has
its full distance matrix in one finite spectrum.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u

def TowerStage (J : Type) : ℕ → Type
  | 0 => J
  | n + 1 => Option (TowerStage J n)

@[instance_reducible] def stageFintype {J : Type} [Fintype J] : (n : ℕ) → Fintype (TowerStage J n)
  | 0 => inferInstanceAs (Fintype J)
  | n + 1 => @instFintypeOption _ (stageFintype n)

theorem stageNontrivial {J : Type} [Nontrivial J] : (n : ℕ) → Nontrivial (TowerStage J n)
  | 0 => inferInstanceAs (Nontrivial J)
  | n + 1 => by
    let : Nontrivial (TowerStage J n) := stageNontrivial n
    exact inferInstanceAs (Nontrivial (Option (TowerStage J n)))

attribute [local instance] stageFintype stageNontrivial

variable {J : Type}

/-- A party named by its creation time first exists at the next stage. -/
def birth : J ⊕ ℕ → ℕ
  | .inl _ => 0
  | .inr m => m + 1

open scoped Classical in
noncomputable def representative [Inhabited J] : (n : ℕ) → J ⊕ ℕ → TowerStage J n
  | 0, x => x.elim (fun j : J ↦ j) (fun _ ↦ (default : J))
  | n + 1, x => if x = Sum.inr n then none else some (representative n x)

/-- The left unpairing coordinate encodes the pair and the right coordinate
can be chosen arbitrarily large. -/
def scheduled [Encodable J] [Inhabited J] (n : ℕ) : (J ⊕ ℕ) × (J ⊕ ℕ) :=
  (Encodable.decode (α := (J ⊕ ℕ) × (J ⊕ ℕ)) n.unpair.1).getD (.inl default, .inl default)

end WireTensor


end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ExteriorLevelRates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adjacent exterior dimensions

Appendix A, equation (A.2), of *VP and VNP differ over every field* chooses
three adjacent exterior powers of a `Q`-dimensional space. Rounding the real
level `(Q + 1) / (1 + x)` approximates the target adjacent-dimension ratios
`x` and `1 / x` within a factor of four, including the extreme levels.
-/

namespace OAI
namespace Computability
namespace VPVNP

open Filter
open scoped Topology

namespace ExteriorLevelRates

/-- The rounded level, capped to leave room for one more generator. -/
noncomputable def level (Q : ℕ) (x : ℝ) : ℕ :=
  min ⌊((Q : ℝ) + 1) / (1 + x)⌋₊ (Q - 1)

/-- The exterior level at tensor power `n` for a marked index of dimension `q`. -/
noncomputable def powerLevel (q : ℕ) (s : ℝ) (n : ℕ) : ℕ :=
  level (q ^ n) ((q : ℝ) ^ (s * n))

end ExteriorLevelRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral wire geometry and compression estimates

In Theorem 4.2 of *VP and VNP differ over every field*, the unit cube's basis
vertices have total distance `√(j * (j - 1))` to their centroid, for a group
of size `j`. Equation (4.5) uses two such groups and charges the wire between
their centroids in proportion to its length `√(1/s + 1/t)`. Lemma 6.2 uses
the squared-distance CAT(0) inequality to reduce the weighted energy of the
six-party wire motif. Appendix A.3 obtains its endpoint-coupling bound by
splitting a two-row cost table and shrinking the range of its column gaps.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

/-- A table on the endpoint choices of two intervals. `false` denotes the first endpoint. -/
abbrev EndpointTable := Bool → Bool → ℝ

/-- The difference between the two rows in column `j`. -/
def columnGap (M : EndpointTable) (j : Bool) : ℝ := M false j - M true j

/-- With two columns the midpoint between the maximum and minimum gap is their average. -/
noncomputable def gapMidpoint (M : EndpointTable) : ℝ := (columnGap M false + columnGap M true) / 2

/-- The `true` branch is the positive split and lowers entries of row zero. The negative
split lowers entries of row one. -/
noncomputable def splitTable (M : EndpointTable) : Bool → EndpointTable
  | true, false, j => min (M false j) (M true j + gapMidpoint M)
  | true, true, j => M true j
  | false, false, j => M false j
  | false, true, j => min (M true j) (M false j - gapMidpoint M)

/-- Follow the specified sequence of positive and negative splits from the root table. -/
noncomputable def leafTable (M : EndpointTable) : List Bool → EndpointTable
  | [] => M
  | branch :: rest => leafTable (splitTable M branch) rest

/-- A joint distribution with endpoint marginals `(1-u,u)` and `(1-v,v)`. -/
structure EndpointCoupling (u v : ℝ) where
  /-- Joint mass at each pair of endpoints, with row and column sums prescribed by the two
  interpolation parameters. -/
  mass : EndpointTable
  nonneg : ∀ i j, 0 ≤ mass i j
  row₀ : mass false false + mass false true = 1 - u
  row₁ : mass true false + mass true true = u
  col₀ : mass false false + mass true false = 1 - v
  col₁ : mass false true + mass true true = v

/-- Independent choices of the two endpoints. -/
noncomputable def independentCoupling {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    EndpointCoupling u v where
  mass i j := (if i then u else 1 - u) * (if j then v else 1 - v)
  nonneg i j := by
    cases i <;> cases j <;> simp <;> exact mul_nonneg (by linarith) (by linarith)
  row₀ := by simp <;> ring
  row₁ := by simp <;> ring
  col₀ := by simp <;> ring
  col₁ := by simp <;> ring

/-- Expected value of the four entries under the coupling. -/
noncomputable def EndpointCoupling.cost {u v : ℝ} (π : EndpointCoupling u v) (M : EndpointTable) : ℝ :=
  π.mass false false * M false false + π.mass false true * M false true +
  π.mass true false * M true false + π.mass true true * M true true

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CouplingAmplification
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amplification of the endpoint-coupling estimate

Appendix A.3 of *VP and VNP differ over every field* bounds a wire value by a
binary tree of exterior decompositions. The finite exterior level estimate
controls each child's table with no asymptotic error. After summing the leaves,
the wire dimension tends to infinity at fixed depth, and then the depth tends
to infinity.
-/

namespace OAI
namespace Computability
namespace VPVNP

open Filter
open scoped Topology

namespace SpectralGeometry

/-- Exterior level used for a split with wire length `t` and current endpoint exponents `N`. -/
noncomputable def couplingLevel (q : ℕ) (t : ℝ) (N : EndpointTable) : ℕ :=
  ExteriorLevelRates.level q ((q : ℝ) ^ (gapMidpoint N / t))

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ExteriorLevels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite exterior levels for wire relocation

The two summands in Appendix A.2 factor through the neighboring exterior
levels. The restricted creation and contraction matrices retain the integral
anticommutation identity in their ordered subset bases.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.ExteriorLevels

/-- The coordinate indices for the degree-`b` exterior power on `Q` generators. -/
def Level (Q b : ℕ) := {s : Finset (Fin Q) // s.card = b}

instance instDecidableEqLevel (Q b : ℕ) : DecidableEq (Level Q b) :=
  inferInstanceAs (DecidableEq {s : Finset (Fin Q) // s.card = b})

instance instFintypeLevel (Q b : ℕ) : Fintype (Level Q b) :=
  inferInstanceAs (Fintype {s : Finset (Fin Q) // s.card = b})

@[simp] theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  calc
    Fintype.card (Level Q b) = Fintype.card {s : Finset (Fin Q) // s.card = b} :=
      Fintype.card_congr (Equiv.refl _)
    _ = Q.choose b := by
      simpa only [Fintype.card_fin] using Fintype.card_finset_len (α := Fin Q) b

/-- Realize bounded generator indices as natural-number indices. -/
def indexSet {Q b : ℕ} (s : Level Q b) : Finset ℕ := s.val.map Fin.valEmbedding

@[simp] theorem card_indexSet {Q b : ℕ} (s : Level Q b) : (indexSet s).card = b :=
  (Finset.card_map _).trans s.property

@[simp] theorem mem_indexSet {Q b : ℕ} (s : Level Q b) (i : Fin Q) :
    i.val ∈ indexSet s ↔ i ∈ s.val :=
  Finset.mem_map' _

end WireTensor.ExteriorLevels

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MarkedTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local operations on marked tensor indices

In Appendix A, the same coefficient table can place its marked indices at
different parties. Each party retains its background basis while receiving one
factor for each marked role assigned to it. These local operations describe
the arrays in the two orders of the exterior-algebra splitting identity.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v w r

variable {k : Type u} {J : Type v} {R : Type r}

/-- A table on the background bases and additional marked indices. -/
abbrev MarkedArray (k : Type*) (B : J → Type*) (I : R → Type*) :=
  ((j : J) → B j) → ((r : R) → I r) → k

/-- Move one extra factor into party `a`'s local basis, carrying it there as a function on the
equality witness. -/
def markedEquiv (B : J → Type*) (I : Type*) (a : J) :
    (((j : J) → B j) × I) ≃ ((j : J) → B j × (j = a → I)) where
  toFun xy j := (xy.1 j, fun _ ↦ xy.2)
  invFun x := (fun j ↦ (x j).1, (x a).2 rfl)
  left_inv _ := rfl
  right_inv x := by
    funext j
    refine Prod.ext ?_ ?_
    · rfl
    funext h
    subst j
    rfl

/-- Regroup role-indexed factors by their assigned parties, with one factor for each role
placed at a given party. -/
def placedEquiv (I : R → Type*) (place : R → J) :
    ((r : R) → I r) ≃ ((j : J) → (r : R) → j = place r → I r) where
  toFun x _ r _ := x r
  invFun x r := x (place r) r rfl
  left_inv _ := rfl
  right_inv x := by
    funext j r h
    subst j
    rfl

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MarkedSplitIdentity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting a marked tensor times an identity wire

In Appendix A.2 the new marked index is placed at the intermediate party. The
column of the exterior operator stays at the first endpoint and its row at
the second. These three roles retain their own local factors even when their
parties coincide.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe w

variable {J k : Type*}

/-- The new marked index, the exterior column, and the exterior row. -/
abbrev tripleBasis (I H : Type w) := cutBasis (fun _ : Bool ↦ H) I

/-- Place the new index at `x`, the column at `a`, and the row at `b`. -/
def triplePlace (x a b : J) : Option Bool → J
  | none => x
  | some false => a
  | some true => b

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MarkedSplitBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cost of the two orders of a marked-index operator

Appendix A.2 places the exterior column and row at fixed endpoints, with an
old index and a newly exposed index. The two matrix orders pair these four
roles in opposite ways. Local restriction first realizes the factorization
and then contracts the old index against the background tensor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

variable {k J : Type*} [Field k] [Fintype J]

def operatorSide (reverse : Bool) : Option (Option Bool) → Bool
  | none => !reverse
  | some none => reverse
  | some (some side) => side

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MarkedPowers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor powers of a marked index

In the proof of Lemma A.1, the same tensor power is placed at three different
parties. Regrouping the marked indices of its copies gives a single index of
dimension `q ^ n`, with the same coefficient table at each placement. The
rounded exterior levels then bound both terms of the split by the same geometric
mean to the power `n`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v
variable {k : Type u} {J : Type v}

/-- The product of `n` copies of the coefficient table, with their marked indices
grouped separately from the background coordinates. -/
def markedPowerTable [CommMonoid k] {B : J → Type} {I : Type} (n : ℕ)
    (T : ((j : J) → B j) → I → k) (b : (j : J) → Fin n → B j) (i : Fin n → I) : k :=
  ∏ t, T (fun j ↦ b j t) (i t)


variable [Field k] [Fintype J]

/-- The index set used for the exterior operators on the powered tensor. -/
noncomputable def markedPowerIndex (I : Type) [Fintype I] (n : ℕ) :
    (Fin n → I) ≃ Fin (Fintype.card I ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

open VPVNP.ExteriorLevelRates

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TwoMarkedTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transporting two marked tensor indices

The two marked factors in Appendix A.3 may be placed at coincident parties.
To relocate one of them, keep the other as part of the background basis.
The two regroupings preserve every coefficient.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open scoped Classical

universe u v
variable {k : Type u} {J : Type v} (B : J → Type) [∀ j, Fintype (B j)]
    (I K : Type) [Fintype I] [Fintype K]
    (T : ((j : J) → B j) → I → K → k)

/-- View the second marked leg as part of the background. -/
def holdSecond (b : J) (x : (j : J) → B j × (j = b → K)) (i : I) : k :=
  T (fun j ↦ (x j).1) i ((x b).2 rfl)

/-- View the first marked leg as part of the background. -/
def holdFirst (a : J) (x : (j : J) → B j × (j = a → I)) (j : K) : k :=
  T (fun t ↦ (x t).1) ((x a).2 rfl) j

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TwoMarkedSplit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor nodes in the endpoint-coupling split

Appendix A.3 splits the first marked index while retaining the second.
The exterior column and row become background indices at the fixed endpoints,
so that a child is again a two-marked table with both marks free to move.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open scoped Classical
open ExteriorLevels

universe u v

/-- A coefficient table with two movable indices and a finite background
basis at each party. The background may grow at successive splits. -/
structure TwoMarkedNode (k : Type u) (J : Type v) (I K : Type) where
  /-- Finite background basis at each party, separate from the two movable indices of the node. -/
  Basis : J → Type
  finiteBasis : ∀ j, Fintype (Basis j)
  /-- Tensor coefficients indexed by a background basis assignment and the two independently
  marked indices. -/
  coeff : ((j : J) → Basis j) → I → K → k

attribute [instance] TwoMarkedNode.finiteBasis

namespace TwoMarkedNode

variable {k : Type u} {J : Type v} {I K : Type} [Fintype I] [Fintype K]

/-- The root table is the identity on a pair of marked indices. -/
noncomputable def wire [Zero k] [One k] (q : ℕ) : TwoMarkedNode k J (Fin q) (Fin q) where
  Basis _ := Unit
  finiteBasis _ := inferInstance
  coeff _ i j := @ite k (i = j) (Classical.propDecidable _) 1 0

/-- Contract the old first index against the last argument of the operator.
Its column lives at `a₀`, its row at `a₁`, and the new first index can be
placed anywhere. -/
noncomputable def child [CommSemiring k] (W : TwoMarkedNode k J I K) (a₀ a₁ : J)
    {H : Type} [Fintype H] (operator : H → H → I → I → k) : TwoMarkedNode k J I K where
  Basis j := W.Basis j × (j = a₀ → H) × (j = a₁ → H)
  finiteBasis _ := inferInstance
  coeff x i l := ∑ j, W.coeff (fun p => (x p).1) j l *
    operator ((x a₁).2.2 rfl) ((x a₀).2.1 rfl) i j

end TwoMarkedNode
end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MarkedEndpointOperation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Acting at a single endpoint of a marked tensor

Appendix A.3 places both exterior operators at the same endpoint of the first
marked leg. One wire supplies the exterior index held by the other endpoint.
The second marked leg and all background indices pass through unchanged.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

open scoped Classical

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

def markedPairEquiv (B : J → Type) (I K : Type) (p y : J) :
    ((∀ j, B j) × I × K) ≃ ((j : J) → B j × (j = p → I) × (j = y → K)) where
  toFun v j := (v.1 j, fun _ ↦ v.2.1, fun _ ↦ v.2.2)
  invFun z := (fun j ↦ (z j).1, (z p).2.1 rfl, (z y).2.2 rfl)
  left_inv _ := rfl
  right_inv z := by
    funext j
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    all_goals funext h; subst j; rfl

def wirePairEquiv (H : Type) (s p : J) :
    (H × H) ≃ ((j : J) → (j = s → H) × (j = p → H)) where
  toFun v _ := (fun _ ↦ v.1, fun _ ↦ v.2)
  invFun z := ((z s).1 rfl, (z p).2 rfl)
  left_inv _ := rfl
  right_inv z := by
    funext j
    apply Prod.ext <;> funext h <;> subst j <;> rfl

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WireCoupling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coupling the endpoint choices of two spectral wire intervals

The recursive split in Appendix A.3 keeps the two marked legs open at every
node. Dividing by the product of the ancestor diagonal-wire values gives a
subadditive binary tree, whose endpoint values obey the shrinking cost tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open SpectralGeometry

variable {k J : Type*}
  [Field k]
  [Fintype J]

/-- Product of the values of the exterior-level wires along the ancestry. -/
noncomputable def ancestry (q : ℕ) (t : ℝ) (M : EndpointTable) (p : List Bool) : ℝ :=
  p.reverseRecOn 1 fun pre _ D => D * (q.choose (couplingLevel q t (leafTable M pre)) : ℝ) ^ t

/-- Pair the first endpoints and the second endpoints with equal interval parameter. -/
def diagonalCoupling {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) : EndpointCoupling u u where
  mass i j := if i = j then (if i then u else 1-u) else 0
  nonneg i j := by cases i <;> cases j <;> simp [hu.1, hu.2]
  row₀ := by simp
  row₁ := by simp
  col₀ := by simp
  col₁ := by simp

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralTangent
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rescaling at a basepoint of a wire metric space

Lemma 4.1 passes to a simultaneous limit of rescaled configurations. An
ultrafilter tending to infinity takes that limit for all bounded marked
sequences at once. Its pseudometric retains every finite configuration when
the cone of spectral configurations is closed. Fractional points can be
chosen term by term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set Topology

variable {X : Type*} [PseudoMetricSpace X]

/-- The rescaling factors at the successive terms of a marked sequence. -/
def tangentScale (n : ℕ) : ℝ := n + 1

theorem tangentScale_pos (n : ℕ) : 0 < tangentScale n := by unfold tangentScale; positivity

/-- The filter used for simultaneous convergence of all marked distances. -/
noncomputable def tangentFilter : Ultrafilter ℕ := Ultrafilter.of atTop

/-- Sequences at uniformly bounded rescaled distance from the basepoint. -/
structure Tangent (o : X) where
  /-- Sequence of marked points whose rescaled distances to the basepoint have a common upper
  bound. -/
  point : ℕ → X
  bounded : ∃ C : ℝ, ∀ n, tangentScale n * dist o (point n) ≤ C

variable {o : X}

theorem bounded_pair (a b : Tangent o) :
    ∃ C : ℝ, ∀ n, tangentScale n * dist (a.point n) (b.point n) ≤ C := by
  obtain ⟨A, hA⟩ := a.bounded
  obtain ⟨B, hB⟩ := b.bounded
  refine ⟨A+B, fun n ↦ ?_⟩
  have ht := mul_le_mul_of_nonneg_left (dist_triangle (a.point n) o (b.point n))
    (tangentScale_pos n).le
  rw [dist_comm (a.point n) o, mul_add] at ht
  exact ht.trans (add_le_add (hA n) (hB n))

noncomputable def tangentDist (a b : Tangent o) : ℝ :=
  limUnder tangentFilter (fun n ↦ tangentScale n * dist (a.point n) (b.point n))

theorem tangentDist_tendsto (a b : Tangent o) :
    Tendsto (fun n ↦ tangentScale n * dist (a.point n) (b.point n)) tangentFilter
      (𝓝 (tangentDist a b)) := by
  obtain ⟨C, hC⟩ := bounded_pair a b
  let d (n : ℕ) := tangentScale n * dist (a.point n) (b.point n)
  have hI : Icc (0 : ℝ) C ∈ tangentFilter.map d := by
    change ∀ᶠ n : ℕ in (tangentFilter : Filter ℕ), d n ∈ Icc 0 C
    exact Eventually.of_forall fun n ↦ ⟨mul_nonneg (tangentScale_pos n).le dist_nonneg, hC n⟩
  obtain ⟨v, _, hv⟩ := isCompact_Icc.ultrafilter_le_nhds' (tangentFilter.map d) hI
  exact tendsto_nhds_limUnder ⟨v, hv⟩

noncomputable instance instPseudoMetricSpaceTangent (o : X) : PseudoMetricSpace (Tangent o) where
  dist := tangentDist
  dist_self a := (tendsto_nhds_unique (tangentDist_tendsto a a) (by simp))
  dist_comm a b := by simp only [tangentDist, dist_comm (a.point _) (b.point _)]
  dist_triangle a b c := le_of_tendsto_of_tendsto (tangentDist_tendsto a c)
    ((tangentDist_tendsto a b).add (tangentDist_tendsto b c)) <| Eventually.of_forall fun n ↦ by
      simpa only [Pi.add_apply, ← mul_add] using
        mul_le_mul_of_nonneg_left (dist_triangle (a.point n) (b.point n) (c.point n))
          (tangentScale_pos n).le

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralTangentRay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rays in the rescaled tangent space

The rescaling of three geodesic segments in Lemma 4.1 produces rays. For
each pair with common origin their equal-parameter distance is exactly
linear, with slope the infimum of the original positive-parameter ratios.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Set Topology

variable {X : Type*} [MetricSpace X]

/-- A constant-speed geodesic on the unit interval, represented by a total
function on the real line for the coordinate sector constructions. -/
structure RadialSegment (o x : X) where
  /-- Parametrized path that runs at constant speed from the basepoint at zero to its endpoint
  at one. -/
  path : ℝ → X
  start : path 0 = o
  finish : path 1 = x
  speed : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    dist (path r) (path s) = dist o x * |r-s|

variable {o x y : X}

theorem RadialSegment.origin_dist (a : RadialSegment o x) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    dist o (a.path r) = r * dist o x := by
  simpa only [zero_sub, abs_neg, abs_of_nonneg hr.1, a.start, mul_comm] using a.speed 0 (by simp) r hr

/-- The speed of separation in the tangent cone. -/
noncomputable def radialSlope (a : RadialSegment o x) (b : RadialSegment o y) : ℝ :=
  sInf ((fun t ↦ dist (a.path t) (b.path t)/t) '' Ioc 0 1)

noncomputable def rayValue (a : RadialSegment o x) (r : ℝ) (n : ℕ) : X :=
  if r / tangentScale n ∈ Icc 0 1 then a.path (r / tangentScale n) else o

/-- Rescaling a segment produces a ray defined at every nonnegative time. -/
noncomputable def tangentRay (a : RadialSegment o x) (r : ℝ) : Tangent o := by
  refine ⟨rayValue a r, max 0 r * dist o x, fun n ↦ ?_⟩
  unfold rayValue
  split_ifs with ht
  · rw [a.origin_dist _ ht, ← mul_assoc, mul_div_cancel₀ r (tangentScale_pos n).ne']
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  · simp only [dist_self, mul_zero]
    exact mul_nonneg (le_max_left _ _) dist_nonneg

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralSectorMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpolation on a sector of the spectral wire geometry

Section 4.1 constructs a sector from two constant-speed segments or rays
whose distance at parameter `r` equals `c * r`. Equation (2.2) forces
affine interpolation of sector coordinates to trace a constant-speed segment.
Taking the radial parameter set to be `Icc 0 R` gives a triangle, and taking
it to be `Ici 0` gives the entire quadrant.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

variable {X : Type*} [PseudoMetricSpace X]

/-- Coordinates in the nonnegative quadrant with radius in `S`. -/
def sectorDomain (S : Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ∈ S}

theorem sectorRatio_mem (p : ℝ × ℝ) (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2) :
    0 ≤ p.2 / (p.1 + p.2) ∧ p.2 / (p.1 + p.2) ≤ 1 :=
  ⟨div_nonneg hp₂ (add_nonneg hp₁ hp₂), div_le_one_of_le₀ (by linarith) (add_nonneg hp₁ hp₂)⟩

/-- The point at fraction `v / (u + v)` on the chord joining the two rays at radius `u + v`.
The total function is used only on its sector domain. -/
noncomputable def sectorPoint (hf : HasFractions X) (a b : ℝ → X) (p : ℝ × ℝ) : X :=
  if hp : 0 ≤ p.1 ∧ 0 ≤ p.2 then
    (hf (a (p.1 + p.2)) (b (p.1 + p.2)) (p.2 / (p.1 + p.2))
      (sectorRatio_mem p hp.1 hp.2).1 (sectorRatio_mem p hp.1 hp.2).2).choose
  else a 0

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedPairing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The integral pairing for shifted crossing

Appendix B of *VP and VNP differ over every field* gives the coefficient of the
full fermionic contraction as a signed binomial determinant. In each sector of
fixed particle number, Cauchy–Binet expresses this determinant as a Gram matrix
of Pascal minors. A nonzero minor can only lower the energy of the intermediate
index. This proves that the pairing on the entire energy cutoff is unimodular.

Its integral inverse acts on the first operator index in both crossing terms.
The two factorization index sets can have different sizes, and each gives a
flattening rank bound after specialization to an arbitrary field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

section

open Set

variable {R I J K : Type*} [CommRing R] [LinearOrder I] [LinearOrder J] [LinearOrder K]

/-- Matrix of the size-`m` minors, with each index set in increasing order. -/
noncomputable def compound (m : ℕ) (A : Matrix I J R) :
    Matrix (powersetCard I m) (powersetCard J m) R :=
  fun s t ↦ (A.submatrix (powersetCard.ofFinEmbEquiv.symm s)
    (powersetCard.ofFinEmbEquiv.symm t)).det

end

open scoped BigOperators Matrix
open Set.powersetCard

/-- The matrix of binomial coefficients before taking exterior powers. -/
def pascalMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (i.val.choose j.val : ℤ)

/-- A sector of Fock states with fixed occupation number and bounded doubled energy. -/
def doubledSectorEnergy {n m : ℕ} (I : Set.powersetCard (Fin n) m) : ℕ :=
  ∑ k : Fin m, (2 * (ofFinEmbEquiv.symm I k).val + 1)

/-- The states with exactly `m` occupied modes among the first `n` and doubled energy at most
`bound`. -/
abbrev EnergySector (n m bound : ℕ) :=
  {I : Set.powersetCard (Fin n) m // doubledSectorEnergy I ≤ bound}

/-- Pascal minors on the energy downset of a fixed occupation number. -/
noncomputable def sectorPascal (n m bound : ℕ) :
    Matrix (EnergySector n m bound) (EnergySector n m bound) ℤ :=
  (compound m (pascalMatrix n)).submatrix Subtype.val Subtype.val

/-- The sign of a full matching in the order of the fermionic fields of Appendix B. -/
def crossingRowSign {n m : ℕ} (I : Set.powersetCard (Fin n) m) : ℤ :=
  (-1) ^ (m.choose 2 + ∑ k : Fin m, (ofFinEmbEquiv.symm I k).val)

/-- The signed determinant of the full-contraction coefficients in equation (B.1),
restricted to an energy sector. -/
noncomputable def sectorPairing (n m bound : ℕ) :
    Matrix (EnergySector n m bound) (EnergySector n m bound) ℤ :=
  fun I J => crossingRowSign I.val *
    (compound m (fun i j : Fin n => ((i.val + j.val).choose i.val : ℤ))) I.val J.val

/-- The pairing on all nonempty states uses the positive particle-number sectors as blocks. -/
noncomputable def crossingPairing (n bound : ℕ) :
    Matrix (Σ m : Fin n, EnergySector n (m.val + 1) bound)
      (Σ m : Fin n, EnergySector n (m.val + 1) bound) ℤ :=
  Matrix.blockDiagonal' fun m => sectorPairing n (m.val + 1) bound

/-- Enumerating the modes in increasing order preserves the total doubled energy. -/
theorem doubledSectorEnergy_eq_sum {n m : ℕ} (I : Set.powersetCard (Fin n) m) :
    doubledSectorEnergy I = ∑ i ∈ I.val, (2 * i.val + 1) := by
  have hc : I.val.card = m := I.prop
  calc
    doubledSectorEnergy I =
        ∑ i ∈ Finset.univ.map (I.val.orderEmbOfFin hc).toEmbedding, (2 * i.val + 1) := by
      rw [Finset.sum_map]
      rfl
    _ = _ := by rw [Finset.map_orderEmbOfFin_univ I.val hc]

/-- A nonvacuum fermionic state in the energy ball of doubled radius `B`. -/
abbrev BoundedState (B : ℕ) :=
  {S : Finset ℕ // S.Nonempty ∧ ∑ i ∈ S, (2 * i + 1) ≤ B}

def sectorState {B : ℕ} (s : Σ m : Fin B, EnergySector B (m.val + 1) B) :
    BoundedState B := by
  rcases s with ⟨m, I, hI⟩
  refine ⟨I.val.map Fin.valEmbedding, Finset.card_pos.mp ?_, ?_⟩
  · rw [Finset.card_map, I.prop]
    omega
  · rw [Finset.sum_map]
    exact (doubledSectorEnergy_eq_sum I ▸ hI)

theorem sectorState_injective (B : ℕ) : Function.Injective (@sectorState B) := by
  rintro ⟨m, I, hI⟩ ⟨k, J, hJ⟩ h
  have hval : I.val = J.val := Finset.map_injective Fin.valEmbedding (congrArg Subtype.val h)
  have hmk : m = k := Fin.ext (by simpa [I.prop, J.prop] using congrArg Finset.card hval)
  subst k
  have hIJ : I = J := Subtype.ext hval
  subst J
  rfl

theorem sectorState_surjective (B : ℕ) : Function.Surjective (@sectorState B) := by
  rintro ⟨S, hS, hEnergy⟩
  have hmode (i : ℕ) (hi : i ∈ S) : i < B := by
    have hle := Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hi
    omega
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  have hcard : S.card ≤ B := by
    simpa using (Finset.card_le_univ (S.attachFin hmode))
  let m : Fin B := ⟨S.card - 1, by omega⟩
  let I : Set.powersetCard (Fin B) (m.val + 1) := ⟨S.attachFin hmode, by
    change (S.attachFin hmode).card = S.card - 1 + 1
    rw [Finset.card_attachFin]
    omega⟩
  have hI : doubledSectorEnergy I ≤ B := by
    rw [doubledSectorEnergy_eq_sum]
    change ∑ i ∈ S.attachFin hmode, (2 * i.val + 1) ≤ B
    have h := Finset.sum_map (S.attachFin hmode) Fin.valEmbedding (fun i : ℕ => 2 * i + 1)
    rw [Finset.map_valEmbedding_attachFin] at h
    exact h ▸ hEnergy
  exact ⟨⟨m, I, hI⟩, Subtype.ext (Finset.map_valEmbedding_attachFin hmode)⟩

/-- Decompose the energy-bounded nonvacuum states into blocks by occupation number. -/
noncomputable def boundedStateEquivSectors (B : ℕ) :
    BoundedState B ≃ (Σ m : Fin B, EnergySector B (m.val + 1) B) :=
  (Equiv.ofBijective sectorState ⟨sectorState_injective B, sectorState_surjective B⟩).symm

@[simp]
theorem boundedStateEquivSectors_symm_val {B : ℕ}
    (s : Σ m : Fin B, EnergySector B (m.val + 1) B) :
    ((boundedStateEquivSectors B).symm s).val = s.2.val.val.map Fin.valEmbedding := by
  cases s with | mk m I => cases I; rfl

noncomputable instance instFintypeBoundedState (B : ℕ) : Fintype (BoundedState B) :=
  Fintype.ofEquiv _ (boundedStateEquivSectors B).symm

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedFactorization
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two energy cutoffs in the shifted crossing

Appendix B of *VP and VNP differ over every field* extracts `[z^(-s-1) w^s]`
from a product of two normally ordered fermionic fields times `(z-w)^L`.
On the exterior basis of occupation states in the first `N` modes, the two orders
of the product give different finite matrix factorizations over the integers.
All energy variables are doubled to keep track of the half-integral mode energies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

variable {N : ℕ}

/-- An exterior basis state specified by the occupied modes among the first `N` modes. -/
abbrev Occupation (N : ℕ) := Finset (Fin N)

/-- Twice the energy of an occupation state, obtained by summing `2 * r + 1` over its occupied
modes. -/
def doubledEnergy (input : Occupation N) : ℤ := ∑ r ∈ input, (2 * (r.val : ℤ) + 1)

variable {S I J : Type*} [Fintype S] (energy : S → ℤ)

/-- A coefficient of exponent `b` for a block of doubled energy `h` changes doubled
energy by `2*b+h`. -/
def ModeHomogeneous (h : ℤ) (Y : ℤ → Matrix S S ℤ) : Prop :=
  ∀ b out input, Y b out input ≠ 0 → energy out = energy input + 2 * b + h

/-- The states whose specified energy is at most `E`. -/
abbrev Cutoff (E : ℤ) := {p : S // energy p ≤ E}

/-- The coefficient of `z^(L-a) w^a` in `(z-w)^L`. -/
def multiplier (L a : ℕ) : ℤ := (-1) ^ a * L.choose a

/-- The power `-s - 1 - L + a` required from the first field after choosing `z^(L-a) * w^a` in
the multiplier. -/
def firstExponent (L : ℕ) (s : ℤ) (a : Fin (L+1)) : ℤ := -s - 1 - L + a.val

/-- The power `s - a` required from the second field after choosing the term of degree `a` in
`w` in the multiplier. -/
def secondExponent (s : ℤ) {L : ℕ} (a : Fin (L+1)) : ℤ := s - a.val

/-- Two factorizations of the signed coefficient, with an integral factor on each side
of the two respective cuts. The finite coordinate types include the binomial index
and the intermediate occupation state. -/
def HasShiftedFactorizations (H E s : ℤ) (m L : ℕ)
    (X : I → ℤ → Matrix S S ℤ) (Y : J → ℤ → Matrix S S ℤ) : Prop :=
    ∃ (p : Fin (L+1) × Cutoff energy (E+H+2*s) → I → Cutoff energy E → ℤ)
      (q : Fin (L+1) × Cutoff energy (E+H+2*s) → J → Cutoff energy E → ℤ)
      (r : Fin (L+1) × Cutoff energy (E+H-2*s) → I → Cutoff energy E → ℤ)
      (t : Fin (L+1) × Cutoff energy (E+H-2*s) → J → Cutoff energy E → ℤ),
    ∀ (i : I) (j : J) (out input : Cutoff energy E),
      (∑ a : Fin (L+1), multiplier L a.val *
        ((X i (firstExponent L s a) * Y j (secondExponent s a)) out.val input.val -
          (-1 : ℤ)^(m*m) *
            (Y j (secondExponent s a) * X i (firstExponent L s a)) out.val input.val)) =
        (∑ v, p v i out * q v j input) + ∑ v, r v i input * t v j out

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StateCount
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# State counts for the shifted crossing

Appendix B of *VP and VNP differ over every field* bounds the sizes of two
integral factorizations using different energy cutoffs. Energies here are
doubled, so a signed integer shift changes the cutoff by twice that integer.

We use the fermionic partition asymptotic from Khoruzhii's development, count
the finite-mode states, and evaluate the two dimension sequences and both
factorization bounds for the same shift.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped Topology BigOperators

/-- A signed integer cut at quadratic scale. In particular the displacement may be negative. -/
noncomputable def roundedQuadratic (a : ℝ) (n : ℕ) : ℤ :=
  ⌊(n : ℝ) ^ 2 * a⌋

/-- A nonnegative integer energy, obtained from the signed cut by truncation at zero. -/
noncomputable def quadraticEnergy (a : ℝ) (n : ℕ) : ℕ :=
  (roundedQuadratic a n).toNat

/-- Both shifted energies use the same integer displacement. -/
noncomputable def shiftedEnergy (v w δ : ℝ) (positive : Bool) (n : ℕ) : ℕ :=
  let base : ℤ := quadraticEnergy v n + (quadraticEnergy w n : ℤ)
  let displacement := 2 * roundedQuadratic δ n
  (if positive then base + displacement else base - displacement).toNat

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CrossingCard
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dimensions of the two wires in the shifted crossing

The operator indices in Appendix B range over nonvacuum occupation states.
The sigma type used for the integral pairing separates these states by their
positive particle number. Counting that type removes exactly the vacuum.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

abbrev OccupationsBelow (H : ℕ) :=
  {s : Occupation H // doubledEnergy s ≤ (H : ℤ)}

def emptyOccupation (H : ℕ) : OccupationsBelow H :=
  ⟨∅, by simp [doubledEnergy]⟩

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedReadout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coefficient extraction for opposite-order products of energy-graded matrices.
The grades can be doubled fermionic energies, which are integers for all states. -/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators
open LaurentPolynomial

variable {R ι : Type*} [CommRing R]

/-- Retain the entries of an operator that change the energy by exactly `q`. -/
def energyMode (energy : ι → ℤ) (A : Matrix ι ι R) (q : ℤ) : Matrix ι ι R :=
  fun i j => if energy i - energy j = q then A i j else 0

/-- Record the energy change of an operator entry as a Laurent monomial. -/
noncomputable def energyField (energy : ι → ℤ) (h : ℤ) (A : Matrix ι ι R) :
    Matrix ι ι (LaurentPolynomial R) :=
  fun i j => C (A i j) * T (energy i - energy j - h)

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedBlockCuts
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From shifted Fock modes to the two crossing factorizations

The tensor in a fixed source block is its integral vacuum pairing times the
Kronecker delta on the exterior-state indices. Its two summands factor through
energy cutoffs differing by twice the coefficient shift in doubled-energy units.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

variable {S I J : Type*} [Fintype S]

/-- An integral four-index tensor written as the sum of two cut factorizations,
with the source block's binomial index included in each coordinate set. -/
def ShiftedBlockCuts (energy : S → ℤ) (H E s : ℤ) (d : ℕ)
    (C : I → J → ℤ) [DecidableEq S] : Prop :=
  ∃ (p : Fin (d + 1) × Cutoff energy (E + H + 2 * s) → I → Cutoff energy E → ℤ)
    (q : Fin (d + 1) × Cutoff energy (E + H + 2 * s) → J → Cutoff energy E → ℤ)
    (r : Fin (d + 1) × Cutoff energy (E + H - 2 * s) → I → Cutoff energy E → ℤ)
    (t : Fin (d + 1) × Cutoff energy (E + H - 2 * s) → J → Cutoff energy E → ℤ),
    ∀ i j (out input : Cutoff energy E),
      C i j * (if out = input then 1 else 0) =
        (∑ v, p v i out * q v j input) + ∑ v, r v i input * t v j out

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Assembly of the shifted crossing blocks

Appendix B indexes a block by the particle number and the two doubled source
energies. We extend both factors of each cut by zero at incompatible source
indices, concatenate their intermediate coordinates, and remove the integral
pairing by its inverse. Each cut retains its own set of intermediate states.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

/-- The nonempty source states of doubled energy at most `H`. -/
abbrev CrossingState (n H : ℕ) := Σ m : Fin n, EnergySector n (m.val + 1) H

/-- The first coordinate is the particle number minus one. The other coordinates
are the doubled energies of the two operator indices. -/
abbrev CrossingBlock (n H : ℕ) := Fin n × Fin (H + 1) × Fin (H + 1)

/-- The doubled energy of a crossing source state, viewed as a grade between zero and the
cutoff. -/
def sourceGrade {n H : ℕ} (i : CrossingState n H) : Fin (H + 1) :=
  ⟨doubledSectorEnergy i.2.val, Nat.lt_succ_of_le i.2.property⟩

/-- The exponent of the multiplier `(z - w)^L` for this block. For an inhabited block it is the
sum of the two source energies minus one. -/
def blockPoleDegree {n H : ℕ} (t : CrossingBlock n H) : ℕ :=
  (t.2.1.val + t.2.2.val) / 2 - 1

/-- A source state belongs to the row block when its particle number and doubled energy agree
with the first source index of the block. -/
def isBlockRow {n H : ℕ} (t : CrossingBlock n H) (i : CrossingState n H) : Prop :=
  (t.1, t.2.1) = (i.1, sourceGrade i)

/-- A source state belongs to the column block when its particle number and doubled energy
agree with the second source index of the block. -/
def isBlockColumn {n H : ℕ} (t : CrossingBlock n H) (i : CrossingState n H) : Prop :=
  (t.1, t.2.2) = (i.1, sourceGrade i)

/-- The source states with the particle number and row energy specified by the crossing block. -/
abbrev BlockRows {n H : ℕ} (t : CrossingBlock n H) := {i // isBlockRow t i}
/-- The source states with the particle number and column energy specified by the crossing
block. -/
abbrev BlockColumns {n H : ℕ} (t : CrossingBlock n H) := {j // isBlockColumn t j}

/-- Each intermediate coordinate retains its block and its binomial index. -/
abbrev BlockCoordinates (n H : ℕ) (M : Type*) :=
  Σ t : CrossingBlock n H, Fin (blockPoleDegree t + 1) × M

/-- The local decomposition on the block tagged by `t`. It uses the two opposite
orders of the input and output state, with the binomial index ranging to its
actual pole degree. -/
def BlockDecomposition {n H : ℕ} (t : CrossingBlock n H)
    (Y K L : Type*) [Fintype K] [Fintype L] [DecidableEq Y] : Prop :=
  ∃ (a : Fin (blockPoleDegree t + 1) × K → BlockRows t → Y → ℤ)
    (b : Fin (blockPoleDegree t + 1) × K → BlockColumns t → Y → ℤ)
    (c : Fin (blockPoleDegree t + 1) × L → BlockRows t → Y → ℤ)
    (d : Fin (blockPoleDegree t + 1) × L → BlockColumns t → Y → ℤ),
    ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α =
      crossingPairing n H i.val j.val * (if α = β then 1 else 0)

noncomputable def extendByZero {X Y : Type*} {p : X → Prop}
    (f : {x // p x} → Y → ℤ) (x : X) (y : Y) : ℤ := by
  classical
  exact if h : p x then f ⟨x, h⟩ y else 0

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedCrossing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral factorizations for the two-wire crossing tensor

The wire labels are numbered from zero, and each of the two summands has its
own number of factor coordinates. The four integer arrays can be reduced into
any field without changing either cut.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped BigOperators Topology

/-- Two integral matrix factorizations, one on each of the two cuts of the
product of the two identity wires. -/
structure IntegralCrossing (x y plus minus : ℕ) where
  /-- The integer factor indexed by the first operator index `i` and output state `α` on the
  forward cut. -/
  leftPlus : Fin plus → Fin x → Fin y → ℤ
  /-- The integer factor indexed by the second operator index `j` and input state `β` on the
  forward cut. -/
  rightPlus : Fin plus → Fin x → Fin y → ℤ
  /-- The integer factor indexed by the first operator index `i` and input state `β` on the
  reversed cut. -/
  leftMinus : Fin minus → Fin x → Fin y → ℤ
  /-- The integer factor indexed by the second operator index `j` and output state `α` on the
  reversed cut. -/
  rightMinus : Fin minus → Fin x → Fin y → ℤ
  identity : ∀ i j α β,
    ∑ k, leftPlus k i α * rightPlus k j β + ∑ k, leftMinus k i β * rightMinus k j α =
      (if i = j then 1 else 0) * (if α = β then 1 else 0)

noncomputable def padded {K X Y : Type*} [Fintype K] (r : ℕ)
    (f : K → X → Y → ℤ) (k : Fin r) (x : X) (y : Y) : ℤ :=
  if h : k.val < Fintype.card K then f ((Fintype.equivFin K).symm ⟨k.val, h⟩) x y else 0

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CrossingPlacement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placing the two crossing wires at tensor parties

The four roles in Lemma 3.2 are the positive and negative endpoints of the two
wires. An arbitrary map from roles to parties may put several endpoints at one
party. Its local basis retains a coordinate for each role at that party.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open VPVNP.WireTensor
open scoped BigOperators

/-- The two copies of `Bool` label the two wires. On either wire, `false` is
the positive endpoint and `true` is the negative endpoint. -/
abbrev Terminal := Bool ⊕ Bool

/-- Basis label carried by each terminal. -/
abbrev terminalBasis (x y : ℕ) : Terminal → Type
  | .inl _ => Fin x
  | .inr _ => Fin y

instance instFintypeTerminalBasis (x y : ℕ) (r : Terminal) : Fintype (terminalBasis x y r) := by
  cases r <;> exact inferInstanceAs (Fintype (Fin _))

variable {x y plus minus : ℕ} {J k : Type*}

variable [Fintype J] [CommRing k]

/-- Side of the two-center cut. The second cut reverses the ends of the Y wire. -/
def cutSide (flipY : Bool) : Terminal → Bool
  | .inl b => b
  | .inr b => b.xor flipY

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_NormRigidity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Norm rigidity from the shifted crossing

The two flattening bounds in Theorem 3.1 give a geometric inequality on the
cost of placing the auxiliary wire endpoints. This file derives Lemma 3.2's
inner-product conclusion from that inequality. If the dual quadratic bound
fails at smooth points, both costs strictly decrease along suitable directions.
Dense differentiability of the norm supplies supporting functionals and extends
the estimate to arbitrary vectors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NormRigidity

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two crossing cuts use opposite partners at the terminal marked by `y`.
The central-wire costs are the two square roots in Theorem 3.1. -/
def CrossingPlacement (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y zp zm : E) (t u δ : ℝ), 0 < t → 0 < u →
    -(t^2 + u^2) < δ → δ < t^2 + u^2 →
    t * ‖x‖ + u * ‖y‖ ≤ max
      (t * ‖x - zp‖ + u * ‖y - zp‖ + Real.sqrt (t^2 + u^2 + δ) * ‖zp‖)
      (t * ‖x - zm‖ + u * ‖-y - zm‖ + Real.sqrt (t^2 + u^2 - δ) * ‖zm‖)

/-- The spectral inequality for the two placements of a finite, integer crossing.
The shared scale belongs to the realization of the eight points. -/
def FiniteCrossingCost (x y zp zm : E) (σ : ℝ) : Prop :=
  ∀ {X Y P M : ℕ}, 0 < X → 0 < Y → 0 < P → 0 < M →
    Crossing.IntegralCrossing X Y P M →
    (X : ℝ)^(2*σ*‖x‖) * (Y : ℝ)^(2*σ*‖y‖) ≤
      (X : ℝ)^(2*σ*‖x-zp‖) * (Y : ℝ)^(2*σ*‖y-zp‖) * (P : ℝ)^(2*σ*‖zp‖) +
      (X : ℝ)^(2*σ*‖x-zm‖) * (Y : ℝ)^(2*σ*‖-y-zm‖) * (M : ℝ)^(2*σ*‖zm‖)

/-- The two possible placements use eight roles. Roles 0 and 1 are the endpoints
of the first wire, 2 and 3 those of the second wire, and the last four are the
two pairs of auxiliary centers. The distances may vanish between distinct roles. -/
def EightPointCrossingCost (d : Fin 8 → Fin 8 → ℝ) : Prop :=
  ∀ {X Y P M : ℕ}, 0 < X → 0 < Y → 0 < P → 0 < M → Crossing.IntegralCrossing X Y P M →
    (X : ℝ)^(d 0 1) * (Y : ℝ)^(d 2 3) ≤
      (X : ℝ)^(d 0 4 + d 1 5) * (Y : ℝ)^(d 2 4 + d 3 5) * (P : ℝ)^(d 4 5) +
      (X : ℝ)^(d 0 6 + d 1 7) * (Y : ℝ)^(d 3 6 + d 2 7) * (M : ℝ)^(d 6 7)

end NormRigidity

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SectorSpeeds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Directional speeds on an affine sector

In Section 4.1 of *VP and VNP differ over every field*, the sector map takes
affine segments to constant-speed geodesics. The distance per unit step in
a direction is independent of the step length. Fraction transport toward a
point beyond a second interior base point shows that the speed is independent
of the base point as well.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set
open scoped Topology

variable {D : Set (ℝ × ℝ)} {X : Type*} [PseudoMetricSpace X] {H : (ℝ × ℝ) → X}

variable (hD : Convex ℝ D) (ht : FractionTransport X)
  (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
    AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))

def RadialSpeedAt (D : Set (ℝ × ℝ)) (H : (ℝ × ℝ) → X) (p v : ℝ × ℝ) (a : ℝ) : Prop :=
  ∀ (t : ℝ), 0 < t → p + t • v ∈ D → dist (H p) (H (p + t • v)) = t * a

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CloudReplacement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cloud replacement in the bounded-degree amplification

Section 5.3 of *VP and VNP differ over every field* replaces each old vertex
with a copy of a fixed port graph. Half the steps stay in the cloud and half
follow a matching on the ports. The matching realizes an averaged walk on the
old vertices. The estimates below use the same normalization as `walkEnergy`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

open scoped BigOperators

variable {V K X : Type*} [Fintype V] [Fintype K] [PseudoMetricSpace X]

/-- The transition matrix on clouds obtained by following a matching from a
uniformly chosen port. -/
noncomputable def portWalk [DecidableEq V] (σ : Equiv.Perm (V × K)) : Matrix V V ℝ :=
  fun v w ↦ ((Finset.univ.filter (fun k : K ↦ (σ (v, k)).1 = w)).card : ℝ) /
    Fintype.card K

/-- The internal transition kernel and the matching transition each have weight one half. -/
noncomputable def cloudWalk [DecidableEq V] [DecidableEq K]
    (H : Matrix K K ℝ) (σ : Equiv.Perm (V × K)) : Matrix (V × K) (V × K) ℝ :=
  fun p q ↦ ((if p.1 = q.1 then H p.2 q.2 else 0) + (if σ p = q then 1 else 0)) / 2

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CubeExclusion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Enlarging a class of targets by the real line

In Section 5.1 of *VP and VNP differ over every field*, uniform exclusion
passes to every larger cube by restriction to a face. In dimension at least
two the real line can then be included among the targets. Every triple on
the real line satisfies a closed polynomial identity on its distances, while
three corners of a Euclidean square violate that identity.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Grassmann

open Set
open scoped symmDiff

universe u

variable {κ : Type*} (X : κ → Type u) [∀ k, PseudoMetricSpace (X k)]

/-- Add the real line at the extra index `none`. -/
def withRealLine (X : κ → Type u) : Option κ → Type u
  | none => ULift.{u} ℝ
  | some k => X k

instance instPseudoMetricSpaceWithRealLine (k : Option κ) : PseudoMetricSpace (withRealLine X k) := by
  cases k <;> unfold withRealLine <;> infer_instance

instance instCompleteSpaceWithRealLine [∀ k, CompleteSpace (X k)] (k : Option κ) : CompleteSpace (withRealLine X k) := by
  cases k <;> unfold withRealLine <;> infer_instance

instance instNonemptyWithRealLine [∀ k, Nonempty (X k)] (k : Option κ) : Nonempty (withRealLine X k) := by
  cases k <;> unfold withRealLine <;> infer_instance

end Grassmann

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionSchedule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing one fixed compression block

Section 7.4 chooses the number of shrinking steps before their output
degrees. The refresh multiplier depends only on the common expander bound,
the expander degree and the fixed initial degree. Each subsequent power of
two can therefore be chosen large enough to represent the four supply masses,
and the last one can be an order of the common expander family.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open SpectralGeometry

/-- The exact position-count ratio in the dyadic packing at degree `2^a`. -/
def packingFactor (a : ℕ) : ℕ := 2 ^ (2 * 2 ^ a + 1) * 2 ^ a

theorem two_lt_packingFactor (a : ℕ) : 2 < packingFactor a := by
  have h₁ := Nat.two_pow_pos a
  have h₂ : 2 ≤ 2 * 2 ^ a + 1 := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h₂
  exact (show 2 < 2 ^ (2 * 2 ^ a + 1) by omega).trans_le
    (Nat.le_mul_of_pos_right _ h₁)

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RefreshHistory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local records of a degree refresh

Each physical port keeps exactly one old vertex. Its kernel checks the two
diagonal segment equalities and evaluates one expander-motif entry. The demand
arguments read the old half-wires and the two lists of external segments. The
supply arguments use the two directions of the inner expander slots. The
remaining slot fields, including the external and padding wires, are recorded
by the common pass constructor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Refresh

open NetworkKernel SpectralGeometry DegreeRefresh
open scoped Classical

variable {a g a₀ dH : ℕ} {k : Type*} [Field k] {K K' : ℝ}
variable (hdH : 0 < dH)
  (hD : 1 < 2 ^ a)
  (hd : dH + 1 ≤ 2 ^ a₀)
variable {R : Type*}
  [CommRing R]

/-- A degree-dependent upper bound on the counts of the local descriptors,
including the complete demand and supply argument views. -/
def refreshExtraCount (a dH : ℕ) : ℕ := 4 + 4 * 2 ^ a + 2 * dH

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMSortCompareCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word program for one sorting comparison

The fixed five-word format is ordered first by address, then by the
initialization flag, start cost and probe ordinal. Ties are broken by kind
and value. Empty records follow every occupied record. The comparator below
uses only fixed-offset reads, word constants, comparisons and conditional
selection. Each expression node costs one elementary operation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM

namespace WordCompare

/-- Word expressions. A conditional selection is evaluated after its three
operands, so the operation count is independent of the input. -/
inductive Expr where
  | field (right : Bool) (index : Fin 5)
  | const (n : Fin 4)
  | eq (a b : Expr)
  | lt (a b : Expr)
  | le (a b : Expr)
  | select (test yes no : Expr)

/-- Two five-word comparison operands indexed by side and by field within each record. -/
abbrev Input := Bool → Fin 5 → ℕ

/-- Evaluate a comparison expression on the two input records, encoding truth by one and
selecting the false arm on a zero test. -/
def Expr.eval (x : Input) : Expr → ℕ
  | .field right index => x right index
  | .const n => n.val
  | .eq a b => if a.eval x = b.eval x then 1 else 0
  | .lt a b => if a.eval x < b.eval x then 1 else 0
  | .le a b => if a.eval x ≤ b.eval x then 1 else 0
  | .select test yes no => if test.eval x = 0 then no.eval x else yes.eval x

/-- Word-operation count for a comparison expression, charging field accesses, constants,
comparisons, and both arms of a select. -/
def Expr.steps : Expr → ℕ
  | .field .. | .const _ => 1
  | .eq a b | .lt a b | .le a b => a.steps + b.steps + 1
  | .select test yes no => test.steps + yes.steps + no.steps + 1

def occupied (right : Bool) : Expr :=
  .select (.lt (.const 3) (.field right 0)) (.const 0) (.lt (.const 0) (.field right 0))

def lexStep (a b tail : Expr) : Expr := .select (.eq a b) tail (.lt a b)

def compareField (i : Fin 5) (tail : Expr) : Expr :=
  lexStep (.field false i) (.field true i) tail

def probeFlag (right : Bool) : Expr := .lt (.const 1) (.field right 0)

/-- The straight-line word comparison for two encoded slots. Tags outside
the occupied range 1--3 compare as empty, as in the parser. -/
def program : Expr :=
  .select (occupied true)
    (.select (occupied false)
      (compareField 1 (lexStep (probeFlag false) (probeFlag true)
        (compareField 3 (compareField 4 (compareField 0 (.le (.field false 2) (.field true 2)))))))
      (.const 0))
    (.const 1)

/-- Assemble the comparator input from two five-word arrays, choosing the right array on true
and the left array on false. -/
def inputs (l r : Fin 5 → ℕ) : Input := fun side ↦ if side then r else l

end WordCompare

end RAMSort

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_Diagonal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The paired-chain contraction in Proposition 9.1

`Cut` indexes all assignments to the exterior cuts of the primed pairs.
`Path ξ i μ` indexes the successful local paths for pair `i` at exterior
assignment `ξ` and nominated production histogram `μ`. The weights below
are the values of the corresponding label monomials in the coefficient algebra.

The algebraic argument uses linearity only after multiplying the weights of
all the pairs. The local simulation, equality with the original contraction,
and realization by the live program are explicit hypotheses of the criterion.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Diagonal

open scoped BigOperators

variable {Cut Pair Hist A k : Type*}
variable [Fintype Cut] [Fintype Pair] [DecidableEq Pair] [Fintype Hist]
variable {Path : Cut → Pair → Hist → Type*} [∀ ξ i μ, Fintype (Path ξ i μ)]
variable [Field k] [CommRing A] [Algebra k A]

/-- The value of a label monomial with the given vector of exponents. -/
def labelMonomial {Label : Type*} [Fintype Label] (values : Label → A)
    (exponents : Label → ℕ) : A :=
  ∏ j, values j ^ exponents j

omit [DecidableEq Pair] in
/-- Adding the exponents along the chain produces the same element of the
coefficient algebra as multiplying the local label monomials. -/
theorem labelMonomial_accumulate {Label : Type*} [Fintype Label] (values : Label → A)
    (exponents : Pair → Label → ℕ) :
    labelMonomial values (fun j => ∑ i, exponents i j) =
      ∏ i, labelMonomial values (exponents i) := by
  unfold labelMonomial
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]

end Diagonal

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_NetworkMonomials
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The monomials of an expanded contraction

In equation (12.2) of *VP and VNP differ over every field*, each path records
the old half-wire indices, a local witness for each kernel entry, and an
accepting path at each original site. Products add parameter exponents.
The choice sets are specified independently of the parameter values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NetworkKernel

open Diagonal

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}

/-- An entry specified by finite witnesses, each contributing a parameter
monomial. The empty witness set represents a failed local check. -/
structure MonomialWitness (κ : Label → A) (value : A) where
  /-- Finite index type of the monomials in the witnessed sum, retaining repeated summands as
  separate choices. -/
  Choice : Type
  choiceFintype : Fintype Choice
  /-- Exponent of each label in the monomial selected by a given witness choice. -/
  exponents : Choice → Label → ℕ
  evaluates : ∑ p, labelMonomial κ (exponents p) = value

attribute [instance] MonomialWitness.choiceFintype

namespace MonomialWitness

/-- Change only the proved value of an expansion, preserving the choice
type and exponent function by definition. -/
def changeValue {x y : A} (w : MonomialWitness κ x) (h : x = y) : MonomialWitness κ y where
  Choice := w.Choice
  choiceFintype := w.choiceFintype
  exponents := w.exponents
  evaluates := w.evaluates.trans h

/-- All accepting local paths have unit weight before kernel substitution. -/
def paths (κ : Label → A) (P : Type) [Fintype P] :
    MonomialWitness κ (Fintype.card P : A) where
  Choice := P
  choiceFintype := inferInstance
  exponents _ _ := 0
  evaluates := by simp [labelMonomial]

/-- A single successful local monomial. Its witness persists under every
parameter specialization, including one sending the monomial to zero. -/
def oneMonomial (κ : Label → A) (e : Label → ℕ) : MonomialWitness κ (labelMonomial κ e) where
  Choice := Unit
  choiceFintype := inferInstance
  exponents _ := e
  evaluates := by simp

/-- Disjointly enumerate a finite sum of local choices. -/
noncomputable def sum {I : Type} [Fintype I] {f : I → A}
    (w : ∀ i, MonomialWitness κ (f i)) : MonomialWitness κ (∑ i, f i) where
  Choice := (i : I) × (w i).Choice
  choiceFintype := inferInstance
  exponents p := (w p.1).exponents p.2
  evaluates := by simp only [Fintype.sum_sigma, MonomialWitness.evaluates]

open scoped Classical in
/-- Independent local choices multiply. Exponents accumulate coordinatewise. -/
noncomputable def prod {I : Type} [Fintype I] {f : I → A}
    (w : ∀ i, MonomialWitness κ (f i)) : MonomialWitness κ (∏ i, f i) where
  Choice := (i : I) → (w i).Choice
  choiceFintype := inferInstance
  exponents p l := ∑ i, (w i).exponents (p i) l
  evaluates := by
    simp_rw [labelMonomial_accumulate κ]
    rw [← Fintype.prod_sum (fun i p ↦ labelMonomial κ ((w i).exponents p))]
    simp only [MonomialWitness.evaluates]

/-- Combine witnesses of two successive factors of the path weight. -/
noncomputable def mul {x y : A} (v : MonomialWitness κ x) (w : MonomialWitness κ y) :
    MonomialWitness κ (x * y) where
  Choice := v.Choice × w.Choice
  choiceFintype := inferInstance
  exponents p l := v.exponents p.1 l + w.exponents p.2 l
  evaluates := by
    rw [Fintype.sum_prod_type]
    simp only [labelMonomial, pow_add, Finset.prod_mul_distrib]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    exact congrArg₂ (· * ·) v.evaluates w.evaluates

end MonomialWitness

end NetworkKernel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifEntryWitness
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Monomial witnesses for fixed-motif entries

The successful entry of a local conversion map reads one parameter label
for every repeated base block. Its exponent vector counts these labels
with multiplicity. A failed entry has an empty choice type.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifConversion

open Diagonal NetworkKernel
open scoped Classical

variable {Label : Type} [Fintype Label] {A : Type*} [CommRing A] {u : ℕ}

/-- Number of copies in which the entry reader returns a given parameter label. -/
noncomputable def entryMultiplicity (t : Fin u → Label) (l : Label) : ℕ :=
  ∑ i, if t i = l then 1 else 0

theorem labelMonomial_entryMultiplicity (κ : Label → A) (t : Fin u → Label) :
    labelMonomial κ (entryMultiplicity t) = ∏ i, κ (t i) := by
  unfold entryMultiplicity
  rw [labelMonomial_accumulate]
  apply Finset.prod_congr rfl
  intro i _
  simp [labelMonomial, apply_ite]

end MotifConversion

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordChoices
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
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

/-- A prefix parser with exactly one code per output. The untouched suffix can
contain the choices of all later motifs and compression levels. -/
structure ChoiceReader (α : Type*) where
  /-- Boolean word encoding an individual choice so that the reader can consume it as a prefix. -/
  encode : α → List Bool
  /-- Decode the next choice and return its unconsumed suffix, or fail when the stream has no
  valid choice prefix. -/
  read : List Bool → Option (α × List Bool)
  read_iff : ∀ bits i tail, read bits = some (i, tail) ↔ bits = encode i ++ tail

namespace ChoiceReader

universe u
variable {α : Type u} {β : Type*}

/-- A deterministic choice takes no bits. -/
def single (a : α) (h : ∀ x, x = a) : ChoiceReader α where
  encode _ := []
  read bits := some (a, bits)
  read_iff bits x tail := by simp [h x]

/-- Keep the same concrete reader under a change of indices. -/
def reindex (C : ChoiceReader α) (e : α ≃ β) : ChoiceReader β where
  encode i := C.encode (e.symm i)
  read bits := (C.read bits).map (fun (a, tail) => (e a, tail))
  read_iff bits i tail := by
    constructor
    · intro h
      obtain ⟨⟨a, rest⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simpa using (C.read_iff _ _ _).mp hr
    · intro h
      rw [(C.read_iff _ _ _).mpr h]
      simp

/-- Read the first choice before looking up the next reader. This preserves
multiplicity when two first choices lead to identical continuation data. -/
def sigma {β : α → Type u} (C : ChoiceReader α) (D : ∀ i, ChoiceReader (β i)) :
    ChoiceReader ((i : α) × β i) where
  encode p := C.encode p.1 ++ (D p.1).encode p.2
  read bits := do
    let (i, mid) ← C.read bits
    let (j, tail) ← (D i).read mid
    return (⟨i, j⟩, tail)
  read_iff bits p tail := by
    obtain ⟨i, j⟩ := p
    constructor
    · intro h
      cases hc : C.read bits with
      | none => simp [hc] at h
      | some x =>
        obtain ⟨i', mid⟩ := x
        cases hd : (D i').read mid with
        | none => simp [hc, hd] at h
        | some y =>
          obtain ⟨j', rest⟩ := y
          have he : ((⟨i', j'⟩ : Sigma β), rest) = (⟨i, j⟩, tail) := by simpa [hc, hd] using h
          cases he
          rw [(C.read_iff _ _ _).mp hc, ((D i).read_iff _ _ _).mp hd, List.append_assoc]
    · intro h
      simp only [List.append_assoc] at h
      rw [(C.read_iff _ _ _).mpr h]
      simp [((D i).read_iff ((D i).encode j ++ tail) j tail).mpr rfl]

/-- Reject a candidate which fails the deterministic admission test. -/
def restrict (C : ChoiceReader α) (ok : α → Bool) : ChoiceReader {i // ok i = true} where
  encode i := C.encode i.val
  read bits := do
    let (a, tail) ← C.read bits
    if h : ok a = true then return (⟨a, h⟩, tail) else none
  read_iff bits i tail := by
    constructor
    · intro h
      cases hc : C.read bits with
      | none => simp [hc] at h
      | some x =>
        obtain ⟨a, rest⟩ := x
        by_cases ha : ok a = true
        · have he : ((⟨a, ha⟩ : {i // ok i = true}), rest) = (i, tail) := by simpa [hc, ha] using h
          cases he
          exact (C.read_iff _ _ _).mp hc
        · simp [hc, ha] at h
    · intro h
      rw [(C.read_iff _ _ _).mpr h]
      simp [i.property]

/-- Read a finite ordered list of motifs. Each motif can have its own set of
terms and its own number of supply coordinates. -/
def vector : (d : ℕ) → (A : Fin d → Type*) →
    (∀ i, ChoiceReader (A i)) → ChoiceReader (∀ i, A i)
  | 0, _, _ => single (fun i => nomatch i) (fun _ => funext fun i => nomatch i)
  | d + 1, A, C =>
    let rest := vector d (fun i => A i.succ) (fun i => C i.succ)
    let merge : ((_ : A 0) × ((i : Fin d) → A i.succ)) ≃ ((i : Fin (d + 1)) → A i) :=
      { toFun := fun x => Fin.cons x.1 x.2
        invFun := fun f => ⟨f 0, Fin.tail f⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := Fin.cons_self_tail }
    ((C 0).sigma fun _ => rest).reindex merge

theorem vector_length (d : ℕ) (A : Fin d → Type*) (C : ∀ i, ChoiceReader (A i)) (a : ∀ i, A i) :
    ((vector d A C).encode a).length = ∑ i, ((C i).encode (a i)).length := by
  induction d with
  | zero => simp [vector, single]
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    change ((C 0).encode (a 0) ++ (vector d (fun i => A i.succ) (fun i => C i.succ)).encode (Fin.tail a)).length = _
    rw [List.length_append, ih]
    rfl

theorem vector_encode (d : ℕ) (A : Fin d → Type*) (C : ∀ i, ChoiceReader (A i)) (a : ∀ i, A i) :
    (vector d A C).encode a = (List.ofFn (fun i => (C i).encode (a i))).flatten := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.ofFn_succ]
    change (C 0).encode (a 0) ++ (vector d (fun i => A i.succ) (fun i => C i.succ)).encode (Fin.tail a) = _
    rw [ih]
    rfl

end ChoiceReader

open MotifGrid MotifConversion

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationHistory
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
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

/-- An ordered descriptor list with each of its entries present once. -/
structure Order (I : Type) where
  /-- Number of positions in the descriptor's enumeration. -/
  length : ℕ
  /-- Bijection from descriptor positions to entries, used to visit each entry once in that
  order. -/
  entries : Fin length ≃ I

/-- Read a list of dependent fields or child vertices in descriptor order. -/
def Order.reader {I : Type} (o : Order I) {B : I → Type} (c : ∀ i, ChoiceReader (B i)) :
    ChoiceReader (∀ i, B i) :=
  (ChoiceReader.vector o.length _ (fun j => c (o.entries j))).reindex (Equiv.piCongrLeft B o.entries)

theorem Order.reader_length {I : Type} [Fintype I] (o : Order I) {B : I → Type}
    (c : ∀ i, ChoiceReader (B i)) (x : ∀ i, B i) :
    ((o.reader c).encode x).length = ∑ i, ((c i).encode (x i)).length := by
  unfold reader ChoiceReader.reindex
  dsimp only
  rw [ChoiceReader.vector_length]
  apply Fintype.sum_equiv o.entries
  intro i
  rfl

/-- Read the first factor and then the second, with no separator or tag. -/
def pair {α β : Type} (a : ChoiceReader α) (b : ChoiceReader β) : ChoiceReader (α × β) :=
  (a.sigma fun _ => b).reindex (Equiv.sigmaEquivProd α β)

@[simp] theorem pair_length {α β : Type} (a : ChoiceReader α) (b : ChoiceReader β) (x : α × β) :
    ((pair a b).encode x).length = (a.encode x.1).length + (b.encode x.2).length :=
  List.length_append ..

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationAssembly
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

/-- Enumerate the indices of `Fin n` in increasing order. The position passed to a descriptor
reader is the index itself. -/
def Order.fin (n : ℕ) : Order (Fin n) := ⟨n, Equiv.refl _⟩

/-- Enumerate a pair of ordered sets by dividing a single position among blocks of length
`t.length`. Within the block for an entry of `s`, visit every entry of `t` in order. -/
def Order.prod {I J : Type} (s : Order I) (t : Order J) : Order (I × J) :=
  ⟨s.length * t.length, finProdFinEquiv.symm.trans (s.entries.prodCongr t.entries)⟩

/-- Scanning a descriptor list and retaining just the records in one fiber
preserves the relative order of their numerical identifiers. -/
noncomputable def Order.restrict {I : Type} (s : Order I) (P : I → Prop) [Fintype (Subtype P)] :
    Order (Subtype P) :=
  letI := LinearOrder.lift' (fun x : Subtype P => s.entries.symm x.val)
    (s.entries.symm.injective.comp Subtype.val_injective)
  ⟨Fintype.card _, (Fintype.orderIsoFinOfCardEq _ rfl).toEquiv⟩

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMFlow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Structured finite jump tables for the auxiliary burst RAM

A straight-line instruction, a branch, a sequence and a loop all have
finite sets of instruction labels. A loop introduces one test and a back
edge to that test. Neither the width of a word nor the number of iterations
affects the table size. Compilation maps local labels to ordinary bounded
program counters of the fixed burst RAM template.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {r k : ℕ}

namespace Flow

def unitFin : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := Subsingleton.elim _ i

def link {A B : Type} (f : A → B) (exit : Option B) : Option A → Option B
  | none => exit
  | some a => some (f a)

end Flow
end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedCounterGuessWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native binary-word choice subroutine

Three registers hold the partial value, the weight of the next bit, and zero.
Doubling the weight wraps to zero exactly after the last of the machine word's
bits. The eight-opcode fragment works at every word width, including zero, and
may be embedded at arbitrary program counters with an arbitrary continuation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter.GuessWord

open BurstRAM
open scoped Fin.CommRing

variable {p r k w : ℕ}

/-- Value of a little-endian bit string, independently of the RAM word modulus. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: bs => (finTwoEquiv.symm b).val + 2 * value bs

end PrimedCounter.GuessWord

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelCalendar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online controller for repeated descriptor phases

The finite controller contains the planner tags for an initial sequence and
for one compression block. On each entry it reads the current ordinal and
the total number of phases. A quotient and remainder recover the current
block and its phase. The controller writes the planner tag and returns the address of the
current block header. The subsequent row launch increments the ordinal.
At the total it accepts. The same finite instruction table serves every block count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.LevelCalendar

open BurstRAM
open scoped Fin.CommRing

variable {w d : ℕ}

/-- The initial and repeated tags are operands in the program text. -/
structure Calendar (d : ℕ) where
  /-- Planner tags visited once before the first repeated compression block. -/
  initial : List (Fin d)
  /-- Planner tags traversed in order for each repetition of a compression block. -/
  block : List (Fin d)
  /-- Words reserved per directory row when locating the level headers after the directory. -/
  rowPitch : ℕ
  /-- Number of level-header strides from the start of one compression block to the next. -/
  levelsPerBlock : ℕ

/-- Number of distinct phase slots in the initial sequence and one copy of the repeated block. -/
def Calendar.size (A : Calendar d) := A.initial.length + A.block.length
/-- Number of scheduled phases for the given block count, including the initial phases exactly
once. -/
def Calendar.total (A : Calendar d) (blocks : ℕ) := A.initial.length + blocks*A.block.length
/-- Convert a chronological ordinal to a finite phase slot, using the remainder within the
repeated block after the initial sequence. -/
def Calendar.phase (A : Calendar d) (j : ℕ) :=
  if j < A.initial.length then j else A.initial.length + (j-A.initial.length)%A.block.length
/-- The zero-based block number containing a repeated phase, with initial phases assigned to
block zero. -/
def Calendar.level (A : Calendar d) (j : ℕ) :=
  if j < A.initial.length then 0 else (j-A.initial.length)/A.block.length

/-- The planner tag at a phase slot in the concatenation of the initial sequence and one
repeated block. -/
def Calendar.planner (A : Calendar d) (i : Fin A.size) : Fin d :=
  (A.initial ++ A.block)[i.val]'(by simpa [Calendar.size] using i.isLt)

/-- Number of native calendar instruction labels, with 31 shared rows and three lookup rows per
phase slot. -/
abbrev PCs (A : Calendar d) := 31 + A.size*3
def labels (A : Calendar d) : Fin 31 ⊕ (Fin A.size × Fin 3) ≃ Fin (PCs A) :=
  ((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv
def head (A : Calendar d) (i : Fin 31) := labels A (.inl i)
def slot (A : Calendar d) (i : Fin A.size) (q : Fin 3) := labels A (.inr (i,q))
def lookup (A : Calendar d) (n : ℕ) :=
  if h : n < A.size then slot A ⟨n,h⟩ 0 else head A 25

/-- Enough bits to represent the tags, phase indices, row pitch and number
of levels per block. The level size is read from RAM. -/
def literalWidth (A : Calendar d) := Nat.clog 2 (A.size+d+A.rowPitch+A.levelsPerBlock+2)

/-- Stage zero launches the row, the next stages are the data workers,
and the calendar follows them. The recipe tags follow the calendar in
initial-then-block order. -/
def recipeCalendar (workers initial phases rowPitch levelsPerBlock : ℕ) :
    Calendar (workers+1+(initial+phases)) where
  initial := List.ofFn fun i : Fin initial ↦ (i.castAdd phases).natAdd (workers+1)
  block := List.ofFn fun i : Fin phases ↦ (i.natAdd initial).natAdd (workers+1)
  rowPitch := rowPitch
  levelsPerBlock := levelsPerBlock

theorem recipe_tag (workers initial phases rowPitch levelsPerBlock : ℕ)
    (i : Fin (recipeCalendar workers initial phases rowPitch levelsPerBlock).size) :
    ((recipeCalendar workers initial phases rowPitch levelsPerBlock).planner i).succ.val = workers+2+i.val := by
  unfold Calendar.planner
  simp only [recipeCalendar, Fin.val_succ]
  by_cases h : i.val < initial
  · rw [List.getElem_append_left (by simpa using h)]
    simp
    omega
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
    simp
    omega

end CompressorRecords.Schedule.LevelCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnline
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

open BurstRAM
open scoped Fin.CommRing

variable {d initial phases w : ℕ}

/-- Total number of linked online stages, including a launcher, the data workers, a calendar
and the row recipes. -/
abbrev N (d q : ℕ) := (d+1)+(q+1)

/-- Stage zero, where the controller snapshots the directory row and launches its data worker. -/
def launchIndex (d q : ℕ) : Fin (N d q) := (0 : Fin (d+1)).castAdd (q+1)
/-- The linked stage of a data worker, immediately following the launcher in catalog order. -/
def workerIndex (q : ℕ) (i : Fin d) : Fin (N d q) := i.succ.castAdd (q+1)
/-- The stage after the data-worker bank that selects the next planner recipe. -/
def calendarIndex (d q : ℕ) : Fin (N d q) := (0 : Fin (q+1)).natAdd (d+1)
/-- The linked stage of a row-building recipe, numbered after the calendar. -/
def recipeIndex (d : ℕ) {q : ℕ} (j : Fin q) : Fin (N d q) := j.succ.natAdd (d+1)

/-- The continuation on stage acceptance. A completed worker goes to the calendar and a
completed recipe goes to the launcher. -/
def handoff (d q : ℕ) : Fin (N d q) → Option (Fin (N d q)) :=
  Fin.addCases (Fin.cons none (fun _ ↦ some (calendarIndex d q))) (Fin.cons none (fun _ ↦ some (launchIndex d q)))

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMChoices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing the internal primed bits of Section 11

The first pass visits the `2Rn` endpoint positions in flattened address order. At
the designated endpoint of each shared bit it branches once and writes that choice
to scratch. All initial memory outside those writes is preserved. No consistency
test on a primed sorting or successor message is part of this pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {N w : ℕ}

/-- Control for the single call associated to a position. -/
inductive CellControl
  | visit
  | emit (bit : Bool)
  | done

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordSlots
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recording the two slot numbers of each surviving arc

In the third scan of Appendix E, each new position receives two lists of
actual arc identifiers, one for each orientation. Translating the original
CD source to lane zero gives the integer key used by the packed graph.
Each key occurs once per incidence list. Counting smaller keys in that list
therefore computes the same slot number as sorting. The two ranks occupy
separate fields at a common absolute arc address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Slots

open Compression Compression.PackingData BurstRAM

/-- The list at one endpoint after the arc-generation scan, in visitation order. -/
structure IncidentRow {E S : Type*} (endpoint : E → S) (s : S) where
  /-- The duplicate-free list of all arc identifiers incident at the row's specified endpoint. -/
  ids : List E
  nodup : ids.Nodup
  complete : ∀ a, a ∈ ids ↔ endpoint a = s

variable {V H Tag L : Type*} {d c N J nL : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (subdiv : Fin 4 → ℕ)

/-- The radix of the unconsumed-lane-independent relative key. -/
abbrev keyCount (N J d c : ℕ) (subdiv : Fin 4 → ℕ) :=
  4 * ((N * (J * (d * (2 ^ c * d)))) * ∑ t, subdiv t)

variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J)

/-- Two directly addressed endpoint fields for each generated actual arc. -/
def endpointAddress {E : Type*} {B : ℕ} (arc : E ↪ Fin B) : E × Fin 2 ↪ Fin (B * 2) :=
  (arc.prodMap (Equiv.refl (Fin 2)).toEmbedding).trans finProdFinEquiv.toEmbedding

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotAddresses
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

open Compression Compression.PackingData

variable {V H Tag L : Type*} {d c N J nL : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL) (pad : ℕ)

/-- Size of the address space for surviving slot records, including unused genuine candidate
addresses and all dummy slots. -/
abbrev RecordCount (N J nL d c pad : ℕ) (subdiv : Fin 4 → ℕ) :=
  keyCount N J d c subdiv * nL + (N * (J * nL)) * pad

def pairCode {A B : Type*} {a b : ℕ} (f : A ≃ Fin a) (g : B ≃ Fin b) : A × B ≃ Fin (a * b) :=
  (f.prodCongr g).trans finProdFinEquiv

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordering actual compressor arc records at each endpoint

In a single endpoint fiber the high-order relative key already distinguishes
all genuine arcs. Hence adding the absolute lane as a low-order address digit
preserves their order. The padding records come afterwards, in dummy-number
order at the unique dummy source for this fiber.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Slots

open Compression Compression.PackingData

variable {V H Tag L : Type*} {d c N J nL pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

noncomputable def allIncident {E S : Type*} [Fintype E] [DecidableEq S] (endSite : E → S) (s : S) :
    IncidentRow endSite s := by
  let fiber := Finset.univ.filter (fun e ↦ endSite e = s)
  exact ⟨fiber.toList, fiber.nodup_toList, fun _ ↦ by simp [fiber]⟩

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotSchedule
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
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

open BurstRAM

/-- Numeric endpoint field space and the selected owners for the current layout. -/
structure Directory (E : Type*) (A B : ℕ) where
  /-- Inject each genuine or dummy endpoint field into its absolute address in the candidate
  range. -/
  address : E ↪ Fin A
  /-- Decode an absolute candidate address to its endpoint field when occupied, returning none
  for a hole. -/
  decode : Fin A → Option E
  decode_eq_some : ∀ i e, decode i = some e ↔ address e = i
  /-- Real owner row to which an endpoint field is assigned under the chosen layout. -/
  owner : E → Fin B

variable {E : Type*} {A B w : ℕ} (D : Directory E A B)

/-- Allocate an auxiliary row for each unoccupied address. Its count is at most one. -/
def Directory.destination (a : Fin A) : Fin (B + A) :=
  finSumFinEquiv ((D.decode a).elim (.inr a) (fun e ↦ .inl (D.owner e)))

/-- Number fields first by their row owner and then by increasing numeric
field address within the row. Every real row has the fixed degree `deg`. -/
noncomputable def sortedFields [Fintype E] (deg : ℕ) (hc : ∀ b, Fintype.card {e // D.owner e = b} = deg) :
    E ≃ Fin (B * deg) :=
  let := LinearOrder.lift' D.address D.address.injective
  ((Equiv.sigmaFiberEquiv D.owner).symm.trans (Equiv.sigmaEquivProdOfEquiv fun b ↦
    (Fintype.orderIsoFinOfCardEq {e // D.owner e = b} (hc b)).symm.toEquiv)).trans finProdFinEquiv

/-- The contiguous real rows have this concrete rectangular address order. -/
theorem sortedFields_val [Fintype E] (deg : ℕ) (hc : ∀ b, Fintype.card {e // D.owner e = b} = deg) (e : E) :
    (sortedFields D deg hc e).val =
      Fintype.card {x // D.owner x = D.owner e ∧ D.address x < D.address e} + deg * (D.owner e).val := by
  let := LinearOrder.lift' D.address D.address.injective
  let F := {x // D.owner x = D.owner e}
  let label := (Fintype.orderIsoFinOfCardEq F (hc (D.owner e))).symm
  let a : F := ⟨e,rfl⟩
  let ordered := label.toEquiv.subtypeEquiv (p := fun x : F ↦ x < a)
    (q := fun j : Fin deg ↦ j.val < (label a).val) (fun x ↦ by change x < a ↔ label x < label a; simp)
  let members : {x : F // x < a} ≃ {x // D.owner x = D.owner e ∧ D.address x < D.address e} :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  change (label a).val + _ = _
  congr 1
  rw [← Fintype.card_fin_lt_of_le (label a).isLt.le, ← Fintype.card_congr ordered, Fintype.card_congr members]

end CompressorRecords.SlotSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerDecode
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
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

open Compression Compression.PackingData

variable {V H Tag L : Type*} {d c N J nL pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- Cardinality of the old outgoing arc space with the remaining lane suppressed. -/
abbrev oldBaseArcCount (N J d c : ℕ) := N * (J * (d * (2 ^ c * d)))

def digitPair {A B : Type*} {a b : ℕ} (f : A ≃ Fin a) (g : B ≃ Fin b) : A × B ≃ Fin (a*b) :=
  (f.prodCongr g).trans finProdFinEquiv

/-- Mixed-radix coordinates of a genuine candidate arc, consisting of edge type, old base arc,
subdivision, and absolute lane. -/
abbrev GenuineDigits (N J nL d c : ℕ) (subdiv : Fin 4 → ℕ) :=
  ((Fin 4 × Fin (oldBaseArcCount N J d c)) × Fin (∑ t, subdiv t)) × Fin nL

def genuineIndex : GenuineDigits N J nL d c subdiv ≃ Fin (keyCount N J d c subdiv * nL) :=
  (digitPair (digitPair finProdFinEquiv (Equiv.refl (Fin (∑ t, subdiv t)))) (Equiv.refl (Fin nL))).trans
    (finCongr (by unfold keyCount oldBaseArcCount; ac_rfl))

/-- In order, the role-edge type, old base arc number, subdivision and absolute lane. -/
def genuineDigits (a : Fin (keyCount N J d c subdiv * nL)) : GenuineDigits N J nL d c subdiv :=
  (genuineIndex subdiv).symm a

open SlotSchedule

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwners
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

open BurstRAM

variable {w : ℕ}

/-- The decoded side, role edge type, subdivision, and absolute old arc used to classify one
genuine candidate field. -/
structure Digits (α : Type) where
  /-- Endpoint bit of the candidate field, zero for the outgoing side and one for the incoming
  side. -/
  side : α
  /-- Index of the role edge type used to select the endpoint roles and subdivision limit. -/
  edgeType : α
  /-- Candidate subdivision index to compare with the selected edge type's subdivision count. -/
  subdivision : α
  /-- Absolute old arc index, with the residual lane as its least significant digit. -/
  oldArc : α

/-- Natural-number decoding in the same mixed radices as the genuine arc address. -/
def natDigits (lanes subdivisions oldBases field : ℕ) : Digits ℕ :=
  let arc := field / 2
  let key := arc / lanes
  let typeAndBase := key / subdivisions
  ⟨field % 2, typeAndBase / oldBases, key % subdivisions,
    (typeAndBase % oldBases) * lanes + arc % lanes⟩

end CompressorRecords.SlotOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandRAM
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

open BurstRAM
open scoped Fin.CommRing

variable {w : ℕ}

/-- The demand record of an old arc, storing its packed A, B and D site numbers and the CD
indicator. -/
structure Roles (α : Type) where
  /-- Packed source site of the bundle assigned to the thin C endpoint on a CD arc. -/
  A : α
  /-- Packed target site of the bundle assigned to the thin C endpoint on a CD arc. -/
  B : α
  /-- Packed site selected by the placement for the opposite, D endpoint on a CD arc. -/
  D : α
  /-- The CD indicator, set to one unless both endpoints of the old arc are thick. -/
  cd : α

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandScan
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

open BurstRAM
open scoped Fin.CommRing

variable {w : ℕ}

/-- Select a field from a demand record in storage order A, B, D, CD. -/
def Roles.field {α : Type} (r : Roles α) (t : Fin 4) : α := ![r.A,r.B,r.D,r.cd] t

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorChoiceRAM
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native RAM admission for a compressor motif

Appendix E scans the outer indices of Theorem 6.1 in supply-edge order. This
finite instruction table reads each coordinate as a full machine word, checks
its cap, stores the payload, and accumulates the cleared quadratic score. Both
valid and rejected prefixes can be embedded in larger native programs. For a
complete call the successful streams are exactly the encodings admitted by
the motif inequality. The complete call reads the repetition count from persistent state and
computes its cap and energy limit using fixed motif coefficients.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM PrimedInputRAM
open PrimedCounter.GuessWord

namespace MotifChoiceRAM

variable {w d p : ℕ}

/-- Registers 0–2 implement the word reader, register 3 holds the exclusive
coordinate cap, register 4 the running energy, and register 5 the exclusive
energy limit. The following registers retain the complete guessed vector. -/
def low (d : ℕ) (i : Fin 6) : Fin (6 + d) := i.castAdd d

/-- Register retaining guessed supply coordinate `i`, after the six reader and score registers. -/
def slot (i : Fin d) : Fin (6 + d) := i.natAdd 6

def reader (d : ℕ) : Fin 3 ↪ Fin (6 + d) :=
  (Fin.castAddEmb 3).trans (Fin.castAddEmb d)

@[simp] theorem low_eq_low {i j : Fin 6} : low d i = low d j ↔ i = j :=
  (Fin.castAddEmb d).injective.eq_iff

@[simp] theorem slot_eq_slot {i j : Fin d} : slot i = slot j ↔ i = j :=
  (Fin.natAddEmb 6).injective.eq_iff

@[simp] theorem low_ne_slot (i : Fin 6) (j : Fin d) : low d i ≠ slot j := by
  intro h
  have h' := congrArg Fin.val h
  change i.val = 6 + j.val at h'
  omega

@[simp] theorem slot_ne_low (i : Fin 6) (j : Fin d) : slot j ≠ low d i := (low_ne_slot i j).symm

theorem outside_reader (i : Fin 6) (hi : 3 ≤ i.val) : low d i ∉ Set.range (reader d) := by
  rintro ⟨j,h⟩
  have h' := congrArg Fin.val h
  change j.val = i.val at h'
  omega

theorem slot_outside (i : Fin d) : slot i ∉ Set.range (reader d) := by
  rintro ⟨j,h⟩
  exact low_ne_slot (j.castAdd 3) i h

end MotifChoiceRAM
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorChoiceGrid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native lookup of the rounded demand-grid point

For a fixed rational grid, the public data list the address offsets and the
two cleared coefficients of every comparison. The instruction table reads the
demand widths, tests each row in order and returns the first covering index.
The table length is the sentinel for a failed search.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GridRAM

open BurstRAM PrimedInputRAM MotifAdmission
open scoped Fin.CommRing

variable {D : Type*} {d t w : ℕ}

def slot (j : Fin t) (i : Fin d) (f : Fin 3) : Fin (t*d*3) :=
  finProdFinEquiv (finProdFinEquiv (j,i), f)

end CompressorRecords.GridRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPayloadWrite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Writing the selected motif payload to descriptor memory

The incoming persistent word gives the base of a contiguous descriptor. The
admission block receives the prepared registers of the motif choice reader.
After admission, the write block copies every supply coordinate, in order,
from its retained register to an external memory word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PayloadWrite

open BurstRAM PrimedInputRAM
open PrimedCounter.GuessWord MotifChoiceRAM
open scoped Fin.CommRing

variable {w n p : ℕ}

theorem low_ne : low n 1 ≠ low n 0 := fun h =>
  (by decide : (1 : Fin 6) ≠ 0) ((Fin.castAddEmb n).injective h)

end CompressorRecords.PayloadWrite

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedScore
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

open Compression ShrinkEnergy MotifConversion BurstRAM PairSimulation.LocalHistory
open scoped Classical

variable {k : Type*}
  [_root_.Field k]
variable {a g w : ℕ}

/-- The contiguous supply coordinate of one layout and role edge. -/
def coordinate (l : Bool) (t : Fin 4) : Fin 8 := finProdFinEquiv (finTwoEquiv.symm l,t)

end CompressorRecords.SelectedScore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshNewSlots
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

open BurstRAM
open Compression Compression.Refresh Compression.DegreeRefresh

variable {bits : ℕ}

/-- The local index is zero for the external slot, an expander-edge number
for an internal slot, and a padding-copy number for a padding slot. -/
inductive Kind where | external | expander | padding

section Graph

variable {V H L : Type} {n r D dH d₀ : ℕ}
variable (vertices : V ≃ Fin n) (lanes : L ≃ Fin r)

/-- The external directory enumerates the base arc before the residual lane. -/
def sites : (V × L) × Fin D ≃ Fin (n * D * r) :=
  let base := (vertices.prodCongr (Equiv.refl (Fin D))).trans finProdFinEquiv
  promotedSites.trans ((base.prodCongr lanes).trans finProdFinEquiv)

/-- The endpoint identifiers range bijectively over the refreshed half-slots. -/
def arcs : ActualArc V L D d₀ ≃ Fin (n * D * r * d₀) :=
  let site := promotedSites.symm.trans (sites (D := D) vertices lanes)
  (site.prodCongr (Equiv.refl _)).trans finProdFinEquiv

open MotifGrid MotifConversion SpectralGeometry

end Graph


/-- The three output words of a visit. -/
inductive Column where | outgoing | incoming | width

end CompressorRecords.PortRefresh.NewSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleGather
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

open Compression Compression.PackingData BurstRAM
open Slots

variable {V H Tag L : Type} {A n d c w N J : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w)

def incident {E S : Type*} {m : ℕ} {port : E → S} {b : S}
    (order : Fin m ≃ {e // port e = b}) : IncidentRow port b where
  ids := List.ofFn fun i ↦ (order i).val
  nodup := List.nodup_ofFn_ofInjective (Subtype.val_injective.comp order.injective)
  complete e := by
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩; exact (order i).prop
    · intro he; exact ⟨order.symm ⟨e,he⟩,congrArg Subtype.val (order.apply_symm_apply _)⟩

end CompressorRecords.BundleGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceAdjacency
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native construction of both endpoint directories for copy slices

Scan the rectangular output frames of Appendix E in row-major order. A nonempty
frame appends its identifier to the row for its source and the row for its
target. The stored counts delimit the meaningful portions of both directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM

open BurstRAM

variable {w : ℕ}

/-- Number of nonempty frames in a contiguous part of the scan. -/
def adjNonempty (length : ℕ → ℕ) (k steps : ℕ) : ℕ :=
  ((List.range' k steps).filter fun t => length t ≠ 0).length

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceSchedule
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

open BurstRAM Compression.PackingData

/-- Descriptor at a numerical array index. The default width occurs only
outside the array and is never read by a scheduled visit. -/
def fieldAt (ws : List ℕ) (i : ℕ) : Field :=
  ⟨i, (ws.take i).sum, ws[i]?.getD 0⟩

/-- Read the pair whose row-major index is `k`. -/
def pairAt (old new : List ℕ) (k : ℕ) : Field × Field :=
  (fieldAt old (k / new.length), fieldAt new (k % new.length))

/-- Copy interval for the `k`th old/new field pair in source-major order. -/
def sliceAt (old new : List ℕ) (k : ℕ) : CopySlice :=
  let p := pairAt old new k
  copySlice p.1.start p.1.width p.2.start p.2.width

/-- Number of records emitted among the first `t` candidate visits,
starting with persistent index `k`. -/
def emitted (old new : List ℕ) (k t : ℕ) : ℕ :=
  ((List.range' k t).map (pairAt old new)).countP (fun p => (intersectFields p).isSome)

variable {w : ℕ}

open SliceRAM

/-- First frame after the two totals, the incidence counts and the prefix arrays. -/
def frameHead (B m n : ℕ) := B + 2 + 2*m + 2*n

/-- Last exclusive workspace address. Each pair reserves three frame cells
and one reference slot in each of the two endpoint directories. -/
def stop (B m n : ℕ) := frameHead B m n + 5*(m*n)

def adjNumbers (B m n : ℕ) : Fin 7 → ℕ :=
  let a := frameHead B m n
  ![n, m, a, B+2, a+3*(m*n), B+2+m, a+4*(m*n)]

end CompressorRecords.SliceSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBaseLookup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extracting the base target and lane displacement from the endpoint arrays

The packed graph is a lift. At source lane zero the destination lane is the
base arc displacement. Unpacking the destination rectangular slot therefore
recovers both base-table words needed by the next substep, for real and dummy
arcs alike.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotSchedule

open Compression Compression.PackingData Slots BurstRAM

variable {V H Tag L : Type*} {d c N J nL pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- Numeric order of the next graph's packed bases and their outgoing slots. -/
def baseIndex {degree : ℕ} : (V × Tag) × Fin degree ≃ Fin ((N*J)*degree) :=
  ((((vertices.prodCongr tags).trans finProdFinEquiv).prodCongr (Equiv.refl _))).trans finProdFinEquiv

/-- Linear index of a packed base vertex, with its tag index as the low digit. -/
def packedCode (b : V × Tag) : Fin (N*J) := finProdFinEquiv (vertices b.1, tags b.2)

/-- Source rectangular slot at lane zero, computed from the base arc's
numeric index by quotient and remainder. -/
def laneZeroRow (degree laneCount i : ℕ) : ℕ := (i/degree)*laneCount*2*degree + i%degree

/-- Decode a packed incoming rectangular index into the base arc and lane. -/
def unpackBaseTarget (degree laneCount rect : ℕ) : ℕ × ℕ :=
  let site := rect / degree / 2
  (site/laneCount*degree + rect%degree, site%laneCount)

end CompressorRecords.SlotSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotLevel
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

open Compression Compression.PackingData Slots SlotSchedule SlotOwners
open BurstRAM

/-- Counts at a shrinking level. The four subdivisions are chosen for the new degree. -/
structure Shape where
  /-- Number of old base vertices whose tags form the next level's packed base vertices. -/
  bases : ℕ
  /-- Number of tag values per old base vertex in the packed graph. -/
  tags : ℕ
  /-- Number of residual lanes over each packed base vertex. -/
  lanes : ℕ
  /-- Degree of the input slot graph used to enumerate the old arc records. -/
  oldDegree : ℕ
  /-- Number of bits in an old position's color mask. -/
  colors : ℕ
  /-- Number of surviving subdivisions for each of the four role edge types. -/
  subdivisions : Fin 4 → ℕ
  /-- Target degree of the next graph after padding with dummy slots. -/
  newDegree : ℕ

/-- Source tables selected by the current branch and the start of fresh scratch space. -/
structure Heads where
  /-- Start of the old arc records containing three role sites and a CD indicator for each arc. -/
  oldArc : ℕ
  /-- Start of the eight-entry table selecting a source and target role for each edge type. -/
  role : ℕ
  /-- Start of the four published subdivision counts indexed by edge type. -/
  subdivisions : ℕ
  /-- Start of the table of cyclic tag successors used to choose dummy target sites. -/
  nextSite : ℕ
  /-- First fresh word for constructing the endpoint owner, count, row, and inverse tables. -/
  scratch : ℕ

variable (s : Shape) (h : Heads)

/-- Number of packed sites across all base vertices, tags, and residual lanes. -/
def sites := s.bases*(s.tags*s.lanes)

/-- Number of endpoint fields scanned in the genuine candidate range, counting both ends even
for candidates that decode to holes. -/
def genuineCount := (keyCount s.bases s.tags s.oldDegree s.colors s.subdivisions * s.lanes)*2
/-- Number of real endpoint owners, with separate outgoing and incoming rows at each packed
site. -/
def owners := sites s*2
/-- Number of outgoing slots over packed base vertices, before lifting the matching to residual
lanes. -/
def baseArcs := s.bases*s.tags*s.newDegree

/-- Pass order used by the descriptor controller. -/
inductive Phase where
  | genuineOwners | dummyOwners | appendFields | invertFields | baseMatching
  deriving DecidableEq

/-- Number of public parameter words required by the worker for each slot phase. -/
abbrev arity : Phase → ℕ
  | .genuineOwners => 8
  | .dummyOwners => 3
  | .appendFields | .baseMatching => 6
  | .invertFields => 2

end CompressorRecords.SlotLevel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationFinalBits
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scan of the final arc bits

After the compression descriptors have supplied the total width, the burst
starts at the exclusive upper address of the final bit array. Each data call
decrements this cursor, makes one binary choice, writes its value at the new
cursor and returns that cursor. The lower address is fixed public data, so
the same instruction table works for every selection of compression terms.
The reads at the two incident positions use the same prefix-sum address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.FinalBits

open BurstRAM PrimedInputRAM
open scoped Fin.CommRing

variable {w p r k : ℕ}
  {pc : Fin 10 → Fin p}
  {reg : Fin 2 ↪ Fin r}
  {base : Fin k}
  {done : Fin p}

variable {E : ℕ} (width : Fin E → ℕ)

/-- Edge number and offset address a single contiguous bit array. -/
def index (e : Fin E) (j : Fin (width e)) : Fin (∑ e, width e) :=
  finSigmaFinEquiv ⟨e,j⟩

end PairSimulation.FinalBits

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationEndpointBits
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading a final arc inside a vertex call

The five-opcode loop reads a contiguous final arc from external memory and
copies its bits into the private tape of the current vertex. It can be entered
at each source or target incidence with new interval bounds. Its continuation
keeps all private cells outside that interval, and the external memory and
branch stream are available to the rest of the vertex expansion.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.EndpointBits

open BurstRAM FinalBits PrimedInputRAM
open scoped Fin.CommRing

variable {w p r k : ℕ}

variable {pc : Fin 5 → Fin p}
  {reg : Fin 5 ↪ Fin r}
  {done : Fin p}

variable {E : ℕ} (width : Fin E → ℕ)

/-- Beginning of an arc relative to the lower address of the bit array. -/
def offset (e : Fin E) : ℕ := ∑ i : Fin e, width (Fin.castLE e.isLt.le i)

end PairSimulation.EndpointBits

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalRows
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

open BurstRAM NetworkKernel LocalHistory Compression
open scoped Fin.CommRing

/-- A layer in numerical site order. Child identifiers refer to the preceding
layer's site numbers, before translation to absolute word addresses. -/
structure Layer where
  /-- Number of site rows in a single DFS layer. -/
  count : ℕ
  /-- The list of old-site child ordinals for each row of this layer. -/
  ids : Fin count → List ℕ

/-- The initial cursor layer with one childless DFS row per site in the chosen initial order. -/
def leafLayer {I : Type} (initial : Order I) : Layer := ⟨initial.length, fun _ => []⟩

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}

variable {w : ℕ}

/-- Total row storage has a fixed number of words per position at each layer. -/
def words (cap : ℕ) (layers : List Layer) : ℕ := (cap + 2) * (layers.map Layer.count).sum

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalNativeRows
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

theorem restrict_mono (o : Order I) (P : I → Prop) [Fintype (Subtype P)] :
    StrictMono fun j => o.entries.symm ((o.restrict P).entries j).val := by
  let _ := LinearOrder.lift' (fun x : Subtype P => o.entries.symm x.val)
    (o.entries.symm.injective.comp Subtype.val_injective)
  exact (Fintype.orderIsoFinOfCardEq (Subtype P) rfl).strictMono

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkPreimages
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

open BurstRAM Compression
open PairSimulation.LocalHistory PairSimulation.TraversalRows
open scoped Classical

variable {a g w : ℕ}

/-- Number of old children per packed site in either layout, equal to the number of color masks
times the degree. -/
abbrev capacity (a : ℕ) := 2^(Shrink.colors a) * 2^a

end CompressorRecords.ShrinkPreimages

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeArguments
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

open BurstRAM Compression LocalHistory CompressorRecords
open scoped Fin.CommRing

/-- The private argument interval of a node is indexed by its absolute DFS address. -/
structure Arena where
  /-- Private memory address from which the per-node half-wire argument intervals are
  allocated. -/
  start : ℕ
  /-- Distance in private words between the starts of argument intervals for consecutive
  descriptor addresses. -/
  stride : ℕ

/-- Starting address of the private argument interval for an absolute descriptor address,
obtained by scaling the address by the arena stride. -/
def Arena.base (A : Arena) (node : ℕ) : ℕ := A.start + node * A.stride

end PairSimulation.NodeArguments

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationMapLookup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native fixed-table lookups for motif maps

The code compares the supplied fields with fixed public words. On the first
matching row it loads the corresponding selector or label ordinal. Reaching
the end of the table transfers control to the rejecting instruction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.MapLookup

open BurstRAM PrimedCounter.GuessWord PrimedInputRAM

variable {ι X : Type*} {w p r k : ℕ}


section Label

open MotifGrid MotifConversion

variable {J D S : Type} [Fintype J] [Fintype D] [Fintype S]
variable {src dst : D → J}

variable {K : Type}
  [Field K]
  {p₀ : D → ℚ}
  {q₀ : S → ℚ}
  {H H' : ℝ}
  (j : J)

/-- An endpoint field used in matrix-row lookup. The sum distinguishes demand from supply
edges, and the Boolean selects the source or target endpoint. -/
abbrev LabelField (D S : Type) := (Bool × D) ⊕ (Bool × S)

end Label

end PairSimulation.MapLookup

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationNodeFieldSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word capacity of the private DFS argument frames

Section 13 indexes a private argument interval by the absolute address of its
DFS row. The row lies in the selected branch's descriptor region, while the
stride only needs to accommodate the two sets of half-wire fields of a single
site. Bounding both before choosing the branch gives a live-word bound on the
product of row address and stride, including all offsets used by the map
entry readers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments

open CursorBounds CursorNetwork Compression CompressorRecords TraversalRows Filter
open MotifConversion MotifGrid

variable {a g : ℕ}

/-- Reserve both sets of numbered half-wires using the fixed schedule's
maximum degree and an upper bound on every selected width. -/
def frameStride (degree width : ℕ) : ℕ := 2 * degree * width + 1

end PairSimulation.NodeArguments

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalRoles
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing local vertex visits by their actual compressor pass

A cursor input is visited as a leaf. Each later descriptor belongs to the
output of a particular selected shrinking or refresh pass. Its tag comes from
that pass's origin before the state and its term are erased to a history.
The resulting tagged layers retain the same order and placement fibers as the
selected local parsers used by the native depth-first traversal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRoles

open CompressorRecords Compression LocalHistory TraversalRows BurstRAM
open scoped Fin.CommRing

/-- The three cases of a vertex visit. -/
inductive Role where
  | cursor
  | shrink
  | refresh
  deriving DecidableEq

/-- Numerical DFS dispatch tag, assigning zero to a cursor leaf, one to a shrink, and two to a
refresh. -/
def Role.code : Role → ℕ
  | .cursor => 0
  | .shrink => 1
  | .refresh => 2

end PairSimulation.TraversalRoles

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadata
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

open BurstRAM RowRecipe
open scoped Fin.CommRing

/-- The kind of compressor pass that produced a traversal layer. -/
inductive Role | shrink | refresh deriving DecidableEq

/-- Numerical role tag stored in the successor header, one for shrinking and two for refresh. -/
def Role.code : Role → ℕ | .shrink => 1 | .refresh => 2

variable {w : ℕ}

/-- Data values supplied by the physical child-directory implementation at this substep. -/
structure Placement where
  /-- Number of output sites indexing the completed placement directory. -/
  newSites : ℕ
  /-- Natural base address of the column recording the owner of each old site. -/
  owner : ℕ
  /-- Natural base address of the column recording the number of children of each output site. -/
  count : ℕ
  /-- Natural base address of the fixed-stride child-identifier rows. -/
  row : ℕ
  /-- Number of child identifiers reserved in each output site's row. -/
  cap : ℕ

/-- The twelve metadata words at offsets 15 through 26, including the DFS stride, argument
frame, incidence pointers and child directory. -/
def payload (recordLimit slotDegree degree n actualIn width oldSites : ℕ) (x : Placement) : Fin 12 → ℕ :=
  ![recordLimit+2,degree,n,PairSimulation.NodeArguments.frameStride slotDegree n,actualIn,width,
    oldSites,x.newSites,x.owner,x.count,x.row,x.cap]

open PairSimulation.TraversalRoles PairSimulation.TraversalRows

end CompressorRecords.BlockMetadata

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorker
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed native worker for a strided motif scan

One call starts at the current motif ordinal. Its address prelude_ multiplies
the ordinal by each of the two strides. The grid search, repetition routine
and payload writer have disjoint reset register banks. Between them two native
stores save the grid and repetition results in the row just computed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM PrimedInputRAM PrimedCounter
open scoped Fin.CommRing

variable {w n g r k : ℕ}

/-- Total private register count for the address prelude_, grid search, repetition routine, and
payload writer. -/
abbrev Registers (n : ℕ) := 7 + (8 + (8 + (6+n)))
/-- Total public operand count for the address, grid, repetition, and payload banks. -/
abbrev Ports (g r k : ℕ) := 4 + (g + (r+k))

/-- Embed the address prelude's seven registers at the start of the fused worker's register
bank. -/
def headReg (n : ℕ) := Fin.castAddEmb (8+(8+(6+n))) (n := 7)
/-- Embed the grid search's eight registers immediately after the address prelude's registers. -/
def gridReg (n : ℕ) := (Fin.castAddEmb (8+(6+n)) (n := 8)).trans (Fin.natAddEmb 7)
/-- Embed the repetition routine's eight registers after the grid search's register bank. -/
def repReg (n : ℕ) := ((Fin.castAddEmb (6+n) (n := 8)).trans (Fin.natAddEmb 8)).trans (Fin.natAddEmb 7)
/-- Embed the payload writer's registers in the final block of the fused worker's register
bank. -/
def payloadReg (n : ℕ) := ((Fin.natAddEmb 8 (m := 6+n)).trans (Fin.natAddEmb 8)).trans (Fin.natAddEmb 7)

/-- Index the two base addresses and two strides in the worker's public operand bank. -/
def addrPort : Fin 4 → Fin (Ports g r k) := Fin.castAdd _
/-- Index the grid-search operands immediately after the four address operands. -/
def gridPort : Fin g → Fin (Ports g r k) := Fin.natAdd 4 ∘ Fin.castAdd _
/-- Index the repetition routine's operands after the address and grid operands. -/
def repPort : Fin r → Fin (Ports g r k) := Fin.natAdd 4 ∘ Fin.natAdd g ∘ Fin.castAdd k
/-- Index the payload writer's operands in the final block of public words. -/
def payloadPort : Fin k → Fin (Ports g r k) := Fin.natAdd 4 ∘ Fin.natAdd g ∘ Fin.natAdd r

theorem head_left {j : Fin 7} {i : Fin 8} : gridReg n i ≠ headReg n j := by
  intro h; have := congrArg Fin.val h; change 7+i.val = j.val at this; omega

theorem grid_left {i j : Fin 8} : repReg n i ≠ gridReg n j := by
  intro h; have := congrArg Fin.val h; change 7+(8+i.val) = 7+j.val at this; omega

theorem head_rep {i : Fin 8} {j : Fin 7} : repReg n i ≠ headReg n j := by
  intro h; have := congrArg Fin.val h; change 7+(8+i.val) = j.val at this; omega

theorem payload_head {i : Fin (6+n)} {j : Fin 7} : payloadReg n i ≠ headReg n j := by
  intro h; have := congrArg Fin.val h; change 7+(8+(8+i.val)) = j.val at this; omega

theorem payload_grid {i : Fin (6+n)} {j : Fin 8} : payloadReg n i ≠ gridReg n j := by
  intro h; have := congrArg Fin.val h; change 7+(8+(8+i.val)) = 7+j.val at this; omega

theorem payload_rep {i : Fin (6+n)} {j : Fin 8} : payloadReg n i ≠ repReg n j := by
  intro h; have := congrArg Fin.val h; change 7+(8+(8+i.val)) = 7+(8+j.val) at this; omega

theorem outRange {a b : Type*} {f : a → b} {y : b} (h : ∀ i, f i ≠ y) :
    y ∉ Set.range f := fun ⟨i,hi⟩ => h i hi

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerScan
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

open BurstRAM PrimedInputRAM MotifGrid MotifConversion
open scoped Fin.CommRing

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J}
  {p : D → ℚ}
  {q : S → ℚ}
  {H H' : ℝ}
variable {m d n w : ℕ} (order : Fin d ≃ D) (supply : Fin n ≃ S)

theorem row_unique {α : Type*} {xs : List α} (nodup : xs.Nodup) {i j : ℕ} {x : α}
    (hi : xs[i]? = some x) (hj : xs[j]? = some x) : i = j := by
  obtain ⟨hi,ei⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj,ej⟩ := List.getElem?_eq_some_iff.mp hj
  exact nodup.getElem_inj_iff.mp (ei.trans ej.symm)

theorem ordinal_order (m : ℕ) : (List.finRange m).map Fin.val = List.range' 0 (List.finRange m).length := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem isSome_iff_of_rel {X Y : Type*} {r : X → Y → Prop} {x : Option X} {y : Option Y}
    (h : Option.Rel r x y) : x.isSome ↔ y.isSome := by cases h <;> rfl

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAllocation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packed allocation of one degree-refresh level

Seven equal-capacity segment columns are followed by dense demands, strided terms,
selected expander supplies, the two fixed expander columns, and the next state's six
incidence columns. The one-past-the-end word count bounds the complete allocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Allocation

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry NewSlots

/-- Dimensions and start address determining the packed segment, motif, expander, and refreshed
incidence arrays for one level. -/
structure Plan where
  /-- First address of the seven refresh segment columns. -/
  start : ℕ
  /-- Number of promoted sites, counting the base vertex, promoted port, and residual lane. -/
  sites : ℕ
  /-- Number of motif blocks, one for each old base vertex and residual lane. -/
  blocks : ℕ
  /-- Number of old ports promoted into the new base. -/
  ports : ℕ
  /-- Number of expander slots at each promoted port. -/
  expander : ℕ
  /-- Restored number of slots at each output site. -/
  degree : ℕ
  /-- Number of ordered demand entries in one block's dense demand vector. -/
  ties : ℕ
  /-- Number of words reserved for each block's selected term record. -/
  stride : ℕ

namespace Plan

variable (P : Plan)

/-- Number of segment entries in each scratch column, one per promoted site and old port. -/
def segments := P.sites*P.ports
/-- Capacity of each output incidence column, one slot for each site and restored local slot
number. -/
def capacity := P.sites*P.degree
/-- First demand-vector address, immediately after the seven segment columns. -/
def demand := P.start+7*P.segments
/-- First term-record address, following all blocks' dense demand vectors. -/
def term := P.demand+P.blocks*P.ties
/-- First selected-supply address, following the fixed-stride term records. -/
def supply := P.term+P.blocks*P.stride
/-- First expander target-port address, following the selected per-site supplies. -/
def targetPort := P.supply+P.sites*P.expander
/-- First expander reverse-slot address, following the target-port table. -/
def reverseSlot := P.targetPort+P.ports*P.expander
/-- First address of the refreshed incidence columns, following both expander tables. -/
def next := P.reverseSlot+P.ports*P.expander
/-- Exclusive end address of the allocation after the six output incidence columns. -/
def stop := P.next+6*P.capacity

end Plan

end CompressorRecords.PortRefresh.Allocation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshPrepareAllocation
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

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh
open NewSlots

variable {bits a g : ℕ}

theorem packed_lt_p1 {x j n d : ℕ} (hx : x < n) (hj : j < d) : x*d+j < n*d := by
  have h := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hx)
  rw [Nat.succ_mul] at h; omega

end CompressorRecords.PortRefresh.Allocation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshLevelRecipe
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

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry NewSlots

/-- The fixed combinatorial and arithmetic parameters of a refresh. -/
structure Shape where
  /-- Number of port bits split from an incoming lane to form the promoted base vertex. -/
  a : ℕ
  /-- Exponent of the dyadic slot degree in the refreshed state. -/
  a₀ : ℕ
  /-- Degree of the expander on the refresh ports. -/
  dH : ℕ
  /-- Number of demand ties enumerated in each base-vertex and residual-lane block. -/
  ties : ℕ
  /-- Number of words reserved for each block's stored motif term. -/
  stride : ℕ
  /-- Width in bits of a selector in the fixed refresh template. -/
  selectors : ℕ

/-- The number of promoted ports, equal to two raised to the input port exponent. -/
abbrev Shape.ports (s : Shape) := 2^s.a
/-- The number of output slots per refreshed vertex, equal to two raised to the new degree
exponent. -/
abbrev Shape.degree (s : Shape) := 2^s.a₀

/-- The dispatcher's physical worker tags. All copies of a fixed worker use
one tag, including every demand row and each public expander ROM row. -/
structure Tags where
  /-- Worker tag for gathering old segment widths. -/
  gather : ℕ
  /-- Worker tag for constructing the directory of external bundles. -/
  bundles : ℕ
  /-- Worker tag for scanning the segment offsets. -/
  offsets : ℕ
  /-- Shared worker tag for the demand scans indexed by ties. -/
  demand : ℕ
  /-- Worker tag for the strided motif-term pass. -/
  term : ℕ
  /-- Worker tag for the scan that reads the selected terms and writes expander supply data. -/
  supply : ℕ
  /-- Shared worker tag for publishing the fixed expander's reverse-incidence entries. -/
  rom : ℕ
  /-- Worker tag for writing the refreshed external slot. -/
  external : ℕ
  /-- Worker tag for writing an internal expander slot. -/
  expander : ℕ
  /-- Worker tag for writing a padding slot of the refreshed degree. -/
  padding : ℕ
  /-- Worker tag for publishing the refreshed base-incidence columns. -/
  base : ℕ

variable (s : Shape)

/-- A stage of the native refresh calendar, with separate occurrences for each demand tie,
expander ROM entry and output slot. -/
inductive Stage (s : Shape) where
  | gather | bundles | offsets | demand (k : Fin s.ties) | term | supply
  | rom (i : Fin (s.ports*s.dH)) | slot (k : Fin s.degree) | base

/-- The execution order from width gathering and demand scans through term selection, supply,
ROM publication, slot writing and base output. -/
def order : List (Stage s) :=
  [.gather,.bundles,.offsets] ++ (List.finRange s.ties).map Stage.demand ++ [.term,.supply] ++
  (List.finRange (s.ports*s.dH)).map Stage.rom ++ (List.finRange s.degree).map Stage.slot ++ [.base]

open MotifConversion

end CompressorRecords.PortRefresh.LevelRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshArgumentAddress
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

open BurstRAM Compression
open PairSimulation.NodeArguments

variable {a g w d : ℕ}

variable (A : Arena)
  (node : ℕ)

variable {pub state mem I X u T A node}

theorem sum_range (f : Fin d → ℕ) : ((List.finRange d).map f).sum = ∑ i, f i := by
  rw [← List.ofFn_id,List.map_ofFn,List.sum_ofFn]
  rfl

end CompressorRecords.PortRefresh.ArgumentAddress

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveNominationSweep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological RAM calls for the nominated histogram

The first-half groups in §14.1 guess one fixed-width word for each production
label. The persistent cursor runs in increasing label order. The calls consume
exactly the row-major binary encoding of the histogram and store its entries
in the contiguous array beginning at the public base address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveNominations

open BurstRAM PrimedInputRAM
open scoped Fin.CommRing

variable {w b T : ℕ}

theorem finRange_aligned (T : ℕ) :
    (List.finRange T).map Fin.val = List.range' 0 (List.finRange T).length := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

end LiveNominations

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMProcessorSiteTestsWord
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Read-only word comparisons in the outer site processor

The cumulative charge, its bounds, and the incoming or outgoing persistent
state are full-width words. Two operand copies are compared by a fixed table;
a comparison preserves both source words and returns its decision in one bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteTests

open TapeWord BurstRAM

/-- Full-width site fields for the bucket bounds, cumulative cost, global cap, persistent state
and the target cut's cost and state. -/
inductive WordField where
  | lower | cost | boundary | cap | state | targetCost | targetState
  deriving DecidableEq

instance instFintypeWordField : Fintype WordField := derive_fintype% _

/-- Flags indicating whether the incoming cut is running, whether a target cut is present and
whether that target is running. -/
inductive BitField where
  | running | hasTarget | targetRunning
  deriving DecidableEq

instance instFintypeBitField : Fintype BitField := derive_fintype% _

/-- Stack ports for decoded site fields, unused choices and verdict bits, together with the
operand and scratch stacks for read-only comparisons. -/
inductive Port where
  | word (f : WordField) | bit (f : BitField) | choices | verdict
  | left | right | tmp | out | sourceTmp | copyTmp
  deriving DecidableEq, Fintype

end RAMTape.SiteTests

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeChargesControl
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite control for metering RAM calls and probes

One dispatch removes one unary fuel mark. Starting a call and taking a probe
use the same charge entry: remove a call mark and a site mark, subtract one
from the binary global allowance, and increment the binary cumulative cost.
No branch of the control iterates to the numerical value of a binary word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Charges

/-- Stack labels for dispatch fuel, call and site credits, binary global and cumulative
counters, and arithmetic scratch. -/
inductive Port where
  | fuel | call | site | globalLeft | cost | tmp
  deriving DecidableEq

instance instFintypePort : Fintype Port := derive_fintype% _

end RAMTape.Charges

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMProcessorCreditPorts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ports for the private interpreter's call credits and probe timestamps

The public unary tallies are copied anew for each call. The global cap and
remaining allowance stay binary. The saved start cost and the ordinal are
the two per-call words needed for a chronological probe record.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.CallCredit

open BurstRAM

/-- Stack names for public and remaining credits, the binary global cap, probe timestamps and
scratch space for copying and arithmetic. -/
inductive Port where
  | budget (p : Charges.Port)
  | publicH | publicFuel | globalCap | savedStart | ordinal
  | copyA | copyB | arithA | arithB
  deriving DecidableEq, Fintype

end RAMTape.CallCredit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeRecordWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Record buffer word registers

The pre-sort probe records are accumulated in reverse bit order. Copying a
staged word into the buffer restores the source using one scratch stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

/-- The five staged word fields, temporary copy stack, reverse buffer, free-slot counter,
zeros, and output of the record emitter. -/
inductive Port
  | field (i : Fin 5)
  | temp | reverseBuffer | remaining | zeros | output
  deriving DecidableEq, Fintype

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LivePublicExpr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Length-only operands of the live instruction table

The physical reader supplies the input length, address width, bucket size and
word width. Literals belong to the fixed program. Arithmetic is performed on
natural numbers before packing each output as a word. `Fits` checks every
intermediate result, including inputs to division and logarithms.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveProgram

/-- Length expression formed from geometry parameters, literals, natural arithmetic, constant
division, binary logarithms, and powers of two. -/
inductive PublicExpr where
  | lit (v : ℕ)
  | n | d | H | w
  | add (a b : PublicExpr)
  | sub (a b : PublicExpr)
  | mul (a b : PublicExpr)
  | divConst (a : PublicExpr) (b : ℕ)
  | log2 (a : PublicExpr)
  | clog2 (a : PublicExpr)
  | pow2 (a : PublicExpr)
  deriving DecidableEq, Repr

end LiveProgram

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveHeaderExpressions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic expressions for the complete live header operand bank

Only the four inputs of the physical site reader and fixed constants appear
in these expressions. Their values include the nested stage tag address,
all source and destination buffer addresses, and the public scan limits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveProgram

instance instAddPublicExpr : Add PublicExpr := ⟨PublicExpr.add⟩
instance instMulPublicExpr : Mul PublicExpr := ⟨PublicExpr.mul⟩
instance instOfNatPublicExpr (n : ℕ) : OfNat PublicExpr n := ⟨PublicExpr.lit n⟩

end LiveProgram

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlatRowOperands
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

open BurstRAM

variable {w r k : ℕ}

/-- Register count for a flattened row worker, including the original registers, operand cache,
and three temporaries. -/
abbrev Registers (r k : ℕ) := r + ((k+1)+3)
/-- Number of public words needed for three address fields per local operand, including the
local cursor. -/
abbrev Params (k : ℕ) := (k+1)*3

/-- Flatten an operand number and its base, stride, or offset field into one public-word index. -/
def field (j : Fin (k+1)) (d : Fin 3) := finProdFinEquiv (j,d)

/-- Embed an original worker register into the leading register bank of the flattened worker. -/
def ordinary (k : ℕ) (j : Fin r) : Fin (Registers r k) := j.castAdd _
/-- Register holding one cached local operand or the local cursor after the prologue. -/
def slot (r : ℕ) (j : Fin (k+1)) : Fin (Registers r k) := (j.castAdd 3).natAdd r
/-- Select one of the three temporary registers following the operand cache. -/
def scratch (r k : ℕ) (j : Fin 3) : Fin (Registers r k) := (j.natAdd (k+1)).natAdd r

end CompressorRecords.FlatRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsABWidths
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

open BurstRAM Compression
open scoped Fin.CommRing

variable {w : ℕ}

/-- Starting index of piece rank r in a balanced split. -/
def pieceStart (b q r : ℕ) := r*(b/q) + min r (b%q)

end CompressorRecords.ABWidths

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleRankLayout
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

open BurstRAM Compression.PackingData

variable {w A n d c : ℕ}

/-- Two disjoint half-open intervals, in either physical order. -/
def separated (base₁ size₁ base₂ size₂ : ℕ) : Prop :=
  base₁+size₁ ≤ base₂ ∨ base₂+size₂ ≤ base₁

end CompressorRecords.BundleGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkKernelSlices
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

open BurstRAM Compression Compression.PackingData
open SliceSchedule

variable {w : ℕ}

theorem fieldAt_ordered {A : Type*} {n : ℕ} (order : A ≃ Fin n) (width : A → ℕ) (a : A) :
    fieldAt (orderedWidths order width) (order a).val = numberedField order width a := by
  simp [fieldAt,orderedWidths,numberedField,fieldStart,← Fin.ofFn_take_eq_take_ofFn (order a).isLt.le,
    List.sum_ofFn,Fin.take]

theorem sliceAt_pair (old new : List ℕ) (i : ℕ) (j : Fin new.length) :
    sliceAt old new (i*new.length+j.val) =
      let s := fieldAt old i
      let t := fieldAt new j.val
      copySlice s.start s.width t.start t.width := by
  have hd : (i*new.length+j.val) / new.length = i := by
    rw [Nat.mul_comm i, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  simp [sliceAt,pairAt,hd,Nat.mul_add_mod_of_lt j.isLt]

section Surviving

open MotifGrid MotifConversion

variable {V H Tag L : Type} {d c N J nL : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (vertices : V ≃ Fin N)
  (tags : Tag ≃ Fin J)
  (lanes : L ≃ Fin nL)
variable {K : Type*} [_root_.Field K] {factor : ℝ}

/-- The fixed order of the two groups of four supply roles, as in the term reader. -/
def supplyRoles : Fin 8 ≃ Bool × Fin 4 :=
  (finProdFinEquiv (m := 2) (n := 4)).symm.trans (finTwoEquiv.prodCongr (Equiv.refl (Fin 4)))

theorem supplyRoles_index (l : Bool) (t : Fin 4) :
    (supplyRoles.symm (l,t)).val = l.toNat*4+t.val := by
  change t.val + 4 * (finTwoEquiv.symm l).val = l.toNat*4+t.val
  cases l <;> simp [Nat.add_comm] <;> rfl

end Surviving

end CompressorRecords.ShrinkSliceArrays

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceIndexedStarts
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

open BurstRAM SliceRAM SliceSchedule

variable {w : ℕ}

/-- Workspace size for the endpoint counts, three-word pair frames, and references at both
endpoints. -/
def capacity (m n : ℕ) := m+n+5*(m*n)

end CompressorRecords.IndexedStarts

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceTable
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

open BurstRAM Compression Compression.PackingData ShrinkSliceArrays
open IndexedStarts

variable {w : ℕ}

variable {rows m n first : ℕ}

theorem mul_step {i stride : ℕ} (hi : i < rows) :
    i*stride+stride ≤ rows*stride := (Nat.succ_mul i stride) ▸ Nat.mul_le_mul_right stride hi

end CompressorRecords.ShrinkABSliceTable

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceRecipe
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Whole-level calendar visits for the shrinking AB slice bank

Each fixed field count or rank pair contributes one catalog visit. The global
cursor ranges over assigned bundles. Register operands are computed from
that ordinal and the level's four sorted width/offset heads.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM
open IndexedStarts ShrinkABSliceTable SliceRAM
open scoped Fin.CommRing

variable {w : ℕ}

/-- One indexed whole-bundle scan that clears endpoint counts, computes an intersection frame
or appends its endpoint references. -/
inductive Stage (m n : ℕ)
  | clear (i : Fin (m+n))
  | pair (i : Fin (m*n))
  | refs (i : Fin (m*n))

/-- The AB execution order, clearing every endpoint count before computing all field-pair
frames and then linking their references. -/
def phases (m n : ℕ) : List (Stage m n) :=
  ((List.finRange (m+n)).map .clear ++ (List.finRange (m*n)).map .pair) ++ (List.finRange (m*n)).map .refs

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyWalk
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

open BurstRAM Compression

variable {w N width : ℕ} {V A : Type*}

/-- `width` counts pointer words after each two-word header. -/
structure WalkLayout (w N width : ℕ) where
  /-- First address of the contiguous vertex assignments, followed by their fixed-stride greedy
  records. -/
  origin : ℕ
  fits : origin + N + N * (2 + width) ≤ 2 ^ w

namespace WalkLayout

variable (L : WalkLayout w N width)

variable {d j : ℕ}

/-- Number of four-operand tests for one tag. -/
abbrev tagCount (d : ℕ) := 2 * d * ((d + 1) + (d + 1) ^ 2)

end WalkLayout
end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedyLayout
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

/-- The origin of the greedy color assignment's fresh storage. -/
def colorBase (origin : ℕ) := origin
/-- The first address after the color walk's labels and work rows, where the tag-offset walk
begins. -/
def offsetBase (origin n a : ℕ) := origin + n + n * (2 + 2 * 2 ^ a)
/-- The first address after both greedy walk regions, reserved for the projected displacements
of old base ports. -/
def shiftBase (origin n a : ℕ) := offsetBase origin n a + n + n * (2 + 4 * WalkLayout.tagCount (2 ^ a))
/-- The shared zero operand stored immediately after the projected displacement column. -/
def zeroCell (origin n a : ℕ) := shiftBase origin n a + n * 2 ^ a
/-- The exclusive upper bound of the greedy assignment workspace, one word past its zero
operand. -/
def greedyStop (origin n a : ℕ) := zeroCell origin n a + 1

theorem bounds (origin n a : ℕ) :
    colorBase origin + n ≤ offsetBase origin n a ∧ offsetBase origin n a + n ≤ shiftBase origin n a ∧
      shiftBase origin n a + n * 2 ^ a < greedyStop origin n a := by
  simp only [colorBase, greedyStop, zeroCell, shiftBase, offsetBase]
  omega

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkRankSpace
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

/-- Number of outgoing slots at each site when the slot index uses `a` bits. -/
abbrev degree (a : ℕ) := 2^a

/-- Dimensions and starting address of the workspace that classifies old ports by bundle and
ranks them within each bucket. -/
structure Shape where
  /-- Number of base vertices before accounting for tags, lanes, or outgoing slots. -/
  vertices : ℕ
  /-- Bit width of a slot index. It determines the degree, tag width, and number of colors used
  to size the arena. -/
  degreeBits : ℕ
  /-- Bit width of the residual lane retained alongside the tag at a packed site. -/
  residualBits : ℕ
  /-- First address reserved for the rank arena, where the per-port bucket owner column begins. -/
  origin : ℕ

namespace Shape

variable (s : Shape)

/-- Base address of the column mapping each absolute old port ID to its bucket. -/
def owner := s.origin

end Shape

end CompressorRecords.ShrinkRankSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkDemandGather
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

open BurstRAM

variable {w B Q : ℕ}

theorem packed_lt {b r B Q : ℕ} (hb : b < B) (hr : r < Q) : b*Q+r < B*Q := by
  have h := Nat.mul_le_mul_right Q hb
  rw [Nat.succ_mul] at h
  omega

end CompressorRecords.ShrinkDemandGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePlan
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

open BurstRAM Compression Compression.PackingData
open scoped Fin.CommRing

variable (step a : ℕ)

/-- Number of thick fields per bundle, one quarter of the product of the color-word count and
the input degree. -/
abbrev thickCount := 2^(Shrink.colors a) * 2^a / 4

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotLevelRecipe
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

open BurstRAM
open scoped Fin.CommRing
open Compression Compression.PackingData Slots SlotOwners

/-- Constants in a shrinking substep's fixed finite instruction template. -/
structure Template where
  /-- Fixed number of tags per base vertex used by this shrinking substep's planner. -/
  tags : ℕ
  /-- Input slot degree compiled into the planner's old arc counts. -/
  oldDegree : ℕ
  /-- Fixed number of old color-mask bits used to size the genuine candidate range. -/
  colors : ℕ
  /-- Fixed subdivision count for each role edge type, used to size the candidate range and
  determine padding. -/
  subdivisions : Fin 4 → ℕ
  /-- Padded output degree compiled into the slot rows and base-matching phase. -/
  newDegree : ℕ

/-- Combine the template constants with the current base and lane counts to obtain the slot
level shape. -/
def Template.shape (T : Template) (bases lanes : ℕ) : Shape :=
  ⟨bases, T.tags, lanes, T.oldDegree, T.colors, T.subdivisions, T.newDegree⟩

variable {w : ℕ}

/-- Derived counts and array addresses used by the native passes. -/
structure Counts (α : Type) where
  /-- Total number of packed sites including all residual lanes. -/
  sites : α
  /-- Number of dummy outgoing slots needed at each packed site to reach the target degree. -/
  pad : α
  /-- Number of old arc identifiers before adding the residual lane digit. -/
  oldBaseArcs : α
  /-- Size of the genuine candidate arc range across edge types, subdivisions, and residual
  lanes, including holes. -/
  genuineArcs : α
  /-- Number of source and target fields in the genuine candidate range. -/
  genuine : α
  /-- Number of source and target fields in the dummy arc range. -/
  dummy : α
  /-- Total number of field addresses covered by the owner and append scans. -/
  fields : α
  /-- Count of real site-and-side owners before allocating private rows for holes. -/
  owners : α
  /-- Number of packed base ports for which the matching scan computes a target and
  displacement. -/
  baseArcs : α
  /-- Starting address of the rectangular field rows following the append counters. -/
  rows : α
  /-- Starting address of the inverse table that maps each real endpoint field to its
  rectangular slot. -/
  inverse : α
  /-- Starting address of the matching target column indexed by packed base port. -/
  targets : α
  /-- Starting address of the lane displacement column indexed by packed base port. -/
  shifts : α
  /-- First address after the slot directory's base displacement column. -/
  stopAddress : α

/-- Apply the same conversion to every derived count and address, as when evaluating planner
expressions or encoding natural values as words. -/
def Counts.map {α β : Type} (f : α → β) (c : Counts α) : Counts β :=
  ⟨f c.sites, f c.pad, f c.oldBaseArcs, f c.genuineArcs, f c.genuine, f c.dummy, f c.fields,
    f c.owners, f c.baseArcs, f c.rows, f c.inverse, f c.targets, f c.shifts, f c.stopAddress⟩

end CompressorRecords.SlotLevel.Recipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOutputLayout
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

/-- Number of outgoing ports in the next graph across all packed sites and residual lanes. -/
def actualCount := sites s*s.newDegree

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOutputRecipe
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

open SlotLevel.Recipe BurstRAM
open scoped Fin.CommRing

/-- The four output passes following base matching, inverting base mates, expanding actual
mates in each direction, and collecting outgoing widths. -/
inductive Phase where
  | baseInverse | actualOut | actualIn | widths
  deriving DecidableEq

/-- Number of public words required by each output worker, two for base inversion, five for
actual incidence, and eight for widths. -/
abbrev arity : Phase → ℕ
  | .baseInverse => 2
  | .actualOut | .actualIn => 5
  | .widths => 8

/-- Exclusive output scan bound, counting base ports for the inverse scan and actual ports for
the other three passes. -/
def limit (s : SlotLevel.Shape) : Phase → ℕ
  | .baseInverse => SlotLevel.baseArcs s
  | .actualOut | .actualIn | .widths => actualCount s

end CompressorRecords.ShrinkSlots.Recipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidthScan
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

open BurstRAM

variable {w : ℕ}

/-- Natural offset of the outgoing field in the rectangular rows, accounting for both endpoint
sides at every site. -/
def rowNumber (d i : ℕ) := i/d*2*d+i%d

/-- Natural split-table offset obtained by rearranging the genuine arc's digits into old arc,
edge type, and subdivision order. -/
def splitNumber (l sub old a : ℕ) :=
  let key := a/l
  let pair := key/sub
  ((pair%old*l+a%l)*4+pair/old)*sub + key%sub

end CompressorRecords.SlotWidthScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotPlan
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

open BurstRAM
open scoped Fin.CommRing

/-- Fixed tag, degree, color and subdivision data used to build the shrinking output slots. -/
abbrev Template := SlotLevel.Recipe.Template

end CompressorRecords.ShrinkSlotPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSliceSweep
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

open BurstRAM Compression SliceSchedule ShrinkSliceArrays

variable {w : ℕ}

variable {ι : Type*}


variable {n A : ℕ}

namespace Allocation

/-- A surviving row identified by its dense motif ordinal and one of four supply roles. -/
abbrev Id (n : ℕ) := Fin n × Fin 4

/-- Flatten the dense motif ordinal and role into a single index of the interval-record table. -/
def denseKey (i : Id n) : Fin (n*4) := finProdFinEquiv i

end Allocation

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputAllocation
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

open Compression Compression.PackingData Compression.ShrinkEnergy
open MotifGrid MotifConversion SlotLevel ShrinkSlots
open BurstRAM ShrinkSliceSweep

variable {a b g w : ℕ}

/-- Place the role, next-site, subdivision and scratch tables for slot construction from the
given start, using the existing old-arc role records. -/
def heads (s : Shape) (role start : ℕ) : Heads :=
  ⟨role,start,start+8+sites s,start+8,start+8+sites s+4⟩

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkHistory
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

open Compression Compression.PackingData BurstRAM PairSimulation.LocalHistory PairSimulation.TraversalRows
open scoped Classical Fin.CommRing

variable {I J : Type} [Fintype I] [DecidableEq J] {w : ℕ}

/-- Restrict an existing enumeration to entries whose placement equals the given owner,
retaining their original order. -/
abbrev residents (old : Order I) (place : I → J) (v : J) := old.restrict (fun u => v = place u)

end CompressorRecords.ShrinkHistoryRows

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentLayout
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

open BurstRAM Compression Compression.PackingData
open PairSimulation.LocalHistory ShrinkHistoryRows
open scoped Fin.CommRing Classical

/-- Occurrences per motif in a resident scan, four for absorbed fields and six for party maps. -/
def radix (maps : Bool) := if maps then 6 else 4

/-- Dimensions and starting address for two consecutive resident directories, each with an
owner column, per-site counts and ordered preimage rows. -/
structure Layout where
  /-- Number of packed output sites, each with its own count and preimage row in both
  directories. -/
  sites : ℕ
  /-- Number of shrinking motifs whose field and party-map occurrences must be assigned to
  owners. -/
  motifs : ℕ
  /-- Base of the hidden-field owner column, the first address of the combined resident
  workspace. -/
  first : ℕ

namespace Layout

/-- Number of occurrences in the selected directory, the motif count times four hidden fields
or six party maps. -/
def size (L : Layout) (maps : Bool) := L.motifs*radix maps

/-- Start of the selected owner column. The hidden-field column comes first and the map column
follows the complete hidden-field directory. -/
def owner (L : Layout) (maps : Bool) :=
  if maps then L.first + L.size false + L.sites + L.size false else L.first

/-- Start of the per-site counts immediately following the selected occurrence-owner column. -/
def counts (L : Layout) (maps : Bool) := L.owner maps + L.size maps

/-- Start of the selected preimage rows, following one count word per packed site. -/
def rows (L : Layout) (maps : Bool) := L.counts maps + L.sites

/-- First free address following the party-map preimage rows and hence both resident
directories. -/
def endAddr (L : Layout) := L.rows true + L.size true

theorem ranges (L : Layout) (maps : Bool) : L.first ≤ L.owner maps ∧
    L.owner maps + L.size maps = L.counts maps ∧ L.counts maps+L.sites = L.rows maps ∧
    L.rows maps+L.size maps ≤ L.endAddr := by
  cases maps <;> dsimp [endAddr,rows,counts,owner] <;> omega

end Layout

end CompressorRecords.ShrinkResidentLayout

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkLevelSpace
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

open BurstRAM Compression Compression.PackingData
open SlotLevel ShrinkSlots

variable {a b g w : ℕ}

/-- Selected scores, role columns and both child-preimage arrays after the term table. -/
def selectedRate (a : ℕ) := 9+4*2^a

end CompressorRecords.ShrinkLevelSpace

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentOwners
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

open Compression BurstRAM
open scoped Fin.CommRing

/-- The six map parties or four absorbed edge types stored per motif. -/
def arity (maps : Bool) := if maps then 6 else 4

end CompressorRecords.ResidentOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockIndex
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

open Compression

/-- A particular occurrence in a list, recorded with the prefix and suffix that locate it. -/
structure Focus {α : Type*} (items : List α) where
  /-- Entries preceding the distinguished occurrence. -/
  before : List α
  /-- The entry at the distinguished occurrence. -/
  item : α
  /-- Entries following the distinguished occurrence. -/
  after : List α
  split : items = before ++ item :: after

namespace Focus

variable {α : Type*} {items : List α}

/-- Retain the distinguished occurrence when a suffix is appended to the list. -/
def append (F : Focus items) (tail : List α) : Focus (items++tail) :=
  ⟨F.before,F.item,F.after++tail,(congrArg (·++tail) F.split).trans (by simp)⟩

/-- Retain the distinguished occurrence when a prefix is prepended to the list. -/
def prepend (head : List α) (F : Focus items) : Focus (head++items) :=
  ⟨head++F.before,F.item,F.after,(congrArg (head++·) F.split).trans (List.append_assoc ..).symm⟩

theorem bound (F : Focus items) : F.before.length < items.length := by
  have h := congrArg List.length F.split
  simp only [List.length_append,List.length_cons] at h
  omega

/-- The zero-based list index of the distinguished occurrence. -/
def index (F : Focus items) : Fin items.length := ⟨F.before.length,F.bound⟩

end Focus

variable {k : Type*}
  [_root_.Field k]

def mapFocus {α β : Type*} {xs : List α} (f : α → β) (F : Focus xs) : Focus (xs.map f) :=
  ⟨F.before.map f,f F.item,F.after.map f,(congrArg (List.map f) F.split).trans (by simp)⟩

end CompressorRecords.BlockIndex

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorExecutionCalendar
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

variable {k : Type*}
  [_root_.Field k]
variable {R : Type*}
  [CommRing R]

/-- Calendar label for an indexed shrinking pass or the subsequent degree refresh. -/
inductive Phase where
  | shrink (index : ℕ)
  | refresh
  deriving DecidableEq

variable {a b l d : ℕ} {μ : ℝ}

/-- Chronological pass labels of one compressor block, with each shrink in order followed by
refresh. -/
def oneBlock (steps : ℕ) := (List.range steps).map Phase.shrink ++ [.refresh]

/-- Calendar obtained by concatenating the pass lists of the requested number of complete
blocks. -/
def blocks (steps t : ℕ) := (List.replicate t (oneBlock steps)).flatten

end CompressorRecords.ExecutionCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPassTimeline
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

open Compression

/-- An elementary pass of the repeated block script, either a bounded shrink index or the final
refresh. -/
inductive Pass (steps : ℕ) where
  | shrink (index : Fin steps)
  | refresh
  deriving DecidableEq

/-- An occurrence of an elementary pass together with its zero-based block number. -/
structure Located (steps : ℕ) where
  /-- Number of the block repetition containing this pass occurrence. -/
  block : ℕ
  /-- Shrink or refresh pass executed at this occurrence in the block. -/
  pass : Pass steps
  deriving DecidableEq

/-- Calendar phase label of the located pass, forgetting its block number. -/
def Located.phase {steps : ℕ} (z : Located steps) : ExecutionCalendar.Phase :=
  match z.pass with | .shrink i => .shrink i.val | .refresh => .refresh

/-- Pass occurrences within one specified block, listing all shrink indices before its refresh. -/
def oneBlock (steps t : ℕ) : List (Located steps) :=
  (List.finRange steps).map (fun i => ⟨t,.shrink i⟩) ++ [⟨t,.refresh⟩]

/-- Chronological pass occurrences across all block repetitions in the script. -/
def timeline (steps T : ℕ) : List (Located steps) := (List.range T).flatMap (oneBlock steps)

end CompressorRecords.PassTimeline

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPublishedHeadsRun
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native publication of consecutive DFS header words

Each published head executes one fixed six-instruction write and returns its
cursor at one. The following source packet evaluates its operands on the
memory left by that write. The frame and readback proofs ensure that each
value is the one computed from the original graph and its arena pointers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PublishedHeads

open BurstRAM
open scoped Fin.CommRing

variable {w N : ℕ}

/-- All addresses outside a contiguous field block retain their old words. -/
def Outside (base count a : ℕ) := a < base ∨ base+count ≤ a

end CompressorRecords.PublishedHeads

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyVisitWalk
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

open BurstRAM Compression Greedy GreedyArena
open scoped Fin.CommRing

/-- The six native stages used to build the shrinking level's greedy color and tag directories. -/
inductive Stage | extract | zero | colorPrepare | colorRead | tagPrepare | tagRead
  deriving DecidableEq

/-- Execution order of the greedy stages, beginning with shift extraction and ending with the
tag scan. -/
def stages : List Stage := [.extract,.zero,.colorPrepare,.colorRead,.tagPrepare,.tagRead]

instance instFintypeStage : Fintype Stage := ⟨stages.toFinset, by intro j; cases j <;> decide⟩

end CompressorRecords.GreedyVisit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreWalk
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

open BurstRAM

/-- A stage of layout scoring clears both accumulators, scans one of the eight layout-and-role
coordinates, or compares the totals to choose a layout. -/
inductive Stage where
  | clear
  | axis (j : Fin 8)
  | compare

/-- Score stages in execution order, clearing the accumulators once, scanning coordinates zero
through seven, then comparing the two layout scores. -/
def stages : List Stage := [.clear] ++ List.ofFn Stage.axis ++ [.compare]

end CompressorRecords.ScorePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Memory footprints and cursor progress of the ten score stages -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScorePackets

open BurstRAM Compression
open scoped Classical Fin.CommRing

variable {w : ℕ}
  (n : ℕ)

/-- Exclusive stopping cursor for a score visit. Each axis scans `n` motif rows, while clearing
and comparison each take one call. -/
def Stage.limit (n : ℕ) : Stage → ℕ | .axis _ => n | _ => 1

end CompressorRecords.ScorePackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreVisits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Typed planner launches for the score workers -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScorePackets

open scoped Fin.CommRing

open BurstRAM

variable {w : ℕ}

/-- Per-call instruction budget for a score worker, seven for clearing, twenty-seven for an
axis, and ten for comparison. -/
def Stage.fuel : Stage → ℕ | .clear => 7 | .axis _ => 27 | .compare => 10

end CompressorRecords.ScorePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleWalk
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

open BurstRAM Compression
open scoped Fin.CommRing

/-- The eleven dense bundle worker stages, from preliminary placement and rank preparation to
AB pieces and absolute identifiers. -/
inductive Stage where
  | positions | clear | classify | collect | gather | rank | scatter
  | thickPrefix | motifPrefix | ab | absolute
  deriving DecidableEq

/-- Number a bundle stage from zero for placement to ten for the final absolute-ID pass. -/
def Stage.index : Stage → Fin 11
  | .positions => 0
  | .clear => 1
  | .classify => 2
  | .collect => 3
  | .gather => 4
  | .rank => 5
  | .scatter => 6
  | .thickPrefix => 7
  | .motifPrefix => 8
  | .ab => 9
  | .absolute => 10

/-- The first ten bundle stages that prepare the sorted widths, both prefix tables and AB
pieces. -/
def preparationOrder : List Stage :=
  [.positions,.clear,.classify,.collect,.gather,.rank,.scatter,.thickPrefix,.motifPrefix,.ab]

/-- The full bundle-stage sequence, ending with the absolute-ID scan after preparation. -/
def order := preparationOrder ++ [.absolute]

variable (step a : ℕ)

/-- Number of public operands required by the local worker for this bundle stage. -/
abbrev Stage.arity : Stage → ℕ
  | .positions => 14
  | .clear => 1
  | .classify => 11
  | .collect | .rank => 6
  | .gather | .absolute => 7
  | .scatter | .thickPrefix | .motifPrefix | .ab => 5

end CompressorRecords.ShrinkBundlePlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCopyIncidence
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

open BurstRAM Compression
open scoped Fin.CommRing

variable {w a l : ℕ}

/-- The six column indices in the order used to copy the full incidence directory. -/
def allColumns : List (Fin 6) := [0,1,2,3,4,5]

end CompressorRecords.CopyIncidence

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotScheduledRuns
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

open BurstRAM ShrinkSlots SlotLevel
open scoped Fin.CommRing

/-- A scheduled slot-builder stage for publishing subdivision data, preparing lookups, building
the directory or copying one incidence column. -/
inductive Stage where
  | subdivision (i : Fin 4)
  | roles | cyclic | clear
  | core (p : SlotLevel.Phase)
  | output (p : ShrinkSlots.Recipe.Phase)
  | copy (c : Fin 6)
  deriving DecidableEq

/-- Publish four subdivision counts, prepare the role and cyclic-site lookups, then clear the
append counters. -/
def preparationOrder : List Stage := List.ofFn Stage.subdivision ++ [.roles,.cyclic,.clear]

/-- The five sorted-slot core phases followed by base inverse, actual outgoing, actual incoming
and width publication. -/
def directoryOrder : List Stage := [.core .genuineOwners,.core .dummyOwners,.core .appendFields,
  .core .invertFields,.core .baseMatching,.output .baseInverse,.output .actualOut,.output .actualIn,.output .widths]

/-- The preparation and directory phases in the order that builds all six output columns. -/
def constructionOrder := preparationOrder ++ directoryOrder

/-- The complete shrinking slot schedule, ending with the six copies into the next level's
canonical arrays. -/
def order := constructionOrder ++ CopyIncidence.allColumns.map Stage.copy

/-- Number of public operand words expected by the worker for this scheduled stage. -/
abbrev Stage.arity : Stage → ℕ
  | .subdivision _ | .roles => 2
  | .cyclic | .copy _ => 3
  | .clear => 1
  | .core p => SlotLevel.arity p
  | .output p => ShrinkSlots.Recipe.arity p

end CompressorRecords.ShrinkSlotPlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotFillFootprint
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

open BurstRAM

variable {w : ℕ}

/-- The half-open physical range of a contiguous column. -/
def InColumn (base count addr : ℕ) : Prop := base ≤ addr ∧ addr < base + count

open SlotLevel

end CompressorRecords.SlotFillFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeChildSlots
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

open BurstRAM Compression CompressorRecords LocalHistory
open scoped Fin.CommRing

variable {w p r k a g : ℕ}

variable {reg : Fin 9 ↪ Fin r}
variable {port : Fin (2 ^ a) → Fin k}
  {ret : Fin p}

/-- All outgoing and then all incoming slots, including slots of width zero. -/
def slots (n : ℕ) : List (Bool × Fin n) :=
  List.ofFn (fun i ↦ (false,i)) ++ List.ofFn (fun i ↦ (true,i))

end PairSimulation.NodeArguments.ChildSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairPendingArguments
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pending arguments of the depth-first native hook

The node address indexes a private argument interval. Writing a batch of
child half-wires establishes their exact bit values, preserves distinct
pending siblings, and leaves the DFS stack below the scratch boundary.
The row traversal then propagates the local hook's input invariant through
all visited addresses, including prefixes that reject.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments

open BurstRAM
open scoped Fin.CommRing

variable {w endAddr : ℕ}

/-- A genuinely supplied local half-wire argument, named by its node address. -/
structure Packet where
  /-- Absolute DFS node address used as the index of this packet’s interval in the private
  argument arena. -/
  node : ℕ
  /-- Ordered half-wire bits supplied to the node’s handler, stored one bit per word in its
  argument interval. -/
  bits : List Bool

/-- Bounds ensuring the packet starts at or above the DFS stack boundary, occupies at most one
arena stride and ends within the machine-word address space. -/
def Packet.Fits (q : Packet) (A : Arena) (w endAddr : ℕ) : Prop :=
  endAddr ≤ A.base q.node ∧ q.bits.length ≤ A.stride ∧ A.base q.node + q.bits.length ≤ 2^w

end PairSimulation.NodeArguments

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledSliceRates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Traffic of the flattened slice workers

All AB operands are affine functions of the global bundle ordinal. The
flattening prologue uses registers for these operands. Each surviving-role
worker reads the selected term and writes the thirteen cells of a piece.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledRates

open BurstRAM ShrinkABSliceRecipe SliceRAM
open ShrinkSliceSweep

variable {w : ℕ}

/-- The three different AB row workers have their own input arities. -/
def abFuel {m n : ℕ} : Stage m n → ℕ
  | .clear _ => 25
  | .pair _ => 90
  | .refs _ => 95

/-- Maximum probes for one AB slice visit, one to clear a count and seven to test a pair or
update its references. -/
def abProbeCap {m n : ℕ} : Stage m n → ℕ
  | .clear _ => 1
  | .pair _ | .refs _ => 7

end CompressorRecords.ScheduledRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingCells
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cells written for each subdivision of a surviving wire

Every piece writes its own width, offset, interval frame and references. The
source width and source directory header are shared across all pieces. These
repeated writes agree, even when the source width is zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingCells

open BurstRAM SliceSchedule Compression

variable {w b q j k : ℕ}

/-- The balanced width, prefix, and adjacency data written by piece `j`. -/
def value (b q j : ℕ) : Fin 13 → ℕ :=
  let width := b/q + (if j < b%q then 1 else 0)
  let start := j*(b/q) + min j (b%q)
  ![b, width, b, b, min b q, if j < min b q then 1 else 0, 0, start,
    start, 0, width, j, j]

end CompressorRecords.ShrinkSliceSweep.SurvivingCells

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerFootprint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses touched by the endpoint-owner scans

The genuine scan reads from the old arc, selected role and subdivision
tables, then writes the genuine prefix of the owner stream. The dummy scan
reads the cyclic successor table and writes the trailing dummy fields. The
bounds apply to the emitted probes of every call in the two native segments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwnerFootprint

open BurstRAM SlotLevel Slots
open Compression Compression.PackingData

variable {w : ℕ}

/-- A half-open external array of the given length. -/
def interval (base count addr : ℕ) : Prop := base ≤ addr ∧ addr < base+count

/-- Size in words of the old arc record table, with three role sites and a CD flag per absolute
old arc. -/
def oldWords (s : Shape) := 4*(oldBaseArcCount s.bases s.tags s.oldDegree s.colors*s.lanes)

/-- Addresses in the old arc, role, or subdivision tables that the genuine owner scan may read. -/
def genuineRead (s : Shape) (h : Heads) (addr : ℕ) : Prop :=
  interval h.oldArc (oldWords s) addr ∨ interval h.role 8 addr ∨ interval h.subdivisions 4 addr

/-- The cyclic successor table range read by the dummy endpoint owner scan. -/
def dummyRead (s : Shape) (h : Heads) := interval h.nextSite (sites s)

/-- The leading scratch interval that receives owner words for genuine candidate fields. -/
def genuineWrite (s : Shape) (h : Heads) := interval h.scratch (genuineCount s)

end CompressorRecords.SlotOwnerFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairResidentFrameColumn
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

open BurstRAM CompressorRecords
open scoped Fin.CommRing

/-- One resident copy interval, described by its two private buffer bases, its external header
address, the offset in each buffer and the bits to transfer. -/
structure Row where
  /-- Private buffer base to which the source offset is added before reading the first bit. -/
  source : ℕ
  /-- Base of the private buffer into which the row's bits are copied. -/
  destination : ℕ
  /-- External address of this row's offset pair, followed by its length word at `frame + 2`. -/
  frame : ℕ
  /-- Number of private cells from the source base to the first bit of this slice. -/
  sourceOffset : ℕ
  /-- Number of private cells from the destination base to the start of the copied slice. -/
  targetOffset : ℕ
  /-- Payload in increasing address order. Its length is the number of private cells to copy. -/
  bits : List Bool

end PairSimulation.ResidentColumn

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationMapCallArg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word fields of the private motif-call descriptor

Every map initializer reads a fixed set of addresses and widths. Its callers
use this same field order to compile their descriptor writes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.MapCallSetup

open MapLookup

/-- A fixed descriptor with no derived ends, offsets, or per-copy selector sequence. -/
inductive Arg (D E : Type) where
  | base (f : LabelField D E)
  | demand (e : D)
  | payload (e : E)
  | copies | directory | source | target | hist
  deriving DecidableEq, Fintype

end PairSimulation.MapCallSetup

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCallFields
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

open BurstRAM CompressorRecords
open Compression Compression.PackingData
open MotifGrid MotifConversion
open scoped Fin.CommRing

/-- One descriptor slot of the map evaluator, indexed by a demand edge or one of the eight
supply roles where needed. -/
abbrev Arg := MapCallSetup.Arg Bool (Bool × Fin 4)
/-- A source or target half of a demand edge or supply role whose field buffer the six-party
map can read. -/
abbrev Endpoint := MapLookup.LabelField Bool (Bool × Fin 4)

/-- The eight surviving endpoint staging intervals follow the single AB interval.
Every absolute absorbed role has its own earlier interval, shared by its ends. -/
structure Scratch where
  /-- First private word reserved for absorbed supply labels shared by their two endpoints. -/
  hidden : ℕ
  /-- Number of private words reserved for each shared or staged field. -/
  stride : ℕ
  /-- Number of motifs for which the hidden pass reserves four shared field intervals apiece. -/
  motifs : ℕ
  /-- Private base address of the label histogram updated by the map evaluator. -/
  hist : ℕ

/-- Base of the AB buffer, immediately after the four shared intervals for each motif. -/
def Scratch.staging (s : Scratch) := s.hidden + 4 * s.motifs * s.stride

/-- Base of absorbed role `t`'s shared label in the four-field block for motif `ordinal`. -/
def Scratch.shared (s : Scratch) (ordinal : ℕ) (t : Fin 4) :=
  s.hidden + (ordinal * 4 + t.val) * s.stride

/-- Base of role `t`'s staged surviving field at the chosen source or target end. -/
def Scratch.surviving (s : Scratch) (dir : Bool) (t : Fin 4) :=
  s.staging + (1 + dir.toNat * 4 + t.val) * s.stride

/-- Base of the lookup directory after the AB interval and the eight surviving endpoint
intervals. -/
def Scratch.directory (s : Scratch) := s.staging + 9 * s.stride
/-- Base of the map descriptor following the sixteen directory words. -/
def Scratch.descriptor (s : Scratch) := s.directory + 16
/-- Start of the source-copy indices immediately after the complete descriptor. -/
def Scratch.source (s : Scratch) := s.descriptor + Fintype.card Arg
/-- Start of the target-copy indices after all source-copy indices. -/
def Scratch.target (s : Scratch) (copies : ℕ) := s.source + copies

end PairSimulation.ShrinkCallFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentCosts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear cost of the shrinking resident-directory phases -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkResidentLayout

open Compression Compression.PackingData PairSimulation.LocalHistory

namespace Layout

/-- All native source calls, including the six published head words. -/
def calls (L : Layout) := 20*L.motifs+2*L.sites+6

/-- Calls plus probes: four units per owner, five per append, two per
cleared counter and two per published head. -/
def charge (L : Layout) := 90*L.motifs+4*L.sites+12

end Layout

end CompressorRecords.ShrinkResidentLayout

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentHeaders
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Publishing the six resident-directory heads of a shrinking level -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkResidentsPlan

open BurstRAM ShrinkResidentLayout
open scoped Fin.CommRing

variable {w : ℕ}

/-- The six directory pointers in header order, owner, count and row bases for hidden fields
followed by the corresponding bases for party maps. -/
def headValues (L : Layout) : Fin 6 → ℕ :=
  ![L.owner false,L.counts false,L.rows false,L.owner true,L.counts true,L.rows true]

end CompressorRecords.ShrinkResidentsPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMExecution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete native execution of the cursor-controlled input program

Every accepting native path performs the entire public schedule followed by one
halt call. Its only private branch bits are those at the scheduled choice positions.
Conversely, every such assignment determines all reads, writes and reports uniquely.
The prefix theorem allows replacing the terminal call with the grammar parser.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {M w : ℕ}

/-- The remaining cells form the consecutive suffix beginning at cursor k and ending at the
exclusive schedule bound. -/
def Aligned (k : ℕ) (cells : List (Fin M)) : Prop :=
  cells.map Fin.val = List.range' k cells.length ∧ k + cells.length = M

theorem aligned_all (M : ℕ) : Aligned 0 (List.finRange M) := by
  constructor
  · apply List.ext_getElem (by simp)
    intro i _ _
    simp
  · simp

theorem aligned_cons {k : ℕ} {i : Fin M} {xs : List (Fin M)} (ha : Aligned k (i::xs)) :
    i.val = k ∧ Aligned (k+1) xs := by
  obtain ⟨he, hl⟩ := ha
  simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at he
  exact ⟨he.1, he.2, by simp only [List.length_cons] at hl; omega⟩

theorem aligned_fresh {k : ℕ} {i : Fin M} {xs : List (Fin M)} (ha : Aligned k (i::xs)) :
    i ∉ xs := by
  obtain ⟨hi, ht, _⟩ := aligned_cons ha
  intro hm
  have hval : i.val ∈ xs.map Fin.val := List.mem_map_of_mem hm
  rw [ht, List.mem_range'_1, hi] at hval
  omega

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePublicExprCompiler
attribute [-instance] _root_.OAI.Computability.VPVNP.LiveProgram.instAddPublicExpr _root_.OAI.Computability.VPVNP.LiveProgram.instMulPublicExpr _root_.OAI.Computability.VPVNP.LiveProgram.instOfNatPublicExpr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed finite stack program for every live public operand expression

The syntax fixes the instruction table and the number of temporary registers.
Word width and operand values come from the parsed geometry at execution time.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.PublicExprMachine

open BurstRAM LiveProgram

/-- Number of extra registers required above the result slot to evaluate an expression
recursively. -/
def extra : PublicExpr → ℕ
  | .add a b | .sub a b | .mul a b => max (extra a) (extra b + 1)
  | .divConst a _ | .pow2 a => max (extra a) 1
  | .log2 a | .clog2 a => extra a
  | _ => 0

end RAMTape.PublicExprMachine

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePublicExprVector
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.LiveProgram.instAddPublicExpr _root_.OAI.Computability.VPVNP.LiveProgram.instMulPublicExpr _root_.OAI.Computability.VPVNP.LiveProgram.instOfNatPublicExpr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the finite vector of public operands for the live instruction table

Registers are filled in increasing order. Each expression's private registers
lie above its result, so later evaluations preserve the preceding outputs.
After the last expression, the same finite loop writes zero to every remaining
register.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.PublicExprMachine

open BurstRAM LiveProgram

variable {k r : ℕ}

/-- Largest register index used by the vector program. -/
def capacity (expr : Fin k → PublicExpr) := k + Finset.univ.sup (fun i => extra (expr i))

/-- Size of the register file allocated for evaluating the entire public expression vector. -/
abbrev registerCount (expr : Fin k → PublicExpr) := capacity expr + 1

end RAMTape.PublicExprMachine

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeInputPorts
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stack registers of the length-independent physical input reader -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- Input, working counters, and the four extracted data fields. Each stack
contains individual bits in head-first order. -/
inductive InputPort where
  | input | tmp | count | prefix | address | header | incident | addressCount | incidentCount | size
  deriving DecidableEq

instance instFintypeInputPort : Fintype InputPort := derive_fintype% _

end RAMTape

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeInputParametersFromSize
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing the live bucket from the unary input length

The fixed rational exponent has numerator `p` and positive denominator `q`.
The potentially large integer `n^p` stays in a padded binary word. Only its
binary logarithm and the final bucket size are expanded as unary tallies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputBucketFromSize

open BurstRAM

/-- Stack labels for converting unary size to a padded word, exponentiating, taking its
logarithm, and producing the unary bucket. -/
inductive Port
  | size | bucket | base | acc | log | tmp | pending | factor | product | shifted | sum
  deriving DecidableEq

instance instFintypePort : Fintype Port := derive_fintype% _

end RAMTape.InputBucketFromSize

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeInputParametersWidth
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the incident-vector width on the validator's actual stacks

The address and bucket registers contain `d` and `H` in unary. The fixed program
forms `w = (d+10)^4`, counts the sorting layers, and writes the entire incident
width of equation (10.1). It returns both input registers and clears its scratch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputWidth

/-- Unary counters for the address, bucket, incident width, and intermediate arithmetic in the
layout-width calculation. -/
inductive Port where
  | address | bucket | incident | base | duplicate | square | word | layers
  | blocks | payload | factor | outer | tmp
  deriving DecidableEq

noncomputable instance instFintypePort : Fintype Port := derive_fintype% Port

end RAMTape.InputWidth

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeInputParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the physical reader's field lengths

Copy the unary input length before computing the address width and the live
bucket on separate passes. The incident width calculation reads both results,
after which the bucket tally can be erased. The raw input and the reader's data
fields are carried through every pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputParameters

/-- Work ports for the saved length, unary bucket, and the separate bucket and incident-width
computations. -/
inductive Work (K L : Type) where
  | lengthCopy | bucket | bucketWork (k : K) | widthWork (l : L)
  deriving DecidableEq, Fintype

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- Scratch bank for preparing the physical input fields with the bucket and width subroutines. -/
abbrev Scratch := Work InputBucketFromSize.Port InputWidth.Port

end RAMTape.InputParameters

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePhysicalInput
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete uniform finite-stack reader for a live site

The only initially occupied stack contains the physical input. This fixed
control measures its length, prepares the exact widths, and extracts the
literal data fields. It retains the public length, address width, and bucket
capacity in unary for the site's remaining computations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

open BurstRAM ProcessorInput RAMLayout

/-- Retained unary length and address-width tallies of the physical site reader. -/
inductive Public where
  | length | address
  deriving DecidableEq

instance instFintypePublic : Fintype Public := derive_fintype% _

/-- Complete reader bank combining parsing ports, parameter scratch, and the retained public
tallies. -/
abbrev Registers := InputPort ⊕ (InputParameters.Scratch ⊕ Public)

end RAMTape.InputReader

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeValidatorSetup
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Starting the local validator on its physical tape

The fixed input reader and width routines share the public address and bucket
registers. At their return the fields are in their original bit order. The record
emitter receives a writable slot counter and a zero-word template, while a
second slot count remains available for sorting and boundary checks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteSetup

open BurstRAM ProcessorInput RAMLayout

/-- Working registers for computing the validator dimensions, remaining slot tally, zero
template, and temporary storage. -/
inductive Work
  | shape (p : InputWidth.Port)
  | remaining | zeros | tmp
  deriving DecidableEq

noncomputable instance instFintypeWork : Fintype Work := derive_fintype% Work

/-- Combined register bank for the physical input reader and validator setup. -/
abbrev Port := InputReader.Registers ⊕ Work

end RAMTape.SiteSetup

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeProcessorPublic
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Public registers of the fixed site processor

The fields produced by the physical reader share a bank with the cost endpoints
and three instruction tallies. All routines use four temporary stacks in common.
Their finite tables depend only on the processor's fixed parameters.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ProcessorPublic

open BurstRAM ProcessorInput RAMLayout TapeWord

/-- Additional processor registers for fuel, credits, choice bounds, costs, initial-record
words, and four scratch stacks. -/
inductive Extra where
  | fuel | callCredit | choiceBudget | bucketLog | globalCap | startCost | endCost | initial
  | addressWord | headerWord | scratch (i : Fin 4)
  deriving DecidableEq

instance instFintypeExtra : Fintype Extra := derive_fintype% _
/-- Combined site-setup ports and the additional public processor registers. -/
abbrev Port := SiteSetup.Port ⊕ Extra

/-- Word encoding the global cumulative-cost cap. -/
def capPort : Port := .inr .globalCap
/-- Word encoding the beginning of the site’s cost interval. -/
def startPort : Port := .inr .startCost
/-- Word encoding the end of the site’s cost interval. -/
def endPort : Port := .inr .endCost
/-- Word holding the validator’s fixed initial-state literal. -/
def initPort : Port := .inr .initial
/-- Padded word containing the site address for the initial record. -/
def addressWordPort : Port := .inr .addressWord
/-- Padded word containing the four header bits for the initial record. -/
def headerWordPort : Port := .inr .headerWord
/-- Stack holding the binary logarithm of the power-of-two bucket capacity in unary. -/
def bucketLogPort : Port := .inr .bucketLog

end RAMTape.ProcessorPublic

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSuccessors
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing the two successor checks of a RAM processor

One uniform finite stack program examines the site address, reads the outgoing
eight words and then the incoming eight words, and checks both fields. The
first site installs the public initial state. The terminal site emits a false
outgoing-presence flag. The unconsumed incident bits are the sorting fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Successors

open BurstRAM RAMLayout

/-- Outgoing and incoming sides of a site's successor check. -/
inductive Side where
  | send | receive
  deriving DecidableEq

instance instFintypeSide : Fintype Side := derive_fintype% _

end RAMTape.Successors

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSiteCutBank
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The successor guard on the actual public processor bank

The reader addresses the parsed site and incident bits, the computed word width and cap,
and the literal initial word directly in the public bank. Its running flags, decoded words
and record payloads occupy separate auxiliary stacks. The guarded output below is the exact
stack state supplied to the call loop or sorting pass on a valid pair of successor fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteCutBank
set_option synthInstance.maxSize 256

open BurstRAM ProcessorInput RAMLayout

/-- Auxiliary guard ports for outgoing presence, per-side status, endpoint records, and eight
decoded words on each side. -/
inductive Aux where
  | outPresent | running (side : Successors.Side) | verdict (side : Successors.Side)
  | record (side : Successors.Side) | word (side : Successors.Side) (i : Fin 8)
  deriving DecidableEq, Fintype

end RAMTape.SiteCutBank

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSortOffsetsCode
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed stack controls for a physical sorting row counter

The width arrives on a unary stack. Initialization builds a zero word of
that width and restores the width tally. Each advance adds one to the binary
and unary counters. The outgoing carry records when the traversal has reached
the last row, including the one-row case at width zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOffsets

open BurstRAM TapeWord

/-- Stacks for the unary row width, binary row index, unary row index, temporary bits and
continuation flag. -/
inductive Port | width | index | unary | tmp | again
  deriving DecidableEq

instance instFintypePort : Fintype Port := derive_fintype% _

end RAMTape.SortOffsets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSortRowAddress
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The bitonic sorter’s finite row-address machine

The global wire has the row bits followed by the site bits in little-endian
order. The phase and stride are unary counters on the tape. Two indexed reads
supply the direction. A third pass toggles the stride bit within the row, if
present, and converts the resulting offset to a unary record count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRowAddress

open BurstRAM TapeWord

/-- The phase and stride bit positions queried in the global wire address to determine the
comparator orientation. -/
inductive Axis where | phase | stride
  deriving DecidableEq

instance instFintypeAxis : Fintype Axis := derive_fintype% _

end RAMTape.SortRowAddress

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSortRowPorts
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fetching comparison operands at one physical sorting row

The row traversal retains its unary row offset. A local stride additionally
fetches its XOR partner from the same materialized block. At a cross-site
stride the two remote fields are instead consumed as record streams.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMSort

/-- Stacks for a sorting row, including the current and next blocks, remote streams, row
offsets, comparator orientation, and validity flags. -/
inductive Port
  | current | next | crossSend | crossReceive | width | row | partner | orientation | localFlag
  | lookup | saved | widthBack | recordBack | left | right | savedLeft | savedRight | selectTmp | flags
  deriving DecidableEq

instance instFintypePort : Fintype Port := derive_fintype% _

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSortLayerRowsPorts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stack assignments inside a sorting layer

The address routine reads the binary index, and the record lookup reads
its unary copy. The partner count and two decision bits go directly from
the address routine to the record routine. Both routines preserve the
site identifier and the stage counters throughout the traversal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort

/-- Site address, stage counters, observed wire bits and scratch stacks used when computing the
comparator's partner and orientation. -/
inductive Extra
  | site | phase | stride | observed (axis : SortRowAddress.Axis) | bits | count | rev | tmp
  deriving DecidableEq, Fintype

/-- Combine the record-operation ports with the additional ports for computing a row's address
and partner. -/
abbrev Data := SortRow.Port ⊕ Extra
/-- The layer's data stacks together with the row iterator's binary and unary counters. -/
abbrev Port := Data ⊕ SortOffsets.Port

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSortCompareBits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite bit summaries for physical record comparison

The sorter scans each five-word record from its tag through its probe
ordinal. Within a word, the most recent unequal pair of bits decides the
unsigned order. Only the low two bits and the presence of a higher set bit
matter for tag validation. The summaries therefore use a fixed finite state
space independent of the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open BurstRAM RAMSort TapeWord

instance sorterOrderingFintype : Fintype Ordering := ⟨{.lt,.eq,.gt}, fun q ↦ by cases q <;> simp⟩

end RAMTape.Sorter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSortSchedule
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite control for the bitonic phase and stride loops

Start with one unary mark for each bit of the global wire address. Each
outer pop advances the phase. A preserved copy of the new phase drives
the inner loop, which presents the exponents in descending order. The
layer routine sees the actual unary phase and stride while it works on
the site's bit stacks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortSchedule

open RAMSort

/-- Unary loop counters and scratch stack for the phase and descending-stride loops of bitonic
sorting. -/
inductive Control | remaining | phase | stride | tmp
  deriving DecidableEq

instance instFintypeControl : Fintype Control := derive_fintype% _

/-- Sorting schedule registers formed from the loop-control stacks and the caller's layer
registers. -/
abbrev Port (K : Type) := Control ⊕ K

end RAMTape.SortSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSortOneStagePorts
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Registers shared by the boundary moves and row traversal of a sorting stage

The row traversal and the exchange-stream split share their temporary ports.
The stage also has a preserved unary record count for splitting a whole block.
When installed in the schedule, its phase and stride refer directly to the
schedule's counters.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM

/-- The extra port holds the unary number of records in a site block. -/
abbrev Port := SortLayerRows.Port ⊕ Unit

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSortStages
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executable local sorting of the transcript records

The nested stage and offset loops run on the literal site stacks. For every
input bit vector, they consume exactly the suffix after the two successor
fields, materialize the selected block and retain every validity flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStages

open BurstRAM RAMSort RAMLayout

/-- Registers for the phase and stride scheduler together with the registers used by each
sorting layer. -/
abbrev Port := SortSchedule.Port SortOneStage.Port

end RAMTape.SortStages

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSitePostBank
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The shared bank for sorting and checking the predecessor records -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SitePost

open BurstRAM

/-- Additional post-pass ports for the previous boundary record, sent boundary record, and
unary address width. -/
inductive Extra where | previous | sent | addressWidth deriving DecidableEq
instance instFintypeExtra : Fintype Extra := derive_fintype% _
/-- Combined bank for the sorting stages and the boundary-record checks. -/
abbrev Port := SortStages.Port ⊕ Extra

end RAMTape.SitePost

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationLeafStartup
attribute [-instance] _root_.OAI.Computability.VPVNP.LiveProgram.instAddPublicExpr _root_.OAI.Computability.VPVNP.LiveProgram.instMulPublicExpr _root_.OAI.Computability.VPVNP.LiveProgram.instOfNatPublicExpr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Input stacks of an auxiliary RAM validator in a compression history

The auxiliary RAM has an entire word of header data at each address, including
the nomination words. Each input of the successor reader is taken from the
four half-wire buffers at the current vertex. Only the selected local incident
vector is used. The sender array extending it serves in the correctness proof.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LeafStartup

open BurstRAM CursorNetwork CursorRouting RAMLayout RAMTape LiveProgram

variable {d e w k r : ℕ}

/-- The constant-zero expression at each public index used to fix the type of the auxiliary
site processor's ports. -/
abbrev expr (k : ℕ) : Fin k → PublicExpr := fun _ => .lit 0
end PairSimulation.LeafStartup

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingOperands
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Surviving supply operands in the shrinking kernel

Each surviving wire is gathered from the numbered half-wires of the output
state. At the target this uses the incoming slot of the translated actual
arc. The two endpoints may hold independent half-wire assignments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingOperands

open Compression Compression.PackingData
open LocalHistory NodeArguments

theorem ofFn_cast {n m : ℕ} (h : n = m) (f : Fin n → Bool) :
    List.ofFn f = List.ofFn (cast (congrArg (fun n ↦ Fin n → Bool) h) f) := by
  subst m
  rfl

open BurstRAM
open scoped Fin.CommRing

open CompressorRecords CompressorRecords.SliceSchedule
open scoped Fin.CommRing

end PairSimulation.ShrinkSurvivingOperands

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationLeafArena
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Private addresses of the cursor-leaf verifier -/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LeafArena

open NodeArguments Filter BurstRAM

/-- The node arguments occupy their full stride even at the last genuine
descriptor. The histogram and further reserved scratch precede the cache
of 38 virtual operands. Each verifier stack starts beyond the entire cache. -/
structure Regions where
  /-- The start and stride of the private argument frames indexed by descriptor node addresses. -/
  arguments : Arena
  /-- Exclusive upper bound on node indices with reserved argument frames. -/
  nodes : ℕ
  /-- Number of private words reserved for the histogram immediately after the node frames. -/
  histWords : ℕ
  /-- Number of additional scratch words reserved between the histogram and the operand cache. -/
  otherWords : ℕ

/-- First private histogram address, immediately following the last reserved node frame. -/
def Regions.histBase (R : Regions) := R.arguments.base R.nodes
/-- First private address for the cached auxiliary operands, after the histogram and its
neighboring scratch interval. -/
def Regions.cacheBase (R : Regions) := R.histBase + R.histWords + R.otherWords
/-- First available private address for verifier stacks, immediately after the 38 cached
operand words. -/
def Regions.stackBase (R : Regions) := R.cacheBase + 38

end PairSimulation.LeafArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesRead
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

abbrev SwitchTables := List (List (List Bool × Bool × Bool))

abbrev Layer := List (List Bool × Bool × Bool)

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FormulaSwitchProgram
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical preparation of the padded permutation and all its switch bits -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open NearSquareRoot NearSquareRoot.Benes
open scoped Classical
noncomputable section

abbrev Key := List Bool

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SyntaxLists
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit syntax-key lists for the trivalent site and wire tables -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork

open scoped Classical
noncomputable section

variable {n : ℕ}

/-- Each occurrence is named by one literal code followed by its clause's codes. -/
def occurrences (cs : List (List ℕ)) := cs.flatMap fun c => c.map fun l => l :: c

def realSlot (x : List ℕ) := x.headD 0 / 2 :: 0 :: x

def slots (n : ℕ) (cs : List (List ℕ)) :=
  (List.range n).map (fun v => [v]) ++ (occurrences cs).map realSlot

/-- Tags separate the two sides of each disjoint union. -/
def joinKeys (a b : List (List ℕ)) := a.map (0::·) ++ b.map (1::·)

def siteKeys (n : ℕ) (cs : List (List ℕ)) := joinKeys (slots n cs) cs
def wireKeys (n : ℕ) (cs : List (List ℕ)) := joinKeys (slots n cs) (occurrences cs)
def endKeys (n : ℕ) (cs : List (List ℕ)) := joinKeys (wireKeys n cs) (wireKeys n cs)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_VolumeGrid
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Turning the grid-index saving into a fixed power saving in the volume -/

namespace OAI.Computability.MultitapeWeakETH.DyadicBudget

open VPVNP Compression Filter

/-- Least grid index whose capacity accommodates the volume. -/
def index (b N : ℕ) := Nat.clog (2^b) N

theorem base_gt_one {b : ℕ} (hb : 0 < b) : 1 < 2^b := Nat.one_lt_two_pow hb.ne'

theorem grid_cover {b N : ℕ} (hb : 0 < b) (hN : 1 < N) :
    N ≤ 2^(b*index b N) ∧ 2^(b*index b N) ≤ 2^b*N := by
  rw [pow_mul]
  have base := base_gt_one hb
  refine ⟨Nat.le_pow_clog base _,?_⟩
  have hs : 0 < index b N := Nat.clog_pos base hN
  have prev := Nat.pow_pred_clog_lt_self base hN
  change (2^b)^(index b N).pred < N at prev
  conv_lhs => rw [← Nat.succ_pred_eq_of_pos hs,pow_succ]
  exact (Nat.mul_le_mul_right _ prev.le).trans_eq (Nat.mul_comm ..)

end OAI.Computability.MultitapeWeakETH.DyadicBudget
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_EntryProgram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical initialization of the formula scheduler on a binary address -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords BurstRAM CursorBounds DyadicBudget
open IntegerMultiplication
open scoped Classical Fin.CommRing
noncomputable section

def bankNumber (ar : ℕ) : Fin 6 → ℕ := ![9,11+ar,7,8,6,6]

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CallProgram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # External accesses, choice consumption and halts of a native descriptor call -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication VPVNP RAMTape BurstRAM NativeGrid
noncomputable section

variable {p r k w : ℕ}

inductive Phase (p : ℕ)
  | running (pc : Fin p) | returned | accepted | failed
  deriving DecidableEq, Fintype

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Capacity
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quantitative upper estimate for a small folded graph -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork
noncomputable section

def costCoefficient (W D K R F : ℝ) :=
  2*W*Real.sqrt D*Real.sqrt K + Real.sqrt (8*(1+F)*K) + Real.sqrt (12*K*R)

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Trace
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The head-motion and pigeonhole parts of the coarse trace lemma -/

namespace OAI.Computability.MultitapeWeakETH

open IntegerMultiplication

theorem head_step {A Q I : Type} (rule : TM.Rule A Q I) {x y : TM.Config A Q I}
    (h : TM.advance rule x = some y) (i : I) :
    |(y.tape i).pos - (x.tape i).pos| ≤ 1 := by
  cases he : rule x.pc (fun j => (x.tape j).view 0) with
  | none => simp [TM.advance, he] at h
  | some result =>
    obtain ⟨q, ops⟩ := result
    simp only [TM.advance, he, Option.map_some, Option.some.injEq] at h
    subst y
    change |(x.tape i).pos + (ops i).2.shift - (x.tape i).pos| ≤ 1
    rw [add_sub_cancel_left]
    cases (ops i).2 <;> decide

theorem head_displacement (pos : ℕ → ℤ) (step : ∀ t, |pos (t+1) - pos t| ≤ 1)
    (start steps : ℕ) : |pos (start+steps) - pos start| ≤ steps := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    have h := abs_add_le (pos (start+steps+1) - pos (start+steps)) (pos (start+steps) - pos start)
    rw [sub_add_sub_cancel] at h
    have one := step (start + steps)
    rw [← Nat.add_assoc]
    push_cast
    omega

/-- During one epoch every visited cell lies in the starting block or one
of its two neighbors, including when the absolute head position is negative. -/
theorem epoch_blocks {b : ℕ} (hb : 0 < b) (pos : ℕ → ℤ)
    (step : ∀ t, |pos (t+1) - pos t| ≤ 1) (start t : ℕ) (ht : t ≤ b) :
    |pos (start+t)/(b:ℤ) - pos start/(b:ℤ)| ≤ 1 := by
  have h := (abs_le.mp (head_displacement pos step start t))
  have p : (0:ℤ) < b := by exact_mod_cast hb
  have le : (t:ℤ) ≤ b := by exact_mod_cast ht
  have up := Int.ediv_le_ediv p (show pos (start+t) ≤ pos start+b by omega)
  have down := Int.ediv_le_ediv p (show pos start ≤ pos (start+t)+b by omega)
  rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self p.ne'] at up down
  exact abs_le.mpr ⟨by omega,by omega⟩

abbrev TraceCode (heads epochs : ℕ) := Fin epochs → Fin heads → Fin 3

/-- Encode the signed block change at each epoch boundary with one trit per head. -/
def recordBlocks {heads : ℕ} (epochs b : ℕ) (hb : 0 < b)
    (pos : Fin heads → ℕ → ℤ) (step : ∀ i t, |pos i (t+1) - pos i t| ≤ 1) :
    TraceCode heads epochs := fun j i =>
  let start := j.val*b
  let d := pos i (start+b)/(b:ℤ) - pos i start/(b:ℤ)
  have hd := abs_le.mp (epoch_blocks hb (pos i) (step i) start b le_rfl)
  ⟨(d+1).toNat, by dsimp [d,start] at *; omega⟩

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Deadline
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Freezing complete machine configurations at the physical deadline -/

namespace OAI.Computability.MultitapeWeakETH

open IntegerMultiplication

inductive Phase (M : Machine)
  | running (cfg : Config M)
  | halted (cfg : Config M)

def freezeStep (M : Machine) (choice : M.Choice) : Phase M → Phase M
  | .halted cfg => .halted cfg
  | .running cfg =>
    match TM.advance (M.rule choice) cfg with
    | none => .halted cfg
    | some next => .running next

def frozenRun (M : Machine) (coins : ℕ → M.Choice) (init : Config M) : ℕ → Phase M
  | 0 => .running init
  | t+1 => freezeStep M (coins t) (frozenRun M coins init t)

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TraceNetwork
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Outside the finite schedule there are no uses. -/
def Uses (t : ℕ) (i : I) : Prop := ∃ h : t < V, i ∈ touch ⟨t,h⟩

@[simp] theorem uses_time (t : Fin V) (i : I) : Uses touch t.val i ↔ i ∈ touch t :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨t.isLt,h⟩⟩

abbrev Port := (t : Fin V) × ↥(touch t)

variable (width : I → ℕ) (input output : Fin (n ⌈/⌉ b) ↪ Fin V)

abbrev Local (v : Fin V) := (k : ↥(touch v)) → Word (width k.val)
abbrev Values := (v : Fin V) → Local touch width v

end
end OAI.Computability.MultitapeWeakETH.TraceNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PhysicalBlocks
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Computability.MultitapeWeakETH.Difference.correction_mask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tape-block alphabets and the participating blocks of each stage -/

namespace OAI.Computability.MultitapeWeakETH.PhysicalBlocks

open IntegerMultiplication
open scoped Classical
noncomputable section

variable (M : Machine)

local instance instFintypeTapes : Fintype M.Tapes := @Fintype.ofFinite _ M.tapesFinite
local instance instFintypeAlphabet : Fintype M.Alphabet := @Fintype.ofFinite _ M.alphabetFinite
local instance instFintypeState : Fintype M.State := @Fintype.ofFinite _ M.stateFinite

/-- The extra register stores the phase, state and head offsets at a boundary. -/
abbrev Key := Option (M.Tapes × ℤ)

def Value (b : ℕ) : Key M → Type
  | none => Bool × M.State × (M.Tapes → Fin b)
  | some _ => Fin b → M.Alphabet

def widthFactor := 1 + Fintype.card M.State + Fintype.card M.Tapes + Fintype.card M.Alphabet

/-- One factor depending only on the machine suffices for both kinds of wire. -/
def pack {b : ℕ} (hb : 0 < b) (i : Key M) : Value M b i ↪ Word (widthFactor M * b) := by
  cases i with
  | none =>
    change (Bool × M.State × (M.Tapes → Fin b)) ↪ _
    apply Classical.choice
    apply Function.Embedding.nonempty_of_card_le
    simp only [Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
    let q := Fintype.card M.State
    let h := Fintype.card M.Tapes
    change 2 * (q * b^h) ≤ 2 ^ (widthFactor M * b)
    calc
      _ ≤ 2 * (2^q * (2^b)^h) := by gcongr <;> exact Nat.lt_two_pow_self.le
      _ = 2^(1+q+b*h) := by rw [pow_add,pow_add,pow_one,pow_mul]; ring
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        dsimp [widthFactor,q,h]
        nlinarith [Nat.mul_le_mul_right (1+Fintype.card M.State) hb]
  | some cell =>
    change (Fin b → M.Alphabet) ↪ _
    apply Classical.choice
    apply Function.Embedding.nonempty_of_card_le
    simp only [Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    calc
      _ ≤ (2 ^ Fintype.card M.Alphabet)^b := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2^(Fintype.card M.Alphabet * b) := (pow_mul ..).symm
      _ ≤ _ := by unfold widthFactor; gcongr <;> omega

/-- Each head supplies three candidate blocks, plus the one shared controller. -/
def epochKeys (base : M.Tapes → ℤ) : Finset (Key M) :=
  insert none (Finset.univ.biUnion fun i : M.Tapes =>
    {some (i,base i-1),some (i,base i),some (i,base i+1)})

/-- The high-address endpoint of a big-endian external block fixes its two
candidate physical blocks even when the output starts at a negative address. -/
def ioKeys (tape : M.Tapes) (start : ℤ) (n b j : ℕ) : Finset (Key M) :=
  let top := (start + n - 1 - (j:ℤ)*b) / (b:ℤ)
  {some (tape,top),some (tape,top-1)}

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PhysicalEpoch
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interpreting an epoch table on physical tape configurations -/

namespace OAI.Computability.MultitapeWeakETH.PhysicalBlocks

open IntegerMultiplication
open scoped Classical
noncomputable section
variable {M : Machine}

def config : Phase M → Config M
  | .running c | .halted c => c

def stopped : Phase M → Bool
  | .running _ => false
  | .halted _ => true

/-- Execute a segment starting in either phase. Its final halt test can freeze
the machine, leaving all heads and cells fixed for the remainder. -/
def segment (coins : ℕ → M.Choice) (start : ℕ) (p : Phase M) : ℕ → Phase M
  | 0 => p
  | t+1 => freezeStep M (coins (start+t)) (segment coins start p t)

theorem freeze_motion (p : Phase M) (choice : M.Choice) (i : M.Tapes) :
    |((config (freezeStep M choice p)).tape i).pos - ((config p).tape i).pos| ≤ 1 := by
  cases p with
  | halted _ => simp [freezeStep,config]
  | running c =>
    cases h : TM.advance (M.rule choice) c with
    | none => simp [freezeStep,config,h]
    | some d => simpa [freezeStep,config,h] using head_step _ h i

def Fits {b : ℕ} (base : M.Tapes → ℤ) (p : Phase M) :=
  ∀ i, ((config p).tape i).pos / (b:ℤ) = base i

def region (b : ℕ) (base : M.Tapes → ℤ) (i : M.Tapes) : Set ℤ :=
  {z | some (i,z/(b:ℤ)) ∈ epochKeys M base}

def offset {b : ℕ} (hb : 0 < b) (z : ℤ) : Fin b :=
  ⟨(z % b).toNat,by
    have pos : (0:ℤ) < b := by omega
    have := Int.emod_nonneg z pos.ne'
    have := Int.emod_lt_of_pos z pos
    omega⟩

def store {b : ℕ} (hb : 0 < b) (p : Phase M) : (i : Key M) → Value M b i
  | none => (stopped p,(config p).pc,fun i => offset hb ((config p).tape i).pos)
  | some (i,j) => fun r => ((config p).tape i).absolute (j * b + r.val)

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_InputBlocks
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Computability.MultitapeWeakETH.Difference.correction_mask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Loading the first operand from its external block terminals -/

namespace OAI.Computability.MultitapeWeakETH.PhysicalBlocks

open IntegerMultiplication
open scoped Classical
noncomputable section

def leftTape (M : Machine) := M.layout.elim M.input InputLayout.leftTape
def leftStart (M : Machine) (n : ℕ) := M.layout.elim 0 (fun layout => layout.leftStart n)

/-- Identify the external input bit at a physical cell, if there is one. -/
def inputIndex (M : Machine) (n : ℕ) (tape : M.Tapes) (z : ℤ) : Option (Fin n) :=
  let d := z-leftStart M n
  if h : tape = leftTape M ∧ 0 ≤ d ∧ d.toNat < n then some ⟨d.toNat,h.2.2⟩ else none

variable {M : Machine} {n b : ℕ}

/-- The operand loaded after the first j external block vertices. -/
def loadedPrefix (x : Word n) (b j : ℕ) : Word n := fun i => if block b i < j then x i else false

@[simp] theorem prefix_zero (x : Word n) (b : ℕ) : loadedPrefix x b 0 = fun _ => false := by
  funext i
  simp [loadedPrefix]

/-- Updating a single external block leaves every other register unchanged.
Within its two possible physical blocks it overwrites exactly the new bits. -/
def insertBits (_hb : 0 < b) (j : ℕ) (x : Word n) (i : Key M) (old : Value M b i) :
    Value M b i :=
  match i with
  | none => old
  | some (tape,blockId) => fun r =>
    match inputIndex M n tape (blockId*b+r.val) with
    | none => old r
    | some k => if block b k = j then M.bit (x k) else old r

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TraceSchedule
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed trace schedule, its clock and its network bounds -/

namespace OAI.Computability.MultitapeWeakETH.PhysicalBlocks

open scoped Classical
noncomputable section

def cut (T b j : ℕ) := min (j*b) (T+1)
def epochs (T b : ℕ) := T/b+1

variable (M : Machine)
local instance instFintypeTapes_1 : Fintype M.Tapes := @Fintype.ofFinite _ M.tapesFinite

/-- Record the heads of a run through the inclusive deadline, padding with its
final head positions. -/
def boundaryPos (coins : ℕ → M.Choice) (initial : Config M) (T : ℕ) (i : M.Tapes) (t : ℕ) :=
  ((config (frozenRun M coins initial (min t (T+1)))).tape i).pos

theorem boundary_motion (coins : ℕ → M.Choice) (initial : Config M) (T : ℕ) (i : M.Tapes) (t : ℕ) :
    |boundaryPos M coins initial T i (t+1) - boundaryPos M coins initial T i t| ≤ 1 := by
  by_cases before : t < T+1
  · simpa only [boundaryPos,min_eq_left (Nat.succ_le_of_lt before),min_eq_left before.le,frozenRun] using
      freeze_motion (frozenRun M coins initial t) (coins t) i
  · simp [boundaryPos,min_eq_right (by omega : T+1 ≤ t),min_eq_right (by omega : T+1 ≤ t+1)]

def headIndex := Fintype.equivFin M.Tapes

def traceOf {b : ℕ} (hb : 0 < b) (T : ℕ) (coins : ℕ → M.Choice) (initial : Config M) :
    TraceCode (Fintype.card M.Tapes) (epochs T b) :=
  recordBlocks _ b hb (fun i => boundaryPos M coins initial T ((headIndex M).symm i))
    (fun _ => boundary_motion M coins initial T _)

def bases {b T : ℕ} (start : M.Tapes → ℤ) (code : TraceCode (Fintype.card M.Tapes) (epochs T b)) :
    ℕ → M.Tapes → ℤ
  | 0,i => start i / b
  | j+1,i => bases start code j i + if h : j < epochs T b then ((code ⟨j,h⟩ (headIndex M i)).val:ℤ)-1 else 0

variable (n b T : ℕ)
def vertices := n ⌈/⌉ b + epochs T b + n ⌈/⌉ b
def inVertex : Fin (n ⌈/⌉ b) ↪ Fin (vertices n b T) :=
  ⟨fun j => ⟨j.val,by have := j.isLt; unfold vertices; omega⟩,fun _ _ eq => Fin.ext (congrArg (Fin.val (n:=vertices n b T)) eq)⟩
def outVertex : Fin (n ⌈/⌉ b) ↪ Fin (vertices n b T) :=
  ⟨fun j => ⟨n ⌈/⌉ b + epochs T b + j.val,Nat.add_lt_add_left j.isLt _⟩,
   fun _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩

def schedule (base : ℕ → M.Tapes → ℤ) (v : Fin (vertices n b T)) : Finset (Key M) :=
  if v.val < n ⌈/⌉ b then ioKeys M (leftTape M) (leftStart M n) n b v.val
  else if v.val < n ⌈/⌉ b + epochs T b then epochKeys M (base (v.val - n ⌈/⌉ b))
  else ioKeys M M.output (M.offset n) n b (v.val - (n ⌈/⌉ b + epochs T b))

def degreeFactor := max (widthFactor M) (2*(3 * Fintype.card M.Tapes + 2))

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TraceTables
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tables testing the input, frozen epoch and output stages of a common trace -/

namespace OAI.Computability.MultitapeWeakETH.PhysicalBlocks

open scoped Classical
noncomputable section

variable {M : Machine} {n b T : ℕ}
abbrev Memory (M : Machine) (b : ℕ) := (k : Key M) → Value M b k

def readCell (hb : 0 < b) (a : Memory M b) (i : M.Tapes) (z : ℤ) : M.Alphabet :=
  a (some (i,z/b)) (offset hb z)

def Accept (p : Phase M) := stopped p = true ∧ M.accepts (config p).pc = true

def InputStep (hb : 0 < b) (j : ℕ) (x : Word n) (a d : Memory M b) : Prop :=
  ∀ k ∈ ioKeys M (leftTape M) (leftStart M n) n b j, d k = insertBits hb j x k (a k)

def EpochStep (hb : 0 < b) (T : ℕ) (base : ℕ → M.Tapes → ℤ)
    (allowed : ℕ → M.Choice → Prop) (j : ℕ) (a d : Memory M b) : Prop :=
  ∃ (p : Phase M) (coins : ℕ → M.Choice), (∀ t, allowed t (coins t)) ∧
    let finish := segment coins (cut T b j) p (cut T b (j+1) - cut T b j)
    Fits (b:=b) (base j) p ∧ Fits (b:=b) (base (j+1)) finish ∧
    (j+1 = epochs T b → Accept finish) ∧
    ∀ k ∈ epochKeys M (base j), store hb p k = a k ∧ store hb finish k = d k

def OutputStep (hb : 0 < b) (j : ℕ) (out : Word n) (a d : Memory M b) : Prop :=
  (∀ k ∈ ioKeys M M.output (M.offset n) n b j, a k = d k) ∧
  ∀ i : Fin n, block b i = j → readCell hb a M.output (M.offset n + i.val) = M.bit (out i)

def testStage (hb : 0 < b) (T : ℕ) (base : ℕ → M.Tapes → ℤ) (allowed : ℕ → M.Choice → Prop)
    (v : Fin (vertices n b T)) (a d : Memory M b) (x out : Word n) : Prop :=
  if v.val < n ⌈/⌉ b then InputStep hb v.val x a d
  else if v.val < n ⌈/⌉ b + epochs T b then EpochStep hb T base allowed (v.val - n ⌈/⌉ b) a d
  else OutputStep hb (v.val - (n ⌈/⌉ b + epochs T b)) out a d

def History (hb : 0 < b) (T : ℕ) (base : ℕ → M.Tapes → ℤ) (allowed : ℕ → M.Choice → Prop)
    (x y out : Word n) : Prop :=
  ∃ mem : ℕ → Memory M b, mem 0 = store hb (.running (initial M (fun _ => false) y)) ∧
    ∀ v : Fin (vertices n b T), testStage hb T base allowed v (mem v.val) (mem (v.val+1)) x out ∧
      ∀ k, k ∉ schedule M n b T base v → mem (v.val+1) k = mem v.val k

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PhysicalHistory
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gluing the three parts of a physical trace history -/

namespace OAI.Computability.MultitapeWeakETH.PhysicalBlocks

open scoped Classical
noncomputable section

variable {M : Machine} {n b T : ℕ}

structure Stages (hb : 0 < b) (T : ℕ) (base : ℕ → M.Tapes → ℤ) (allowed : ℕ → M.Choice → Prop)
    (x y out : Word n) (mem : ℕ → Memory M b) : Prop where
  startMem : mem 0 = store hb (.running (MultitapeWeakETH.initial M (fun _ => false) y))
  load : ∀ j < n ⌈/⌉ b, ∀ k, mem (j+1) k = insertBits hb j x k (mem j k)
  epoch : ∀ j < epochs T b, let t := n ⌈/⌉ b + j
    EpochStep hb T base allowed j (mem t) (mem (t+1)) ∧
      ∀ k ∉ epochKeys M (base j), mem (t+1) k = mem t k
  output : ∀ j < n ⌈/⌉ b, let t := n ⌈/⌉ b + epochs T b + j
    mem (t+1) = mem t ∧ ∀ i : Fin n, block b i = j →
      readCell hb (mem t) M.output (M.offset n+i.val) = M.bit (out i)

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TracePaths
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Concatenating local witnesses into a single timely path -/

namespace OAI.Computability.MultitapeWeakETH.PhysicalBlocks

open scoped Classical
noncomputable section

variable {M : Machine} {n b T : ℕ}

def RunAt (coins : ℕ → M.Choice) (p : Config M) (T b j : ℕ) := frozenRun M coins p (cut T b j)

def Follows (b T : ℕ) (base : ℕ → M.Tapes → ℤ) (coins : ℕ → M.Choice) (p : Config M) :=
  ∀ j ≤ epochs T b, Fits (b:=b) (base j) (RunAt coins p T b j)

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CoarseTrace
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed-machine coarse trace lemma for timely successful paths -/

namespace OAI.Computability.MultitapeWeakETH

open PhysicalBlocks
open scoped Classical
noncomputable section

variable {M : Machine} {n T : ℕ}

abbrev Seed (M : Machine) (T : ℕ) := Fin (T+1) → M.Choice

def extend (s : Seed M T) (t : ℕ) : M.Choice := s ⟨min t T,by omega⟩

def Permits (mode : Option (Seed M T)) (s : Seed M T) :=
  ∀ f, mode = some f → s = f

def admitted (mode : Option (Seed M T)) (t : ℕ) (c : M.Choice) :=
  ∀ f, mode = some f → c = extend f t

def Eligible (mode : Option (Seed M T)) (x y : Word n) :=
  ∃ s out, Permits mode s ∧ timely M T s x y out ∧ 100 * errors out (lowProduct x y) ≤ n

local instance instFintypeTapes (M : Machine) : Fintype M.Tapes := @Fintype.ofFinite _ M.tapesFinite

end
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_DecisionTapes
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact clock transfer from absolute-position tapes to the Weak ETH machine

The two libraries use a different representation of a bi-infinite tape.
The scanner's relative view and the mathlib tape agree at every integer
offset. This relation needs no space bound or slack in the running time.
-/

namespace OAI.Computability.MultitapeWeakETH.DecisionTapes

open DepthThreeLowerBound IntegerMultiplication Turing

variable {A Q I : Type} [Inhabited A]

def move : TM.Move → HeadMove
  | .left => .left
  | .stay => .stay
  | .right => .right

def code (rule : TM.Rule A Q I) : MultiTapeCode I A Q :=
  fun q r => (rule q r).map fun (p,ops) => (p,fun i => (ops i).1,fun i => move (ops i).2)

def Agrees (x : TM.Config A Q I) (y : MultiTapeCfg I A Q) :=
  x.pc = y.q ∧ ∀ k i, (x.tape k).view i = (y.tapes k).nth i

def start [DecidableEq I] (input : I) (symbol : Bool → A) (q : Q) (xs : List Bool) :
    TM.Config A Q I := ⟨q, fun i => TM.Tape.loaded default (if i = input then xs.map symbol else [])⟩

def machine [Fintype A] [Fintype I] [DecidableEq I] [Fintype Q] (rule : TM.Rule A Q I)
    (input : I) (symbol : Bool → A) (hinj : Function.Injective symbol) (mark : ∀ b, symbol b ≠ default)
    (q : Q) (accept : Q → Bool) : FiniteMultiTapeMachine where
  K := I
  Γ := A
  alphabetInhabited := inferInstanceAs (Inhabited A)
  tapeDecidableEq := inferInstanceAs (DecidableEq I)
  Q := Q
  inputTape := input
  inputSymbol := symbol
  input_injective := hinj
  input_ne_blank := mark
  initialState := q
  accept := accept
  code := code rule

end OAI.Computability.MultitapeWeakETH.DecisionTapes
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ExternalRoot
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging pin entropy to a point outside the placed network -/

namespace OAI.Computability.MultitapeWeakETH

open VPVNP.WireTensor Finset MatrixMultiplication MatrixMultiplication.Foundation
open LabelHierarchyCounts StageHierarchyResources ConditionalLabels
open scoped Classical
noncomputable section

variable {K J E A : Type} [Field K] [Fintype J] [Fintype E] [Fintype A]

def extraPin (Pin : J → Type) : Option J → Type
  | none => Unit
  | some j => Pin j

instance instFintypeExtraPin (Pin : J → Type) [∀ j, Fintype (Pin j)] (j : Option J) : Fintype (extraPin Pin j) := by
  cases j <;> unfold extraPin <;> infer_instance

end
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FieldColumns
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying the weighted four-column lemma to the successful field tables -/

namespace OAI.Computability.MultitapeWeakETH

open Finset
open scoped Classical BigOperators
noncomputable section

variable {n b : ℕ} {K : Type} [Field K] (G : Network n b)
    (tables : Word n → (v : Fin G.vertices) → G.View v → K)

def quadColumns (y z y' z' : Fin (2^n)) : Fin 4 → Fin (2^n) := ![y,z,y',z']

end
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FrameProgram
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A polynomial-time tape reader for nested binary frames -/

namespace OAI.Computability.MultitapeWeakETH.FrameProgram

open IntegerMultiplication

abbrev Word := List Bool
abbrev State := (Bool × Bool) × List Word × Word × Word

/-- The finite flags record a list tag, frame tag, escaped bit, or the
suffix following the list terminator. A missing terminator rejects. -/
def step (p : State × Bool) : State :=
  let s := p.1
  let b := p.2
  let records := s.2.1
  let current := s.2.2.1
  let tail := s.2.2.2
  bif s.1.1 then
    bif s.1.2 then ((true,false),records,current++[b],tail)
    else bif b then ((true,true),records,current,tail) else ((false,false),records++[current],[],tail)
  else bif s.1.2 then ((false,true),records,current,tail++[b])
    else bif b then ((true,false),records,current,tail) else ((false,true),records,current,tail)

def walk (bits : Word) (s : State) := bits.foldl (fun z b => step (z,b)) s

def base : State := ((false,false),[],[],[])

/-- The Boolean field records whether the list terminated. The returned
suffix makes the same routine usable on an encoded clause or a padded
descriptor path. -/
def read (bits : Word) : Bool × List Word × Word :=
  let s := walk bits base
  ((!s.1.1 && s.1.2),s.2.1,s.2.2.2)

end OAI.Computability.MultitapeWeakETH.FrameProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FrameDecoding
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Soundness and zero-padding checks for the physical history reader -/

namespace OAI.Computability.MultitapeWeakETH.FrameProgram

def escaped (bits : Word) : Word := bits.flatMap fun b => [true,b]

def WF (s : State) : Prop :=
  (s.1.1 = false → s.2.2.1 = []) ∧ ((s.1.1,s.1.2) ≠ (false,true) → s.2.2.2 = [])

def zeros (bits : Word) : Bool := (bits.filter id).isEmpty

/-- A single flag validates the framing and all remaining bits. Rejected rows can
be ignored by the subsequent bounded native simulation. -/
def padded (bits : Word) : Bool × List Word :=
  let parsed := read bits
  (parsed.1 && zeros parsed.2.2,parsed.2.1)

end OAI.Computability.MultitapeWeakETH.FrameProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_InputCharge
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging only the low input coordinates at the original sites -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open MatrixMultiplication MatrixMultiplication.Foundation Finset
open scoped Classical BigOperators
noncomputable section
variable {n b L : ℕ} (G : Network n b)

local instance instFintypeLocalBitsInput (v : Fin G.vertices) : Fintype (G.localBits G.input v) := by
  unfold Network.localBits
  infer_instance

def Varying (L : ℕ) (v : Fin G.vertices) :=
  {i : G.localBits G.input v // n-1-i.val.val < L}

instance instFintypeVarying (v : Fin G.vertices) : Fintype (Varying G L v) := by
  unfold Varying Network.localBits
  infer_instance

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TemplateArithmetic
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed number-field coordinates for the characteristic-zero templates -/

namespace OAI.Computability.MultitapeWeakETH
open VPVNP Compression NumberField
open scoped NumberField Classical BigOperators
noncomputable section

namespace TemplateArithmetic

variable {I K : Type} [Fintype I] [Field K] [NumberField K] (f : I → K) (d : ℤ)
    (integral : ∀ i, IsIntegral ℤ ((d:K)*f i))

def numerator (i : I) : 𝓞 K := ⟨(d:K)*f i,integral i⟩

end TemplateArithmetic
end
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IntegralSums
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-denominator accumulation of variable-degree template monomials -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open NumberField VPVNP
open scoped NumberField Classical BigOperators
noncomputable section

variable {I K : Type} [Fintype I] [Field K] [NumberField K] (f : I → K) (d : ℤ)
    (integral : ∀ i, IsIntegral ℤ ((d:K)*f i))

def factors (e : I → ℕ) : List I :=
  Finset.univ.toList.flatMap fun i => List.replicate (e i) i

/-- Integer numerator over the common denominator d^M. -/
def scaledTerm (M : ℕ) (e : I → ℕ) : 𝓞 K :=
  d^(M - ∑ i, e i) • ((factors e).map (numerator f d integral)).prod

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SyntaxSort
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time sorting of the raw leaf's clauses and literals -/

namespace OAI.Computability.MultitapeWeakETH.SyntaxSort

open scoped List

variable {X : Type} (lt : X × X → Bool)

def splice (xs : List X) (x : X) :=
  xs.filter (fun y => lt (y,x)) ++ x :: xs.filter (fun y => !(lt (y,x)))

/-- No comparator assumptions are needed for the physical time bound:
each comparison sends the earlier entry to exactly one side. -/
def arrange (xs : List X) := xs.foldl (splice lt) []

variable {A : Type} [LinearOrder A]
def insertNum (xs : List A) (x : A) := splice (fun p : A×A => decide (p.1<p.2)) xs x

end OAI.Computability.MultitapeWeakETH.SyntaxSort
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LeafSyntax
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the sparse traversal's retained formula into grid input -/

namespace OAI.Computability.MultitapeWeakETH.LeafSyntax

open FormulaRanks

abbrev Word := List Bool

def records (bits : Word) := (FrameProgram.read bits).2.1

end OAI.Computability.MultitapeWeakETH.LeafSyntax
end

section
-- module Solutions.OAIQ684.RamseyFive_Entropy_Law
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpRamseyFive.FiniteEntropy
open scoped BigOperators Classical

structure Law (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a,0 ≤ mass a
  sum_one : ∑ a,mass a = 1

instance instCoeFunLawForallReal {α : Type*} [Fintype α] : CoeFun (Law α) (fun _ => α → ℝ) := ⟨Law.mass⟩

variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def entropy (p : α → ℝ) : ℝ := -∑ a,p a*Real.log (p a)

end SharpRamseyFive.FiniteEntropy

end OAI
end

section
-- module Solutions.OAIQ684.RamseyFive_Entropy_Map
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpRamseyFive.FiniteEntropy
open scoped BigOperators Classical
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

@[ext] lemma Law.ext {p q : Law α} (h : p.mass=q.mass) : p=q := by
  cases p
  cases q
  cases h
  rfl

noncomputable def map (p : Law α) (f : α → β) : Law β where
  mass b := ∑ a, if f a=b then p a else 0
  nonneg b := Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact p.nonneg a
    · exact le_rfl
  sum_one := by
    rw [Finset.sum_comm]
    classical
    simpa using p.sum_one

end SharpRamseyFive.FiniteEntropy

end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MaskEntropy
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging blockwise error masks by their marginal entropies -/

namespace OAI.Computability.MultitapeWeakETH

open MatrixMultiplication.Foundation Finset
open scoped Classical BigOperators

def asLaw {A : Type*} [Fintype A] (p : FiniteLaw A) : SharpRamseyFive.FiniteEntropy.Law A :=
  ⟨p.mass,p.nonneg,p.total⟩

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MaskCharge
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Entropy of the four physical masks on each block processor -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open Finset MatrixMultiplication MatrixMultiplication.Foundation
open scoped BigOperators Classical
noncomputable section

def flatten {b : ℕ} (p : Fin 4 → Word b) : Word (4*b) := fun k =>
  let ri := finProdFinEquiv.symm k
  p ri.1 ri.2

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCatalogRates
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Maximum instructions of either worker of a prepared greedy pass. -/
def greedyCap (rows width arity candidates : ℕ) :=
  max (33+8*rows+6*width) (13+((4*arity+4)*candidates+4)*candidates)

open Greedy.WalkLayout in
/-- Maximum per-call instruction bound over the color and tag passes at degree `d`. -/
def greedyShrinkCap (d : ℕ) :=
  max (greedyCap (2*d) (2*d) 1 (2*d)) (greedyCap (tagCount d) (4*tagCount d) 4 (tagCount d))

end CompressorRecords.CatalogRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSetupFootprint
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addresses accessed while preparing a shrinking state's bundle lists

The preliminary placement and classification read their old input columns.
Their writes, as well as all counter clears and bounded appends, lie in the
new shrinking arena. This permits each native segment to run with the
scheduler control memory overlaid below the data.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput

open BurstRAM Compression

variable {w a g : ℕ}

abbrev Within (lo hi z : ℕ) := lo ≤ z ∧ z < hi

end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePackets
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open BurstRAM Compression ShrinkBundlePlan
open ShrinkBundlePlan.Scheduled (Stage)
open scoped Fin.CommRing

variable {k : Type*}
  [_root_.Field k]

/-- The ordered bundle stages from preliminary placement to the absolute motif-ID scan. -/
abbrev stages := ShrinkBundlePlan.Scheduled.order

end CompressorRecords.ShrinkBundlePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyPrepareHeaderAccess
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addresses touched by the relocated greedy initializer

The control-word prefix runs entirely in registers. The next block clears
one label and writes the two words at the beginning of the vertex record.
The final block increments the private cursor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy.PrepareAccess

open BurstRAM Compression
open scoped Fin.CommRing

variable {w N width d : ℕ} {V : Type*}

/-- Membership in the half-open interval of physical addresses from `lo` to `hi`. -/
def Interval (lo hi x : ℕ) := lo ≤ x ∧ x < hi

end CompressorRecords.Greedy.PrepareAccess

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshFrontFrame
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Guarded refresh gather, directory and segment scans

The first two scans read only the old incidence columns. The offset scan reads the new
scratch columns, using the translated destination stored by the bundle scan. All three
write inside the selected level's allocation and return consecutive ordinal cursors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.FrontFrame

open BurstRAM Compression Compression.Refresh
open Allocation NewSlots
open scoped Fin.CommRing

variable {w a g : ℕ}

/-- An address in the half-open interval allocated to this refresh level. -/
def LevelCell (P : Plan) (x : ℕ) : Prop := P.start ≤ x ∧ x < P.stop

end CompressorRecords.PortRefresh.FrontFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshIncidenceWorkerSafety
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry MotifConversion NewSlots Allocation

variable {w : ℕ}

/-- An inclusive lower bound and exclusive upper bound in the packed allocation. -/
def interval (lo hi x : ℕ) := lo ≤ x ∧ x < hi

end CompressorRecords.PortRefresh.IncidenceWorkerSafety

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshTermDataFrame
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scheduler frames for the refresh demand, supply and expander-ROM workers

These three passes read and write inside the packed refresh allocation.
A single tie pass preserves every previously completed demand cell. Supply
visits preserve the term records and advance the supply prefix. Each fixed
ROM row starts at its own edge ordinal and fills the two reverse-edge cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.TermDataFrame

open BurstRAM Compression Compression.Refresh
open Compression.DegreeRefresh SpectralGeometry NewSlots Allocation
open scoped Fin.CommRing

/-- Addresses from the refresh allocation's start inclusive to its stop exclusive. -/
def InArena (P : Plan) (addr : ℕ) := P.start ≤ addr ∧ addr < P.stop

end CompressorRecords.PortRefresh.TermDataFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermPackets
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open BurstRAM Compression ShrinkInput
open scoped Classical Fin.CommRing

/-- The two native stages of term preparation, gathering AB/CD demand widths and selecting a
term for each motif. -/
inductive Stage where
  | gather | select
  deriving DecidableEq

end CompressorRecords.ShrinkTermPackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorNativePassRates
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open BurstRAM Schedule Compression PassTimeline

/-- Uniform source-rate bound taking the maximum over all shrink indices and the refresh rate. -/
def commonRawRate {s : ℕ} (shrinking : Fin s → ℕ) (refresh : ℕ) :=
  max (Finset.univ.sup shrinking) refresh

/-- Source rate for a particular scheduled pass, selected from the indexed shrink rates or the
single refresh rate. -/
def rawPassRate {s : ℕ} (p : PassTimeline.Pass s) (shrinking : Fin s → ℕ) (refresh : ℕ) :=
  match p with | .shrink i => shrinking i | .refresh => refresh

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationSelectorRow
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open Compression CompressorRecords NetworkKernel BurstRAM
open CompressorRecords.Schedule CompressorRecords.Schedule.Online
open scoped Fin.CommRing

variable {k : Type*}
  [Field k]
  {A : Type*}
  [CommRing A]
  {a g b n w : ℕ}

variable {d initial phases : ℕ}

theorem of_length {m : ℕ} (xs : List (List Bool)) (len : xs.length=m) :
    ∃ t : Fin m → List Bool, List.ofFn t = xs := by
  subst m
  exact ⟨xs.get,List.ofFn_get _⟩

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTimelineDepth
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The stored level number of each chronological block visit

A pass advances the stored history by one level, while its calendar ordinal
advances by its number of physical rows. The current history length agrees
with the block number and shrinking or refresh index at every pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PassTimeline

variable {steps : ℕ}

/-- History level of a pass, counting all previous blocks and the preceding passes in the
current block. -/
def Located.depth (loc : Located steps) : ℕ :=
  loc.block*(steps+1) + match loc.pass with | .shrink i => i.val | .refresh => steps

/-- Every pass in the list has its position plus `first` as its stored history depth. -/
def Numbered (first : ℕ) (xs : List (Located steps)) : Prop :=
  ∀ i : Fin xs.length, xs[i.val].depth = first+i.val

@[simp] theorem oneBlock_length (steps t : ℕ) : (oneBlock steps t).length = steps+1 := by simp [oneBlock]

@[simp] theorem timeline_length (steps T : ℕ) : (timeline steps T).length = T*(steps+1) := by
  induction T with
  | zero => simp [timeline]
  | succ t ih =>
    simp only [timeline,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,oneBlock_length]
    change (timeline steps t).length+_ = _
    rw [ih,Nat.succ_mul]

end CompressorRecords.PassTimeline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentPackets
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open Compression BurstRAM
open ShrinkResidentLayout
open scoped Fin.CommRing

/-- A resident-directory operation, either writing owners, clearing counts, appending preimages
for one resident kind, or publishing one of the six heads. -/
inductive Stage
  | owners (maps : Bool)
  | clear (maps : Bool)
  | append (maps : Bool)
  | header (i : Fin 6)

/-- The three visits that build one resident directory, assigning owners, clearing site counts
and appending occurrence identifiers in order. -/
def scans (maps : Bool) : List Stage := [.owners maps,.clear maps,.append maps]

/-- Execution order of the twelve stages, building hidden-field rows, then party-map rows, then
publishing their six pointers. -/
def order : List Stage := scans false ++ scans true ++ (List.finRange 6).map Stage.header

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotFixedOperands
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical read addresses of the shrinking slot planners

The fixed block computes its slot operands from the pitch word, the two
level headers and the stored layout bit. The arithmetic locating that bit
includes the two greedy directories, the ranked bundles and the motif terms.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkSlotCalendar

open BurstRAM Compression ShrinkSlotPlan.Scheduled
open scoped Fin.CommRing

/-- The physical inputs of the slot planners at a shrinking substep. The
fixed level header consists of 54 scalars, six incidence pointers and six
table pointers. -/
def RootCell (pitch old next score x : ℕ) : Prop :=
  x = pitch ∨ (old ≤ x ∧ x < old+66) ∨ (next ≤ x ∧ x < next+66) ∨ x = score

end CompressorRecords.ShrinkSlotCalendar

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedEmission
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The shrinking directory produced by the selected native term and placement passes -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.ShrinkScheduledTail

open BurstRAM Compression
open PairSimulation.TraversalRows
open scoped Fin.CommRing

variable {k R : Type*}
  [_root_.Field k]
  [CommRing R]
variable {w g : ℕ}
variable {tape : List Bool}
variable {positions blocks t cap n : ℕ}

theorem and_rec {a b : Prop} {motive : a ∧ b → Sort*}
    (f : ∀ x y, motive ⟨x, y⟩) (h : a ∧ b) : And.rec (motive := motive) f h = f h.1 h.2 := by
  cases h
  rfl

end CompressorRecords.ShrinkScheduledTail

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkGeometryCharge
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calls and probes of installed selected shrinking geometry -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedTailPackets

open BurstRAM Compression Schedule ScheduledTrace
open scoped Fin.CommRing Classical

variable {k : Type*}
  [_root_.Field k]
variable {a g w : ℕ}
variable (start : ℕ)
variable {fuel : ℕ}

/-- Source cost per incoming position. It uses the stronger dense-motif
bound of one motif per old arc. -/
def geometryRate (a : ℕ) := 51*2^a+23

end CompressorRecords.SelectedTailPackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledRun
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open BurstRAM Compression
open ShrinkOutput
open scoped Fin.CommRing

variable {k : Type*}
  [_root_.Field k]
variable (start positions blocks round : ℕ) (live : round < blocks)

variable {R : Type*}
  [CommRing R]
variable {g w : ℕ}
variable (fuel cap : ℕ)
variable (tape : List Bool)

/-- Facts of the physical shrinking interval. Keeping their component types
as parameters also lets the kernel check each large stage separately. -/
structure PacketFacts (G F U N Q W M : Prop) : Prop where
  geometry : G
  finish : F
  suffix : U
  suffixLength : N
  quiet : Q
  whole : W
  final : M

end CompressorRecords.ShrinkScheduledRun

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ReaderEnumeration
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Exhaust the Boolean tree with one callback per complete word. -/
def treeSum [AddCommMonoid R] (term : List Bool → R) (k : ℕ) (acc : List Bool) : R :=
  match k with
  | 0 => term acc
  | n+1 => treeSum term n (false::acc) + treeSum term n (true::acc)

end OAI.Computability.MultitapeWeakETH.ReaderEnumeration
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SiteCheck
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Boolean checks at variable slots and clause sites -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck

open IntegerMultiplication FormulaRanks

abbrev Row := Bool × Bool

def check (q : Bool × List Row) : Bool :=
  bif q.1 then !(q.2.any Prod.fst) || !(q.2.any (fun r => !r.1))
  else q.2.any (fun r => r.1 == r.2)

end OAI.Computability.MultitapeWeakETH.CNFNetwork.SiteCheck
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifPorts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Synchronized selector sequences on the incident supply wires -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication VPVNP
open scoped Classical
noncomputable section

theorem same_masks {A : Type} [DecidableEq A] (xs ys : List A)
    (eqs : ∀ t, xs.map (fun x => decide (x=t)) = ys.map (fun y => decide (y=t))) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => have := eqs y; simp at this
  | cons x xs ih =>
    cases ys with
    | nil => have := eqs x; simp at this
    | cons y ys =>
      have head := (List.cons.inj (eqs x)).1
      have same : y=x := by simpa using head.symm
      exact congrArg₂ List.cons same.symm (ih ys (fun t => (List.cons.inj (eqs t)).2))

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifSupply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the selector and synchronization phase of a local motif map -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication VPVNP
open scoped Classical
noncomputable section

def bank {I A : Type} [Fintype I] (f : I → A) : List A := List.ofFn fun i => f ((Fintype.equivFin I).symm i)

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifArguments
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reconstructing both finite coordinates of a motif lookup -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication VPVNP
open scoped Classical
noncomputable section

variable {D J : Type} (src dst : D → J) (j : J)
abbrev Ends := {e // j=src e} ⊕ {e // j=dst e}
def wire : Ends src dst j → D := Sum.elim Subtype.val Subtype.val

def assemble {A : D → Type} (z : ∀ p : Ends src dst j, A (wire src dst j p)) :
    ((e : D) → j=src e → A e) × ((e : D) → j=dst e → A e) :=
  (fun e h => z (.inl ⟨e,h⟩), fun e h => z (.inr ⟨e,h⟩))

variable [Fintype D] [DecidableEq J]

variable {E S : Type}
  [Fintype E]
  [Fintype S]
  (w : S → E → ℕ)

theorem truncate {u bits v : ℕ} (x : Fin (v+u*bits) → Bool) :
    (List.ofFn x).take v = List.ofFn (MotifEntry.payloadBits x) := by
  rw [← Fin.ofFn_take_eq_take_ofFn (Nat.le_add_right v (u*bits))]
  rfl

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.NearSquareRoot_PrecisionGrid
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width and accuracy of complex record multiplication

A complex record uses P192's signed pair of fixed-width words. Its multiplication
forms four full signed integer products, adds and subtracts them in pairs,
shifts both components towards zero, and re-encodes at the original width.
The integer headroom below covers products of two represented operands of norm
up to `2^(13k)`, including before the fractional bits are discarded.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

/-- Fractional precision used for the full-array arithmetic. -/
def fractionBits (k : ℕ) := 70 * k + 1

/-- Width parameter of the balanced integer representation in a complex record. -/
def componentBits (k : ℕ) := 96 * k + 4

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_PrecisionGridStream
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Phase-table prefix multiplication on bounded records

The coefficient streams and operands can all use the grid for `2k+1`.
This leaves enough guard bits for the crude exponential error bound
`4^j` after at most `k` prefix multiplications. In particular neither
a stored prefix nor a local table entry can overflow the record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

/-- A few extra linear bits avoid changing record layouts between local
table construction, global phase streaming, and array arithmetic. -/
def guardedK (k : ℕ) := 2 * k + 1

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_PrecisionChirpTable
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Guard bits for the normalized chirp sums

Each Bluestein multiplier and each restoration diagonal entry is one normalized
sum of at most `2 * a` phases. The integer accumulator adds the real and
imaginary numerators exactly before multiplying by one integer approximation
to the inverse square root. The error accounts for both input approximations
and a final rounding to the working grid.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChirpTable

open Finset

/-- Fractional working precision for a sum over a fiber of length `a`. -/
def sumPrecision (a target : ℕ) := target + Nat.clog 2 a + 5

end ChirpTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_PrecisionChirpSumProgram
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Summation and scaling of fixed-point chirp rows

The P192 regime supplies each local parameter on a descriptor tape. The setup
programs below enumerate all the root words for one coefficient, sum their
signed numerators, compute a reciprocal square root, and multiply and truncate
before storing a finite output record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChirpTable

open IntegerMultiplication FixedPoint

attribute [local irreducible] Nat.clog

set_option maxHeartbeats 2000000

variable {J : Type}
  {a target : J → ℕ}

/-- All values in the Bluestein multiplier table have modulus at most 40.
Six integer bits suffice for its approximate coefficients and for the
unit-modulus spectrum. -/
def sumWidth (a target : ℕ) := sumPrecision a target + 6

attribute [local irreducible] sumWidth sumPrecision

end ChirpTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifBuffers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembling a motif argument from its numerical widths and operand ranges -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication VPVNP MotifConversion
open MotifGrid PairSimulation LocalHistory
open scoped Classical
noncomputable section

variable {X k J D E : Type}
  [Field k]
  [Fintype J]
  [Fintype D]
  [Fintype E]
  [DecidableEq J]
  {a b : D → J}
  {p : D → ℚ}
  {q : E → ℚ}
  {H H' : ℝ}

def endId {A B : Type} {src dst : A → B} {j : B} : Ends src dst j → Bool × A
  | .inl e => (false,e.val)
  | .inr e => (true,e.val)

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Overlay
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Superimposing a scalar expander on the supply graph -/

namespace OAI.Computability.MultitapeWeakETH

open MetricKMedian.PCP VPVNP.SpectralGeometry
open scoped BigOperators

variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq V]

def ports (G : PortGraph V D) (v w : V) : ℕ :=
  (Finset.univ.filter fun d => G.step v d = w).card

/-- The remaining regularity is filled with diagonal arcs. -/
def withLoops (H : Matrix V V ℕ) (degree : ℕ) (v w : V) : ℕ :=
  H v w + if w = v then degree - ∑ u, H v u else 0

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Normalization
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Normalizing the placement and its terminal and advice costs -/

namespace OAI.Computability.MultitapeWeakETH

open Finset VPVNP.SpectralGeometry
open scoped BigOperators

variable {V X : Type} [Fintype V] [Nonempty V] [MetricSpace X]

noncomputable def normalizedDist (a : ℝ) (p : V → X) (v w : V) := a * dist (p v) (p w)

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PinBudget
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Joint pin budget for one fixed high input part and four columns -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork
open Finset MatrixMultiplication.Foundation
open scoped BigOperators Classical
noncomputable section
variable {n b N L : ℕ} {A : Type} [Fintype A] (G : Network n b)

def charge (p : FiniteLaw A) (pin : (v : Site G N) → A → Pin G v) (v : Site G N) :=
  finiteEntropy (p.map (pin v)).mass / Real.log 2

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalk
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Depth-first tape traversal of the placed child packets in a local witness -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication

def data? {A : Type} [Inhabited A] (o : Option A) := o.elim default id

def present {A : Type} (o : Option A) := o.elim false (fun _ => true)

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ResidueFold
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite sums and products of bounded integral-basis representatives -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {m : ℕ} (basis : Module.Basis (Fin m) ℤ R)

abbrev modulus (R : Type) [CommRing R] (w : ℕ) := Ideal.span ({(2:R)^w} : Set R)
abbrev Mod (R : Type) [CommRing R] (w : ℕ) := R ⧸ modulus R w

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShiftLaw
attribute [-instance] _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Entropy price of a retained payload on the common folded supply -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork
open VPVNP.WireTensor MatrixMultiplication.Foundation Finset
open scoped Classical BigOperators
noncomputable section

variable {n b N Q : ℕ} [NeZero N] [NeZero b] {K X : Type} [Field K] [PseudoMetricSpace X]
    (G : Network n b) (tables : Word n → (v : Fin G.vertices) → G.View v → K)

def supplyCost (place : Site G N → X) (a : ℝ) :=
  ∑ e, (width G e:ℝ)*(a*dist (place (src G e)) (place (dst G e)))

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RetainedSupply
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Averaging field-slice entropy over every folded shift -/

namespace OAI.Computability.MultitapeWeakETH.FoldedNetwork

open Finset
open scoped BigOperators Classical
noncomputable section

def gamma := 1-1/Real.sqrt 2
def rho : ℝ := 11/1000
def quadConstant (γ : ℝ) := 1+1/(2-(2:ℝ)^γ)
def retainedInfo (n B : ℕ) := (gamma-4*rho)*n-2*gamma*B-Real.logb 2 (quadConstant gamma)
def maskCost (n b : ℕ) := ((n ⌈/⌉ b : ℕ):ℝ)*(4*b:ℕ)*entropyBits (1/100)

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenStep
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open BurstRAM CompressorRecords ShrinkSliceArrays
open scoped Fin.CommRing

variable {W p r k : ℕ}

/-- Each pair consists of a dense hidden ID and the actual independent
bits to consume. Address and width conditions are checked against memory. -/
abbrev Row := ℕ × List Bool

end PairSimulation.ShrinkHiddenGuess

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenGuess
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing the complete absorbed-field row

The native count probe controls a forward scan of the selected owner's ID
directory. Each iteration reads its actual term cells and consumes one
independent field in the restricted order. The private storage is indexed
by dense ID, so both motif incidences refer to the same guessed bit word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkHiddenGuess

open BurstRAM
open scoped Fin.CommRing

variable {W p r k : ℕ}
  {reg : Fin 22 ↪ Fin r}
  {done : Fin p}

/-- The choice stream for an ordered row of hidden fields, formed by concatenating their bit
lists in scan order. -/
def stream (rows : List Row) := rows.flatMap Prod.snd

end PairSimulation.ShrinkHiddenGuess

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenParser
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open Compression CompressorRecords ShrinkHistoryRows LocalHistory NetworkKernel
open scoped Classical

variable {a g : ℕ}

theorem order_member {U V : Type} (o : Order U) (f : U → V) (e : U) :
    f e ∈ List.ofFn (fun j => f (o.entries j)) :=
  List.mem_ofFn.mpr ⟨o.entries.symm e, congrArg f (o.entries.apply_symm_apply e)⟩

theorem skip_empty (a b c : List Bool) (ha : a = c) (hb : b.length = 0) :
    a ++ b = c := by simp [ha, List.length_eq_zero_iff.mp hb]

end PairSimulation.ShrinkHiddenSlots

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenDecode
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decoding an arbitrary complete native hidden-field stream

The same field widths that the native loop reads determine a partition of
any sufficiently long bit list. This includes empty fields and preserves
the remaining bits for the next node operation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkHiddenGuess

open BurstRAM

variable {W p r k : ℕ}

/-- Replace each field's bits, retaining its ID and consuming its recorded width. -/
def decode : List Row → List Bool → List Row × List Bool
  | [], bs => ([],bs)
  | e::es, bs =>
    let next := decode es (bs.drop e.2.length)
    ((e.1,bs.take e.2.length)::next.1,next.2)

end PairSimulation.ShrinkHiddenGuess

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkHiddenCapacity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Capacity of the shrinking hidden-field directory on the sparse grid -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkHidden

open VPVNP Compression CompressorRecords
open PairSimulation ShrinkHistoryRows BurstRAM Filter
noncomputable section

variable {k : Type}
  [_root_.Field k]

/-- The tape reader only needs the public rows. Use an empty node arena in the
native certificate that also supplies those rows' IDs and widths. -/
def regions : LeafArena.Regions := ⟨⟨0,0⟩,0,0,0⟩

end
end OAI.Computability.MultitapeWeakETH.ShrinkHidden
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparseClock
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A dyadic, integer-computable choice of the sparsification budget -/

namespace OAI.Computability.MultitapeWeakETH

/-- One every q binary length bits contributes a doubling to the budget. -/
def sparseBudget (q n : ℕ) := 2^(Nat.log 2 n / q)

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_StackDecision
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Boolean decisions on finite stacks compiled to the Weak ETH tape clock -/

namespace OAI.Computability.MultitapeWeakETH.DecisionTapes

open DepthThreeLowerBound IntegerMultiplication
open scoped Classical
noncomputable section

variable {A Q I : Type}

/-- Inspect the scanned symbols on the first halt and retain the answer in
one of two final control states. -/
def observe (rule : TM.Rule A Q I) (answer : Q → (I → A) → Bool) : TM.Rule A (Q ⊕ Bool) I
  | .inr _, _ => none
  | .inl q, top =>
    match rule q top with
    | some (p,op) => some (.inl p,op)
    | none => some (.inr (answer q top),fun i => (top i,.stay))

def live (x : TM.Config A Q I) : TM.Config A (Q ⊕ Bool) I := ⟨.inl x.pc,x.tape⟩

end
end OAI.Computability.MultitapeWeakETH.DecisionTapes
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Supply
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Supply costs and simultaneous bounds for a common graph -/

namespace OAI.Computability.MultitapeWeakETH

open Finset VPVNP.SpectralGeometry
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

def directedMultiplicity (src dst : E → V) (i j : V) : ℕ :=
  ∑ e, if src e = i then (if dst e = j then 1 else 0) else 0

def supplyMultiplicity (src dst : E → V) (i j : V) :=
  directedMultiplicity src dst i j + directedMultiplicity dst src i j

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchColumn
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the two observations and the unused outgoing bit at each switch offset -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open IntegerMultiplication CNFNetwork CNFNetwork.SiteCheck
open NearSquareRoot.Benes VPVNP Compression
noncomputable section

abbrev Row := Bool × Bool × Bool

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_VariableClock
attribute [-instance] _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging the traversal and the sparse searches to the original variable count -/

namespace OAI.Computability.MultitapeWeakETH.VariableClock

open IntegerMultiplication
noncomputable section

def volume (cut K n s : ℕ) := cut+2*n+8*(n*(4*K^2*s^4))+1

def depth (d N : ℕ) := ⌊(N:ℝ)^(1-1/(d:ℝ))⌋₊

def exponent (cut K d q n : ℕ) :=
  let s := sparseBudget q n
  n/s+depth d (volume cut K n s)

end
end OAI.Computability.MultitapeWeakETH.VariableClock
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_VariableSetup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building the actual padded inputs from the canonical formula alone -/

namespace OAI.Computability.MultitapeWeakETH.VariableSetup

open IntegerMultiplication DyadicBudget VariableClock
open scoped Classical
noncomputable section

def visits (K n s : ℕ) := (24*K*s^2*n+1)^2*2^(n/s+1)

end
end OAI.Computability.MultitapeWeakETH.VariableSetup
end


