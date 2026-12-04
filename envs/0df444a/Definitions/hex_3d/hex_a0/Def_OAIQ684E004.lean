-- Prove2me | Definitions.hex_3d.hex_a0.Def_OAIQ684E004
-- name    : OAIQ684E004
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T16:51:47.136806+00:00
-- url     : https://prove2.me/theorems/3da0ffe1-fcc7-5d59-894a-febb31474071
-- title:
--   Definitions bundle OAIQ684E004 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 678 declarations of OpenAI's Lean: 450 definitions, 50 inductive types or structures, 7 instances and 171 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Interface.Does`, `OAI.Computability.IntegerMultiplication.Interface.codeY`, `OAI.Computability.IntegerMultiplication.Interface.inList`, `OAI.Computability.IntegerMultiplication.Interface.raw`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram.fiberList`, `OAI.Computability.MultitapeWeakETH.DecisionTapes.observation`, `OAI.Computability.MultitapeWeakETH.Difference.borrow`, `OAI.Computability.MultitapeWeakETH.Difference.process`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.auxSupply`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.binaryMaps`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.binarySupply`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.carryAfter`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.checks`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.copyMaps`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.coreSupply`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.decode`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.demand`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.diffBlock`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.errorMasks`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.maps`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.pairedStep`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.read`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.rowPin`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.tests`, `OAI.Computability.MultitapeWeakETH.FoldedNetwork.typedSupply`, `OAI.Computability.MultitapeWeakETH.FrameProgram.closed`, `OAI.Computability.MultitapeWeakETH.FrameProgram.consumed`, `OAI.Computability.MultitapeWeakETH.MiddleCountBridge`, `OAI.Computability.MultitapeWeakETH.MotifFields.digit`, `OAI.Computability.MultitapeWeakETH.NativeGrid.pathCode`, `OAI.Computability.MultitapeWeakETH.Network.parallelMap`, `OAI.Computability.MultitapeWeakETH.Network.parallelSupply`, `OAI.Computability.MultitapeWeakETH.PhysicalBlocks.PhaseAgrees`, `OAI.Computability.MultitapeWeakETH.PhysicalBlocks.traceNetwork`, `OAI.Computability.MultitapeWeakETH.PortZero`, `OAI.Computability.MultitapeWeakETH.PriceZero`, `OAI.Computability.MultitapeWeakETH.SpectralTarget`, `OAI.Computability.MultitapeWeakETH.StackInterpreter.fresh`, `OAI.Computability.MultitapeWeakETH.TablePipeline.combined`, `OAI.Computability.MultitapeWeakETH.TablePipeline.left` and 460 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `IntegerMultiplication_Interface`, `KMedian_Expanders_ExpanderFamily`, `KMedian_Expanders_Rademacher`, `KMedian_Expanders_SmallBias`, `KMedian_Expanders_Walsh`, `KMedian_PCP_FiniteTest`, `MatrixMultiplication_Entropy_ComplexConditionalPrefixWords`, `MatrixMultiplication_Entropy_ComplexHierarchyEntropy`, `MultitapeWeakETH_BinaryDisplay`, `MultitapeWeakETH_BitRates`, `MultitapeWeakETH_BlockSubtraction`, `MultitapeWeakETH_Cloud`, `MultitapeWeakETH_CorrectedDisplay`, `MultitapeWeakETH_CyclicKeys`, `MultitapeWeakETH_DispatchProgram`, `MultitapeWeakETH_EncodedDecision`, `MultitapeWeakETH_ExternalRoot`, `MultitapeWeakETH_FieldColumns`, `MultitapeWeakETH_FoldedDisplay`, `MultitapeWeakETH_FoldedSlices`, `MultitapeWeakETH_FourCopyTensor`, `MultitapeWeakETH_FrameDecoding`, `MultitapeWeakETH_Grouping`, `MultitapeWeakETH_MotifFields`, `MultitapeWeakETH_PhysicalEpoch`, `MultitapeWeakETH_PhysicalPaths`, `MultitapeWeakETH_PinBudget`, `MultitapeWeakETH_Price`, `MultitapeWeakETH_Processor`, `MultitapeWeakETH_ProcessorWires`, `MultitapeWeakETH_ShrinkDemandAddress`, `MultitapeWeakETH_StackInterpreter`, `MultitapeWeakETH_TablePipeline`, `MultitapeWeakETH_TraceNetwork`, `MultitapeWeakETH_TraceSchedule`, `MultitapeWeakETH_TypeCoding`, `MultitapeWeakETH_VariableSetup`, `NearSquareRoot_CRTControlledBenes`, `NearSquareRoot_CRTControlledBenesCompiler`, `NearSquareRoot_CRTControlledBenesRead`, `NearSquareRoot_CRTControlledBenesSplit`, `VPVNP_BitSlotIndex`, `VPVNP_CompressionBoundedBind`, `VPVNP_CompressionHistory`, `VPVNP_CompressionState`, `VPVNP_CompressionTemplates`, `VPVNP_CompressorBlockHeaderPlan`, `VPVNP_CompressorChoiceGrid`, `VPVNP_CompressorChoiceGridStage`, `VPVNP_CompressorChoiceRoot`, `VPVNP_CompressorDescriptorSpace`, `VPVNP_CompressorDescriptorTableFits`, `VPVNP_CompressorFlatRowOperands`, `VPVNP_CompressorFlowFootprint`, `VPVNP_CompressorGreedyVisitAccess`, `VPVNP_CompressorPayloadCall`, `VPVNP_CompressorRecordFrame`, `VPVNP_CompressorRecordGreedyInit`, `VPVNP_CompressorRecordGreedySlots`, `VPVNP_CompressorRecordIncidenceLayout`, `VPVNP_CompressorRecordPlacement`, `VPVNP_CompressorRecordPreimageScan`, `VPVNP_CompressorRecordPreimages`, `VPVNP_CompressorRecordRefreshAdmitted`, `VPVNP_CompressorRecordRefreshAllSlots`, `VPVNP_CompressorRecordRefreshAllocation`, `VPVNP_CompressorRecordRefreshArgumentAddress`, `VPVNP_CompressorRecordRefreshArgumentSite`, `VPVNP_CompressorRecordRefreshBaseOutput`, `VPVNP_CompressorRecordRefreshBuild`, `VPVNP_CompressorRecordRefreshDemandScan`, `VPVNP_CompressorRecordRefreshDirectory`, `VPVNP_CompressorRecordRefreshExternal`, `VPVNP_CompressorRecordRefreshNewSlots`, `VPVNP_CompressorRecordRefreshOldWidths`, `VPVNP_CompressorRecordRefreshPhases`, `VPVNP_CompressorRecordRefreshRAM`, `VPVNP_CompressorRecordRefreshScan`, `VPVNP_CompressorRecordRefreshSupplyScan`, `VPVNP_CompressorRecordScores`, `VPVNP_CompressorRecordSlots`, `VPVNP_CompressorRecordTable`, `VPVNP_CompressorRecordsBlockPlanner`, `VPVNP_CompressorRecordsBundleLists`, `VPVNP_CompressorRecordsBundleRAM`, `VPVNP_CompressorRecordsCursorRAM`, `VPVNP_CompressorRecordsDemandOutput`, `VPVNP_CompressorRecordsDemandRAM`, `VPVNP_CompressorRecordsOnline`, `VPVNP_CompressorRecordsPhaseRecipe`, `VPVNP_CompressorRecordsPortRankRAM`, `VPVNP_CompressorRecordsRowRecipe`, `VPVNP_CompressorRecordsSchedule`, `VPVNP_CompressorRecordsShrinkFrame`, `VPVNP_CompressorRecordsShrinkGraph`, `VPVNP_CompressorRecordsShrinkGreedy`, `VPVNP_CompressorRecordsShrinkOutputBuild`, `VPVNP_CompressorRecordsShrinkPlacement`, `VPVNP_CompressorRecordsShrinkRAM`, `VPVNP_CompressorRecordsShrinkRankArena`, `VPVNP_CompressorRecordsShrinkRankSpace`, `VPVNP_CompressorRefreshArgumentPlan`, `VPVNP_CompressorRefreshLevelRecipe`, `VPVNP_CompressorRefreshMapFrameFields`, `VPVNP_CompressorRefreshOperandInputs`, `VPVNP_CompressorRefreshScheduledRuns`, `VPVNP_CompressorRefreshTraversalHeaders`, `VPVNP_CompressorScatterCall`, `VPVNP_CompressorScheduledSlotRates`, `VPVNP_CompressorShrinkABSliceRecipe`, `VPVNP_CompressorShrinkKernelSlices`, `VPVNP_CompressorShrinkOutputAllocation`, `VPVNP_CompressorShrinkResidentLayout`, `VPVNP_CompressorShrinkResidentOwners`, `VPVNP_CompressorShrinkResidentsPlan`, `VPVNP_CompressorShrinkSelectedPlan`, `VPVNP_CompressorShrinkTablesPhysical`, `VPVNP_CompressorShrinkTermPhases`, `VPVNP_CompressorShrinkTermRecipe`, `VPVNP_CompressorSliceAdjacency`, `VPVNP_CompressorSliceAdjacencyNative`, `VPVNP_CompressorSliceAdjacencyRows`, `VPVNP_CompressorSlicePairVisit`, `VPVNP_CompressorSlotBaseFootprint`, `VPVNP_CompressorSlotCoreAccess`, `VPVNP_CompressorSlotFinish`, `VPVNP_CompressorSlotFrames`, `VPVNP_CompressorSlotLevel`, `VPVNP_CompressorSlotLevelRecipe`, `VPVNP_CompressorSlotLevelRun`, `VPVNP_CompressorSlotOutputLayout`, `VPVNP_CompressorSlotOwnerFootprint`, `VPVNP_CompressorSlotOwners`, `VPVNP_CompressorSlotScatter`, `VPVNP_CompressorSlotSelectedAccess`, `VPVNP_CompressorSlotState`, `VPVNP_CompressorSlotWidthState`, `VPVNP_CompressorSourceTransport`, `VPVNP_CompressorSurvivingImage`, `VPVNP_CompressorSurvivingNative`, `VPVNP_CompressorTermRecordScan`, `VPVNP_CompressorTermWorkerRecipe`, `VPVNP_ConfigurationLimits`, `VPVNP_ContractionClass`, `VPVNP_ContractionValue`, `VPVNP_CrossingCard`, `VPVNP_CrossingPlacement`, `VPVNP_ExteriorLevels`, `VPVNP_LiveHeaderBounded`, `VPVNP_LiveOneShot`, `VPVNP_LiveStageOperands`, `VPVNP_MarkedSplitIdentity`, `VPVNP_MarkedTensor`, `VPVNP_MatrixWire`, `VPVNP_MotifBase`, `VPVNP_MotifConversion`, `VPVNP_MotifGrid`, `VPVNP_MotifParameters`, `VPVNP_MotifWirePowers`, `VPVNP_NetworkHalfIso`, `VPVNP_PackingPreimages`, `VPVNP_PairResidentFrameColumn`, `VPVNP_PairShrinkABFrameAddress`, `VPVNP_PairShrinkCallFields`, `VPVNP_PairShrinkHiddenSlots`, `VPVNP_PairShrinkOldHalfAddresses`, `VPVNP_PairShrinkSurvivingBuffer`, `VPVNP_PairShrinkSurvivingColumn`, `VPVNP_PairShrinkSurvivingFrames`, `VPVNP_PairShrinkSurvivingPointers`, `VPVNP_PairSimulationEntryWork`, `VPVNP_PairSimulationLeafScalarStartup`, `VPVNP_PairSimulationLeafStartup`, `VPVNP_PairSimulationMapResidentRows`, `VPVNP_PrimedCounterGuessWord`, `VPVNP_PrimedCounterRename`, `VPVNP_PrimedStackRAMCode`, `VPVNP_RAMPrivateLog`, `VPVNP_RAMProcessorBank`, `VPVNP_RAMProcessorFlow`, `VPVNP_RAMTapeAddressLogControl`, `VPVNP_RAMTapeAddressLogLoad`, `VPVNP_RAMTapeAddressLogPhases`, `VPVNP_RAMTapeAddressLogStore`, `VPVNP_RAMTapeISAOperand`, `VPVNP_RAMTapeISAPorts`, `VPVNP_RAMTapeISAPrepare`, `VPVNP_RAMTapeISASemantics`, `VPVNP_RAMTapeProcessorPublic`, `VPVNP_RAMTapePublicGeometryPorts`, `VPVNP_RAMTapePublicOperandPorts`, `VPVNP_RAMTapePublicOperandStartup`, `VPVNP_RAMTapeSiteEndpointWords`, `VPVNP_RAMTapeSiteProcessorPorts`, `VPVNP_RAMTapeSuccessorParameters`, `VPVNP_RAMTapeWordComparison`, `VPVNP_RAMTapeWordISAClear`, `VPVNP_ShiftedBlocks`, `VPVNP_ShiftedResidue`, `VPVNP_ShrinkFieldBounds`, `VPVNP_ShrinkHistory`, `VPVNP_ShrinkPayload`, `VPVNP_ShrinkStateInput`, `VPVNP_SlotDemandSlices`, `VPVNP_SpectralCatalyst`, `VPVNP_SpectralCompactGap`, `VPVNP_SpectralLocalization`, `VPVNP_SpectralLocalizationCone`, `VPVNP_SpectralMatching`, `VPVNP_SpectralMidpointTower`, `VPVNP_SpectralRealizable`, `VPVNP_SpectralRelabel`, `VPVNP_SpectralStateHom`, `VPVNP_SpectralStrictComparison`, `VPVNP_SplitWireExtension`, `VPVNP_SplitWires`, `VPVNP_StarContraction`, `VPVNP_StarEmbedding`, `VPVNP_StateCount`, `VPVNP_StatePassHistory`, `VPVNP_StructuredStacks`, `VPVNP_TensorExtensionMatching`, `VPVNP_TensorRestrictionSemiring`, `VPVNP_TensorRestrictionSpectrum`, `VPVNP_TwoMarkedSplit`, `VPVNP_TwoMarkedTransport`, `VPVNP_VacuumPairing`, `VPVNP_WireCoupling`, `VPVNP_WireExpanders`, `VPVNP_WireGeodesic`, `VPVNP_WireSpectrum`, `VPVNP_WireTensor`.
--
--   **Imports.** It imports the published bundles `Def_OAIIntMulTapes`, `Def_OAIMultitapeWeakETH` and `Def_SubexponentialSAT`; the bundles `OAIQ684E000`, `OAIQ684E001` and `OAIQ684E002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E005`, `OAIQ684E006`, `OAIQ684E007` and `OAIQ684E008`; the statements `OAI.Computability.MultitapeWeakETH.FoldedNetwork.folded_geometry` and `OAI.Computability.MultitapeWeakETH.price_of_variable_weakETH`; the proof of `OAI.Computability.MultitapeWeakETH.FoldedNetwork.folded_geometry`.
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
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_d9.hex_f9.Def_OAIMultitapeWeakETH
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002

section
-- module Solutions.OAIQ684.Compat
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- `norm_num` cannot decide equalities of `Fin` literals here (oaiq-091). -/
@[simp] theorem fin3_lit_0_1 : ((0 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin3_lit_1_0 : ((1 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_0_1 : ((0 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_1_0 : ((1 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_0_1 : ((0 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_0_2 : ((0 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_4 : ((0 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_1_0 : ((1 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_1_2 : ((1 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_1_4 : ((1 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_2_0 : ((2 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_2_1 : ((2 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_2_4 : ((2 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_3_0 : ((3 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_3_1 : ((3 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_3_2 : ((3 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_3_4 : ((3 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_4_0 : ((4 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_4_1 : ((4 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_4_2 : ((4 : Fin 5) = 2) ↔ False := by decide
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Interface
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Standard conversion for two input strings and one output. Specialized to Boolean letters.
Costs linear. -/

namespace Interface
open Code

def raw (l : List Ltr) : Reg Ltr := fun i => if i=0 then l else []

abbrev Does (c : Cmd) (E : Env) (l w : List Ltr) (k) :=
  Prog.Run E c (raw l) k (raw w)

def inList (E₁ E₂ : Cmd) : Cmd :=
  .look 0 fun v => .join (.pop 0) <| match v with
  | some (.bit b) => .join (.again 0) (.join (.push 0 (.bit b)) (.push 0 .node))
  | some .sep => E₁
  | _ => E₂
-- if none, preceding pop allowed (empty no effect).

def codeY : Cmd := inList (.pass) (.push 0 (.bit false))

end Interface

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.KMedian_PCP_FiniteTest
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPFiniteTest

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

section Rates
variable {S T : Type} [Fintype S] [Fintype T]

theorem testRate_mono {p q : S → Prop} (h : ∀ s, p s → q s) : testRate p ≤ testRate q := by
  classical
  apply expect_le_expect
  intro s _
  by_cases hp : p s
  · simp [hp, h s hp]
  · simp only [ite_eq_right hp]; split_ifs <;> norm_num

end Rates

end MetricKMedian.PCP

end Inline_PCPFiniteTest

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_Walsh
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.MetricKMedian.PCP.Walsh.cayley_step _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

variable {I : Type} [Fintype I]

variable [DecidableEq I]

lemma character_mean (b : BitVector I) : (𝔼 x, character b x) = if b=0 then 1 else 0 := by
  classical
  by_cases hb : b=0
  · subst b; simp
  rw [ite_eq_right hb]
  obtain ⟨i,hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (funext h)
  have hd : dot b (Pi.single i 1) ≠ 0 := by simpa only [dot_single] using hi
  have hbalance := linear_nonzero_rate (dotHom b) (Pi.single i 1) hd
  have he (x : BitVector I) : character b x=1-2*(if dot b x ≠ 0 then (1:ℝ) else 0) := by
    unfold character sign
    split_ifs <;> norm_num; simp_all
  simp_rw [he]
  rw [expect_sub_distrib, ← mul_expect, Fintype.expect_const]
  have hh : (𝔼 x : BitVector I, if dot b x ≠ 0 then (1:ℝ) else 0) =
      testRate (fun x => dotHom b x ≠ 0) := by
    unfold testRate
    apply expect_congr rfl
    intro x _
    by_cases hx : dot b x ≠ 0 <;> simp [dotHom,hx]
  rw [hh,hbalance]
  norm_num

end Walsh
end MetricKMedian.PCP

end Inline_PCPWalsh

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_Rademacher
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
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

include hf hmean

theorem large_sum_rate (n : ℕ) (a : ℝ) (ha : 0 < a) :
    testRate (fun c : Fin n → S => a ≤ |wordSum f n c|) * a^10 ≤ 945*(n:ℝ)^5 := by
  classical
  have hm : testRate (fun c : Fin n → S => a ≤ |wordSum f n c|) * a^10 ≤ moment f n 10 := by
    unfold testRate moment
    rw [expect_mul]
    apply expect_le_expect
    intro c _
    dsimp only
    by_cases hc : a ≤ |wordSum f n c|
    · rw [ite_eq_left hc, one_mul]
      have hpow := pow_le_pow_left₀ (le_of_lt ha) hc 10
      simpa only [Even.pow_abs (by decide : Even 10)] using hpow
    · rw [ite_eq_right hc, zero_mul]
      exact Even.pow_nonneg (by decide : Even 10) _
  exact hm.trans (moments_bound f hf hmean n).2.2.2.2

end Rademacher
end MetricKMedian.PCP

end Inline_PCPRademacher

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_SmallBias
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section Inline_PCPSmallBias

namespace MetricKMedian.PCP
open Finset
open scoped BigOperators

lemma testRate_exists_le_sum {S B : Type} [Fintype S] [Fintype B] (p : B → S → Prop) :
    testRate (fun s => ∃ b, p b s) ≤ ∑ b, testRate (p b) := by
  classical
  unfold testRate
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro s _
  by_cases h : ∃ b, p b s
  · rw [ite_eq_left h]
    obtain ⟨b,hb⟩ := h
    calc
      (1:ℝ) = (if p b s then 1 else 0) := by rw [ite_eq_left hb]
      _ ≤ ∑ b, if p b s then (1:ℝ) else 0 :=
        single_le_sum (f := fun b => if p b s then (1:ℝ) else 0)
          (fun b _ => by split_ifs <;> norm_num) (mem_univ b)
  · rw [ite_eq_right h]
    exact sum_nonneg (fun b _ => by split_ifs <;> norm_num)

namespace Walsh
variable {I : Type} [Fintype I] [DecidableEq I]

lemma small_bias_word_bound (b : BitVector I) (n : ℕ) (ρ : ℝ) (hn : 0 < n) (hρ : 0 < ρ) :
    testRate (fun g : Fin n → BitVector I => b≠0 ∧ ρ ≤ |bias g b|) * ((n:ℝ)*ρ)^10 ≤
      945*(n:ℝ)^5 := by
  classical
  by_cases hb : b=0
  · subst b
    have he : testRate (fun g : Fin n → BitVector I => (0:BitVector I)≠0 ∧ ρ ≤ |bias g 0|)=0 := by
      simp [testRate]
    rw [he,zero_mul]
    positivity
  have hbmean : (𝔼 x, character b x)=0 := by rw [character_mean,ite_eq_right hb]
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hh := Rademacher.large_sum_rate (character b) (character_cases b) hbmean n ((n:ℝ)*ρ)
    (mul_pos hnR hρ)
  have hi : testRate (fun g : Fin n → BitVector I => b≠0 ∧ ρ ≤ |bias g b|) ≤
      testRate (fun g : Fin n → BitVector I => (n:ℝ)*ρ ≤ |Rademacher.wordSum (character b) n g|) := by
    apply testRate_mono
    intro g hg
    unfold bias at hg
    rw [Fintype.expect_eq_sum_div_card] at hg
    simp only [Fintype.card_fin,abs_div,abs_of_pos hnR] at hg
    change (n:ℝ)*ρ ≤ |∑ i, character b (g i)|
    have ht := (le_div_iff₀ hnR).mp hg.2
    simpa only [mul_comm] using ht
  exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans hh

theorem exists_small_bias (n : ℕ) (ρ : ℝ) (hn : 0 < n) (hρ : 0 < ρ)
    (hsize : (Fintype.card (BitVector I):ℝ)*945*(n:ℝ)^5 < ((n:ℝ)*ρ)^10) :
    ∃ g : Fin n → BitVector I, ∀ b, b≠0 → |bias g b| < ρ := by
  classical
  let p (b : BitVector I) (g : Fin n → BitVector I) := b≠0 ∧ ρ ≤ |bias g b|
  have hu := testRate_exists_le_sum p
  have hbound : testRate (fun g : Fin n → BitVector I => ∃ b, p b g) * ((n:ℝ)*ρ)^10 ≤
      (Fintype.card (BitVector I):ℝ)*945*(n:ℝ)^5 := by
    calc
      _ ≤ (∑ b, testRate (p b))*((n:ℝ)*ρ)^10 := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = ∑ b, testRate (p b)*((n:ℝ)*ρ)^10 := sum_mul _ _ _
      _ ≤ ∑ _b : BitVector I, 945*(n:ℝ)^5 := sum_le_sum (fun b _ => small_bias_word_bound b n ρ hn hρ)
      _ = _ := by simp <;> ring
  have hlt : testRate (fun g : Fin n → BitVector I => ∃ b, p b g) < 1 := by
    have hh := hbound.trans_lt hsize
    have hw : 0 < ((n:ℝ)*ρ)^10 := pow_pos (mul_pos (Nat.cast_pos.mpr hn) hρ) _
    nlinarith
  by_contra h
  push Not at h
  have hall : ∀ g : Fin n → BitVector I, ∃ b, p b g := by
    intro g
    obtain ⟨b,hb,hbad⟩ := h g
    exact ⟨b,hb,hbad⟩
  have he : testRate (fun g : Fin n → BitVector I => ∃ b, p b g)=1 := by
    rw [testRate_congr (fun g => iff_true_intro (hall g)),testRate_true]
  linarith

theorem exists_base_generators : ∃ g : Fin (2^44) → BitVector (Fin 176),
    ∀ b, b≠0 → |bias g b| ≤ 1/10 := by
  obtain ⟨g,hg⟩ := exists_small_bias (I := Fin 176) (2^44) (1/10) (by positivity) (by norm_num)
    (by simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] <;> norm_num)
  exact ⟨g,fun b hb => le_of_lt (hg b hb)⟩

noncomputable def baseGenerators : Fin (2^44) → BitVector (Fin 176) :=
  Classical.choose exists_base_generators
noncomputable def baseGraph : PortGraph (BitVector (Fin 176)) (Fin (2^44)) := cayley baseGenerators

end Walsh
end MetricKMedian.PCP

end Inline_PCPSmallBias

end OAI
end

section
-- module Solutions.OAIQ684.KMedian_Expanders_ExpanderFamily
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

noncomputable def base : PortGraph Branch SmallPort :=
  Walsh.baseGraph.relabel baseVertexEquiv (Equiv.refl SmallPort)

noncomputable def graph : (n : ℕ) → PortGraph (Vertex n) Degree
  | 0 => { rotate := Equiv.refl _
           involutive := fun _ => rfl }
  | n+1 => (graph n).square.zigzag base

end ExpanderFamily
end MetricKMedian.PCP

end Inline_PCPExpanderFamily

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ComplexHierarchyEntropy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.labelRecordZero_subsingleton
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.MatrixMultiplication.ConditionalLabels.normalizedCountLaw_mass _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.appendCode_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.appendPrefix_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.decodedFine_eq_geometryDecode _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.finePrefix_val _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.mem_conditionalFinset _root_.OAI.MatrixMultiplication.Foundation.ConditionalPrefixWords.oldPrefix_val _root_.OAI.MatrixMultiplication.Foundation.FiniteLaw.uniform_mass _root_.OAI.MatrixMultiplication.Foundation.RationalLaw.toFiniteLaw_mass _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

namespace FiniteLabelHierarchy

variable {Label : ℕ → Type u} [∀ n, Fintype (Label n)] {depth : ℕ}

@[simp] theorem refinementEntropy_eq_zero_of_le
    (h : FiniteLabelHierarchy Label depth) {n : ℕ} (hn : depth ≤ n) :
    h.refinementEntropy n = 0 := by
  simp only [refinementEntropy, dite_eq_right (Nat.not_lt.mpr hn)]

def recordLaw (h : FiniteLabelHierarchy Label depth) :
    FiniteLaw (LabelRecord Label depth) := h.prefixLaw depth le_rfl

def ofLawLabels {A : Type v} [Fintype A] (p : FiniteLaw A)
    (labels : ∀ n, A → Label n) (depth : ℕ) : FiniteLabelHierarchy Label depth where
  conditional n _ r := (p.conditional (labelRecordOf labels n) r).map (labels n)

end FiniteLabelHierarchy

end
end MatrixMultiplication.Foundation

end OAI
end

section
-- module Solutions.OAIQ684.MatrixMultiplication_Entropy_ComplexConditionalPrefixWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

variable {A : Type u} [Fintype A] {Label : ℕ → Type v}
  [∀ n, Fintype (Label n)]

variable {Position : Type w} [Fintype Position]
variable {counts : A → ℕ} {labels : ∀ n, A → Label n} {n t : ℕ}

section Root

omit [∀ n, Fintype (Label n)]

local instance (priority := low) instDecidableEq_solutions_rf12d06_1 {B : Type*} : DecidableEq B := Classical.decEq B
theorem rootPopulation (counts : A → ℕ) (labels : ∀ n, A → Label n) (t : ℕ)
    (r : LabelRecord Label 0) :
    sourcePrefixCounts (fun a => t * counts a) labels 0 r = ∑ a, t * counts a := by
  cases r
  unfold sourcePrefixCounts pushforwardCounts
  apply Finset.sum_congr rfl
  intro a ha
  exact ite_eq_left (Subsingleton.elim _ _)

def rootPrefixWord (counts : A → ℕ) (labels : ∀ n, A → Label n) (t : ℕ)
    (Position : Type w) [Fintype Position]
    (hN : Fintype.card Position = ∑ a, t * counts a) :
    ExactPrefix counts labels 0 t Position := by
  classical
  refine ⟨fun _ => PUnit.unit, ?_⟩
  intro r
  cases r
  calc
    _ = Fintype.card Position := by
      unfold wordPopulation
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))
    _ = ∑ a, t * counts a := hN
    _ = sourcePrefixCounts (fun a => t * counts a) labels 0 PUnit.unit :=
      (rootPopulation counts labels t PUnit.unit).symm

@[simp] theorem rootPrefixWord_val (counts : A → ℕ) (labels : ∀ n, A → Label n) (t : ℕ)
    (hN : Fintype.card Position = ∑ a, t * counts a) (i : Position) :
    (rootPrefixWord counts labels t Position hN).val i = PUnit.unit := rfl

end Root

section Terminal

omit [∀ n, Fintype (Label n)]

variable {depth : ℕ}

local instance (priority := low) instDecidableEq_solutions_rf12d06_2 {B : Type*} : DecidableEq B := Classical.decEq B
theorem prefixSymbol_in_source_range (word : ExactPrefix counts labels depth t Position)
    (i : Position) : ∃ a : A, labelRecordOf labels depth a = word.val i := by
  by_contra hnone
  have hnot : ∀ a : A, labelRecordOf labels depth a ≠ word.val i := not_exists.mp hnone
  have hzero : sourcePrefixCounts (fun a => t * counts a) labels depth (word.val i) = 0 := by
    simp [sourcePrefixCounts, pushforwardCounts, hnot]
  have hpos : 0 < wordPopulation word.val (word.val i) :=
    Fintype.card_pos_iff.mpr ⟨⟨i, rfl⟩⟩
  rw [word.property (word.val i)] at hpos
  exact (Nat.ne_of_gt hpos) hzero

def sourceSymbol (word : ExactPrefix counts labels depth t Position) (i : Position) : A :=
  Classical.choose (prefixSymbol_in_source_range word i)

@[simp] theorem sourceSymbol_record (word : ExactPrefix counts labels depth t Position)
    (i : Position) : labelRecordOf labels depth (sourceSymbol word i) = word.val i :=
  Classical.choose_spec (prefixSymbol_in_source_range word i)

theorem sourceSymbol_eq_iff
    (hinjective : Function.Injective (labelRecordOf labels depth))
    (word : ExactPrefix counts labels depth t Position) (i : Position) (a : A) :
    sourceSymbol word i = a ↔ word.val i = labelRecordOf labels depth a := by
  constructor
  · intro h
    rw [← sourceSymbol_record word i, h]
  · intro h
    exact hinjective ((sourceSymbol_record word i).trans h)

def decodeSourceWord (hinjective : Function.Injective (labelRecordOf labels depth))
    (word : ExactPrefix counts labels depth t Position) :
    PopulationWords Position (fun a => t * counts a) := by
  refine ⟨fun i => sourceSymbol word i, ?_⟩
  intro a
  calc
    wordPopulation (fun i => sourceSymbol word i) a =
        wordPopulation word.val (labelRecordOf labels depth a) :=
      Fintype.card_congr (Equiv.subtypeEquivRight
        (fun i => sourceSymbol_eq_iff hinjective word i a))
    _ = sourcePrefixCounts (fun a => t * counts a) labels depth (labelRecordOf labels depth a) :=
      word.property _
    _ = t * counts a := pushforwardCounts_apply (fun a => t * counts a)
      (labelRecordOf labels depth) hinjective a

def encodeSourceWord (counts : A → ℕ) (labels : ∀ n, A → Label n) (depth t : ℕ)
    (hinjective : Function.Injective (labelRecordOf labels depth))
    (word : PopulationWords Position (fun a => t * counts a)) :
    ExactPrefix counts labels depth t Position := by
  refine ⟨fun i => labelRecordOf labels depth (word.val i), ?_⟩
  intro r
  by_cases hr : ∃ a : A, labelRecordOf labels depth a = r
  · obtain ⟨a, rfl⟩ := hr
    calc
      wordPopulation (fun i => labelRecordOf labels depth (word.val i))
          (labelRecordOf labels depth a) = wordPopulation word.val a := by
        simp only [wordPopulation, hinjective.eq_iff]
      _ = t * counts a := word.property a
      _ = sourcePrefixCounts (fun a => t * counts a) labels depth (labelRecordOf labels depth a) :=
        (pushforwardCounts_apply (fun a => t * counts a)
          (labelRecordOf labels depth) hinjective a).symm
  · have hnot : ∀ a : A, labelRecordOf labels depth a ≠ r := not_exists.mp hr
    simp [wordPopulation, sourcePrefixCounts, pushforwardCounts, hnot]

@[simp] theorem encodeSourceWord_val (counts : A → ℕ) (labels : ∀ n, A → Label n)
    (depth t : ℕ) (hinjective : Function.Injective (labelRecordOf labels depth))
    (word : PopulationWords Position (fun a => t * counts a)) (i : Position) :
    (encodeSourceWord counts labels depth t hinjective word).val i =
      labelRecordOf labels depth (word.val i) := rfl

@[simp] theorem sourceSymbol_encodeSourceWord (counts : A → ℕ) (labels : ∀ n, A → Label n)
    (depth t : ℕ) (hinjective : Function.Injective (labelRecordOf labels depth))
    (word : PopulationWords Position (fun a => t * counts a)) (i : Position) :
    sourceSymbol (encodeSourceWord counts labels depth t hinjective word) i = word.val i :=
  hinjective (sourceSymbol_record (encodeSourceWord counts labels depth t hinjective word) i)

def sourcePrefixEquiv (counts : A → ℕ) (labels : ∀ n, A → Label n) (depth t : ℕ)
    (Position : Type w) [Fintype Position]
    (hinjective : Function.Injective (labelRecordOf labels depth)) :
    ExactPrefix counts labels depth t Position ≃ PopulationWords Position (fun a => t * counts a) where
  toFun word := decodeSourceWord hinjective word
  invFun word := encodeSourceWord counts labels depth t hinjective word
  left_inv word := by
    apply Subtype.ext
    funext i
    exact sourceSymbol_record word i
  right_inv word := by
    apply Subtype.ext
    funext i
    exact sourceSymbol_encodeSourceWord counts labels depth t hinjective word i

@[simp] theorem sourcePrefixEquiv_apply_val (counts : A → ℕ) (labels : ∀ n, A → Label n)
    (depth t : ℕ) (hinjective : Function.Injective (labelRecordOf labels depth))
    (word : ExactPrefix counts labels depth t Position) (i : Position) :
    (sourcePrefixEquiv counts labels depth t Position hinjective word).val i =
      sourceSymbol word i := rfl

@[simp] theorem sourcePrefixEquiv_symm_val (counts : A → ℕ) (labels : ∀ n, A → Label n)
    (depth t : ℕ) (hinjective : Function.Injective (labelRecordOf labels depth))
    (word : PopulationWords Position (fun a => t * counts a)) (i : Position) :
    ((sourcePrefixEquiv counts labels depth t Position hinjective).symm word).val i =
      labelRecordOf labels depth (word.val i) := rfl

end Terminal

end MatrixMultiplication.Foundation.ConditionalPrefixWords

end

end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WireTensor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

namespace WireTensor

variable {k : Type u} {J : Type v}

/-- Move the factors indexed by `R` to the prescribed parties, grouping all
factors at the same party into one local basis. -/
noncomputable def placedTensor {R : Type*} [Fintype R] (place : R → J) (B : R → Type w)
    [∀ r, Fintype (B r)] (T : Array k B) : Tensor k J where
  Basis j := (r : R) → j = place r → B r
  finiteBasis _ := by classical exact inferInstance
  coeff x := T (fun r ↦ x (place r) r rfl)

end WireTensor


universe z

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FourCopyTensor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypePin _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeRaw _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {K R : Type} [Field K] [Fintype R]

abbrev parallelSupply (G : Network n b) (K R : Type) [Field K] [Fintype R] :=
  wireNetwork (k:=K) (G.parallelSrc (R:=R)) G.parallelDst (fun e => Word (G.width e.2))

/-- At an original site all copies read the same input block but use
independent internal wires and their independently programmed field tables. -/
def parallelMap (tables : R → (v : Fin G.vertices) → G.View v → K)
    (v : Fin G.vertices) (pin : G.localBits G.input v → Bool)
    (out : R → G.localBits G.output v → Bool) (wire : (parallelSupply G K R).Basis v) : K :=
  ∏ r, tables r v (fun e => if h : G.src e.val = v then wire.1 (r,e.val) h.symm
    else wire.2 (r,e.val) (e.property.resolve_left h).symm,pin,out r)

end
end OAI.Computability.MultitapeWeakETH.Network
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BlockSubtraction
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Reindex the VPVNP fixed-width encoding into the physical machine's
most-significant-first word convention. -/
def residueWord (n : ℕ) : Fin (2^n) ≃ Word n :=
  (RAMSerialization.wordBits n).trans (Fin.revPerm.arrowCongr (Equiv.refl Bool))

namespace Difference
open TapeWord

def borrow (a b : List Bool) (k : ℕ) := (subScan false (a.take k) (b.take k)).2

end Difference
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Processor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local correction, borrow propagation and folded payload coordinates -/

namespace OAI.Computability.MultitapeWeakETH.Difference

open VPVNP
open scoped Classical
noncomputable section

/-- Process one pair of corrected blocks. Outgoing difference bits are
zero-padded only after subtracting the actual (possibly short) block. -/
def process (n j : ℕ) {b : ℕ} (left right maskL maskR : Word b) (carry : Bool) : Word b × Bool :=
  let ans := TapeWord.subScan carry (unpack n j (correction left maskL)) (unpack n j (correction right maskR))
  (message b 0 ans.1,ans.2)

end
end OAI.Computability.MultitapeWeakETH.Difference
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TablePipeline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

abbrev combined := wireNetwork (k:=K) (Sum.elim a c) (Sum.elim b d) (Alphabet U W)

def left (j : J) (wire : (combined a b c d U W (K:=K)).Basis j) :
    (wireNetwork (k:=K) a b U).Basis j :=
  ⟨fun e h => wire.1 (.inl e) h,fun e h => wire.2 (.inl e) h⟩

def right (j : J) (wire : (combined a b c d U W (K:=K)).Basis j) :
    (wireNetwork (k:=K) c d W).Basis j :=
  ⟨fun e h => wire.1 (.inr e) h,fun e h => wire.2 (.inr e) h⟩

variable {X Z : J → Type} [∀ j, Fintype (X j)]
    (first : ∀ j, X j → (wireNetwork (k:=K) a b U).Basis j → K)
    (next : ∀ j, Z j → X j → (wireNetwork (k:=K) c d W).Basis j → K)

def localMap (j : J) (z : Z j) (wire : (combined a b c d U W (K:=K)).Basis j) : K :=
  ∑ x, next j z x (right a b c d U W j wire) * first j x (left a b c d U W j wire)

/-- Typed labels can be sent through a binary wire with any larger alphabet.
Selecting the encoded endpoint indices preserves the exact equality checks
at loops as well as at distinct sites. -/
theorem restrict_alphabets (small big : E → Type) [∀ e, Fintype (small e)] [∀ e, Fintype (big e)]
    (encode : (e : E) → small e ↪ big e) :
    Restricts (wireNetwork (k:=K) a b big) (wireNetwork a b small) := by
  let lift (j : J) (x : (wireNetwork (k:=K) a b small).Basis j) :
      (wireNetwork (k:=K) a b big).Basis j :=
    ⟨fun e h => encode e (x.1 e h),fun e h => encode e (x.2 e h)⟩
  refine ⟨fun j x y => if lift j x = y then 1 else 0,?_⟩
  rw [applyLocal_pullback]
  funext x
  simp only [wireNetwork,lift,Function.Embedding.apply_eq_iff_eq]

end
end OAI.Computability.MultitapeWeakETH.TablePipeline
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ProcessorWires
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypePin _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeRaw _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

abbrev auxSupply (K : Type) [Field K] := wireNetwork (k:=K) (auxSrc G (N:=N)) (auxDst G) Message

variable {K : Type} [Field K]
def checks (emit : Fin 4 → Block n b → Word b) (step : ProcessorRule (n:=n) (b:=b))
    (v : Site G N) (wire : (auxSupply G K (N:=N)).Basis v) : Prop :=
  match v with
  | .inl v => ∀ r j (h : v = G.output j), wire.1 (.inl (r,j)) (congrArg Sum.inl h) = emit r j
  | .inr (.inl j) =>
    let raw := fun r => wire.2 (.inl (r,j)) rfl
    let old := if j.val = 0 then fun _ => false else
      wire.2 (.inr (.inl ((finRotate _).symm j))) (congrArg (processor G) ((finRotate _).apply_symm_apply j).symm)
    let result := step j raw old
    wire.1 (.inr (.inr j)) rfl = result.1 ∧ wire.1 (.inr (.inl j)) rfl = result.2
  | .inr (.inr _) => True

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FoldedSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

abbrev coreSupply (K : Type) [Field K] := wireNetwork (k:=K) (coreSrc G (N:=N)) (coreDst G) (CoreMessage G)

def copyMaps (tables : Fin 4 → (v : Fin G.vertices) → G.View v → K)
    (v : Site G N) (pin : Pin G v) (ext : Raw G v) (wire : (coreSupply G K (N:=N)).Basis v) : K :=
  match v with
  | .inl v => G.parallelMap tables v pin ext
      (fun e h => wire.1 e (congrArg Sum.inl h),fun e h => wire.2 e (congrArg Sum.inl h))
  | .inr _ => 1

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FoldedDisplay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def pairedStep (j : Block n b) (masks raw : Fin 4 → Word b) (old : Bool → Bool) :
    (Bool → Word b) × (Bool → Bool) :=
  let result (lane : Bool) := Difference.process n j.val (raw (column lane false)) (raw (column lane true))
    (masks (column lane false)) (masks (column lane true)) (old lane)
  (fun lane => (result lane).1,fun lane => (result lane).2)

def tests (hb : 0 < b) (v : Site G N) (p : Pin G v) (ext : Raw G v) :
    (auxSupply G K (N:=N)).Basis v → Prop :=
  checks G (localEmit G hb v ext) (fun j => pairedStep j (localMasks G v p)) v

abbrev demand (hb : 0 < b) (l r : Fin L → Fin n) :=
  wireNetwork (k:=K) (destination G (N:=N) hb ∘ l) (destination G hb ∘ r) (fun _ => Bool)

/-- Each terminal exposes precisely the bits assigned to it, in both lanes.
This includes the two distinct half-edges of a colocated pair. -/
def read (hb : 0 < b) (l r : Fin L → Fin n) (v : Site G N) (w : (auxSupply G K (N:=N)).Basis v) :
    (demand G hb l r (K:=K)).Basis v :=
  (fun j h => w.2 (.inr (.inr (indexOf hb (l j)))) h false ⟨(l j).val%b,Nat.mod_lt _ hb⟩,
   fun j h => w.2 (.inr (.inr (indexOf hb (r j)))) h true ⟨(r j).val%b,Nat.mod_lt _ hb⟩)

abbrev typedSupply (K : Type) [Field K] := TablePipeline.combined (K:=K) (coreSrc G (N:=N)) (coreDst G)
  (auxSrc G) (auxDst G) (CoreMessage G) Message

/-- Each site's matrix is a function of its own pin value only. The four
field tables and the two exposed intervals can be chosen separately per shift. -/
def maps (hb : 0 < b) (l r : Fin L → Fin n) (tables : Fin 4 → (v : Fin G.vertices) → G.View v → K)
    (v : Site G N) (p : Pin G v) (z : (demand G hb l r (K:=K)).Basis v)
    (wire : (typedSupply G K (N:=N)).Basis v) : K :=
  let prior := TablePipeline.left (coreSrc G) (coreDst G) (auxSrc G) (auxDst G) (CoreMessage G) Message v wire
  let post := TablePipeline.right (coreSrc G) (coreDst G) (auxSrc G) (auxDst G) (CoreMessage G) Message v wire
  ∑ ext, (if tests G hb v p ext post ∧ z = read G hb l r v post then 1 else 0) *
    copyMaps G tables v p ext prior

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CorrectedDisplay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def errorMasks (b : ℕ) (z : Fin 4 → Word n) (target : Fin 4 → Fin (2^n))
    (r : Fin 4) (j : Block n b) : Word b :=
  Difference.maskFor (Difference.message b j.val (List.ofFn (z r)).reverse)
    (Difference.message b j.val (BurstRAM.wordBits (target r)))

def carryAfter (target : Fin 4 → Fin (2^n)) (j : Block n b) (lane : Bool) :=
  Difference.borrow (BurstRAM.wordBits (target (column lane false))) (BurstRAM.wordBits (target (column lane true)))
    ((j.val+1)*b)

def diffBlock (target : Fin 4 → Fin (2^n)) (j : Block n b) (lane : Bool) :=
  Difference.message b j.val (BurstRAM.wordBits (difference target lane))

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BinaryDisplay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

abbrev binarySupply (K : Type) [Field K] := wireNetwork (k:=K) (src G (N:=N)) (dst G)
  (fun e => Fin (2^width G e))

/-- The local decoding maps depend solely on the graph and wire widths.
The same decoding works for all shifts and all rows. -/
theorem decode_restriction : Restricts (binarySupply G K (N:=N)) (typedSupply G K (N:=N)) := by
  let a := Sum.elim (coreSrc G (N:=N)) (auxSrc G)
  let b' := Sum.elim (coreDst G (N:=N)) (auxDst G)
  have a_eq : src G (N:=N) = a := by funext e; rcases e with ⟨i,e⟩ | h <;> rfl
  have b_eq : dst G (N:=N) = b' := by funext e; rcases e with ⟨i,e⟩ | h <;> rfl
  unfold binarySupply
  rw [a_eq,b_eq]
  apply TablePipeline.restrict_alphabets
  intro e
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  rw [alphabet_card,Fintype.card_fin]

def decode := Classical.choose (decode_restriction G (N:=N) (K:=K))

def binaryMaps {L : ℕ} (hb : 0 < b) (l r : Fin L → Fin n)
    (tables : Fin 4 → (v : Fin G.vertices) → G.View v → K)
    (v : Site G N) (p : Pin G v) (z : (demand G hb l r (K:=K)).Basis v)
    (wire : (binarySupply G K (N:=N)).Basis v) : K :=
  ∑ x, maps G hb l r tables v p z x * decode G v x wire

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.VPVNP_WireSpectrum
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral points on finite multipartite tensors

A spectral point of Section 2 of *VP and VNP differ over every field* is a
nonnegative, normalized, additive and multiplicative function that is monotone
under local linear restriction. This presentation uses coefficient arrays and
derives invariance under mutual restrictions from monotonicity.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor


variable {k : Type u} {J : Type v} [Field k] [Fintype J]

/-- Product of a finite family of tensors, regrouping all factors at each party. -/
noncomputable def tensorFamilyProduct {E : Type} [Fintype E] (T : E → Tensor.{u,v,0} k J) :
    Tensor.{u,v,0} k J where
  Basis j := (e : E) → (T e).Basis j
  finiteBasis _ := by classical exact inferInstance
  coeff x := ∏ e, (T e).coeff (fun j ↦ x j e)

namespace SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

theorem wireDistance_nonneg (a b : J) : 0 ≤ F.wireDistance a b :=
  div_nonneg (Real.log_nonneg (F.one_le_wireDimension a b (by decide))) (Real.log_pos (by norm_num)).le

/-- Every positive-dimensional wire follows the same power law at this spectral point. -/
theorem value_wire_eq_rpow (a b : J) {q : ℕ} (hq : 0 < q) :
    (F.value (wire a b (Fin q)) : ℝ) = (q : ℝ) ^ F.wireDistance a b :=
  monotone_dimension_power_law (F.wireDimension a b) (F.wireDimension_monotone a b) hq

end SpectralPoint

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TypeCoding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Independent colors extracted from prescribed joint types -/

namespace OAI.Computability.MultitapeWeakETH

open MatrixMultiplication MatrixMultiplication.Foundation
open ConditionalPrefixWords StageHierarchyResources LabelHierarchyCounts HierarchySeparationRates
open Filter
open scoped BigOperators Topology Classical

def prefixBit : (n : ℕ) → LabelRecord (fun _ => Bool) n → Fin n → Bool
  | 0, _, i => Fin.elim0 i
  | n+1, r, i => Fin.lastCases r.2 (prefixBit n r.1) i

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Grouping
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Regrouping a restriction along an arbitrary placement of its parties -/

namespace OAI.Computability.MultitapeWeakETH

open VPVNP.WireTensor Finset
open scoped Classical BigOperators

variable {K V J : Type} [Field K] [Fintype V] [Fintype J]

noncomputable abbrev groupAt (f : V → J) (T : Tensor K V) := placedTensor f T.Basis T.coeff

def groupProductEquiv (f : V → J) (T U : Tensor K V) (j : J) :
    (tensorProduct (groupAt f T) (groupAt f U)).Basis j ≃ (groupAt f (tensorProduct T U)).Basis j where
  toFun p v h := (p.1 v h,p.2 v h)
  invFun p := (fun v h => (p v h).1,fun v h => (p v h).2)
  left_inv _ := rfl
  right_inv _ := rfl

def groupFamilyEquiv {R : Type} [Fintype R] (f : V → J) (T : R → Tensor K V) (j : J) :
    (tensorFamilyProduct (fun r => groupAt f (T r))).Basis j ≃
      (groupAt f (tensorFamilyProduct T)).Basis j where
  toFun p v h r := p r v h
  invFun p r v h := p v h r
  left_inv _ := rfl
  right_inv _ := rfl

def groupWireEquiv {E : Type} [Fintype E] (f : V → J) (a b : E → V) (B : E → Type)
    [∀ e, Fintype (B e)] (j : J) :
    (wireNetwork (k := K) (f ∘ a) (f ∘ b) B).Basis j ≃
      (groupAt f (wireNetwork (k := K) a b B)).Basis j where
  toFun p v h := (fun e hv => p.1 e (h.trans (congrArg f hv)),
    fun e hv => p.2 e (h.trans (congrArg f hv)))
  invFun p := (fun e h => (p (a e) h).1 e rfl,fun e h => (p (b e) h).2 e rfl)
  left_inv _ := rfl
  right_inv p := by
    funext v h
    apply Prod.ext <;> funext e hv <;> subst v <;> rfl

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralRealizable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite configurations of spectral wire distances

A configuration of labelled points is realized up to scale when the distances
between labels are a single positive multiple of their distances in a spectral
wire pseudometric. Several labels may designate the same tensor party.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

/-- The data realizing a matrix of distances by finitely many tensor parties.
The ambient party set has at least two members, as in Section 2. -/
structure WireRealization (k : Type*) [Field k] {ι : Type*} (d : ι → ι → ℝ) where
  /-- Finite ambient party set, with at least two members, carrying the wire metric of the
  realization. -/
  Parties : Type
  [finiteParties : Fintype Parties]
  [nontrivialParties : Nontrivial Parties]
  /-- Spectral point that assigns the wire distance between ambient tensor parties. -/
  spectrum : SpectralPoint k Parties
  /-- Party representing each label of the given configuration. Labels may share a party. -/
  label : ι → Parties
  /-- Positive factor multiplying the spectral wire distances to recover the given labelled
  distances. -/
  scale : ℝ
  scale_pos : 0 < scale
  distances : ∀ i j, d i j = scale * spectrum.wireDistance (label i) (label j)

attribute [instance] WireRealization.finiteParties WireRealization.nontrivialParties

/-- Realizability up to a common positive scale, in the sense of Section 2.2. -/
def RealizableUpToScale (k : Type*) [Field k] {ι : Type*} (d : ι → ι → ℝ) : Prop :=
  Nonempty (WireRealization k d)

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WireGeodesic
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Every finite list of points is jointly realized up to one scale in a
spectral wire pseudometric. -/
def RealizableConfigurations (k X : Type*) [Field k] [PseudoMetricSpace X] : Prop :=
  ∀ n (p : Fin n → X), RealizableUpToScale k (fun i j ↦ dist (p i) (p j))

end WireGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BitRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def bitRate (p : FiniteLaw A) (labels : ℕ → A → Bool) (depth : ℕ) (i : Fin depth) : ℝ :=
  (FiniteLabelHierarchy.ofLawLabels p labels depth).refinementEntropy i / Real.log 2

end
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Price
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The variable-count hypothesis and the characteristic-zero alternative -/

namespace OAI.Computability.MultitapeWeakETH

open OAI.DepthThreeLowerBound OAI.Algorithms.SubexponentialSAT
open VPVNP.SpectralGeometry VPVNP.WireGeometry

/-- Port over the algebraic closure of the prime field in characteristic zero.
The arc sum and ordered independent-pair sum are cross-multiplied. -/
def PortZero : Prop := ∃ (D : ℕ) (Γ : ℝ), 0 < D ∧ 0 < Γ ∧
  ∀ minimum : ℕ, ∃ exponent : ℕ, minimum ≤ 2 ^ exponent ∧
    ∃ graph : RegularArcGraph (Fin (2^exponent)) D,
      (∀ u v, Relation.ReflTransGen (fun a b => 0 < graph.multiplicity a b) u v) ∧
      ∀ (X : Type) [MetricSpace X] [CompleteSpace X], HasFractions X →
        RealizableConfigurations (AlgebraicClosure ℚ) X → ∀ place : Fin (2^exponent) → X,
          (D : ℝ) * (∑ u, ∑ v, dist (place u) (place v) ^ 2) ≤
            Γ * (2 : ℝ)^exponent *
              ∑ u, ∑ port : Fin D, dist (place u) (place (graph.reverse (u, port)).1) ^ 2

def PriceZero : Prop := ¬ PortZero

/-- The decision consequence needed from Middle, Theorem 3.2, after taking
width three, setting all weights to one and testing the exact count for positivity. -/
def MiddleCountBridge : Prop :=
  PortZero → PowerSavingDecision (fun _ formula => decide (0 < SAT.count formula))

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.VPVNP_ConfigurationLimits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Limits of scaled finite spectral configurations

The compactness step in Lemma 2.3 uses a positive lower bound on the diameter
of a normalized configuration. For a fixed set of `k ≥ 2` used parties, the
spanning-tree estimate supplies the lower bound `1 / (k - 1)`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open Filter Set
open scoped NNReal Topology

universe u v

variable {k : Type u} [Field k] {J : Type v} [Fintype J] [Nonempty J]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A matrix of labeled wire distances realized at one spectral point and one
positive common scale. -/
def Realizes (k : Type u) [Field k] {J : Type v} [Fintype J] {ι : Type*}
    (label : ι → J) (d : ι × ι → ℝ) : Prop :=
  ∃ G : SpectralPoint k J, ∃ t : ℝ, 0 < t ∧ ∀ i : ι × ι,
    t * G.wireDistance (label i.1) (label i.2) = d i

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralRelabel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relabeling the parties of a spectral point

In Lemma 2.3 of *VP and VNP differ over every field*, the parties used by a
fixed pattern of labels are identified across different realizations. A
bijection of party sets transports all local restrictions and both tensor
operations, so it gives a spectral point with the corresponding wire distances.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v v' w

namespace WireTensor

variable {k : Type u} {J : Type v} {R : Type v'}

/-- Use a bijection to rename every party of a tensor. The finite local bases
are the same bases, indexed by the new party names. -/
def relabelTensor (e : J ≃ R) (T : Tensor.{u,v',w} k R) : Tensor.{u,v,w} k J where
  Basis j := T.Basis (e j)
  finiteBasis j := T.finiteBasis (e j)
  coeff x := T.coeff (Equiv.piCongrLeft T.Basis e x)

theorem relabelTensor_coeff (e : J ≃ R) (T : Tensor.{u,v',w} k R)
    (x : (r : R) → T.Basis r) :
    (relabelTensor e T).coeff (fun j ↦ x (e j)) = T.coeff x :=
  congrArg T.coeff ((Equiv.piCongrLeft T.Basis e).apply_symm_apply x)

section
variable [CommSemiring k] [Fintype J] [Fintype R]

/-- Local contractions agree after reindexing the sum of basis assignments and
the product of local matrix entries. -/
theorem applyLocal_relabel (e : J ≃ R) {B C : R → Type*} [∀ r, Fintype (B r)]
    (L : ∀ r, C r → B r → k) (f : Array k B) (c : (r : R) → C r) :
    applyLocal (B := fun j ↦ B (e j)) (C := fun j ↦ C (e j))
      (fun j ↦ L (e j)) (fun b ↦ f (Equiv.piCongrLeft B e b)) (fun j ↦ c (e j)) =
      applyLocal L f c := by
  classical
  unfold applyLocal
  symm
  apply Fintype.sum_equiv (Equiv.piCongrLeft B e).symm
  intro b
  simp only [Equiv.apply_symm_apply, Equiv.piCongrLeft_symm_apply]
  exact congrArg (· * f b) (e.prod_comp (fun r ↦ L r (c r) (b r))).symm

theorem Restricts.relabelTensor {T U : Tensor.{u,v',w} k R} (h : Restricts T U) (e : J ≃ R) :
    Restricts (relabelTensor e T) (relabelTensor e U) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨fun j ↦ L (e j), ?_⟩
  funext x
  obtain ⟨c, rfl⟩ := (Equiv.piCongrLeft U.Basis e).symm.surjective x
  exact (applyLocal_relabel e L T.coeff c).trans ((congrFun hL c).trans (relabelTensor_coeff e U c).symm)

theorem relabelTensor_directSum (e : J ≃ R) (T U : Tensor.{u,v',w} k R) :
    Restricts (relabelTensor e (directSum T U)) (directSum (relabelTensor e T) (relabelTensor e U)) ∧
    Restricts (directSum (relabelTensor e T) (relabelTensor e U)) (relabelTensor e (directSum T U)) := by
  classical
  apply restricts_of_reindex (T := relabelTensor e (directSum T U))
    (U := directSum (relabelTensor e T) (relabelTensor e U)) (fun _ ↦ Equiv.refl _)
  intro x
  obtain ⟨c, rfl⟩ := (Equiv.piCongrLeft (fun r ↦ T.Basis r ⊕ U.Basis r) e).symm.surjective x
  have h₁ := applyLocal_relabel e (fun r (c : T.Basis r ⊕ U.Basis r) b ↦
    if c = Sum.inl b then 1 else 0) T.coeff c
  have h₂ := applyLocal_relabel e (fun r (c : T.Basis r ⊕ U.Basis r) b ↦
    if c = Sum.inr b then 1 else 0) U.coeff c
  exact (congrArg₂ (· + ·) h₁ h₂).trans (relabelTensor_coeff e (directSum T U) c).symm

omit [Fintype R] in
theorem relabelTensor_tensorProduct (e : J ≃ R) (T U : Tensor.{u,v',w} k R) :
    Restricts (relabelTensor e (tensorProduct T U)) (tensorProduct (relabelTensor e T) (relabelTensor e U)) ∧
    Restricts (tensorProduct (relabelTensor e T) (relabelTensor e U)) (relabelTensor e (tensorProduct T U)) := by
  apply restricts_of_reindex (T := relabelTensor e (tensorProduct T U))
    (U := tensorProduct (relabelTensor e T) (relabelTensor e U)) (fun _ ↦ Equiv.refl _)
  intro x
  obtain ⟨c, rfl⟩ := (Equiv.piCongrLeft (fun r ↦ T.Basis r × U.Basis r) e).symm.surjective x
  exact (congrArg₂ (· * ·) (relabelTensor_coeff e T (fun r ↦ (c r).1))
    (relabelTensor_coeff e U (fun r ↦ (c r).2))).trans (relabelTensor_coeff e (tensorProduct T U) c).symm

end

namespace SpectralPoint
variable [Field k] [Fintype J] [Fintype R]

/-- Pull a spectral point back along a bijection of its party labels. -/
noncomputable def relabel (F : SpectralPoint k J) (e : R ≃ J) : SpectralPoint k R where
  value T := F.value (relabelTensor e.symm T)
  monotone h := F.monotone (h.relabelTensor e.symm)
  value_unit := F.value_unit
  value_zero T h := F.value_zero _ (funext fun x ↦ congrFun h (Equiv.piCongrLeft T.Basis e.symm x))
  value_directSum T U := (F.value_eq_of_mutual (relabelTensor_directSum e.symm T U)).trans
    (F.value_directSum _ _)
  value_tensorProduct T U := (F.value_eq_of_mutual (relabelTensor_tensorProduct e.symm T U)).trans
    (F.value_tensorProduct _ _)

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralLocalizationCone
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The rational cone used for strict spectral comparison

Appendix A.1 writes a positive element as a sum of differences over nonzero
tensor denominators. Addition can be done over a common tensor denominator,
so a single ordered difference suffices. The witnesses are kept in the
original semiring so they can later be used to recover a restriction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {S A : Type*} [CommSemiring S] [Preorder S] [CommRing A]

/-- Multiplication by a tensor fraction preserves the cone. -/
theorem fractionPositive_mul [NoZeroDivisors S] {f : S →+* A} (H : OrderBounds S) {x y : A}
    (hx : FractionPositive f x) (t u : S) (hu : u ≠ 0) (hy : y * f u = f t) :
    FractionPositive f (y * x) := by
  obtain ⟨a,b,s,hab,hs,hx⟩ := hx
  refine ⟨t*a, t*b, s*u, H.mul_mono t hab, mul_ne_zero hs hu, ?_⟩
  simp only [map_mul]
  calc
    _ = (y * f u) * (x * f s) := by ring
    _ = _ := by rw [hy, hx, mul_sub]

theorem fractionPositive_one [Nontrivial S] (f : S →+* A) (H : OrderBounds S) :
    FractionPositive f 1 := by
  simpa using fractionPositive_difference (f := f) (H.zero_le 1)

theorem fractionPositive_bound (f : S →+* A) (H : OrderBounds S) (x : A)
    (hx : ∃ a b s : S, s ≠ 0 ∧ x * f s = f a - f b) :
    ∃ n : ℕ, FractionPositive f (n • (1 : A) + x) := by
  obtain ⟨a,b,s,hs,hx⟩ := hx
  obtain ⟨n,hn⟩ := H.bounded b
  have hn' : (n : S) ≤ (n : S)*s := by simpa using H.mul_mono (n : S) (H.one_le hs)
  refine ⟨n, (n : S)*s+a, b, s, ?_, hs, ?_⟩
  · exact (hn.trans hn').trans (by simpa using H.add_mono (le_refl ((n:S)*s)) (H.zero_le a))
  · simp only [nsmul_eq_mul, mul_one, map_add, map_mul, map_natCast, add_mul, hx]
    ring

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TensorRestrictionSemiring
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The restriction semiring on a finite party set

The direct sum and parallel tensor product of arrays make their mutual
restriction classes into a commutative semiring. The natural number `n`
is represented by the all-party diagonal with `n` entries. A nonzero array
restricts to the unit, and the product of its local dimensions gives a
natural number that restricts to the array. These are the order bounds
used in Appendix A.1 of *VP and VNP differ over every field*.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.RestrictionClass

universe u v

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

instance instNontrivial : Nontrivial (RestrictionClass k J) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have hz := (ofTensor_eq_zero_iff (k := k) (J := J) unit).1 h
  exact one_ne_zero (α := k) (congrFun hz (fun _ => PUnit.unit))

/-- Nonzero coefficient witnesses in the two factors combine into one in their product. -/
instance instNoZeroDivisors : NoZeroDivisors (RestrictionClass k J) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    rw [← ofTensor_tensorProduct, ofTensor_eq_zero_iff, ofTensor_eq_zero_iff, ofTensor_eq_zero_iff]
    contrapose!
    rintro ⟨hT, hU⟩
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hT
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hU
    exact Function.ne_iff.mpr ⟨fun j => (x j, y j), mul_ne_zero hx hy⟩

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StarContraction
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport of a center covector

For the extension in Theorem 2.4, a covector on the output of a restriction
pulls back through the matrix at the new party. The matrices at the old
parties act after this contraction. Direct sums split the pulled-back
covector into its two coordinate blocks. An embedded old tensor has a
singleton center basis, so it factors through an arbitrary contraction.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w w'

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k]

/-- A general covector on the center leg of an old tensor times an extended
tensor leaves the old tensor intact. -/
theorem contractCenter_old_product (T : Tensor.{u,v,w} k J)
    (U : Tensor.{u,v,w'} k (Option J)) (ξ : (tensorProduct (embedOld T) U).Basis none → k) :
    contractCenter (tensorProduct (embedOld T) U) ξ =
      tensorProduct T (contractCenter U (fun y ↦ ξ (PUnit.unit, y))) := by
  classical
  unfold contractCenter tensorProduct embedOld
  congr 1
  funext x
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Finset.mul_sum, withCenter, mul_left_comm]
  apply Finset.sum_congr rfl
  intro y _
  congr 2
  apply congrArg U.coeff
  funext j
  cases j <;> rfl

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ContractionValue
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Supremum of spectral values of center contractions

In the proof of Theorem 2.4 of *VP and VNP differ over every field*, the
center contraction may use any covector, including on products of several
wires. Its supremal spectral value is monotone under local restrictions.
Direct sums separate into independent blocks, and an embedded old factor
can be evaluated separately.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

variable [Nonempty J]

/-- The real least upper bound used in the root-limit estimates. -/
theorem isLUB_contractionValue (T : Tensor.{u,v,0} k (Option J)) :
    IsLUB (Set.range (fun ξ ↦ (F.value (contractCenter T ξ) : ℝ))) (F.contractionValue T : ℝ) := by
  rw [contractionValue, NNReal.coe_iSup]
  apply isLUB_ciSup
  refine ⟨(F.contractionValue T : ℝ), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact NNReal.coe_le_coe.mpr (F.value_le_contractionValue T ξ)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MatrixWire
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

/-- Place the row and column indices of a matrix at the indicated parties. -/
noncomputable def matrixTensor (a b : J) (M : Matrix I K k) : Tensor k J where
  Basis j := (j = a → I) × (j = b → K)
  finiteBasis _ := by classical exact inferInstance
  coeff x := M ((x a).1 rfl) ((x b).2 rfl)

theorem matrixTensor_one [DecidableEq I] [Zero k] [One k] (a b : J) :
    matrixTensor a b (1 : Matrix I I k) = wire a b I := by
  unfold matrixTensor wire
  congr 1
  funext x
  simp [Matrix.one_apply]

variable [Fintype J] [CommSemiring k]

/-- An exact factorization with inner index `Z` is obtained by acting with
its two factors at the respective ends of a `Z`-dimensional wire. -/
theorem wire_restricts_matrixTensor_of_factorization (a b : J) (M : Matrix I K k)
    (A : Matrix I Z k) (B : Matrix Z K k) (h : ∀ i j, M i j = ∑ z, A i z * B z j) :
    Restricts (wire (k := k) a b Z) (matrixTensor a b M) := by
  classical
  let L (j : J) (x : (j = a → I) × (j = b → K)) (y : (j = a → Z) × (j = b → Z)) :=
    (if e : j = a then A (x.1 e) (y.1 e) else 1) *
    (if e : j = b then B (y.2 e) (x.2 e) else 1)
  refine ⟨L, ?_⟩
  funext x
  let f (y : ∀ j, (j = a → Z) × (j = b → Z)) :=
    (∏ j, L j (x j) (y j)) * (wire (k := k) a b Z).coeff y
  change (∑ y, f y) = M ((x a).1 rfl) ((x b).2 rfl)
  rw [← (wireEndpoints a b Z).sum_comp f, Fintype.sum_prod_type, h]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only [f, L, wireEndpoints, wire, Equiv.coe_fn_mk]
  simp only [Finset.prod_mul_distrib, Fintype.prod_dite_eq']
  simp [mul_ite]

/-- Use the row index as the wire index and put the whole matrix at the column endpoint. -/
theorem wire_restricts_matrixTensor_left (a b : J) (M : Matrix I K k) :
    Restricts (wire (k := k) a b I) (matrixTensor a b M) := by
  classical
  apply wire_restricts_matrixTensor_of_factorization a b M (1 : Matrix I I k) M
  intro i j
  simp [Matrix.one_apply, ite_mul]

/-- Use the column index as the wire index and put the whole matrix at the row endpoint. -/
theorem wire_restricts_matrixTensor_right (a b : J) (M : Matrix I K k) :
    Restricts (wire (k := k) a b K) (matrixTensor a b M) := by
  classical
  apply wire_restricts_matrixTensor_of_factorization a b M M (1 : Matrix K K k)
  intro i j
  simp [Matrix.one_apply, mul_ite]

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StarEmbedding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Embedded old tensor classes

Adjoining the trivial center leg preserves parallel products and reflects
local restrictions. The old factors in a monomial of Theorem 2.4 can thus
be multiplied in the old party set, then embedded as one tensor class.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor.RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

/-- Adjoining a trivial leg is faithful on tensor restriction classes. -/
theorem embedOldClass_injective : Function.Injective (embedOldClass (k := k) (J := J)) := by
  intro x y h
  exact le_antisymm ((embedOldClass_le_iff _ _).1 h.le) ((embedOldClass_le_iff _ _).1 h.ge)

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SplitWires
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Contraction of a split pair of wires

In the first case of Theorem 2.4 of *VP and VNP differ over every field*,
the added party is the common endpoint of two bundles of binary wires.
Contracting with one covector gives a rectangular matrix on the old parties.
The identity covector on equal-size bundles recovers the old equality wire.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k]

/-- Two wire bundles with a common new endpoint and outside endpoints `a` and `b`. -/
noncomputable def splitWires (a b : J) (I K : Type w) [Fintype I] [Fintype K] :
    Tensor k (Option J) :=
  tensorProduct (wire none (some a) I) (wire none (some b) K)

/-- The center keeps one independent index for each bundle. -/
def splitCenterEquiv (a b : J) (I K : Type w) [Fintype I] [Fintype K] :
    I × K ≃ (splitWires (k := k) a b I K).Basis none where
  toFun z := ((fun _ ↦ z.1, fun h ↦ nomatch h), (fun _ ↦ z.2, fun h ↦ nomatch h))
  invFun z := (z.1.1 rfl, z.2.1 rfl)
  left_inv _ := rfl
  right_inv z := by
    apply Prod.ext <;> apply Prod.ext <;> funext h
    all_goals first | rfl | cases h

/-- The old legs keep just the corresponding outside endpoint indices. -/
def splitLeafEquiv (a b : J) (I K : Type w) [Fintype I] [Fintype K] (j : J) :
    (j = a → I) × (j = b → K) ≃ (splitWires (k := k) a b I K).Basis (some j) where
  toFun z := (((fun h : some j = none ↦ nomatch h), fun h ↦ z.1 (Option.some.inj h)),
              ((fun h : some j = none ↦ nomatch h), fun h ↦ z.2 (Option.some.inj h)))
  invFun z := (fun h ↦ z.1.2 (congrArg some h), fun h ↦ z.2.2 (congrArg some h))
  left_inv _ := rfl
  right_inv z := by
    apply Prod.ext <;> apply Prod.ext <;> funext h
    all_goals first | rfl | cases h

/-- In endpoint bases a covector is a rectangular matrix of independent entries. -/
def splitMatrix (a b : J) (I K : Type w) [Fintype I] [Fintype K]
    (ξ : (splitWires (k := k) a b I K).Basis none → k) : Matrix I K k :=
  fun i j ↦ ξ (splitCenterEquiv a b I K (i, j))

/-- Exact readout of the matrix supplied by the center covector. -/
theorem contractCenter_splitWires_coeff (a b : J) (I K : Type w) [Fintype I] [Fintype K]
    (ξ : (splitWires (k := k) a b I K).Basis none → k)
    (x : (j : J) → (splitWires (k := k) a b I K).Basis (some j)) :
    (contractCenter (splitWires a b I K) ξ).coeff x =
      splitMatrix a b I K ξ ((x a).1.2 rfl) ((x b).2.2 rfl) := by
  classical
  let f (c : (splitWires (k := k) a b I K).Basis none) :=
    ξ c * (splitWires (k := k) a b I K).coeff (withCenter c x)
  change (∑ c, f c) = _
  rw [← (splitCenterEquiv (k := k) a b I K).sum_comp f, Fintype.sum_prod_type]
  change (∑ i : I, ∑ j : K, ξ (splitCenterEquiv a b I K (i, j)) *
    ((if i = (x a).1.2 rfl then 1 else 0) * if j = (x b).2.2 rfl then 1 else 0)) = _
  simp [mul_ite, splitMatrix]

/-- A tensor power of an equality wire is one wire whose index is the tuple
of the individual edge indices. -/
theorem wire_power_mutual [Fintype J] (a b : J) (I : Type w) [Fintype I] (n : ℕ) :
    Restricts (wire (k := k) a b (Fin n → I)) (tensorPowerFin n (wire a b I)) ∧
      Restricts (tensorPowerFin n (wire (k := k) a b I)) (wire a b (Fin n → I)) := by
  classical
  let e (j : J) : (Fin n → (j = a → I) × (j = b → I)) ≃
      (j = a → Fin n → I) × (j = b → Fin n → I) :=
    { toFun := fun z ↦ (fun h i ↦ (z i).1 h, fun h i ↦ (z i).2 h)
      invFun := fun z i ↦ (fun h ↦ z.1 h i, fun h ↦ z.2 h i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro x
  simp only [tensorPowerFin, wire, Fintype.prod_boole, funext_iff]
  split_ifs <;> first | rfl | contradiction

/-- The split monomial before regrouping the parallel binary factors. -/
noncomputable def binarySplit (a b : J) (u v : ℕ) : Tensor.{u,v,0} k (Option J) :=
  tensorProduct (tensorPowerFin u (wire none (some a) (Fin 2)))
    (tensorPowerFin v (wire none (some b) (Fin 2)))

/-- Regrouping powers of two binary wires into the two dyadic bundles. -/
theorem binary_splitWires_mutual [Fintype J] (a b : J) (u v : ℕ) :
    let M := binarySplit (k := k) a b u v
    let S := splitWires (k := k) a b (Fin (2 ^ u)) (Fin (2 ^ v))
    Restricts S M ∧ Restricts M S := by
  classical
  have bundle (j : J) (n : ℕ) :
      let W := wire (k := k) none (some j) (Fin (2 ^ n))
      let P := tensorPowerFin n (wire (k := k) none (some j) (Fin 2))
      Restricts W P ∧ Restricts P W := by
    let e : (Fin n → Fin 2) ≃ Fin (2 ^ n) := Fintype.equivOfCardEq (by simp)
    have h := wire_power_mutual (k := k) none (some j) (Fin 2) n
    exact ⟨(wire_restricts_of_embedding _ _ e.toEmbedding).trans h.1,
      h.2.trans (wire_restricts_of_embedding _ _ e.symm.toEmbedding)⟩
  exact ⟨(bundle a u).1.tensorProduct (bundle b v).1, (bundle a u).2.tensorProduct (bundle b v).2⟩

/-- Contraction gives exactly the matrix tensor after local basis changes at the leaves. -/
theorem splitWires_matrix_mutual [Fintype J] (a b : J) (I K : Type w) [Fintype I] [Fintype K]
    (ξ : (splitWires (k := k) a b I K).Basis none → k) :
    let T := contractCenter (splitWires a b I K) ξ
    let M := matrixTensor a b (splitMatrix a b I K ξ)
    Restricts T M ∧ Restricts M T := by
  apply restricts_of_reindex (splitLeafEquiv a b I K)
  intro x
  exact (contractCenter_splitWires_coeff a b I K ξ (fun j ↦ splitLeafEquiv a b I K j (x j))).symm

/-- Conversely every matrix on the two outside endpoints occurs as a center contraction. -/
theorem exists_splitWires_matrix [Fintype J] (a b : J) {I K : Type w} [Fintype I] [Fintype K]
    (M : Matrix I K k) :
    ∃ ξ, Restricts (contractCenter (splitWires a b I K) ξ) (matrixTensor a b M) ∧
      Restricts (matrixTensor a b M) (contractCenter (splitWires a b I K) ξ) := by
  let e := splitCenterEquiv (k := k) a b I K
  let ξ := fun c ↦ M (e.symm c).1 (e.symm c).2
  have hM : splitMatrix a b I K ξ = M := by
    ext i j
    change M (e.symm (e (i, j))).1 (e.symm (e (i, j))).2 = M i j
    rw [e.symm_apply_apply]
  exact ⟨ξ, by simpa only [hM] using splitWires_matrix_mutual a b I K ξ⟩

section Field

variable {k : Type u} [Field k]

namespace SpectralPoint

variable [Fintype J]
variable (F : SpectralPoint k J)

theorem dyadic_wire_value (a b : J) (n : ℕ) :
    (F.value (wire a b (Fin (2 ^ n))) : ℝ) = (2 : ℝ) ^ ((n : ℝ) * F.wireDistance a b) := by
  rw [F.value_wire_eq_rpow a b (by positivity), Real.rpow_natCast_mul (by norm_num)]
  norm_cast

/-- The contracted value is bounded by the wire with the smaller dimension. -/
theorem value_splitWires_le_min (a b : J) (u v : ℕ)
    (ξ : (splitWires (k := k) a b (Fin (2 ^ u)) (Fin (2 ^ v))).Basis none → k) :
    (F.value (contractCenter (splitWires a b (Fin (2 ^ u)) (Fin (2 ^ v))) ξ) : ℝ) ≤
      (2 : ℝ) ^ ((min u v : ℕ) * F.wireDistance a b) := by
  let M := splitMatrix a b (Fin (2 ^ u)) (Fin (2 ^ v)) ξ
  have hm := (splitWires_matrix_mutual a b (Fin (2 ^ u)) (Fin (2 ^ v)) ξ).2
  rcases le_total u v with h | h
  · rw [min_eq_left h, ← F.dyadic_wire_value]
    exact_mod_cast F.monotone ((wire_restricts_matrixTensor_left a b M).trans hm)
  · rw [min_eq_right h, ← F.dyadic_wire_value]
    exact_mod_cast F.monotone ((wire_restricts_matrixTensor_right a b M).trans hm)

/-- Every joint center covector obeys the split target for arbitrary prescribed
nonnegative lengths whose sum equals the old wire distance. -/
theorem value_splitWires_le (a b : J) (u v : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b)
    (ξ : (splitWires (k := k) a b (Fin (2 ^ u)) (Fin (2 ^ v))).Basis none → k) :
    (F.value (contractCenter (splitWires a b (Fin (2 ^ u)) (Fin (2 ^ v))) ξ) : ℝ) ≤
      (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  apply (F.value_splitWires_le_min a b u v ξ).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [← hs, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left u v) h₁)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right u v) h₂)

/-- With equal bundle widths the identity covector attains the split target. -/
theorem exists_splitWires_value_eq (a b : J) (n : ℕ) {l₁ l₂ : ℝ}
    (hs : l₁ + l₂ = F.wireDistance a b) :
    ∃ ξ, (F.value (contractCenter (splitWires a b (Fin (2 ^ n)) (Fin (2 ^ n))) ξ) : ℝ) =
      (2 : ℝ) ^ ((n : ℝ) * l₁ + (n : ℝ) * l₂) := by
  obtain ⟨ξ, h⟩ := exists_splitWires_matrix a b (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) k)
  rw [matrixTensor_one] at h
  rw [← mul_add, hs, ← F.dyadic_wire_value]
  exact ⟨ξ, congrArg (fun z : NNReal ↦ (z : ℝ)) (F.value_eq_of_mutual h)⟩

/-- The same bound for a monomial in the original binary wire generators times any
embedded old tensor. The covector can couple all binary indices. -/
theorem value_binarySplit_monomial_le (T : Tensor.{u,v,0} k J) (a b : J) (u v : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b)
    (ξ : (tensorProduct (embedOld T) (binarySplit a b u v)).Basis none → k) :
    (F.value (contractCenter (tensorProduct (embedOld T) (binarySplit a b u v)) ξ) : ℝ) ≤
      (F.value T : ℝ) * (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  rw [contractCenter_old_product, F.value_tensorProduct, NNReal.coe_mul]
  apply mul_le_mul_of_nonneg_left _ (F.value T).coe_nonneg
  obtain ⟨η, hη⟩ := contractCenter_restricts (binary_splitWires_mutual (k := k) a b u v).1
    (fun y ↦ ξ (PUnit.unit, y))
  exact (NNReal.coe_le_coe.mpr (F.monotone hη)).trans (F.value_splitWires_le a b u v h₁ h₂ hs η)

/-- Equal multiplicities attain the monomial target, with the embedded old factor
passing through the contraction. -/
theorem exists_binarySplit_monomial_eq (T : Tensor.{u,v,0} k J) (a b : J) (n : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b) :
    ∃ ξ, (F.value (contractCenter (tensorProduct (embedOld T) (binarySplit a b n n)) ξ) : ℝ) =
      (F.value T : ℝ) * (2 : ℝ) ^ ((n : ℝ) * l₁ + (n : ℝ) * l₂) := by
  obtain ⟨η, hη⟩ := F.exists_splitWires_value_eq a b n hs
  obtain ⟨ξ, hξ⟩ := contractCenter_restricts (binary_splitWires_mutual (k := k) a b n n).2 η
  refine ⟨fun y ↦ ξ y.2, le_antisymm (F.value_binarySplit_monomial_le T a b n n h₁ h₂ hs _) ?_⟩
  rw [contractCenter_old_product, F.value_tensorProduct, NNReal.coe_mul, ← hη]
  exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (F.monotone hξ)) (F.value T).coe_nonneg

/-- The upper bound holds for the supremum of all joint contractions. -/
theorem contractionValue_binarySplit_monomial_le [Nonempty J]
    (T : Tensor.{u,v,0} k J) (a b : J) (u v : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b) :
    (F.contractionValue (tensorProduct (embedOld T) (binarySplit a b u v)) : ℝ) ≤
      (F.value T : ℝ) * (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  apply (F.isLUB_contractionValue _).2
  rintro _ ⟨ξ, rfl⟩
  exact F.value_binarySplit_monomial_le T a b u v h₁ h₂ hs ξ

/-- The supremum for equal multiplicities is the target itself. -/
theorem contractionValue_binarySplit_monomial_eq [Nonempty J]
    (T : Tensor.{u,v,0} k J) (a b : J) (n : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b) :
    (F.contractionValue (tensorProduct (embedOld T) (binarySplit a b n n)) : ℝ) =
      (F.value T : ℝ) * (2 : ℝ) ^ ((n : ℝ) * l₁ + (n : ℝ) * l₂) := by
  apply le_antisymm (F.contractionValue_binarySplit_monomial_le T a b n n h₁ h₂ hs)
  obtain ⟨ξ, hξ⟩ := F.exists_binarySplit_monomial_eq T a b n h₁ h₂ hs
  rw [← hξ]
  exact NNReal.coe_le_coe.mpr (F.value_le_contractionValue _ ξ)

end SpectralPoint

namespace RestrictionClass

variable [Fintype J]

/-- On restriction classes the two bundles are the corresponding monomial
in the two added generators. -/
@[simp] theorem ofTensor_binarySplit (a b : J) (u v : ℕ) :
    ofTensor (binarySplit (k := k) a b u v) =
      (ofTensor (wire none (some a) (Fin 2))) ^ u * (ofTensor (wire none (some b) (Fin 2))) ^ v := by
  simp only [binarySplit, ofTensor_tensorProduct, ofTensor_tensorPowerFin]

end RestrictionClass

end Field

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TensorRestrictionSpectrum
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral points on the semiring of tensor restriction classes

A spectral point is constant on each class of mutually restricting tensors.
Its real values define a monotone semiring homomorphism on the quotient.
Conversely, monotonicity bounds the values of such a homomorphism below by
zero, so its evaluations on tensor representatives form a spectral point.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

theorem ofSpectralPoint_monotone (F : SpectralPoint k J) : Monotone (ofSpectralPoint F) := by
  intro a b hab
  obtain ⟨T, rfl⟩ := ofTensor_surjective a
  obtain ⟨U, rfl⟩ := ofTensor_surjective b
  exact F.monotone ((ofTensor_le_iff T U).1 hab)

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ContractionClass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_binarySplit _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Center contractions on restriction classes

The supremal contraction value descends to the extended-party restriction
classes. Its additivity evaluates the copy multiplicities on both sides of
the comparison in Theorem 2.4. Multiplication by an embedded old tensor
can also be evaluated, even with an arbitrary covector on the other factor.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.SpectralPoint

open RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J] (F : SpectralPoint k J)

theorem contractionClassValue_monotone : Monotone F.contractionClassValue := by
  intro x y h
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  exact NNReal.coe_le_coe.mpr (F.contractionValue_mono ((ofTensor_le_iff T U).mp h))

theorem contractionClassValue_nonneg (x : RestrictionClass k (Option J)) :
    0 ≤ F.contractionClassValue x := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  exact NNReal.coe_nonneg _

/-- A natural-number copy factor gives that many times the single value. -/
@[simp] theorem contractionClassValue_copies (n : ℕ) (x : RestrictionClass k (Option J)) :
    F.contractionClassValue ((n : RestrictionClass k (Option J)) * x) = n * F.contractionClassValue x := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralCatalyst
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Removing additive slack in strict spectral comparison

Appendix A.1 obtains a comparison with a common summand after clearing
denominators. Trading multiple copies absorbs that summand and leaves a
single multiplicative catalyst. Its size bounds the number of copies needed
for all tensor powers simultaneously.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {S : Type*} [CommSemiring S] [Preorder S] (H : OrderBounds S)
include H

theorem copy_trade {u v w : S} (h : u + w ≤ v + w) (q : ℕ) :
    (q : S) * u + w ≤ (q : S) * v + w := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc
      _ = (q : S) * u + (u + w) := by push_cast <;> ring
      _ ≤ (q : S) * u + (v + w) := H.add_mono le_rfl h
      _ = v + ((q : S) * u + w) := by ring
      _ ≤ v + ((q : S) * v + w) := H.add_mono le_rfl ih
      _ = _ := by push_cast <;> ring

theorem one_le_product {u v : S} (hu : 1 ≤ u) (hv : 1 ≤ v) : 1 ≤ u * v :=
  hu.trans (by simpa using H.mul_mono u hv)

theorem one_le_succ (n : ℕ) : (1 : S) ≤ (n : S) + 1 := by
  simpa using H.add_mono (H.zero_le (n : S)) (le_rfl (a := (1 : S)))

/-- A common summand in the comparison between `(b+1)cX` and `bcY` can
be traded away by taking `q` copies, with `q c Y` large enough to cover it. -/
theorem remove_additive_slack {x y c w : S} (hc : c ≠ 0) (hy : y ≠ 0) (b : ℕ)
    (h : c * (((b : S) + 1) * x) + w ≤ c * ((b : S) * y) + w) :
    ∃ D : S, 1 ≤ D ∧ D * x ≤ D * y := by
  obtain ⟨r, hr⟩ := H.bounded w
  let q := r + 1
  have hq : (1 : S) ≤ q := by simpa [q] using one_le_succ H r
  have hcy := one_le_product H (H.one_le hc) (H.one_le hy)
  have hw : w ≤ (q : S) * (c * y) := calc
    w ≤ (r : S) := hr
    _ ≤ (q : S) := by simpa [q] using H.add_mono (le_rfl (a := (r : S))) (H.zero_le 1)
    _ ≤ _ := by simpa using H.mul_mono (q : S) hcy
  let D := (q : S) * ((b : S) + 1) * c
  refine ⟨D, one_le_product H (one_le_product H hq (one_le_succ H b)) (H.one_le hc), ?_⟩
  calc
    D * x = (q : S) * (c * (((b : S) + 1) * x)) := by dsimp [D] <;> ring
    _ ≤ (q : S) * (c * (((b : S) + 1) * x)) + w := by
      simpa using H.add_mono (le_rfl (a := (q : S) * (c * (((b : S) + 1) * x)))) (H.zero_le w)
    _ ≤ (q : S) * (c * ((b : S) * y)) + w := copy_trade H h q
    _ ≤ (q : S) * (c * ((b : S) * y)) + (q : S) * (c * y) := H.add_mono le_rfl hw
    _ = D * y := by dsimp [D] <;> ring

/-- The same catalyst can be reused once per factor of a tensor power. -/
theorem catalyst_powers {x y D : S} (h : D * x ≤ D * y) (m : ℕ) :
    D * x ^ m ≤ D * y ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      D * x ^ (m + 1) = x ^ m * (D * x) := by rw [pow_succ]; ring
      _ ≤ x ^ m * (D * y) := H.mul_mono _ h
      _ = y * (D * x ^ m) := by ring
      _ ≤ y * (D * y ^ m) := H.mul_mono _ ih
      _ = D * y ^ (m + 1) := by rw [pow_succ]; ring

/-- The catalyst is bounded by a natural number independent of the power. -/
theorem catalyst_uniform_bound {x y D : S} (hD : 1 ≤ D) (h : D * x ≤ D * y) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, x ^ m ≤ (K : S) * y ^ m := by
  obtain ⟨r, hr⟩ := H.bounded D
  refine ⟨r + 1, by omega, ?_⟩
  intro m
  calc
    x ^ m ≤ D * x ^ m := by simpa [mul_comm] using H.mul_mono (x ^ m) hD
    _ ≤ D * y ^ m := catalyst_powers H h m
    _ ≤ (r : S) * y ^ m := by simpa [mul_comm] using H.mul_mono (y ^ m) hr
    _ ≤ _ := by
      have hsucc : (r : S) ≤ (r : S) + 1 := by
        simpa using H.add_mono (le_rfl (a := (r : S))) (H.zero_le 1)
      simpa [mul_comm] using H.mul_mono (y ^ m) hsucc

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralCompactGap
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

/-- Tychonoff compactness for the spectral points of Section 2. Each tensor
coordinate lies between zero and an integer rank bound. -/
theorem spectrumValues_isCompact {S : Type*} [CommSemiring S] [Preorder S]
    (H : OrderBounds S) : IsCompact (spectrumValues S) := by
  choose bound hb using H.bounded
  refine (isCompact_univ_pi fun x : S => isCompact_Icc (a := (0 : ℝ)) (b := bound x)).of_isClosed_subset
    (spectrumValues_isClosed S) ?_
  rintro _ ⟨F, hF, rfl⟩ x _
  exact ⟨by simpa using hF (H.zero_le x), by simpa using hF (hb x)⟩

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralLocalization
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

variable {S : Type*} [CommSemiring S]

variable [NoZeroDivisors S]

variable [Nontrivial S]

variable [Preorder S]

/-- Membership of a difference in the order cone clears to a single
restriction with a multiplicative catalyst and a common additive term. -/
theorem clear_comparison (H : OrderBounds S) {x y : S}
    (h : FractionPositive toA (toA y - toA x)) :
    ∃ c : S, c ≠ 0 ∧ ∃ w : S, c*x+w ≤ c*y+w := by
  obtain ⟨a,b,s,hab,hs,h⟩ := h
  have he : toA (s*y + b) = toA (s*x + a) := by
    simp only [map_mul, map_add]
    linear_combination h
  obtain ⟨c,hc,w,hw⟩ := (toA_eq_iff _ _).mp he
  refine ⟨c*s, mul_ne_zero hc hs, c*b+w, ?_⟩
  calc
    _ = c*(s*x+b)+w := by ring
    _ ≤ c*(s*x+a)+w := H.add_mono (H.mul_mono c (H.add_mono (le_refl _) hab)) (le_refl _)
    _ = c*(s*y+b)+w := hw.symm
    _ = _ := by ring

variable [CharZero S]

theorem orderCone_bound (H : OrderBounds S) (x : A S) :
    ∃ n : ℕ, n • (1 : A S) + x ∈ orderCone toA H :=
  fractionPositive_bound toA H x (exists_fraction x)

theorem one_mem_orderCone (H : OrderBounds S) : (1 : A S) ∈ orderCone toA H :=
  fractionPositive_one toA H

/-- A monotone flattening rank excludes minus the unit from the order cone. -/
theorem neg_one_notMem_orderCone (H : OrderBounds S) (rank : S →+* ℕ)
    (hmono : Monotone rank) : (-1 : A S) ∉ orderCone toA H := by
  intro h
  have hp : FractionPositive toA (toA (0:S) - toA (1:S)) := by
    simpa only [map_zero, map_one, zero_sub, mem_orderCone] using h
  obtain ⟨c,hc,w,hw⟩ := clear_comparison H hp
  have hr := hmono hw
  have hrc := hmono (H.one_le hc)
  simp only [mul_zero, zero_add, mul_one, map_add, map_one] at hr hrc
  omega

/-- All tensor fractions, including the two multipliers in the extreme-state
argument, preserve the order cone. -/
theorem orderCone_mul_of_fraction (H : OrderBounds S) {x y : A S}
    (hx : x ∈ orderCone toA H) (t u : S) (hu : u ≠ 0) (hy : y * toA u = toA t) :
    y*x ∈ orderCone toA H :=
  fractionPositive_mul H hx t u hu hy

theorem orderCone_mul_tensor (H : OrderBounds S) (s : S) {x : A S}
    (hx : x ∈ orderCone toA H) : toA s * x ∈ orderCone toA H :=
  orderCone_mul_of_fraction H hx s 1 one_ne_zero (by simp)

theorem orderCone_mul_inv (H : OrderBounds S) (s : S) (hs : s ≠ 0) {x : A S}
    (hx : x ∈ orderCone toA H) : fractionInverse s hs * x ∈ orderCone toA H :=
  orderCone_mul_of_fraction H hx 1 s hs (by simpa using fraction_inverse_spec s hs)

end

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralStateHom
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

section Tensor

variable {S : Type*} [CommSemiring S] [NoZeroDivisors S] [Nontrivial S] [Preorder S] [CharZero S]
variable {H : OrderBounds S} {f : Spectral.A S → ℝ}

/-- Extreme states multiply by every tensor in the localization. -/
theorem extreme_state_mul_tensor
    (he : f ∈ (states (orderCone toA H)).extremePoints ℝ) (rank : S →+* ℕ)
    (s : S) (x : Spectral.A S) : f (toA s * x) = f (toA s) * f x := by
  by_cases hs : s = 0
  · subst s
    have hzero : f 0 = 0 := map_zero (stateLinearMap he.1)
    simp only [map_zero, zero_mul, hzero]
  · let hn := one_add_ne_zero_of_rank rank s
    let v := fractionInverse (1 + s) hn
    have hden : v * (1 + toA s) = 1 := by
      simpa only [v, map_add, map_one] using fraction_inverse_spec (1 + s) hn
    exact extreme_state_mul_of_unit_denominator he (orderCone_bound H) (toA_isUnit hs) hden
      (fun _ => orderCone_mul_tensor H s) (fun _ => orderCone_mul_inv H _ hn) x

/-- Restriction of an extreme state to the original tensor semiring. -/
noncomputable def extremeStateHom (he : f ∈ (states (orderCone toA H)).extremePoints ℝ)
    (rank : S →+* ℕ) : S →+* ℝ where
  toFun s := f (toA s)
  map_zero' := by rw [map_zero]; exact map_zero (stateLinearMap he.1)
  map_one' := by rw [map_one]; exact he.1.1
  map_add' a b := by rw [map_add]; exact he.1.2.1 _ _
  map_mul' a b := by rw [map_mul]; exact extreme_state_mul_tensor he rank _ _

@[simp] theorem extremeStateHom_apply (he : f ∈ (states (orderCone toA H)).extremePoints ℝ)
    (rank : S →+* ℕ) (s : S) : extremeStateHom he rank s = f (toA s) := rfl

theorem monotone_extremeStateHom (he : f ∈ (states (orderCone toA H)).extremePoints ℝ)
    (rank : S →+* ℕ) : Monotone (extremeStateHom he rank) := by
  intro a b hab
  let L := stateLinearMap he.1
  have hp : toA b - toA a ∈ orderCone toA H := fractionPositive_difference hab
  have h : 0 ≤ L (toA b - toA a) := he.1.2.2.2 _ hp
  exact sub_nonneg.mp (by rwa [map_sub] at h)

/-- Strict comparison at every spectral point places the corresponding
difference inside the order cone of the localization. -/
theorem fractionPositive_of_spectrum_lt (H : OrderBounds S)
    (rank : S →+* ℕ) (hmono : Monotone rank) (x y : S)
    (hlt : ∀ F : S →+* ℝ, Monotone F → F x < F y) :
    FractionPositive toA (toA y - toA x) := by
  let P := orderCone toA H
  let z := toA y - toA x
  change z ∈ P
  by_contra hz
  obtain ⟨L, hL1, hLp, hLz⟩ := separate_order_unit P 1 z (one_mem_orderCone H)
    (neg_one_notMem_orderCone H rank hmono) (orderCone_bound H) hz
  have hL : (⇑L : Spectral.A S → ℝ) ∈ states P :=
    ⟨hL1, L.map_add, L.map_smul, hLp⟩
  obtain ⟨f, he, hfle⟩ := exists_extreme_state_le P (orderCone_bound H) z hL
  have hneg : f z ≤ 0 := hfle.trans hLz
  have hpos := hlt (extremeStateHom he rank) (monotone_extremeStateHom he rank)
  let g := stateLinearMap he.1
  have hpos' : 0 < g (toA y) - g (toA x) := sub_pos.mpr hpos
  rw [← map_sub] at hpos'
  exact hpos'.not_ge hneg

end Tensor

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralStrictComparison
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform comparison of powers from spectral separation

A strict inequality at every point of the compact spectrum gives an integer
margin. Detecting this stronger inequality in the rational order cone, clearing
denominators, and removing additive slack gives a restriction with a single
number of copies for all powers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {S : Type*} [CommSemiring S] [Preorder S] [NoZeroDivisors S] [Nontrivial S]

/-- Lemma 2.1 in the ordered-semiring setting of Appendix A.1. A monotone
natural-valued rank is a witness that the negative unit is outside the
localized order cone. Strict comparison at every spectral point gives the
same finite copy bound for all powers. -/
theorem strict_spectral_comparison [CharZero S] (H : OrderBounds S)
    (rank : S →+* ℕ) (hmono : Monotone rank)
    {x y : S} (hy : y ≠ 0)
    (h : ∀ F : S →+* ℝ, Monotone F → F x < F y) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, x ^ m ≤ (K : S) * y ^ m := by
  have hs : ∀ F ∈ spectrumValues S, F x < F y := by
    rintro _ ⟨F, hF, rfl⟩
    exact h F hF
  obtain ⟨b, hb⟩ := compact_strict_comparison_margin (spectrumValues_isCompact H) hs
  have hm : ∀ F : S →+* ℝ, Monotone F →
      F (((b : S) + 1) * x) < F ((b : S) * y) := by
    intro F hF
    simpa only [map_add, map_mul, map_one, map_natCast] using hb F ⟨F, hF, rfl⟩
  obtain ⟨c, hc, w, hw⟩ := clear_comparison H (fractionPositive_of_spectrum_lt H rank hmono _ _ hm)
  obtain ⟨D, hD, htrade⟩ := remove_additive_slack H hc hy b hw
  exact catalyst_uniform_bound H hD htrade

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralMatching
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable [NoZeroDivisors S] [Nontrivial S] [CharZero S]

/-- Finite-generator matching in the proof of Theorem 2.4. A contraction
functional bounds all monomials by their target products. If the bound is
asymptotically attained on each balanced reference monomial, some spectral
point realizes every generator target simultaneously. -/
theorem exists_matching_spectral_point
    (H : OrderBounds S) (rank : S →+* ℕ) (hrank : Monotone rank)
    (G : ι → S) (hG : ∀ i, G i ≠ 0) (target : ι → ℝ) (ht : ∀ i, 0 < target i)
    (required : Finset ι) (hreq : required.Nonempty) (Φ : S → ℝ)
    (hmono : Monotone Φ) (hnonneg : ∀ x, 0 ≤ Φ x)
    (hadd : ∀ a b, Φ (a + b) ≤ Φ a + Φ b)
    (hcopies : ∀ (n : ℕ) x, Φ ((n : S) * x) = (n : ℝ) * Φ x)
    (hmonomial : ∀ d : ι →₀ ℕ, Φ (d.prod fun i n => G i ^ n) ≤ d.prod fun i n => target i ^ n)
    (hbalanced : ∀ s : Finset ι, required ⊆ s → ∀ e : ℕ, 0 < e →
      Tendsto (fun m : ℕ => Φ ((∏ i : s, G i ^ e) ^ m) ^ (m : ℝ)⁻¹)
        atTop (𝓝 (∏ i : s, target i ^ e))) :
    ∃ F : S →+* ℝ, Monotone F ∧ ∀ i, F (G i) = target i := by
  classical
  by_contra hnone
  have miss : ∀ f ∈ spectrumValues S, ∃ i, f (G i) ≠ target i := by
    rintro _ ⟨F, hF, rfl⟩
    by_contra! h
    exact hnone ⟨F, hF, h⟩
  have hpos (F : S →+* ℝ) (hF : Monotone F) (i : ι) : 0 < F (G i) := by
    have h := hF (H.one_le (hG i))
    rw [map_one] at h
    exact zero_lt_one.trans_le h
  obtain ⟨s, hs, δ, hδ, hgap⟩ := compact_finite_generator_gap (spectrumValues_isCompact H)
    (fun i f => f (G i)) target (fun i => continuous_apply (G i)) ht
    (fun _ ⟨F, hF, eq⟩ i => eq ▸ hpos F hF i) miss required
  let : Nonempty s := (hreq.mono hs).coe_sort
  let Ω := { F : S →+* ℝ // Monotone F }
  let v (F : Ω) (i : s) : ℝ := F.val (G i)
  have hgap' (F : Ω) : ∃ i : s, 1 + δ ≤ v F i / target i ∨ 1 + δ ≤ target i / v F i := by
    obtain ⟨i, hi, h⟩ := hgap F.val ⟨F.val, F.property, rfl⟩
    exact ⟨⟨i, hi⟩, h⟩
  obtain ⟨e, L, c, he, hL, _, hdom, hbudget⟩ :=
    finiteProfileAmplification (H := Ω) (fun i : s => target i) v (fun i => ht i) (fun (F : Ω) i => hpos F.val F.property i)
      δ hδ hgap'
  let M : S := ∏ i : s, G i ^ e
  let P := variantSupply s e c
  let Y := P.eval₂ (Nat.castRingHom S) G
  have hyStrict (F : S →+* ℝ) (hF : Monotone F) : F ((L : S) * M) < F Y := by
    obtain ⟨j, hj⟩ := hdom (⟨F, hF⟩ : Ω)
    have hterm (l : s × Bool) :
        0 ≤ (c l : ℝ) * ∏ i : s, F (G i) ^ amplificationExponent e l i :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hpos F hF i).le _)
    have hle := Finset.single_le_sum (fun l _ => hterm l) (Finset.mem_univ j)
    simpa only [M, Y, P, eval_variantSupply, map_sum, map_prod, map_mul, map_natCast, map_pow, v]
      using hj.trans_le hle
  have hY : Y ≠ 0 := by
    intro hz
    let R := (Nat.castRingHom ℝ).comp rank
    have hm : Monotone R := by
      intro a b hab
      change (rank a : ℝ) ≤ (rank b : ℝ)
      exact_mod_cast hrank hab
    have hy := hyStrict R hm
    rw [hz, map_zero] at hy
    have hzero := hm (H.zero_le ((L : S) * M))
    rw [map_zero] at hzero
    exact hy.not_ge hzero
  obtain ⟨K, hK, hrestrict⟩ := strict_spectral_comparison H rank hrank hY hyStrict
  have hpoly (p : MvPolynomial ι ℕ) : Φ (p.eval₂ (Nat.castRingHom S) G) ≤ p.eval₂ (Nat.castRingHom ℝ) target :=
    polynomial_target_bound Φ G target hadd (fun n a => (hcopies n a).le) hmonomial p
  have h := contraction_budget_of_power_comparison G target Φ hmono hnonneg hcopies hpoly
    M (∏ i : s, target i ^ e) L K hK P (hbalanced s hs e he) hrestrict
  rw [show P = variantSupply s e c by rfl, eval_variantSupply] at h
  have hM : 0 < (∏ i : s, target i ^ e) :=
    Finset.prod_pos fun i _ => pow_pos (ht i) _
  have hLp : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  linarith [mul_pos hLp hM]

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TensorExtensionMatching
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prescribing added tensor values while extending the entire old spectrum

For the two cases of Theorem 2.4, the finite set of required generators
consists of the added star or the two added wires. The generator family
also contains every nonzero old restriction class. Multiplication folds
the old factors into one class before the contraction estimates are used.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open Filter Topology
namespace WireTensor.SpectralPoint

open RestrictionClass
variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]
variable (F : SpectralPoint k J)

/-- The contraction estimates for a finite family of added tensors imply
that one spectral point matches their prescribed values and extends the
original point on all old tensors. -/
theorem exists_extension_matching_of_rank {E : Type*} [Fintype E] [Nonempty E]
    (rank : RestrictionClass k (Option J) →+* ℕ) (hrank : Monotone rank)
    (extra : E → RestrictionClass k (Option J)) (cost : E → ℝ)
    (hExtra : ∀ i, extra i ≠ 0) (hcost : ∀ i, 0 < cost i)
    (upper : ∀ (x : RestrictionClass k J) (n : E → ℕ),
      F.contractionClassValue (embedOldClass x * ∏ i, extra i ^ n i) ≤
        ofSpectralPoint F x * ∏ i, cost i ^ n i)
    (balanced : ∀ (x : RestrictionClass k J) (e : ℕ), 0 < e →
      Tendsto (fun m : ℕ ↦ F.contractionClassValue ((embedOldClass x * ∏ i, extra i ^ e) ^ m)
        ^ (m : ℝ)⁻¹) atTop (𝓝 (ofSpectralPoint F x * ∏ i, cost i ^ e))) :
    ∃ H : SpectralPoint k (Option J), (∀ T, H.value (embedOld T) = F.value T) ∧
      ∀ i, ofSpectralPoint H (extra i) = cost i := by
  classical
  let : CharZero (RestrictionClass k (Option J)) := rank.charZero
  let Old := {x : RestrictionClass k J // x ≠ 0}
  let old : Old → RestrictionClass k J := Subtype.val
  let emb := (embedOldClass (k := k) (J := J)).toMonoidHom
  let eval := (ofSpectralPoint F).toMonoidHom
  let G : Old ⊕ E → RestrictionClass k (Option J) := Sum.elim (emb ∘ old) extra
  let target : Old ⊕ E → ℝ := Sum.elim (eval ∘ old) cost
  let required : Finset (Old ⊕ E) := Finset.univ.image Sum.inr
  have hG : ∀ i, G i ≠ 0 := by
    rintro (i | i)
    · change embedOldClass i.val ≠ 0
      exact fun h ↦ i.property (embedOldClass_injective (h.trans (map_zero _).symm))
    · exact hExtra i
  have ht : ∀ i, 0 < target i := by
    rintro (i | i)
    · have h := ofSpectralPoint_monotone F (orderBounds.one_le i.property)
      rw [map_one] at h
      exact zero_lt_one.trans_le h
    · exact hcost i
  have hmonomial (d : (Old ⊕ E) →₀ ℕ) :
      F.contractionClassValue (d.prod fun i n ↦ G i ^ n) ≤ d.prod fun i n ↦ target i ^ n := by
    dsimp only [G, target]
    rw [Spectral.fold_generatorMonomial emb old extra, Spectral.fold_generatorMonomial eval old cost]
    exact upper (∏ j ∈ d.support.toLeft, old j ^ d (.inl j)) (fun i ↦ d (.inr i))
  have hbalanced (s : Finset (Old ⊕ E)) (hs : required ⊆ s) (e : ℕ) (he : 0 < e) :
      Tendsto (fun m : ℕ ↦ F.contractionClassValue ((∏ i : s, G i ^ e) ^ m) ^ (m : ℝ)⁻¹)
        atTop (𝓝 (∏ i : s, target i ^ e)) := by
    have hall (i : E) : Sum.inr i ∈ s := hs (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hGfold := (Finset.prod_coe_sort s (fun i ↦ G i ^ e)).trans
      (Spectral.fold_generatorBalanced emb old extra s e hall)
    have htargetfold := (Finset.prod_coe_sort s (fun i ↦ target i ^ e)).trans
      (Spectral.fold_generatorBalanced eval old cost s e hall)
    rw [hGfold, htargetfold]
    exact balanced _ e he
  obtain ⟨H, hH, hmatch⟩ := Spectral.exists_matching_spectral_point orderBounds rank hrank G hG
    target ht required (Finset.univ_nonempty.image _) F.contractionClassValue
    F.contractionClassValue_monotone F.contractionClassValue_nonneg (fun x y ↦ (map_add _ x y).le)
    F.contractionClassValue_copies hmonomial hbalanced
  refine ⟨toSpectralPoint H hH, ?_, fun i ↦ ?_⟩
  · intro T
    apply NNReal.coe_injective
    change H (embedOldClass (ofTensor T)) = ofSpectralPoint F (ofTensor T)
    by_cases hz : ofTensor T = 0
    · rw [hz, map_zero, map_zero, map_zero]
    · exact hmatch (.inl ⟨ofTensor T, hz⟩)
  · obtain ⟨T, hT⟩ := ofTensor_surjective (extra i)
    rw [← hT, ofSpectralPoint_ofTensor, coe_toSpectralPoint_value, hT]
    exact hmatch (.inr i)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SplitWireExtension
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

open RestrictionClass Filter
open scoped Topology

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]
variable (F : SpectralPoint k J)

noncomputable def splitWireClass (a b : J) (i : Bool) : RestrictionClass k (Option J) :=
  ofTensor (wire none (some (if i then b else a)) (Fin 2))

theorem splitClass_upper (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (u v : ℕ) :
    F.contractionClassValue (embedOldClass x * (splitWireClass a b false ^ u *
        splitWireClass a b true ^ v)) ≤
      ofSpectralPoint F x * (splitWireTarget l₁ l₂ false ^ u * splitWireTarget l₁ l₂ true ^ v) := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  simp only [splitWireClass, Bool.false_eq_true, ↓reduceIte, ← ofTensor_binarySplit,
    embedOldClass_ofTensor, ← ofTensor_tensorProduct, F.contractionClassValue_ofTensor,
    ofSpectralPoint_ofTensor, splitWireTarget_mul]
  exact F.contractionValue_binarySplit_monomial_le T a b u v h₁ h₂ hs

theorem splitClass_balanced (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (e : ℕ) :
    F.contractionClassValue (embedOldClass x * (splitWireClass a b false ^ e *
        splitWireClass a b true ^ e)) =
      ofSpectralPoint F x * (splitWireTarget l₁ l₂ false ^ e * splitWireTarget l₁ l₂ true ^ e) := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  simp only [splitWireClass, Bool.false_eq_true, ↓reduceIte, ← ofTensor_binarySplit,
    embedOldClass_ofTensor, ← ofTensor_tensorProduct, F.contractionClassValue_ofTensor,
    ofSpectralPoint_ofTensor, splitWireTarget_mul]
  exact F.contractionValue_binarySplit_monomial_eq T a b e h₁ h₂ hs

theorem splitClass_power (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (e m : ℕ) :
    F.contractionClassValue ((embedOldClass x * (splitWireClass a b false ^ e *
        splitWireClass a b true ^ e)) ^ m) =
      (ofSpectralPoint F x * (splitWireTarget l₁ l₂ false ^ e * splitWireTarget l₁ l₂ true ^ e)) ^ m := by
  simpa only [mul_pow, ← pow_mul, map_pow] using
    F.splitClass_balanced a b h₁ h₂ hs (x ^ m) (e * m)

theorem splitWireClass_ne_zero (a b : J) (i : Bool) :
    splitWireClass (k := k) a b i ≠ 0 := by
  let W := wire (k := k) none (some (if i then b else a)) (Fin 2)
  change ofTensor W ≠ 0
  intro hz
  have he := congrFun ((ofTensor_eq_zero_iff _).mp hz) (fun _ ↦ (fun _ ↦ 0, fun _ ↦ 0))
  have h : W.coeff (fun _ ↦ (fun _ ↦ 0, fun _ ↦ 0)) ≠ 0 := by simp [W, wire]
  exact h he

theorem splitClass_upper_prod (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (n : Bool → ℕ) :
    F.contractionClassValue (embedOldClass x * ∏ i, splitWireClass a b i ^ n i) ≤
      ofSpectralPoint F x * ∏ i, splitWireTarget l₁ l₂ i ^ n i := by
  simp only [Fintype.prod_bool]
  rw [mul_comm (splitWireClass a b true ^ _), mul_comm (splitWireTarget l₁ l₂ true ^ _)]
  exact F.splitClass_upper a b h₁ h₂ hs x (n false) (n true)

theorem splitClass_limit (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (e : ℕ) :
    Tendsto (fun m : ℕ ↦
      F.contractionClassValue ((embedOldClass x * ∏ i, splitWireClass a b i ^ e) ^ m) ^ (m : ℝ)⁻¹)
      atTop (𝓝 (ofSpectralPoint F x * ∏ i, splitWireTarget l₁ l₂ i ^ e)) := by
  simp only [Fintype.prod_bool]
  rw [mul_comm (splitWireClass a b true ^ _), mul_comm (splitWireTarget l₁ l₂ true ^ _)]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  rw [F.splitClass_power a b h₁ h₂ hs x e m]
  symm
  apply Real.pow_rpow_inv_natCast _ hm.ne'
  have hx : 0 ≤ ofSpectralPoint F x := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective x
    exact NNReal.coe_nonneg _
  exact mul_nonneg hx (mul_nonneg (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
    (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _))

/-- A spectral value prescribed as a power of two fixes the corresponding wire distance. -/
theorem wireDistance_eq_of_target {J' : Type*} [Fintype J'] (H : SpectralPoint k J')
    (i j : J') (l : ℝ) (h : (H.value (wire i j (Fin 2)) : ℝ) = (2 : ℝ) ^ l) :
    H.wireDistance i j = l := by
  change Real.log (H.value (wire i j (Fin 2))) / Real.log 2 = l
  rw [h, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

omit [Nonempty J] in
/-- Theorem 2.4(1). An added party can realize prescribed nonnegative portions of
the old wire distance while preserving the value of every old tensor. -/
theorem exists_split_extension (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) :
    ∃ H : SpectralPoint k (Option J), (∀ T, H.value (embedOld T) = F.value T) ∧
      H.wireDistance (some a) none = l₁ ∧ H.wireDistance none (some b) = l₂ := by
  let : Nonempty J := ⟨a⟩
  obtain ⟨H, hold, hmatch⟩ := F.exists_extension_matching_of_rank
    (flatteningRankHom (k := k) (none : Option J)) (flatteningRankHom_monotone _)
    (splitWireClass a b) (splitWireTarget l₁ l₂) (splitWireClass_ne_zero a b)
    (fun _ ↦ Real.rpow_pos_of_pos (by norm_num) _) (F.splitClass_upper_prod a b h₁ h₂ hs)
    (fun x e _ ↦ F.splitClass_limit a b h₁ h₂ hs x e)
  refine ⟨H, hold, ?_, wireDistance_eq_of_target H _ _ _ (hmatch true)⟩
  rw [H.wireDistance_comm]
  exact wireDistance_eq_of_target H _ _ _ (hmatch false)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralMidpointTower
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

attribute [local instance] stageFintype stageNontrivial

variable {J : Type}

variable {k : Type u} [Field k] [Fintype J] [Inhabited J] [Encodable J]

noncomputable def extendAt {A : Type} [Fintype A] (G : SpectralPoint k A) (a b : A) :
    SpectralPoint k (Option A) :=
  (G.exists_split_extension a b (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num))
    (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num)) (add_halves _)).choose

noncomputable def stagePoint (F : SpectralPoint k J) :
    (n : ℕ) → SpectralPoint k (TowerStage J n)
  | 0 => F
  | n + 1 => extendAt (stagePoint F n) (representative n (scheduled n).1) (representative n (scheduled n).2)

noncomputable def stageDist (F : SpectralPoint k J) (n : ℕ) (x y : J ⊕ ℕ) : ℝ :=
  (stagePoint F n).wireDistance (representative n x) (representative n y)

end WireTensor


end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ExteriorLevels
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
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

open Lemmata.FockCircuits

variable (R : Type*) [CommRing R]

/-- Rectangular matrix of an exterior operator between two finite levels. -/
noncomputable def entry {Q a b : ℕ} (f : Fock R →ₗ[R] Fock R)
    (β : Level Q b) (α : Level Q a) : R :=
  (Fock.basis R).repr (f (Fock.basis R (indexSet α))) (indexSet β)

end WireTensor.ExteriorLevels

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MarkedTensor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Place all marked indices while retaining the original background basis at
 each party. This applies when multiple roles have the same party. -/
noncomputable def placedWith [Fintype R] (B : J → Type*) [∀ j, Fintype (B j)]
    (I : R → Type*) [∀ r, Fintype (I r)] (place : R → J) (T : MarkedArray k B I) : Tensor k J where
  Basis j := B j × ((r : R) → j = place r → I r)
  finiteBasis _ := by classical exact inferInstance
  coeff x := T (fun j ↦ (x j).1) (fun r ↦ (x (place r)).2 r rfl)

/-- One marked index, keeping the background bases unchanged. -/
noncomputable def marked (B : J → Type*) [∀ j, Fintype (B j)]
    (I : Type*) [Fintype I] (a : J) (T : ((j : J) → B j) → I → k) : Tensor k J where
  Basis j := B j × (j = a → I)
  finiteBasis _ := by classical exact inferInstance
  coeff x := T (fun j ↦ (x j).1) ((x a).2 rfl)

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MarkedSplitIdentity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Place the table indexed by the new index, row, and column, in that order. -/
noncomputable abbrev threeMarked (B : J → Type*) [∀ j, Fintype (B j)]
    (I H : Type w) [Fintype I] [Fintype H] (x a b : J)
    (S : ((j : J) → B j) → I → H → H → k) : Tensor k J :=
  placedWith B (tripleBasis I H) (triplePlace x a b)
    (fun bg y ↦ S bg (y none) (y (some true)) (y (some false)))

/-- Contract the old marked index against one of the two exterior-operator orders. -/
noncomputable abbrev splitMarkedTerm [CommSemiring k] (B : J → Type*) [∀ j, Fintype (B j)]
    (I H : Type w) [Fintype I] [Fintype H] (x a b : J)
    (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k) : Tensor k J :=
  threeMarked B I H x a b (fun bg i β α ↦ ∑ j, T bg j * M i j β α)

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TwoMarkedTransport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- An array with a marked row at `a` and a marked column at `b`. -/
noncomputable def twoMarked (a b : J) : Tensor k J where
  Basis j := B j × (j = a → I) × (j = b → K)
  finiteBasis _ := inferInstance
  coeff x := T (fun j ↦ (x j).1) ((x a).2.1 rfl) ((x b).2.2 rfl)

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TwoMarkedSplit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
open ExteriorLevels Lemmata.FockCircuits

universe u v

namespace TwoMarkedNode

variable {k : Type u} {J : Type v} {I K : Type} [Fintype I] [Fintype K]

/-- Place the two indices without moving any background index. -/
noncomputable def place (W : TwoMarkedNode k J I K) (a b : J) : Tensor k J :=
  twoMarked W.Basis I K W.coeff a b

/-- `true` chooses contraction after creation. The intermediate level is
one higher on that branch and one lower on the `false` branch. -/
noncomputable def exteriorOperator [CommRing k] {q : ℕ} (b : ℕ) (branch : Bool)
    (β α : Level q b) (i j : Fin q) : k :=
  if branch then
    ∑ γ : Level q (b+1), entry k (Fock.contract k j) β γ * entry k (Fock.create k i) γ α
  else
    ∑ γ : Level q (b-1), entry k (Fock.create k i) β γ * entry k (Fock.contract k j) γ α

/-- One exterior split in the binary tree of Appendix A.3. -/
noncomputable def exteriorChild [CommRing k] {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (a₀ a₁ : J) (b : ℕ) (branch : Bool) : TwoMarkedNode k J (Fin q) K :=
  W.child a₀ a₁ (exteriorOperator b branch)

end TwoMarkedNode
end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WireCoupling
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {k J : Type*} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- The four pairwise distances between the endpoint choices. -/
noncomputable def wireEndpointTable (A B : Bool → J) : EndpointTable :=
  fun i j => F.wireDistance (A i) (B j)

/-- The two-mark tensor at a path in the exterior split tree. Each level is
chosen from the endpoint table *before* the new branch is taken. -/
noncomputable def couplingNode (q : ℕ) (t : ℝ) (A : Bool → J) (M : EndpointTable)
    (p : List Bool) : TwoMarkedNode k J (Fin q) (Fin q) :=
  p.reverseRecOn (TwoMarkedNode.wire q) fun pre branch W =>
    W.exteriorChild (A false) (A true) (couplingLevel q t (leafTable M pre)) branch

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StateCount
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.mark_apply _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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
open Lemmata.FockCircuits (partitionSlice partitionDimension mem_partitionSlice fermionIntegral
  partitionDimension_zero cumulativeWeight)

/-- Number of fermionic states of doubled energy at most `H`. Each occupied
mode `i` contributes `2*i+1`. -/
def cutoffCount (H : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (H+1), partitionDimension k

/-- Base-two growth constant for a cutoff measured in doubled energy. -/
noncomputable def stateExponent : ℝ :=
  2 * Real.sqrt (fermionIntegral / 2) / Real.log 2

def partitionCutoff (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (k+1)).biUnion partitionSlice

theorem mem_partitionCutoff {k : ℕ} {s : Finset ℕ} :
    s ∈ partitionCutoff k ↔ Lemmata.FockCircuits.doubledEnergy s ≤ k := by
  simp only [partitionCutoff, Finset.mem_biUnion, Finset.mem_range, mem_partitionSlice]
  constructor
  · rintro ⟨e, he, rfl⟩
    omega
  · intro hs
    exact ⟨_, by omega, rfl⟩

theorem doubledEnergy_map_val {N : ℕ} (s : Occupation N) :
    (Lemmata.FockCircuits.doubledEnergy (s.map Fin.valEmbedding) : ℤ) = doubledEnergy s := by
  simp [Lemmata.FockCircuits.doubledEnergy, doubledEnergy, Fin.valEmbedding]

def forgetModeBound (N k : ℕ) :
    {s : Occupation N // doubledEnergy s ≤ (k : ℤ)} ↪ partitionCutoff k where
  toFun s := ⟨s.val.map Fin.valEmbedding, mem_partitionCutoff.mpr (by
    exact_mod_cast ((doubledEnergy_map_val s.val).le.trans s.property))⟩
  inj' := fun _ _ h => Subtype.ext <| Finset.map_injective Fin.valEmbedding (congrArg Subtype.val h)

/-- Doubled-energy cutoff of a wire with prescribed base-two logarithmic rate. -/
noncomputable def crossingEnergy (t : ℝ) (n : ℕ) : ℕ :=
  quadraticEnergy ((t / stateExponent)^2) n

/-- The integer shift shared by the two crossing factorizations. -/
noncomputable def crossingShift (δ : ℝ) (n : ℕ) : ℤ :=
  roundedQuadratic (δ / (2 * stateExponent^2)) n

/-- The number of available factor coordinates on one of the two cuts, including
the polynomial cost of summing over cardinalities, energies, and monomials. -/
noncomputable def crossingFactorBound (t u δ : ℝ) (positive : Bool) (n : ℕ) : ℕ :=
  let H := crossingEnergy t n
  let E := crossingEnergy u n
  let s := crossingShift δ n
  let B : ℤ := if positive then H + (E : ℤ) + 2*s else H + (E : ℤ) - 2*s
  (H+1)^4 * cutoffCount B.toNat

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CrossingCard
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

def nonvacuumEquiv (H : ℕ) :
    {s : OccupationsBelow H // s ≠ emptyOccupation H} ≃ BoundedState H where
  toFun s := ⟨s.val.val.map Fin.valEmbedding, by
    have hn : s.val.val ≠ ∅ := fun hz => s.prop (Subtype.ext hz)
    exact (Finset.nonempty_iff_ne_empty.mpr hn).map, by
    change Lemmata.FockCircuits.doubledEnergy _ ≤ H
    exact_mod_cast (doubledEnergy_map_val s.val.val).le.trans s.val.prop⟩
  invFun s := by
    have hbound (i : ℕ) (hi : i ∈ s.val) : i < H := by
      have := Finset.single_le_sum (f := fun j : ℕ => 2*j+1) (fun _ _ => Nat.zero_le _) hi
      have := s.prop.2
      omega
    refine ⟨⟨s.val.attachFin hbound, ?_⟩, ?_⟩
    · rw [← doubledEnergy_map_val, Finset.map_valEmbedding_attachFin]
      exact_mod_cast s.prop.2
    · intro he
      have hc := congrArg (fun p : OccupationsBelow H => p.val.card) he
      simp [emptyOccupation] at hc
      exact s.prop.1.ne_empty hc
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    apply Finset.map_injective Fin.valEmbedding
    exact Finset.map_valEmbedding_attachFin _
  right_inv s := Subtype.ext (Finset.map_valEmbedding_attachFin _)

open Lemmata.FockCircuits.FiniteIdentity (Index)

abbrev indexEnergy {N : ℕ} (p : Index N) : ℤ :=
  Lemmata.FockCircuits.doubledEnergy p.val

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedResidue
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shifted fermionic residues

Appendix B, equation (B.1), of *VP and VNP differ over every field* extracts a
different coefficient for every shift. Khoruzhii's `weighted_matrix_residue`
computes the constant coefficient. Here the extra factor `T² - 1` clears every
matched pole. On a finite window of Laurent exponents the two resulting
Wick expansions agree, so the even coefficients of the original commutator
all equal its constant coefficient. Widening the mode cutoff permits any
integer shift. We use Khoruzhii's integer-valued doubled energies throughout.
-/

namespace OAI
namespace Computability
namespace VPVNP

set_option autoImplicit false

open scoped BigOperators

open Lemmata.FockCircuits
open Lemmata.FockCircuits.FiniteIdentity
namespace Crossing

def mapTerm {α β : Type*} (f : α → β) (t : Matching.Term α) : Matching.Term β :=
  ⟨t.sign, t.pairs.map (Prod.map f f), t.remaining.map f⟩

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_VacuumPairing
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vacuum pairing in the shifted crossing

The empty-output matrix entry of the finite fermion field is the signed
Pascal minor in Appendix B. Coordinates of exterior products give the
determinant, and the energy-sector enumeration gives the same pairing as the
unimodularity calculation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]
  {n : ℕ}

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Set.powersetCard
open scoped BigOperators


/-- The same occupied modes in the larger mode cutoff used for the Wick identity. -/
def sectorIndex {n m L : ℕ} (hn : n ≤ L) (I : Set.powersetCard (Fin n) m) : Index L :=
  ⟨I.val.map Fin.valEmbedding, Finset.mem_powerset.mpr (by
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
    exact Finset.mem_range.mpr (j.isLt.trans_le hn))⟩

@[simp] theorem sectorIndex_card {n m L : ℕ} (hn : n ≤ L)
    (I : Set.powersetCard (Fin n) m) : (sectorIndex hn I).val.card = m := by
  change (I.val.map Fin.valEmbedding).card = m
  rw [Finset.card_map, I.prop]

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedBlocks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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


open Lemmata.FockCircuits.FiniteIdentity

/-- Finite-mode states of doubled energy at most `B`. -/
abbrev CrossingCutoff (N : ℕ) (B : ℤ) :=
  Cutoff (fun i : Index N => (Lemmata.FockCircuits.doubledEnergy i.val : ℤ)) B

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CrossingPlacement
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {x y plus minus : ℕ} {J k : Type*}

/-- The first ordinary summand uses the cut pairing equal endpoint signs. -/
def plusArray (k : Type*) [Ring k] (f : IntegralCrossing x y plus minus) :
    WireTensor.Array k (terminalBasis x y) := fun z =>
  ∑ a, (f.leftPlus a (z (.inl false)) (z (.inr false)) : k) *
    (f.rightPlus a (z (.inl true)) (z (.inr true)) : k)

/-- The second ordinary summand pairs opposite endpoint signs. -/
def minusArray (k : Type*) [Ring k] (f : IntegralCrossing x y plus minus) :
    WireTensor.Array k (terminalBasis x y) := fun z =>
  ∑ a, (f.leftMinus a (z (.inl false)) (z (.inr true)) : k) *
    (f.rightMinus a (z (.inl true)) (z (.inr false)) : k)

variable [Fintype J] [CommRing k]

/-- Product of the two identity wires at the designated parties. -/
noncomputable def terminalWires (p : Terminal → J) (x y : ℕ) : Tensor k J :=
  tensorProduct (wire (p (.inl false)) (p (.inl true)) (Fin x))
    (wire (p (.inr false)) (p (.inr true)) (Fin y))

def terminalEquiv (p : Terminal → J) (x y : ℕ) (j : J) :
    (terminalWires (k := k) p x y).Basis j ≃
      ((r : Terminal) → j = p r → terminalBasis x y r) where
  toFun w
    | .inl false => w.1.1
    | .inl true => w.1.2
    | .inr false => w.2.1
    | .inr true => w.2.2
  invFun z := ((z (.inl false), z (.inl true)), z (.inr false), z (.inr true))
  left_inv _ := rfl
  right_inv z := by funext r; rcases r with (_ | _) | (_ | _) <;> rfl

/-- The four terminal wires to their respective centers and the wire carrying
the factorization index between the two centers. -/
noncomputable def crossingNetwork (p : Terminal → J) (center : Bool → J)
    (flipY : Bool) (x y rank : ℕ) : Tensor k J :=
  wireNetwork (cutSource p center) (cutTarget (cutSide flipY) center)
    (cutBasis (terminalBasis x y) (Fin rank))

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Cloud
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One-cloud amplification in characteristic zero -/

namespace OAI.Computability.MultitapeWeakETH

open VPVNP.WireGeometry VPVNP.Grassmann VPVNP.SpectralGeometry

structure SpectralTarget where
  carrier : Type
  [metric : MetricSpace carrier]
  [complete : CompleteSpace carrier]
  [inhabitedSpace : Nonempty carrier]
  fractions : HasFractions carrier
  realizable : RealizableConfigurations (AlgebraicClosure ℚ) carrier

attribute [instance] SpectralTarget.metric SpectralTarget.complete SpectralTarget.inhabitedSpace

end OAI.Computability.MultitapeWeakETH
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

def Equation.Valid {V : Type*} (eq : Equation V) (c : V → Bool) : Prop :=
  (c eq.left ^^ c eq.right) = eq.parity

section Compile
variable {V : Type*} [DecidableEq V]

/-- A global solution induces one constant relative orientation for each component. -/
def Coherent (t : Labels V) (w : V → Bool) : Prop :=
  ∀ u v, (label t u).1 = (label t v).1 →
    ((label t u).2 ^^ w u) = ((label t v).2 ^^ w v)

def Joined (t : Labels V) (u v : V) : Prop := (label t u).1 = (label t v).1

end Compile

/-- Left vertices are input pairs, right vertices output pairs. One equation per
input edge states which endpoint switch phases must differ. -/
def portEquation {A : Type*} (p : Equiv.Perm (Bool × A)) (x : Bool × A) : Equation (Bool × A) :=
  ⟨(false,x.2), (true,(p x).2), x.1 ^^ (p x).1⟩

def portTable {A : Type*} [DecidableEq A] (p : Equiv.Perm (Bool × A)) (ports : List (Bool × A)) :
    Labels (Bool × A) := compileEquations (ports.map (portEquation p)) (initialLabels ports)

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

def RawRepresents {d : ℕ} (p : Equiv.Perm (Word d)) (t : RawTable) : Prop :=
  ∃ ks : List (Word d), ks.Nodup ∧ (∀ x, x ∈ ks) ∧
    t = ks.map (fun x => (List.ofFn x, List.ofFn (p x)))

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesCompiler
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniformly charged preparation of the Beneš switch tables

A switch is located by a depth, the bits above it and the remaining bits below it.
Descend along those upper bits, recomputing only the requested child subtable. Subtables
never grow. This bounds the complete traversal by one polynomial with fixed exponent,
independently of depth. Enumerating all addresses and depths then gives all switch
decisions in both halves of the network.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open IntegerMultiplication.Code

abbrev Row := Key × Key
abbrev Table := Labels (Bool × Key)

def pick (t : (Table × Bool) × Row) : RawTable :=
  bif decide (((t.2.1.headD false) ^^ (label t.1.1 (false,t.2.1.tail)).2) = t.1.2)
  then [(t.2.1.tail,t.2.2.tail)] else []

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

/-- Reuse the charged word-key label lookup by placing the selected switch column
in the label's Boolean field. -/
def asLabels (side : Bool) (rows : Layer) : Labels (List Bool) :=
  rows.map (fun r => (r.1,[],if side then r.2.2 else r.2.1))

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CyclicKeys
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the next equality-wire address by a bounded-key scan -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram

open Algorithms.SubexponentialSAT IntegerMultiplication.Code FormulaRanks
open scoped Classical
noncomputable section

def fiberList {n} (F : SAT.CNF (Fin n)) (v : Fin n) :=
  (slots n (Encoding.cnfNumbers F)).filter (fun x => decide (x.headD n = v.val))

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram
end

section
-- module Solutions.OAIQ684.VPVNP_RAMPrivateLog
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear-scan private memory

A fresh call has an empty list of writes. Storing a word conses an address and
value, while loading scans from the head and defaults to zero. A write to a
previously used address therefore supersedes its older entries. Each scan
compares full words without ever iterating up to a supplied address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C D : Type*}

namespace PrivateRAM

variable {p r k : ℕ}

/-- Private RAM configuration with its program counter, persistent word, registers and a
newest-first log of writes. -/
structure LogConfig (w p r : ℕ) where
  /-- Instruction address currently selected in the private machine's finite program table. -/
  pc : Fin p
  /-- Persistent word carried in the current private call configuration. -/
  persistent : Word w
  /-- Current contents of the private word registers. -/
  reg : Fin r → Word w
  /-- Newest-first list of private stores since the beginning of the call. -/
  writes : WriteLog w

/-- Interpret a logged configuration as an ordinary RAM configuration by evaluating its write
log as a private memory. -/
def LogConfig.denote (l : LogConfig w p r) : Config w p r :=
  ⟨l.pc, l.persistent, l.reg, WriteLog.memory l.writes⟩

/-- A store extends the log once. Every other opcode retains the current log. -/
def Instr.nextLog (i : Instr w p r k) (l : LogConfig w p r) : WriteLog w :=
  match i with
  | .storePrivate addr src _ => (l.reg addr, l.reg src) :: l.writes
  | _ => l.writes

end PrivateRAM
end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeAddressLogControl
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite bit-stack control for a private RAM write log

Parallel streams store the newest-first addresses, values, and one occupancy
bit per entry. The query stack itself sets the word width. Even width zero
therefore permits distinct entries. Bits visited during lookup are saved and
restored before return.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Initialize lookup with the query, output tail, encoded write log, one mark per entry, and
empty restoration stacks. -/
def bank (a : Word w) (out : List Bool) (log : WriteLog w) : Bank :=
  ⟨wordBits a, out, keys log, values log, List.replicate log.length true, [], [], [], [], []⟩

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StructuredStacks
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Structured finite-control programs for bit stacks

The local validator in §10 performs nested scans, branches and calls. Each routine
has one normal return and may also halt with acceptance or rejection. Linking a
return to the next instruction introduces no extra machine step. All constructions
on finite controls use only finite sums and individual new labels.

The continuation semantics counts accepting paths with a fixed remaining step budget.
It permits exact accounting through a call even when the callee makes binary choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

namespace Routine

variable {K Q R M : Type*}

/-- Closed executable with an arbitrary halt outcome at the normal-return boundary. -/
def close (r : Routine K Q) (outcome : Bool) : StackCode K (Option Q)
  | none => .halt outcome
  | some q => r.code q

/-- Closes a routine as a stack program by installing a rejecting halt at its normal-return
boundary. -/
abbrev standalone (r : Routine K Q) := r.close false

/-- A deterministic execution from the routine entry to normal return in exactly the indicated
number of instructions, with the specified initial and final stack banks. -/
abbrev Runs [DecidableEq K] (r : Routine K Q) (t : ℕ) (s out : Stacks K) :=
  StackRuns r.standalone t (some r.entry) s none out

end Routine
end RAMTape

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISAPorts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stack bank and returning routines for fixed RAM instruction tables

The program counter is in finite control. Registers, the persistent word and
public words have distinct stack labels. The three stored private-log streams
share the address-log convention. Work ports 14 and 15 serve as scratch for
operand copies, independently of the arithmetic and address-log routines.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

namespace FiniteRoutine

variable {K L Q : Type}

/-- Execution of the routine from the input bank to the output bank in the given number of
steps. -/
abbrev Runs [DecidableEq K] (a : FiniteRoutine K) (n : ℕ) (s t : Stacks K) := a.body.Runs n s t

end FiniteRoutine

namespace ISA

open BurstRAM PrivateRAM

variable {r k w p : ℕ}

/-- Encode the public words, persistent state, registers, and writes of a RAM configuration as
a stack bank. -/
def configBank (pub : Fin k → Word w) (c : LogConfig w p r) := bank pub c.persistent c.reg c.writes

end ISA
end RAMTape

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISAOperand
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Architectural operand staging and scratch cleanup

Copies may read architectural, public, or temporary stacks. Two reserved
work stacks hold the reversed source and output during a copy. A same-register
copy is a separate no-op in the instruction dispatcher. Other instructions
stage their inputs before writing a destination that aliases an input.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM

variable {r k w : ℕ}

/-- The port avoids work stacks 14 and 15, both reserved by operand copying. -/
def copySafe (i : Port r k) := i ≠ .work 14 ∧ i ≠ .work 15

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordComparison
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Conditional jumps on staged RAM words

The equality scan remembers whether all pairs of bits have agreed so far.
For an unsigned less-than test, the subtraction scan's final borrow gives
the answer. The machine clears the emitted word before returning, keeping
the branch bit in finite control. The two staged inputs may contain copies
of the same register.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Comparison

open RAMTape BurstRAM

/-- Evaluate the selected equality or unsigned less-than test directly on two fixed-width
words. -/
def Op.eval {w : ℕ} : Op → Word w → Word w → Bool
  | .eq, a, b => decide (a = b)
  | .lt, a, b => decide (a < b)

end TapeWord.Comparison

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

/-- The fields written by deterministic instruction preparation. The program
counter belongs to the finite control and is set by `Callback.action`. -/
def post (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) : LogConfig w p r :=
  match i with
  | .constant dst val _ => {c with reg := Function.update c.reg dst (Fin.ofNat _ val.val)}
  | .publicWord dst j _ => {c with reg := Function.update c.reg dst (pub j)}
  | .stateWord dst _ => {c with reg := Function.update c.reg dst c.persistent}
  | .copy dst src _ => {c with reg := Function.update c.reg dst (c.reg src)}
  | .binary op dst x y _ => {c with reg := Function.update c.reg dst (op.eval (c.reg x) (c.reg y))}
  | .loadPrivate dst addr _ => {c with reg := Function.update c.reg dst (WriteLog.memory c.writes (c.reg addr))}
  | .storePrivate addr src _ => {c with writes := (c.reg addr, c.reg src) :: c.writes}
  | _ => c

/-- Only conditional jumps leave a single-bit test result for the dispatcher. -/
def jumpTest (i : Instr v p r k) (c : LogConfig w p r) : Option Bool :=
  match i with
  | .jumpEq x y _ _ => some (Comparison.Op.eq.eval (c.reg x) (c.reg y))
  | .jumpLt x y _ _ => some (Comparison.Op.lt.eval (c.reg x) (c.reg y))
  | _ => none

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeAddressLogPhases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact runs for private-log comparison and restoration
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

def Rewind.pair (ph : Rewind) (s : Bank) (x y : List Bool) : Bank :=
  (s.set ph.src x).set ph.dst y

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeAddressLogLoad
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Private log lookup on a fixed finite bit-stack machine

The scan compares each full address against the query, starting at the newest
write. The first hit supplies the output. Exhaustion supplies a width-matched
zero. Rewinding the consumed prefixes restores every occupied entry.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Split after the first matching entry, or after the entire log on a miss. -/
def scanSplit (a : Word w) : WriteLog w → WriteLog w × WriteLog w
  | [] => ([], [])
  | (k, v) :: tail =>
    if a = k then ([(k, v)], tail)
    else let cut := scanSplit a tail; ((k, v) :: cut.1, cut.2)

/-- Cost up to the rewind of the key stream. An unsuccessful final empty
test includes making the zero result and restoring the query. -/
def seekCost (a : Word w) : WriteLog w → ℕ
  | [] => 5 * w + 3
  | (k, _) :: tail => if a = k then 9 * w + 4 else 8 * w + 4 + seekCost a tail

def start (a : Word w) (log : WriteLog w) (s : Bank) : Bank :=
  {s with
    q := wordBits a, ks := keys log, vs := values log, marks := List.replicate log.length true,
    sq := [], so := []}

def finish (a : Word w) (log : WriteLog w) (s : Bank) : Bank :=
  let cut := scanSplit a log
  {s with
    q := wordBits a, ks := keys cut.2, vs := values cut.2, marks := List.replicate cut.2.length true,
    sq := [], so := (wordBits (WriteLog.memory log a)).reverse,
    sk := (keys cut.1).reverse ++ s.sk, sv := (values cut.1).reverse ++ s.sv,
    sm := List.replicate cut.1.length true ++ s.sm}

def advanced (s : Bank) (k v : Word w) : Bank :=
  {s with sk := (wordBits k).reverse ++ s.sk, sv := (wordBits v).reverse ++ s.sv, sm := true :: s.sm}

def afterEntry (a k v : Word w) (tail : WriteLog w) (s : Bank) : Bank :=
  {start a tail (advanced s k v) with so := if a = k then (wordBits v).reverse else []}

/-- The load includes rewinding the visited keys, values, occupancy marks and output. -/
def loadCost (a : Word w) (log : WriteLog w) : ℕ :=
  let n := (scanSplit a log).1.length
  seekCost a log + (2 * (n * w + n * w + n + w) + 4)

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeAddressLogStore
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prepending a private RAM write

The forward pass transfers the address and value to two scratch stacks. The
return pass restores the input words and pushes a copy of each bit onto the
corresponding log stream, low bit first in the completed log. A final marker
records the entry, including when both words have width zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

abbrev StoreRun (n : ℕ) (q : StoreState) (s : Bank) (q' : StoreState) (t : Bank) :=
  StackRuns storeCode n q s.stacks q' t.stacks

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordISAClear
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clearing a finite set of work stacks

An opcode may retain intermediate words at its return boundary. The caller
clears those stacks before the next instruction, using one pop per bit and
one empty-stack test per selected stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

variable {r k : ℕ}

/-- Clearing a stack twice has the same result as clearing it once. -/
def cleared (ks : List (Port r k)) (s : Stacks (Port r k)) : Stacks (Port r k) := fun i => if i ∈ ks then [] else s i

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISAPrepare
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open BurstRAM PrivateRAM TapeWord

variable {v w p r k : ℕ}

/-- Bank after the instruction’s local effects, with its jump-test bit placed on work stack
zero when applicable. -/
def preparedBank (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) : Stacks (Port r k) :=
  let s := configBank pub (post i pub c)
  match jumpTest i c with
  | none => s
  | some b => Function.update s (.work 0) [b]

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_StackInterpreter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time bounded execution of finite bit-stack tables

A unary clock lets the outer tape program call the existing RAM instruction
dispatcher. Halts are absorbing, so the caller may supply a uniform upper bound.
-/

namespace OAI.Computability.MultitapeWeakETH.StackInterpreter

open IntegerMultiplication.Code VPVNP.RAMTape
noncomputable section

variable {Q K X Y : Type}

theorem modify_pack [Fintype K] [DecidableEq K] (k : K) (f : List Bool → List Bool) (s : Stacks K) :
    modify k f (pack s) = pack (Function.update s k (f (s k))) := by
  apply List.ext_getElem
  · simp [modify,pack]
  · intro j hj hk
    have h : j < Fintype.card K := by simpa [pack] using hk
    let i : Fin (Fintype.card K) := ⟨j,h⟩
    by_cases eq : (ordinal K k).val=j
    · have same : (ordinal K).symm i = k := (ordinal K).symm_apply_eq.mpr (Fin.ext eq.symm)
      simp [modify,pack,eq,show (ordinal K).symm ⟨j,h⟩ = k from same]
    · have ne : (ordinal K).symm i ≠ k := fun he => eq (congrArg Fin.val ((ordinal K).symm_apply_eq.mp he)).symm
      simp [modify,pack,eq]
      exact (Function.update_of_ne ne _ _).symm

end
end OAI.Computability.MultitapeWeakETH.StackInterpreter
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_DispatchProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A uniform deterministic tape implementation of native instruction dispatch -/

namespace OAI.Computability.MultitapeWeakETH.StackInterpreter

open IntegerMultiplication Code Strip VPVNP RAMTape BurstRAM PrivateRAM
noncomputable section

variable {p r k w : ℕ}

attribute [local irreducible] ISA.code ISA.entry ISA.resume?

def fresh (r k : ℕ) (s : List Bool) : ISA.Port r k → List Bool
  | .reg _ | .pub _ => s.map (fun _ => false)
  | .persistent => s
  | _ => []

end
end OAI.Computability.MultitapeWeakETH.StackInterpreter
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_EncodedDecision
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From a charged decision on encoded words to the deterministic Weak ETH machine -/

namespace OAI.Computability.MultitapeWeakETH.DecisionTapes

open IntegerMultiplication Code DepthThreeLowerBound
noncomputable section

def observation : Option Ltr → Bool
  | some (.bit b) => b
  | _ => false

end
end OAI.Computability.MultitapeWeakETH.DecisionTapes
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ExternalRoot
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def withRootBasis (a b : E → J) (I : E → Type) [∀ e, Fintype (I e)]
    (j : J) (ext : (wireNetwork (k:=K) (some ∘ a) (some ∘ b) I).Basis (some j)) :
    (wireNetwork (k:=K) a b I).Basis j :=
  (fun e h => ext.1 e (congrArg some h),fun e h => ext.2 e (congrArg some h))

end
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FieldColumns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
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

def commonRows (c : Fin 4 → Fin (2^n)) (x : Fin (2^n)) : Bool :=
  decide (∀ i, G.FieldGood tables (residueWord n x) (residueWord n (c i)))

def rowMass (c : Fin 4 → Fin (2^n)) : ℝ :=
  𝔼 x, if commonRows G tables c x then 1 else 0

end
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FrameDecoding
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Soundness and zero-padding checks for the physical history reader -/

namespace OAI.Computability.MultitapeWeakETH.FrameProgram

open IntegerMultiplication.Code Algorithms.SubexponentialSAT Encoding

def closed (rows : List Word) : Word := rows.flatMap fun r => true :: frame r

/-- The bytes read so far include the unfinished escape or the terminating list bit,
according to the two finite parser flags. -/
def consumed (s : State) : Word :=
  closed s.2.1 ++
    (bif s.1.1 then true :: (escaped s.2.2.1 ++ (bif s.1.2 then [true] else []))
     else bif s.1.2 then false :: s.2.2.2 else [])

end OAI.Computability.MultitapeWeakETH.FrameProgram
end

section
-- module Solutions.OAIQ684.VPVNP_BitSlotIndex
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary numbering of wire slots and tags

The shrinking step in Appendix C of *VP and VNP differ over every field*
uses a fixed coordinate block to label a power-of-two set of slots. The
first coordinate is the most significant bit. Encoding and decoding recurse
on the tail, so the same numbering works for both slot and tag blocks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- Encoding the head and tail as a single ordinary binary integer. -/
theorem bitWordFinEquiv_val (n : ℕ) (w : BitWord (n + 1)) :
    (bitWordFinEquiv (n + 1) w).val =
      (bitWordFinEquiv n (Fin.tail w)).val + 2 ^ n * (w 0).val := rfl

end Compression

end VPVNP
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

/-- Sum of the widths of all shared fields. -/
def totalWidth (X : State a g) : ℕ := ∑ e, X.width e

end State

end Compression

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

/-- One selected branch with its actual terms, placements and records. -/
inductive TermChain (k : Type*) : Network → Network → Type _
  | done (N : Network) : TermChain k N N
  | more {N Y : Network} (t : Term k N) (rec : t.output.Site → SiteRecords)
      (tail : TermChain k t.output Y) : TermChain k N Y

namespace TermChain

/-- Number of selected kernel terms along the branch from the initial network to the final
network. -/
def length {N Y : Network} : TermChain k N Y → ℕ
  | .done _ => 0
  | .more _ _ tail => tail.length + 1

/-- Maximum over the initial stage and all intermediate stages on this branch. -/
noncomputable def peak {N Y : Network} : TermChain k N Y → ℕ → ℕ
  | .done _, W => W
  | .more _ rec tail, W => max W (tail.peak (largest rec))

/-- Every bit field and every individual map entry on every intermediate level. -/
def AllRecordsLe {N Y : Network} : TermChain k N Y → ℕ → Prop
  | .done _, _ => True
  | .more _ rec tail, B =>
      (∀ v f, (rec v).width f ≤ B) ∧ (∀ v j, (rec v).degree j ≤ B) ∧ tail.AllRecordsLe B

end TermChain
end NetworkKernel

namespace Compression

open NetworkKernel
open scoped Classical

variable {a b g n : ℕ}

/-- The largest actual wire width of a lifted state. -/
noncomputable def State.maxWireWidth (X : State a g) : ℕ := Finset.univ.sup X.width

theorem State.width_le_maxWireWidth (X : State a g) (e) : X.width e ≤ X.maxWireWidth :=
  Finset.le_sup (f := X.width) (Finset.mem_univ e)

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedStackRAMCode
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Straight-line word code for the preorder counter

Each operation emits one instruction of the finite burst machine. Guards jump to
the program's reject instruction. The same block may occupy any prescribed
sequence of program counters, so stack and counter operations can be inserted
between the loops which read nondeterministic grammar choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedStackRAM

open BurstRAM BurstRAM.PrivateRAM

variable {p r k w : ℕ}

/-- Occurrence of a block inside a possibly larger, looping instruction table. -/
inductive Contains (M : Machine w p r k) (bad : Fin p) : Fin p → List (Op r k) → Fin p → Prop
  | nil (pc : Fin p) : Contains M bad pc [] pc
  | cons {pc next stop op ops}
      (head : M.code pc = (Op.emit next bad op).resize w)
      (tail : Contains M bad next ops stop) : Contains M bad pc (op :: ops) stop

theorem contains_indexed (M : Machine w p r k) (bad : Fin p) (ops : List (Op r k))
    (pc : Fin (ops.length+1) → Fin p)
    (hc : ∀ i : Fin ops.length, M.code (pc i.castSucc) =
      (Op.emit (pc i.succ) bad ops[i.val]).resize w) :
    Contains M bad (pc 0) ops (pc (Fin.last ops.length)) := by
  induction ops with
  | nil => exact .nil _
  | cons o ops ih =>
    apply Contains.cons (next := pc (⟨0, by simp⟩ : Fin (o :: ops).length).succ) (hc ⟨0, by simp⟩)
    exact ih (fun i => pc i.succ) (fun i => hc i.succ)

/-- The compiler places the complete block before its two terminal instructions. -/
theorem template_contains (ops : List (Op r k)) (result : Fin r) (pub : Fin k → Word w) :
    Contains ((template ops result).instantiate w pub) ⟨ops.length + 1, by omega⟩
      ⟨0, by omega⟩ ops ⟨ops.length, by omega⟩ := by
  apply contains_indexed _ _ ops (fun i => ⟨i.val, by have := i.isLt; omega⟩)
  intro i
  simp [template, Template.instantiate, i.isLt]

end PrimedStackRAM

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

/-- Consecutive descriptor words, in word-address order. -/
def Stores (m : Memory w) : Word w → List (Word w) → Prop
  | _, [] => True
  | base, x :: xs => m base.val = x ∧ Stores m (base + 1) xs

/-- Advance a word address by one cell for each of the given number of steps. -/
def advance : Word w → ℕ → Word w
  | base, 0 => base
  | base, n + 1 => advance (base + 1) n

/-- Dereference each operand address before taking the bitwise sum. -/
def rowValue (m : Memory w) (xs : List (Word w)) (acc : Word w) : Word w :=
  xs.foldl (fun v p => BinaryOp.bitXor.eval v (m p.val)) acc

variable {V : Type*} {d : ℕ}

/-- Find the adjacent vertex at a directed incidence, following the target for outgoing ports
or its inverse for incoming ports. -/
def neighbor (G : SlotGraph V d) (x : V) : Bool × Fin d → V
  | (true, i) => (G.target (x, i)).1
  | (false, i) => (G.target.symm (x, i)).1

/-- Every color row has one operand, the address of the neighboring label. -/
def colorRows (G : SlotGraph V d) (x : V) (address : V → Word w) :
    List (List (Word w)) := (incidences d).map fun t => [address (neighbor G x t)]


/-- The immutable displacement cells and the current mutable assignment cells. -/
structure TagAddresses (V : Type*) (d w : ℕ) where
  /-- Address of the constant zero word used for absent tag increments. -/
  zero : Word w
  /-- Address of the displacement word for a specified outgoing arc. -/
  displacement : V × Fin d → Word w
  /-- Address of the current tag assignment for a specified vertex. -/
  label : V → Word w

/-- Select the displacement address for a present local port and the zero cell for an absent
port. -/
def TagAddresses.increment (A : TagAddresses V d w) (x : V) : Option (Fin d) → Word w
  | none => A.zero
  | some i => A.displacement (x, i)

variable {j : ℕ}

/-- The addressed cells contain zero and the word encodings of the specified displacements and
vertex tags. -/
structure TagAddresses.Represents (A : TagAddresses V d w) (hw : j ≤ w)
    (m : Memory w) (τ : V × Fin d → BitWord j) (f : V → BitWord j) : Prop where
  zero : m A.zero.val = 0
  displacement : ∀ e, m (A.displacement e).val = tagWord hw (τ e)
  label : ∀ y, m (A.label y).val = tagWord hw (f y)

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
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

/-- The degree and external table addresses used to initialize_ greedy operand rows from a
level's directed slots. -/
structure PortTables (w : ℕ) where
  /-- The vertex degree, used to pack and unpack a vertex and local port as one word. -/
  degree : Word w
  /-- Base address of the array mapping outgoing ports to their incoming mates. -/
  outgoing : Word w
  /-- Base address of the inverse array mapping incoming ports to their outgoing mates. -/
  incoming : Word w
  /-- Base address of the displacement array indexed by outgoing ports. -/
  displacements : Word w
  /-- Base address of the greedy assignment cells, one per vertex. -/
  labels : Word w
  /-- Address of the cell supplying zero to a padded tag comparison. -/
  zero : Word w

/-- Encode a vertex's ordinal in the supplied vertex order as a machine word. -/
def vertexNumber (order : V ≃ Fin N) (x : V) : Word w := Fin.ofNat _ (order x).val

/-- Encode a vertex and port as the vertex ordinal times the degree plus the local port number. -/
def portNumber (order : V ≃ Fin N) (e : V × Fin d) : Word w :=
  Fin.ofNat _ ((order e.1).val * d + e.2.val)

/-- The level's two directed incidence arrays, including inverse slot numbers. -/
structure PortTables.Represents (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (m : Memory w) : Prop where
  degree : T.degree.val = d
  fits : N * d ≤ 2 ^ w
  vertices : N ≤ 2 ^ w
  outgoing : ∀ e, m (T.outgoing + portNumber order e).val = portNumber order (G.target e)
  incoming : ∀ e, m (T.incoming + portNumber order e).val = portNumber order (G.target.symm e)

/-- The same address convention in the operand-record reader. -/
def PortTables.addresses (T : PortTables w) (order : V ≃ Fin N) : TagAddresses V d w where
  zero := T.zero
  label x := T.labels + vertexNumber order x
  displacement e := T.displacements + portNumber order e

/-- The public constant at index `i` is the word encoding its ordinal, from zero through the
degree. -/
def slotNumbers (w d : ℕ) (i : Fin (d+1)) : Word w := Fin.ofNat _ i.val

/-- Register contract for starting a row, specifying its vertex, destination cursor, degree,
and five table addresses. -/
structure RowInput (T : PortTables w) (vertex dest : Word w) (rs : Regs w 13) : Prop where
  vertex : rs 0 = vertex
  dest : rs 1 = dest
  degree : rs 2 = T.degree
  outgoing : rs 3 = T.outgoing
  incoming : rs 4 = T.incoming
  shifts : rs 5 = T.displacements
  labels : rs 6 = T.labels
  zero : rs 7 = T.zero

/-- Recover the outgoing arc of an incidence, using the inverse slot matching when the
incidence is incoming. -/
def arcOf (G : SlotGraph V d) (x : V) : Bool × Fin d → V × Fin d
  | (true, i) => (x, i)
  | (false, i) => G.target.symm (x, i)

/-- Resolve a symbolic greedy operand to its address in the zero, displacement, or label table. -/
def operandAddress (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N)
    (x : V) (t : Bool × Fin d) : Operand d → Word w
  | .zero => T.zero
  | .arc => T.displacements + portNumber order (arcOf G x t)
  | .increment remote i =>
    T.displacements + portNumber order ((if remote then neighbor G x t else x), i)
  | .neighborLabel => T.labels + vertexNumber order (neighbor G x t)


theorem next_val (p : Word w) (h : p.val + 1 < 2 ^ w) : (p + 1).val = p.val + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 ^ w by omega), Nat.mod_eq_of_lt h]


/-- One output interval is disjoint from both directed mate arrays. -/
def PortTables.Free (T : PortTables w) (order : V ≃ Fin N) (start size : ℕ) : Prop :=
  ∀ e : V × Fin d, ∀ base ∈ [T.outgoing, T.incoming],
    (base + portNumber order e).val < start ∨ start + size ≤ (base + portNumber order e).val

/-- Flatten the resolved operand addresses of all rows for a vertex in their emission order. -/
def rowWords (T : PortTables w) (G : SlotGraph V d) (order : V ≃ Fin N) (x : V)
    (rows : OperandRows d) : List (Word w) :=
  rows.flatMap fun row => row.2.map (operandAddress T G order x row.1)

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCursorRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native initialization of cursor incidence records

A call visits one actual outgoing port in site-major order. The two address blocks
are numbered by the ordinary binary values of the corresponding bits of the physical
address. The call advances the cursor and translates the appropriate block on port one.
It writes the inverse incidence at the computed destination. Parallel copies retain
their own slot numbers. Lanes over a common base arc repeat the same three base writes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CursorRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Public words are the degree, cursor count, two binary radices, real arc width,
and the six column starts. The persistent word is the site-major outgoing port. -/
def visit : List (Op 20 11) :=
  [.stateWord 0, .publicWord 1 0, .publicWord 2 1, .publicWord 3 2, .publicWord 4 3,
   .binary .div 5 0 1, .binary .mod 6 0 1,
   .binary .mod 7 5 4, .binary .div 8 5 4, .binary .mod 9 8 3, .binary .div 10 8 3,
   .constant 11 1, .constant 12 2,
   .binary .add 13 6 11, .binary .div 13 12 13, .binary .mod 14 13 12,
   .binary .shiftLeft 14 14 10, .binary .mod 15 14 3, .binary .div 16 14 3,
   .binary .bitXor 9 9 15, .binary .bitXor 7 7 16,
   .binary .add 10 10 11, .binary .mod 10 10 2, .binary .mul 10 10 3, .binary .add 10 10 9,
   .binary .mul 8 8 1, .binary .add 8 8 6, .binary .mul 15 10 1, .binary .add 15 15 6,
   .binary .mul 10 10 4, .binary .add 10 10 7, .binary .mul 10 10 1, .binary .add 10 10 6,
   .binary .add 13 13 11, .binary .div 13 13 12, .publicWord 14 4, .binary .mul 13 13 14,
   .publicWord 17 5, .binary .add 17 17 8, .write 17 15,
   .publicWord 17 6, .binary .add 17 17 15, .write 17 8,
   .publicWord 17 7, .binary .add 17 17 8, .write 17 16,
   .publicWord 17 8, .binary .add 17 17 0, .write 17 10,
   .publicWord 17 9, .binary .add 17 17 10, .write 17 0,
   .publicWord 17 10, .binary .add 17 17 0, .write 17 13,
   .binary .add 0 0 11]

end CompressorRecords.CursorRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_NetworkHalfIso
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Half-wire coordinates under network relabelling

In a placed expansion, changing the coordinates of the input network gives
a bijection on the independent half-wire assignments at each old site. The
same expansion can then use the original output network for each choice.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NetworkKernel

namespace Network.Iso

variable {N M : Network}

/-- Pulling the half-wire indices back to an original site is a bijection. -/
def pullHalfEquiv (f : N.Iso M) (u : N.Site) : M.Half (f.site u) ≃ N.Half u where
  toFun := f.pullHalf u
  invFun a :=
    ⟨Equiv.piCongrLeft (fun e ↦ f.site u = M.src e → M.Payload e) f.edge
        (fun e h ↦ f.payload e (a.1 e (f.site.injective (h.trans (f.src e).symm)))),
     Equiv.piCongrLeft (fun e ↦ f.site u = M.dst e → M.Payload e) f.edge
        (fun e h ↦ f.payload e (a.2 e (f.site.injective (h.trans (f.dst e).symm))))⟩
  left_inv a := by
    apply Prod.ext <;> funext e h <;> obtain ⟨x, rfl⟩ := f.edge.surjective e <;>
      simp only [pullHalf, Equiv.piCongrLeft_apply_apply, Equiv.apply_symm_apply]
  right_inv a := by
    apply Prod.ext <;> funext e h <;>
      simp only [pullHalf, Equiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]

end Network.Iso

end NetworkKernel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordIncidenceLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Canonical base and actual slot orders as finite equivalences. -/
def baseOrder (X : State a l) : X.Base × Fin (2^a) ≃ Fin (Fintype.card X.Base * 2^a) :=
  (X.baseIndex.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- Number actual slots in base-vertex, lane, then local-port order, with the local port
varying fastest. -/
def actualOrder (X : State a l) : (X.Base × BitWord l) × Fin (2^a) ≃ Fin (Fintype.card X.Base * 2^l * 2^a) :=
  (((X.baseIndex.prodCongr (bitWordFinEquiv l)).trans finProdFinEquiv).prodCongr (Equiv.refl _)).trans finProdFinEquiv

theorem baseOrder_val (X : State a l) (e : X.Base × Fin (2^a)) :
    (baseOrder X e).val = (X.baseIndex e.1).val * 2^a + e.2.val := by
  change e.2.val + 2^a * (X.baseIndex e.1).val = _
  ring

theorem actualOrder_val (X : State a l) (e : (X.Base × BitWord l) × Fin (2^a)) :
    (actualOrder X e).val = ((X.baseIndex e.1.1).val * 2^l + (bitWordFinEquiv l e.1.2).val) * 2^a + e.2.val := by
  change e.2.val + 2^a * ((bitWordFinEquiv l e.1.2).val + 2^l * (X.baseIndex e.1.1).val) = _
  ring

end CompressorRecords.IncidenceDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {p r k w : ℕ}

variable (T : Template p r k)

/-- Enter the next parameter's loading sequence, or the body entry once the entire frame is
cached. -/
def nextPC (j : ℕ) : Fin (PCs p k) :=
  if hj : j < k then prePC p ⟨j,hj⟩ 0 else bodyPC k T.entry

def literalWidth := max T.literalWidth (Nat.clog 2 k)

theorem literal_fits (j : Fin k) : j.val < 2^literalWidth T :=
  j.isLt.trans_le ((Nat.le_pow_clog (by decide : 1 < 2) k).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right ..)))

end CompressorRecords.Frame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded incidence lists in the descriptor scans

The third scan of Appendix E appends old-position and role identifiers to bounded lists at
their new owners. In the first scan the same operation records members of each wire bundle.
The arrays store the count and the contiguous identifier slots separately. The code below
executes one insertion in the burst RAM. Its three external probes and seven instructions
are independent of the payload width described by the identifier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Array state at one owner. Only the prefix below its stored length is meaningful. -/
def rowRepresents (mem : Memory w) (count row : Word w) (xs : List (Word w)) : Prop :=
  (mem count.val).val = xs.length ∧ ∀ i : Fin xs.length, mem (row.val + i.val) = xs[i.val]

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

/-- Public words, in order, are the degree, old widths, bundle targets, port shifts,
bundle totals, outgoing offsets, incoming offsets and incoming widths. The persistent
state is the source segment number in bundle-major order. -/
def visit : List (Op 12 8) :=
  [.stateWord 0, .publicWord 1 0, .binary .div 2 0 1, .binary .mod 3 0 1,
    .publicWord 4 2, .binary .add 4 4 2, .read 5 4,
    .publicWord 4 3, .binary .add 4 4 2, .read 6 4,
    .binary .bitXor 6 3 6, .binary .mul 5 5 1, .binary .add 5 5 6,
    .publicWord 4 1, .binary .add 4 4 0, .read 7 4,
    .publicWord 8 4, .binary .add 8 8 2, .read 9 8,
    .publicWord 4 5, .binary .add 4 4 0, .write 4 9,
    .publicWord 4 6, .binary .add 4 4 5, .write 4 9,
    .publicWord 4 7, .binary .add 4 4 5, .write 4 7,
    .binary .add 9 9 7, .write 8 9, .constant 10 1, .binary .add 0 0 10]

/-- Recover the source bundle from a segment ordinal by dividing by the port count. -/
def bundle (p : Fin 8 → Word w) (i : Word w) : Word w := BinaryOp.div.eval i (p 0)

/-- Find the incoming segment ordinal using the stored target bundle and the source port
translated by the bundle's XOR shift. -/
def destination (p : Fin 8 → Word w) (m : Memory w) (i : Word w) : Word w :=
  let b := bundle p i
  let j := BinaryOp.mod.eval i (p 0)
  let t := m (p 2 + b).val
  let shift := m (p 3 + b).val
  t * p 0 + BinaryOp.bitXor.eval j shift

end CompressorRecords.RefreshRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveStageOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relocating the operands of a native component template

The live stage linker uses one shared register and public-word format. This
embedding allows arbitrary finite component tables, including their private
loads, stores and jumps, to participate in that format. No extra instruction,
probe or choice is introduced by operand relocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveStageLink

open BurstRAM BurstRAM.PrivateRAM

variable {r k r' k' p w : ℕ}

/-- Relabel each native operand while keeping jump targets and literal words fixed. -/
def relocate (ρ : Fin r → Fin r') (π : Fin k → Fin k') : Instr w p r k → Instr w p r' k'
  | .constant a v j => .constant (ρ a) v j
  | .publicWord a i j => .publicWord (ρ a) (π i) j
  | .stateWord a j => .stateWord (ρ a) j
  | .copy a b j => .copy (ρ a) (ρ b) j
  | .binary op a b c j => .binary op (ρ a) (ρ b) (ρ c) j
  | .loadPrivate a b j => .loadPrivate (ρ a) (ρ b) j
  | .storePrivate a b j => .storePrivate (ρ a) (ρ b) j
  | .jumpEq a b y n => .jumpEq (ρ a) (ρ b) y n
  | .jumpLt a b y n => .jumpLt (ρ a) (ρ b) y n
  | .choose y n => .choose y n
  | .readExternal a b j => .readExternal (ρ a) (ρ b) j
  | .writeExternal a b j => .writeExternal (ρ a) (ρ b) j
  | .returnState a => .returnState (ρ a)
  | .accept => .accept
  | .reject => .reject

/-- Relocate a template's registers and public operand references, preserving its entry and
instruction positions. -/
def widen (T : Template p r k) (ρ : Fin r ↪ Fin r') (π : Fin k → Fin k') : Template p r' k' where
  literalWidth := T.literalWidth
  entry := T.entry
  code j := relocate ρ π (T.code j)

/-- Project a relocated configuration onto its component registers while retaining the program
counter, persistent word, and private memory. -/
def restrictConfig (ρ : Fin r ↪ Fin r') (c : Config w p r') : Config w p r :=
  ⟨c.pc, c.persistent, c.reg ∘ ρ, c.privateMem⟩

theorem restrict_put (ρ : Fin r ↪ Fin r') (c : Config w p r') (j : Fin p) (i : Fin r) (v : Word w) :
    restrictConfig ρ (c.put j (ρ i) v) = (restrictConfig ρ c).put j i v := by
  unfold Config.put restrictConfig
  congr 1
  funext a
  by_cases h : a = i <;> simp [Function.comp_apply, h]

theorem relocate_resize {v : ℕ} (ρ : Fin r → Fin r') (π : Fin k → Fin k') (i : Instr v p r k) :
    (relocate ρ π i).resize w = relocate ρ π (i.resize w) := by cases i <;> rfl

end LiveStageLink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveHeaderBounded
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open BurstRAM BurstRAM.PrivateRAM

variable {p r k w : ℕ}

/-- Shift only the jump destinations of a native instruction. -/
def shift : Instr w p r k → Instr w (4+p) r k
  | .constant a v j => .constant a v (body j)
  | .publicWord a x j => .publicWord a x (body j)
  | .stateWord a j => .stateWord a (body j)
  | .copy a b j => .copy a b (body j)
  | .binary op a b c j => .binary op a b c (body j)
  | .loadPrivate a b j => .loadPrivate a b (body j)
  | .storePrivate a b j => .storePrivate a b (body j)
  | .jumpEq a b yes no => .jumpEq a b (body yes) (body no)
  | .jumpLt a b yes no => .jumpLt a b (body yes) (body no)
  | .choose yes no => .choose (body yes) (body no)
  | .readExternal a b j => .readExternal a b (body j)
  | .writeExternal a b j => .writeExternal a b (body j)
  | .returnState a => .returnState a
  | .accept => .accept
  | .reject => .reject

def wide (T : Template p r k) := LiveStageLink.widen T (regs r) Fin.castSucc

def guardCode (entry : Fin p) : Fin 4 → Instr w (4+p) (r+2) (k+1)
  | 0 => .stateWord (cursorReg r) (pre p 1)
  | 1 => .publicWord (boundReg r) (Fin.last k) (pre p 2)
  | 2 => .jumpLt (cursorReg r) (boundReg r) (body entry) (pre p 3)
  | 3 => .accept

/-- Wrap a worker in a public cursor-bound check that accepts when its capacity is reached. -/
def bounded (T : Template p r k) : Template (4+p) (r+2) (k+1) where
  literalWidth := T.literalWidth
  entry := pre p 0
  code := Fin.addCases (guardCode T.entry) (fun j => shift ((wide T).code j))

/-- Append the stage's capacity word to the worker's original public operand bank. -/
def publicData (pub : Fin k → Word w) (bound : Word w) : Fin (k+1) → Word w := Fin.snoc pub bound

variable (T : Template p r k) (pub : Fin k → Word w) (bound : Word w)

/-- Instantiate the cursor-bounded worker on its original operands and supplied capacity. -/
abbrev machine := (bounded T).instantiate w (publicData pub bound)

theorem code_pre (j : Fin 4) : (machine T pub bound).code (pre p j) = guardCode T.entry j := by
  simp only [machine, bounded, pre, Template.instantiate, Fin.addCases_left]
  fin_cases j <;> rfl

theorem code_body (j : Fin p) : (machine T pub bound).code (body j) =
    shift (((wide T).instantiate w (publicData pub bound)).code j) := by
  simp only [machine, bounded, body, Template.instantiate, Fin.addCases_right]
  cases (wide T).code j <;> rfl

def embed (c : Config w p r) : Config w (4+p) r := ⟨body c.pc, c.persistent, c.reg, c.privateMem⟩

def bootRegs (st bound : Word w) : Fin (r+2) → Word w :=
  Function.update (Function.update (fun _ => 0) (cursorReg r) st) (boundReg r) bound

def bootConfig (pc : Fin (4+p)) (st bound : Word w) : Config w (4+p) (r+2) :=
  ⟨pc, st, bootRegs st bound, fun _ => 0⟩

end LiveHeaderBounded

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

/-- Native pass that writes six cursor-incidence entries for one outgoing port and returns the
next port index in register zero. -/
def cursorPass : Pass := ⟨_,_,_,PrimedStackRAM.template CursorRAM.visit 0⟩
/-- Native pass that writes a segment’s outgoing and incoming offsets and incoming width,
updates the bundle total, and returns the next segment index. -/
def refreshPass : Pass := ⟨_,_,_,PrimedStackRAM.template RefreshRAM.visit 0⟩

variable {w d p r : ℕ}

def guarded (P : Pass) :=
  LiveStageLink.widen (LiveHeaderBounded.bounded P.table) (Function.Embedding.refl _) field

/-- A stage is widened only after its operand format and optional frame loader
have been chosen. This keeps the original worker register budgets independent. -/
structure Slot extends Pass where
  /-- Selects the shared public word for each operand of the slot. The controller uses all five
  words in order, and a framed worker uses only the active-frame base. -/
  publicIndex : Fin params → Fin 5

end CompressorRecords.Schedule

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

/-- One workspace prefix, before accounting for the per-level rows. -/
def Shape.fixedWords (F : Shape) := 11 + F.arity + F.initialRows * (F.arity + 3)

/-- Constant words per level, comprising header fields and level-wide pass rows. -/
def Shape.levelFixed (F : Shape) := F.scalarFields + 6 + F.tables + F.levelPasses * (F.arity + 3)

/-- Words per position at each level, including native directory rows,
six incidence columns and all rectangular slot records. -/
def Shape.siteWords (F : Shape) :=
  F.sitePasses * (F.arity + 3) + F.slots * (6 + F.tables * F.fields)

end CompressorRecords.DescriptorSpace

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

/-- Read the selected new owner of an old site from the placement array. -/
def ownerAt (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w) : Word w :=
  mem (pub 1 + i).val

/-- Address of the current preimage count for one new owner. -/
def countAt (pub : Fin 6 → Word w) (owner : Word w) : Word w := pub 3 + owner

/-- First address of an owner's preimage list, using the public row capacity as its stride. -/
def rowAt (pub : Fin 6 → Word w) (owner : Word w) : Word w := pub 5 + owner * pub 4

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordPreimageScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The preimage-list pass of the descriptor builder

Store the selected placement in increasing old-site order, followed by a count per new
site and a rectangular array of bounded preimage lists. The native visit from
`CompressorRecordPreimages` appends one old-site identifier to exactly its selected row.
The complete pass builds the placement fibers in scan order using five calls-plus-probes
per old site, starting with a zero count in each new-site row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- The owner inputs, the list counters and the row data occupy disjoint address ranges. -/
structure RowRegions (pub : Fin 6 → Word w) : Prop where
  ownersBeforeCounts : (pub 1).val + (pub 0).val ≤ (pub 3).val
  countsBeforeRows : (pub 3).val + (pub 2).val ≤ (pub 5).val
  rowsFit : (pub 5).val + (pub 2).val * (pub 4).val ≤ 2 ^ w

/-- All old identifiers below the scan cursor which have the specified owner. -/
def preimagePrefix (place : Word w → Word w) (owner : Word w) (k : ℕ) : List (Word w) :=
  ((List.range k).map (fun j => Fin.ofNat (2 ^ w) j)).filter fun j => place j == owner

/-- Complete contents of the scan tables after the first `k` old sites. -/
structure PreimagesAt (pub : Fin 6 → Word w) (place : Word w → Word w)
    (mem : Memory w) (k : ℕ) : Prop where
  owners : ∀ i : Word w, i < pub 0 → ownerAt pub mem i = place i
  rows : ∀ v : Word w, v < pub 2 →
    rowRepresents mem (countAt pub v) (rowAt pub v) (preimagePrefix place v k)

theorem countAt_val {pub : Fin 6 → Word w} (a : RowRegions pub)
    {v : Word w} (hv : v < pub 2) : (countAt pub v).val = (pub 3).val + v.val := by
  have h := a.countsBeforeRows
  have hb := (pub 5).isLt
  change v.val < (pub 2).val at hv
  rw [countAt, Fin.val_add, Nat.mod_eq_of_lt (by omega)]

theorem rowAt_val {pub : Fin 6 → Word w} (a : RowRegions pub)
    {v : Word w} (hv : v < pub 2) : (rowAt pub v).val = (pub 5).val + v.val * (pub 4).val := by
  have h := a.rowsFit
  have hstep := Nat.mul_le_mul_right (pub 4).val (show v.val + 1 ≤ (pub 2).val from hv)
  rw [Nat.succ_mul] at hstep
  by_cases hc : (pub 4).val = 0
  · simp [rowAt, Fin.val_add, Fin.val_mul, hc, Nat.mod_eq_of_lt (pub 5).isLt]
  · rw [rowAt, Fin.val_add, Fin.val_mul, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]

theorem row_fits {pub : Fin 6 → Word w} (a : RowRegions pub)
    {v : Word w} (hv : v < pub 2) :
    (rowAt pub v).val + (pub 4).val ≤ 2 ^ w := by
  rw [rowAt_val a hv]
  have h := Nat.mul_le_mul_right (pub 4).val (show v.val + 1 ≤ (pub 2).val from hv)
  rw [Nat.succ_mul] at h
  have := a.rowsFit
  omega

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PackingPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.C_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.D_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.assignedBundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_coe _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.bundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.motifLaneEquiv_symm_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.placement_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleA_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleB_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleD_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.sourceLane_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.thick_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_add _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_zero _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.Compression.sourcePosition_translate _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.Compression.translateSite_add _root_.OAI.Computability.VPVNP.Compression.translateSite_zero _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Old positions at each packed site

In either layout of §7.2 each new site receives exactly `K = 2^c d` old
positions. Half are thick and stay at their site. For thin positions the tag
offset and the chosen side of the bundle permute the ports. Each of the new
site's ports therefore receives the thin half of one old color-word fiber.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

variable {V H Tag L : Type*} {d c : ℕ}
variable (P : PackingData V H Tag L d c)

/-- Recover the old site and slot from a routed port. The only free field
at that port is the bit word with its prescribed old color bit. -/
def positionBitFiber
    (e : Site V Tag L × H ≃ Site V Tag L × Fin d) (s : Site V Tag L) (b : ZMod 2) :
    {x : Position V H Tag L c // x.2.1 (P.color x.1.1) = b ∧ (e (x.1,x.2.2)).1 = s} ≃
      Σ i : Fin d, {w : BitWord c // w (P.color (e.symm (s,i)).1.1) = b} := by
  have recover (p : Site V Tag L × H) (hp : (e p).1 = s) : e.symm (s,(e p).2) = p := by
    rw [← hp]
    exact e.symm_apply_apply p
  exact {
    toFun := fun x ↦ ⟨(e (x.1.1,x.1.2.2)).2, x.1.2.1, by
      rw [recover _ x.2.2]; exact x.2.1⟩
    invFun := fun z ↦ ⟨((e.symm (s,z.1)).1,z.2.1,(e.symm (s,z.1)).2), z.2.2, by simp⟩
    left_inv := fun x ↦ Subtype.ext (by simp [recover _ x.2.2])
    right_inv := fun z ↦ by
      obtain ⟨i,w,hw⟩ := z
      apply Sigma.ext
      · simp
      · exact (Subtype.heq_iff_coe_eq (by simp)).mpr rfl }

variable [Fintype V] [Fintype Tag] [Fintype L] [Fintype H]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

theorem card_positionBitFiber
    (e : Site V Tag L × H ≃ Site V Tag L × Fin d) (s : Site V Tag L) (b : ZMod 2) :
    Fintype.card {x : Position V H Tag L c //
      x.2.1 (P.color x.1.1) = b ∧ (e (x.1,x.2.2)).1 = s} = d * 2 ^ (c - 1) := by
  rw [Fintype.card_congr (P.positionBitFiber e s b), Fintype.card_sigma]
  simp [SlotPacking.card_oneBit]

variable [AddCommGroup Tag] [AddCommGroup L]

/-- Every new position has exactly `K` immediate old positions in its history,
for either common layout. -/
theorem card_placement (hc : 0 < c) (layout : Bool) (s : Site V Tag L) :
    Fintype.card {x : Position V H Tag L c // P.placement layout x = s} = 2 ^ c * d := by
  let keep := (Equiv.refl (Site V Tag L)).prodCongr P.slotLabel
  let route := (P.offsetSite.prodCongr P.slotLabel).trans (P.layoutPorts layout)
  let kept := fun x : Position V H Tag L c ↦ x.2.1 (P.color x.1.1) = 1 ∧ (keep (x.1,x.2.2)).1 = s
  let moved := fun x : Position V H Tag L c ↦ x.2.1 (P.color x.1.1) = 0 ∧ (route (x.1,x.2.2)).1 = s
  have hcases (x : Position V H Tag L c) : P.placement layout x = s ↔ kept x ∨ moved x := by
    have hbit : x.2.1 (P.color x.1.1) = 0 ∨ x.2.1 (P.color x.1.1) = 1 :=
      (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) _
    rcases hbit with h | h <;> cases layout <;>
      simp [placement, thick, keep, kept, moved, route, layoutPorts, assignedBundle, h]
  have hdisj : Disjoint kept moved := fun _ h₁ h₂ x hx ↦ by
    exact one_ne_zero ((h₁ x hx).1.symm.trans (h₂ x hx).1)
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hcases),
    Fintype.card_subtype_or_disjoint kept moved hdisj,
    P.card_positionBitFiber keep s 1, P.card_positionBitFiber route s 0]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
  simp only [Nat.succ_sub_one, pow_succ]
  ring

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordPlacement
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Typed placement fibers in the physical descriptor table

Numbering sites transports the placement function to words in the old-site array. A full
preimage scan stores precisely the old identifiers mapping to each new owner. The number
of records in that row equals the cardinality of the original placement fiber, so the
native scan's capacity condition follows directly from the combinatorial bound.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM
open scoped Count

variable {w : ℕ}

/-- Size of the physical prefix list equals the size of the filtered ordinal set. -/
theorem preimagePrefix_card (place : Word w → Word w) (owner : Word w) (k : ℕ) :
    (preimagePrefix place owner k).length =
      Fintype.card {i : Fin k // place (Fin.ofNat (2 ^ w) i.val) = owner} := by
  let P (i : ℕ) := place (Fin.ofNat (2 ^ w) i) = owner
  have hc : (preimagePrefix place owner k).length = Nat.count P k := by
    simp [preimagePrefix, ← List.countP_eq_length_filter, List.countP_map, Nat.count, P, Function.comp_def]
    congr 1
  rw [hc, Nat.count_eq_card_fintype]
  apply Fintype.card_congr
  exact ⟨fun i => ⟨⟨i.val, i.prop.1⟩, i.prop.2⟩,
    fun i => ⟨i.val.val, i.val.prop, i.prop⟩, fun _ => rfl, fun _ => rfl⟩

variable {Old New : Type*} {oldCount newCount : ℕ}

/-- Read a placement as numeric identifiers in the chosen site order. -/
def encodedPlacement (oldOrder : Old ≃ Fin oldCount) (newOrder : New ≃ Fin newCount)
    (place : Old → New) (i : Word w) : Word w :=
  if h : i.val < oldCount then Fin.ofNat (2 ^ w) (newOrder (place (oldOrder.symm ⟨i.val, h⟩))).val
  else 0

theorem encodedPlacement_eq (oldOrder : Old ≃ Fin oldCount) (newOrder : New ≃ Fin newCount)
    (place : Old → New) (ho : oldCount ≤ 2^w) (hn : newCount ≤ 2^w) (j : Fin oldCount) :
    (encodedPlacement oldOrder newOrder place (Fin.ofNat (2^w) j.val)).val =
      (newOrder (place (oldOrder.symm j))).val := by
  simp [encodedPlacement, Nat.mod_eq_of_lt (j.isLt.trans_le ho),
    Nat.mod_eq_of_lt ((newOrder (place (oldOrder.symm j))).isLt.trans_le hn)]

/-- The preimage bound on the mathematical layout is the exact length of the
corresponding physical row. This also applies to repeated role occurrences by
numbering the occurrences themselves. -/
theorem encodedPlacement_rowLength (oldOrder : Old ≃ Fin oldCount) (newOrder : New ≃ Fin newCount)
    (place : Old → New) (ho : oldCount ≤ 2^w) (hn : newCount ≤ 2^w) (v : New)
    [Fintype Old] [DecidableEq New] :
    (preimagePrefix (encodedPlacement oldOrder newOrder place)
      (Fin.ofNat (2 ^ w) (newOrder v).val) oldCount).length =
      Fintype.card {u : Old // place u = v} := by
  rw [preimagePrefix_card]
  let target := Fin.ofNat (2 ^ w) (newOrder v).val
  have ht : target.val = (newOrder v).val := Nat.mod_eq_of_lt ((newOrder v).isLt.trans_le hn)
  have hg (j : Fin oldCount) :
      encodedPlacement oldOrder newOrder place (Fin.ofNat (2 ^ w) j.val) = target ↔
      place (oldOrder.symm j) = v := by
    rw [Fin.ext_iff, encodedPlacement_eq oldOrder newOrder place ho hn j, ht]
    exact Fin.val_injective.eq_iff.trans newOrder.injective.eq_iff
  apply Fintype.card_congr
  exact {
    toFun := fun i => ⟨oldOrder.symm i.val, (hg _).mp i.prop⟩
    invFun := fun u => ⟨oldOrder u.val, (hg _).mpr (by simpa using u.prop)⟩
    left_inv := fun i => Subtype.ext (oldOrder.apply_symm_apply i.val)
    right_inv := fun u => Subtype.ext (oldOrder.symm_apply_apply u.val) }

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkPayload
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared payloads of the shrinking step

Each surviving motif wire in §7.2 is divided into contiguous strings. Its
subdivision labels are numbered at the base by lane-zero motif IDs and then
lifted at the absolute lane of the source role. A padding slot has a unique
empty string. Thus summing shared output-slot assignments is equivalent to
summing one shared word on each original surviving motif wire.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.ShrinkPayload

open SurvivingSlots

/-- The start of a slice is the sum of the preceding slice widths. -/
theorem sliceBits_offset (b q : ℕ) (hq : 0 < q) (i : Fin q) (j : Fin (splitWidth b q i)) :
    (sliceBits b q hq ⟨i,j⟩ : ℕ) = (∑ k : Fin i, splitWidth b q (Fin.castLE i.isLt.le k)) + j :=
  finSigmaFinEquiv_apply _

end Compression.ShrinkPayload

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotDemandSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

/-- Ordered concatenation preserves the position within each field. -/
theorem orderedBits_offset {A : Type*} [Fintype A] {n : ℕ} (order : A ≃ Fin n)
    (w : A → ℕ) (a : A) (i : Fin (w a)) :
    (orderedBits order w ⟨a,i⟩ : ℕ) = fieldStart order w a + i := by
  simp [orderedBits,fieldStart,Equiv.sigmaCongr]

variable {V H Tag L : Type} {d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (number : P.BundleNumbering) (order : P.ThickNumbering) (w : Arc V H Tag L d c → ℕ)
variable (b : Site V Tag L × Fin d)

/-- Descriptor generated by one old field and one new piece of a bundle.
It depends only on the two lists of widths and their combinatorial orders. -/
def demandSlice (a : P.ThickFiber b) (m : P.MotifFiber b) : CopySlice :=
  copySlice (fieldStart (order b) (fun x ↦ w x.1.1) a) (w a.1.1)
    (fieldStart (number b) (fun y ↦ P.abWidth number w y.1) m) (P.abWidth number w m.1)

/-- The bit bijection sends a new bit to an old bit precisely when the single
copy descriptor for that pair of fields contains both local positions. -/
theorem demandBitEquiv_eq_iff_slice (hc : 2 ≤ c) (hd : 0 < d) (a : P.ThickFiber b)
    (m : P.MotifFiber b) (i : Fin (w a.1.1)) (j : Fin (P.abWidth number w m.1)) :
    P.demandBitEquiv hc hd number order w b ⟨m,j⟩ = ⟨a,i⟩ ↔
      let slice := P.demandSlice number order w b a m
      ∃ k < slice.length, (i : ℕ) = slice.sourceOffset + k ∧
        (j : ℕ) = slice.targetOffset + k := by
  let source := orderedBits (order b) (fun x ↦ w x.1.1)
  let dest := orderedBits (number b) (fun y ↦ P.abWidth number w y.1)
  have h : source (P.demandBitEquiv hc hd number order w b ⟨m,j⟩) =
      finCongr (P.sum_abWidth hc hd number w b) (dest ⟨m,j⟩) := source.apply_symm_apply _
  rw [← source.injective.eq_iff, ← Fin.val_inj, h, finCongr_apply_coe]
  simp only [source, dest, orderedBits_offset, demandSlice]
  exact eq_comm.trans (copySlice_spec _ _ _ _ i j)

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete external-bundle pass of Appendix E

The segment scan visits all old actual arc numbers in increasing order. Each bundle's
accumulator is independent. Both endpoint arrays receive the prefix in source order and
the incoming array receives the source's width, including at an empty segment. The scan
runs from zeroed bundle totals and preserves the read-only directory and old widths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Directory and old wire lengths, in the word format used by `visit`. -/
structure Input (w : ℕ) where
  /-- The old outgoing width at each source-ordered segment ordinal. -/
  width : Word w → Word w
  /-- The translated destination bundle number at each source bundle ordinal. -/
  target : Word w → Word w
  /-- The binary port displacement associated with each source bundle. -/
  shift : Word w → Word w

/-- Compute the destination segment ordinal from the immutable bundle target and port-shift
functions. -/
def Input.dest (A : Input w) (p : Fin 8 → Word w) (i : Word w) : Word w :=
  let b := bundle p i
  A.target b * p 0 + BinaryOp.bitXor.eval (BinaryOp.mod.eval i (p 0)) (A.shift b)

/-- Width accumulated in a given bundle in the first `k` visits. -/
def prefixTotal (p : Fin 8 → Word w) (A : Input w) : ℕ → Word w → ℕ
  | 0, _ => 0
  | k+1, b => prefixTotal p A k b +
      if bundle p (Fin.ofNat (2^w) k) = b then (A.width (Fin.ofNat (2^w) k)).val else 0

/-- Read the indexed word of the table whose base is the selected public operand. -/
def cell (p : Fin 8 → Word w) (m : Memory w) (t : Fin 8) (i : Word w) : Word w := m (p t + i).val

/-- The nonzero public indices name the seven arrays. All array indices are below `n`. -/
structure Regions (p : Fin 8 → Word w) (n : ℕ) : Prop where
  fits : n ≤ 2 ^ w
  apart : ∀ (t u : Fin 8), t ≠ 0 → u ≠ 0 → ∀ (i j : Word w), i.val < n → j.val < n →
    ((p t + i).val = (p u + j).val ↔ t = u ∧ i = j)

/-- Seven consecutive arrays of the same capacity satisfy the address condition. -/
theorem Regions.packed (p : Fin 8 → Word w) {base n : ℕ} (hfit : base + 7 * n ≤ 2 ^ w)
    (haddr : ∀ t : Fin 8, t ≠ 0 → (p t).val = base + (t.val - 1) * n) : Regions p n := by
  constructor
  · omega
  · intro t u ht hu i j hi hj
    have addr (c : Fin 8) (hc : c ≠ 0) (x : Word w) (hx : x.val < n) :
        (p c + x).val = base + (c.val - 1) * n + x.val := by
      have hl : (c.val - 1 + 1) * n ≤ 7 * n := Nat.mul_le_mul_right _ (by have := c.isLt; omega)
      rw [Nat.add_mul, Nat.one_mul] at hl
      rw [Fin.val_add, haddr _ hc, Nat.mod_eq_of_lt (by omega)]
    rw [addr _ ht _ hi, addr _ hu _ hj]
    constructor
    · intro he
      have ha : (t.val - 1) * n + i.val = (u.val - 1) * n + j.val := by omega
      have hi' := Nat.mul_add_mod_of_lt hi (a := t.val-1)
      have hj' := Nat.mul_add_mod_of_lt hj (a := u.val-1)
      have hij : i = j := Fin.ext (hi'.symm.trans ((congrArg (· % n) ha).trans hj'))
      subst j
      have htu := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (Nat.add_right_cancel ha)
      have tpos : t.val ≠ 0 := fun h => ht (Fin.ext h)
      have upos : u.val ≠ 0 := fun h => hu (Fin.ext h)
      exact ⟨Fin.ext (by omega), rfl⟩
    · rintro ⟨rfl,rfl⟩; rfl

/-- `dest` permutes the scanned interval and all computed bundle totals fit in a word. -/
structure Legal (p : Fin 8 → Word w) (n : ℕ) (A : Input w) : Prop where
  dst_lt : ∀ i : Word w, i.val < n → (A.dest p i).val < n
  dst_inj : ∀ i j : Word w, i.val < n → j.val < n → A.dest p i = A.dest p j → i = j
  total_lt : ∀ i : Word w, i.val < n → prefixTotal p A i.val (bundle p i) + (A.width i).val < 2^w

/-- Exactly the directory entries reached by old outgoing slot identifiers. -/
def LiveBundle (p : Fin 8 → Word w) (n : ℕ) (b : Word w) : Prop :=
  ∃ i : Word w, i.val < n ∧ bundle p i = b

/-- Physical contents at the scan cursor. Unvisited output entries may contain arbitrary
words. Every incoming entry below the cursor is keyed by the translated destination. -/
structure AtCursor (p : Fin 8 → Word w) (n : ℕ) (A : Input w) (m : Memory w) (k : ℕ) : Prop where
  old : ∀ i : Word w, i.val < n → cell p m 1 i = A.width i
  target : ∀ b : Word w, LiveBundle p n b → cell p m 2 b = A.target b
  shift : ∀ b : Word w, LiveBundle p n b → cell p m 3 b = A.shift b
  totals : ∀ b : Word w, LiveBundle p n b → cell p m 4 b = Fin.ofNat _ (prefixTotal p A k b)
  done : ∀ i : Word w, i.val < k →
    cell p m 5 i = Fin.ofNat _ (prefixTotal p A i.val (bundle p i)) ∧
    cell p m 6 (A.dest p i) = Fin.ofNat _ (prefixTotal p A i.val (bundle p i)) ∧
    cell p m 7 (A.dest p i) = A.width i

/-- The external pass writes the total and three segment columns, indexed below `n`. -/
def outsideScan (p : Fin 8 → Word w) (n addr : ℕ) : Prop :=
  ∀ t : Fin 8, 4 ≤ t.val → ∀ i : Word w, i.val < n → addr ≠ (p t + i).val

end CompressorRecords.RefreshRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshExternal
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External segment arrays on the actual dyadic refresh graph

Starting with the old widths and the translated bundle directory in memory, the native
pass constructs both ends of every external segment. Its row count is the old degree times
the position count. Its offsets agree with the concatenation used by the kernel even when
widths vary arbitrarily between lanes of the same bundle.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression Compression.Refresh Compression.DegreeRefresh RefreshRAM
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {V L : Type} [AddCommGroup L] {a n bits : ℕ}
variable (X : LiftedSlots V (2 ^ a) (BitWord a × L))
  (ord : (V × L) × Fin (2 ^ a) ≃ Fin n)
  (w : (V × Fin (2 ^ a)) × (BitWord a × L) → ℕ)
  (p : Fin 8 → BurstRAM.Word bits) (A : Input bits)

/-- The bundle identifier used in the target, shift and running-total arrays. -/
def bundleWord (fit : n * 2 ^ a ≤ 2 ^ bits) (b : (V × L) × Fin (2 ^ a)) : BurstRAM.Word bits :=
  Fin.castLE ((Nat.le_mul_of_pos_right n (Nat.two_pow_pos a)).trans fit) (ord b)

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifGrid
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Optimal supply widths at dual distances `d`. -/
noncomputable def maximizer (q d : I → ℝ) (R : ℝ) : I → ℝ :=
  fun i ↦ (R / √(distanceEnergy q d)) * (q i * d i)

end MotifGrid

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifWirePowers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.contractionClassValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width arithmetic for binary wire networks

A wire of width `w` has `2 ^ w` index values. Concatenating two indices at
both endpoints multiplies the corresponding networks under tensor product.
This realizes repetitions of a motif as ordinary powers of its restriction
class, including for loops and repeated edges.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.RestrictionClass

universe u v

variable {k : Type u} {J : Type v} {E : Type} [Field k] [Fintype J] [Fintype E]

/-- The restriction class of a graph with an integer bit width at each edge. -/
noncomputable def binaryNetworkClass (a b : E → J) (w : E → ℕ) : RestrictionClass k J :=
  ofTensor (wireNetwork a b (fun e ↦ Fin (2 ^ w e)))

def joinBasis (a b : E → J) {I U R : E → Type}
    [∀ e, Fintype (I e)] [∀ e, Fintype (U e)] [∀ e, Fintype (R e)]
    (f : ∀ e, I e × U e ≃ R e) (j : J) :
    (tensorProduct (wireNetwork (k := k) a b I) (wireNetwork a b U)).Basis j ≃
      (wireNetwork (k := k) a b R).Basis j where
  toFun x := ⟨fun e h ↦ f e (x.1.1 e h, x.2.1 e h), fun e h ↦ f e (x.1.2 e h, x.2.2 e h)⟩
  invFun x :=
    (⟨fun e h ↦ ((f e).symm (x.1 e h)).1, fun e h ↦ ((f e).symm (x.2 e h)).1⟩,
     ⟨fun e h ↦ ((f e).symm (x.1 e h)).2, fun e h ↦ ((f e).symm (x.2 e h)).2⟩)
  left_inv x := by
    rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    simp
    rfl
  right_inv x := by
    rcases x with ⟨_, _⟩
    simp
    rfl

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifBase
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed base identities for wire motifs

In Theorem 6.1, a finite supply grid beats each demand grid point at every
spectral point. The supply witness may depend on the spectral point.
Taking the direct sum of the supply grid and applying strict comparison
yields one copy bound for all powers. Distributing the powers yields actual
ordinary sums of local maps. Each summand is indexed by one copy and an
ordered list of grid points, with widths added edge by edge.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifBase

open WireTensor WireTensor.RestrictionClass

universe u v
variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nontrivial J]
variable {D S : Type} [Fintype D] [Fintype S] {W Z : Type*} [Fintype W] [Finite Z]

/-- The supply profile in the strict width comparison can vary with the spectral point. -/
def StrictAtSpectrum (k : Type u) [Field k] {J : Type v} [Fintype J]
    (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ) : Prop :=
  ∀ F : SpectralPoint k J, ∃ i : W,
    (∑ e, (z e : ℝ) * F.wireDistance (a e) (b e)) <
      ∑ e, (w i e : ℝ) * F.wireDistance (c e) (d e)

open MotifGrid

end MotifBase

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifParameters
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral equations for the fixed motif maps

For each point of the demand grid in Theorem 6.1, impose its base tensor
identity in every output coordinate. Distinct entries of the selected local
maps are separate indeterminates. The equations can thus be specialized in
any commutative ring, using the same integer tensors and the same bases.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifParameters

open WireTensor MvPolynomial

universe v w x y

namespace Data

variable {J Z : Type*} (G : Data J Z)

instance instFiniteEntry [Finite Z] [Finite J] : Finite G.Entry := by
  unfold Entry
  infer_instance

instance instFiniteOutput [Finite Z] [Finite J] : Finite G.Output := by
  unfold Output
  infer_instance

end Data

section WireBases

variable {J Z W : Type*} {D S : Type} [Fintype D] [Fintype S] [Fintype W]
variable (a b : D → J) (c d : S → J) (z : Z → D → ℕ) (w : W → S → ℕ) (K h : ℕ)

variable [Fintype J]

/-- Spectral base identities over the chosen field supply all the parameters
of a single integral equation system at once. -/
theorem exists_wire_solution {k : Type*} [Field k]
    (base : ∀ i, MotifBase.BaseIdentity k a b c d (z i) w K h) :
    ∃ κ : (wireData a b c d z w K h).Entry → k, (wireData a b c d z w K h).IsSolution κ := by
  choose L hL using base
  let κ : (wireData a b c d z w K h).Entry → k := fun ⟨i, σ, j, r, s⟩ ↦ L i σ j r s
  exact ⟨κ, (wire_solution_iff a b c d z w K h κ).2 hL⟩

end WireBases

end MotifParameters

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifConversion
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Conversion of a fixed wire motif

Theorem 6.1 of *VP and VNP differ over every field* converts the spectral
inequality (6.1) into ordinary tensor identities. All scalar parameters and
their integer equations are chosen before the input widths. A local matrix
entry is represented independently of the coefficient ring by either failure
or the list of parameter indices whose product is the entry.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifConversion

open WireTensor MotifGrid MotifBlocks MotifSelector MotifDemandPadding

universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J]
variable {D S : Type} [Fintype D] [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

theorem exists_solution : ∃ κ : (parameterData B).Entry → k, (parameterData B).IsSolution κ :=
  MotifParameters.exists_wire_solution _ _ _ _ _ _ _ _ B.baseIdentity

end MotifConversion

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshOldWidths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem digits_ofFn {n : ℕ} (x : BitWord n) : digits (List.ofFn x) = (bitWordFinEquiv n x).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, digits, List.length_ofFn, bitWordFinEquiv_val, ← ih (Fin.tail x)]
    change _ * _ + digits (List.ofFn (Fin.tail x)) = _
    rw [Nat.mul_comm, Nat.add_comm]

/-- The port is the high field of the old lane number and the residual lane its low field. -/
theorem splitBitWord_number (a g : ℕ) (x : BitWord (a+g)) :
    (bitWordFinEquiv (a+g) x).val =
      (bitWordFinEquiv a ((splitBitWord a g x).1)).val * 2 ^ g + (bitWordFinEquiv g ((splitBitWord a g x).2)).val := by
  rw [← digits_ofFn, List.ofFn_add, digits_append, List.length_ofFn, digits_ofFn, digits_ofFn]
  rfl

end Compression

namespace CompressorRecords.RefreshGather

open Compression BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Source order is `(base arc, residual lane, port)`. The old width column uses
`(base vertex, port, residual lane, slot)`. -/
def oldIndex (D R i : Word w) : Word w :=
  let b := BinaryOp.div.eval i D
  let port := BinaryOp.mod.eval i D
  let arc := BinaryOp.div.eval b R
  ((BinaryOp.div.eval arc D * D + port) * R + BinaryOp.mod.eval b R) * D + BinaryOp.mod.eval arc D

theorem oldIndex_val (D R i : Word w) {x j g : ℕ} (hj : j < D.val) (hg : g < R.val)
    (hi : i.val = (x * R.val + g) * D.val + j) :
    (oldIndex D R i).val = (((x / D.val * D.val + j) * R.val + g) * D.val + x % D.val) % 2^w := by
  have divVal (a b : Word w) : (BinaryOp.div.eval a b).val = a.val / b.val :=
    Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt a.isLt)
  have modVal (a b : Word w) : (BinaryOp.mod.eval a b).val = a.val % b.val :=
    Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt a.isLt)
  have hd : 0 < D.val := (Nat.zero_le j).trans_lt hj
  have hr : 0 < R.val := (Nat.zero_le g).trans_lt hg
  have hrow : i.val % D.val = j := hi ▸ Nat.mul_add_mod_of_lt hj
  have hb : i.val / D.val = x * R.val + g := by
    rw [hi, Nat.mul_comm _ D.val, Nat.mul_add_div hd, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hbase : (x * R.val + g) / R.val = x := by
    rw [Nat.mul_comm x, Nat.mul_add_div hr, Nat.div_eq_of_lt hg, Nat.add_zero]
  simp only [oldIndex, Fin.val_add, Fin.val_mul, divVal, modVal, hb, hbase, hrow,
    Nat.mul_add_mod_of_lt hg, Nat.mod_add_mod, Nat.mod_mul_mod ]

/-- Public fields are port count, residual-lane count, old actual-width base and new
width-array base. Persistent state is the source-ordered segment index. -/
def gather : List (Op 9 4) :=
  [.stateWord 0, .publicWord 1 0, .publicWord 2 1, .binary .div 3 0 1, .binary .mod 4 0 1,
    .binary .div 5 3 2, .binary .mod 6 3 2, .binary .mod 7 5 1, .binary .div 5 5 1,
    .binary .mul 5 5 1, .binary .add 5 5 4, .binary .mul 5 5 2, .binary .add 5 5 6,
    .binary .mul 5 5 1, .binary .add 5 5 7, .publicWord 7 2, .binary .add 7 7 5,
    .read 6 7, .publicWord 7 3, .binary .add 7 7 0, .write 7 6,
    .constant 8 1, .binary .add 0 0 8]

/-- Locate an old actual width by converting a source-ordered segment ordinal to its old
outgoing-slot index. -/
def widthAddress (p : Fin 4 → Word w) (i : Word w) := p 2 + oldIndex (p 0) (p 1) i

/-- Read the old actual width selected by a segment ordinal. -/
def readWidth (p : Fin 4 → Word w) (m : Memory w) (i : Word w) := m (widthAddress p i).val

/-- The old and new width columns occupy distinct cells. -/
def SourcesDisjoint (p : Fin 4 → Word w) (n : ℕ) : Prop :=
  ∀ (i j : Word w), i.val < n → j.val < n →
    (widthAddress p i).val ≠ (p 3 + j).val

/-- Completed rows and the exact frame after `k` gather calls. -/
structure Gathered (p : Fin 4 → Word w) (old m : Memory w) (k : ℕ) : Prop where
  rows : ∀ i : Word w, i.val < k → m (p 3 + i).val = readWidth p old i
  frame : ∀ addr : ℕ, (∀ i : Word w, i.val < k → addr ≠ (p 3 + i).val) → m addr = old addr

open PortRefresh

/-- Widths at the directly addressed old sites and outgoing slots. -/
def HasOldWidths {a g n : ℕ} (X : State a (a+g)) (base : X.Base × Fin (2^a) ≃ Fin n)
    (p : Fin 4 → Word w) (m : Memory w) : Prop :=
  ∀ (b : X.Base × Fin (2^a)) (l : BitWord (a+g)),
    let oldArc := (base b).val
    let key := (oldArc / 2^a * 2^(a+g) + (bitWordFinEquiv (a+g) l).val) * 2^a + oldArc % 2^a
    (m (p 2 + Fin.ofNat (2^w) key).val).val = X.width (b,l)

end CompressorRecords.RefreshGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkStateInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reindexing the actual input of a shrinking pass

The state network numbers an outgoing edge by a full site and a slot.
Appendix C writes the same edge in color, slot-label, tag and remaining-lane
coordinates. The following relabelling identifies both incident sites and
the entire payload of each directed edge, including parallel edges.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open NetworkKernel

namespace State

variable {a g : ℕ} (X : State a (packingLaneBits a g))

/-- The independent incoming and outgoing half-words at each state site
correspond to the packed half-words at its preimage. -/
noncomputable def packingHalfEquiv
    (p : (X.packingData.oldWireNetwork X.packingWidth).Site) :=
  X.packingInputIso.pullHalfEquiv p

end State
end Compression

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

/-- Public words are the residual and tag radices, degree, color-mask radix, last
color, layout bit, four input columns and four output columns. -/
def visit : List (Op 24 14) :=
  [.stateWord 0, .publicWord 1 0, .publicWord 2 1, .publicWord 3 2, .publicWord 4 3,
    .publicWord 5 4, .publicWord 6 5, .constant 22 1, .constant 23 2,
    .binary .mul 7 2 1, .binary .mod 8 0 7, .binary .div 9 0 7,
    .binary .mod 10 9 3, .binary .div 9 9 3, .binary .mod 11 9 4, .binary .div 12 9 4,
    .publicWord 13 6, .binary .add 13 13 12, .read 14 13,
    .publicWord 13 7, .binary .add 13 13 12, .read 15 13,
    .binary .mul 9 12 3, .binary .add 9 9 10,
    .publicWord 13 8, .binary .add 13 13 9, .read 16 13,
    .publicWord 13 9, .binary .add 13 13 9, .read 17 13,
    .binary .sub 14 5 14, .binary .shiftRight 19 11 14, .binary .mod 19 19 23,
    .binary .mul 15 15 1, .binary .bitXor 15 8 15,
    .binary .mod 17 17 7, .binary .bitXor 17 15 17, .binary .div 16 16 3,
    .binary .mul 16 16 7, .binary .add 16 16 17,
    .binary .mul 18 12 7, .binary .add 15 18 15, .binary .add 18 18 8,
    .binary .mul 20 15 3, .binary .add 20 20 10,
    .binary .sub 21 16 15, .binary .mul 21 6 21, .binary .add 21 15 21,
    .binary .sub 18 18 21, .binary .mul 18 19 18, .binary .add 21 21 18,
    .publicWord 13 10, .binary .add 13 13 0, .write 13 21,
    .publicWord 13 11, .binary .add 13 13 0, .write 13 19,
    .publicWord 13 12, .binary .add 13 13 0, .write 13 20,
    .publicWord 13 13, .binary .add 13 13 0, .write 13 16, .binary .add 0 0 22]

/-- Bitwise exclusive OR of two words, used to apply tag offsets and lane displacements. -/
def xor (x y : Word w) := BinaryOp.bitXor.eval x y

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {w : ℕ}

/-- Straight-line RAM operations for the old-port classifier, with 24 registers and 11 public
operands. -/
abbrev Ops := List (Op 24 11)

/-- Read one external cell at a public column base plus a register offset. -/
def readColumn (column : Fin 11) (offset dst : Fin 24) : Ops :=
  [.publicWord 23 column, .binary .add 23 23 offset, .read dst 23]

def writeColumn (column : Fin 11) (src : Fin 24) : Ops :=
  [.publicWord 23 column, .binary .add 23 23 0, .write 23 src]

/-- Registers 14 through 18 decode the source tag, port label, mask and
base. Registers 19 and 21 collect the thick-to-thick values, and 20 and
22 collect the selected bucket and key. -/
def classify : Ops :=
  [.binary .mul 13 8 9,
   .binary .div 14 5 2, .binary .mod 15 14 3, .binary .div 14 14 3,
   .binary .mod 16 14 1, .binary .div 14 14 1, .binary .mod 17 14 4,
   .binary .div 18 14 4,
   .binary .mul 19 10 1, .binary .add 19 19 6,
   .binary .sub 20 12 11, .binary .mul 20 8 20, .binary .add 20 11 20,
   .publicWord 23 4, .binary .add 20 23 20,
   .binary .sub 19 19 20, .binary .mul 19 13 19, .binary .add 20 20 19,
   .binary .mul 21 17 1, .binary .add 21 21 16,
   .binary .mul 22 18 3, .binary .add 22 22 15, .binary .mul 22 22 1,
   .binary .add 22 22 6, .binary .mul 22 22 4, .binary .add 22 22 17,
   .binary .mul 22 22 1, .binary .add 22 22 16,
   .binary .sub 21 21 22, .binary .mul 21 13 21, .binary .add 22 22 21]

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placement columns on the typed shrinking graph

The four output columns of the native old-position scan encode the owner, the
thickness bit, the assigned outgoing bundle and the bundle's target. The
indexed old positions include the tag, mask, slot label and residual lane.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRAM

open BurstRAM Compression PrimedStackRAM

variable {V : Type} {w a g n : ℕ}
variable (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))) (order : V ≃ Fin n)

/-- The number of old positions scanned for placement, counting every packing lane of each base
vertex. -/
abbrev PositionCount (n a g : ℕ) := n*2^(packingLaneBits a g)

end CompressorRecords.ShrinkRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The number of actual port slots, counting every base vertex, lane, and slot in the state. -/
abbrev slotCount (X : State a l) := Fintype.card X.Base * 2^l * 2^a

end IncidenceDirectory

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveOneShot
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing a single-call stage of the live program

The descriptor initializer ends by returning a word. At its stage boundary
this is a normal accepting exit that lets the linker select the next stage.
The instruction trace, bit consumption, memory probes, and required fuel
agree with the original call.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveOneShot

open BurstRAM BurstRAM.PrivateRAM

variable {p r k w : ℕ}

def closeInstruction : Instr w p r k → Instr w p r k
  | .returnState _ => .accept
  | i => i

/-- Close the returning exits of a single-call native template so the enclosing linker can
advance after its first call. -/
def oneShot (T : Template p r k) : Template p r k :=
  { T with code := fun pc => closeInstruction (T.code pc) }

end LiveOneShot

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsRowRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {r k g w : ℕ}

theorem zeros : (fun _ : Fin (r+2) ↦ (0 : Word w)) =
    Fin.append (fun _ : Fin r ↦ 0) (fun _ : Fin 2 ↦ 0) := by
  funext i; cases i using Fin.addCases <;> simp

theorem fields_length (R : Recipe r k g) : R.fields.length = g+3 := by simp [Recipe.fields]

/-- One-shot version of the row publisher that accepts after the row is stored so the linked
launcher can take control. -/
def Recipe.acceptTable (R : Recipe r k g) := LiveOneShot.oneShot R.table

end CompressorRecords.RowRecipe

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

/-- Form the unsigned remainder of the first planner expression's value modulo the second's. -/
def Expr.mod := Expr.binary .mod

/-- Pad a worker's finite operand vector at the high end of the row. -/
def Phase.ofParams {k g : ℕ} (_ : k ≤ g) (tag : ℕ) (initial stop : Expr) (params : Fin k → Expr) : Phase g :=
  ⟨tag,initial,stop,fun i ↦ if h : i.val < k then params ⟨i.val,h⟩ else .lit 0⟩

end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WireExpanders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Common expanders for spectral wire pseudometrics

In Corollary 5.2 the class of complete CAT(0) targets consists of spaces whose
finite distance configurations are realizable by wires over the given field.
Closedness upgrades exact cube exclusion to uniform exclusion throughout the
class. Theorem 5.1 then provides a single graph at each selected order. Its
Poincaré bound pulls back to every labeling by parties of every spectral point.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

open WireTensor WireGeometry Grassmann

structure WireTarget (k : Type*) [Field k] where
  carrier : Type
  metric : MetricSpace carrier
  complete : CompleteSpace carrier
  realizable : RealizableConfigurations k carrier
  comparison : HasCATZeroSegments carrier

attribute [local instance] WireTarget.metric WireTarget.complete

/-- Connected loopless regular graphs of arbitrarily large power-of-two orders
have the same power-of-two degree and Poincaré bound for all spectral wire
pseudometrics over the field. Arc multiplicities come from port reversal. -/
def HasWireExpanders (k : Type*) [Field k] : Prop :=
  ∃ (e : ℕ) (γ : ℝ), 0 < γ ∧ ∀ minimum : ℕ, ∃ o : ℕ, minimum ≤ 2 ^ o ∧
    ∃ G : RegularArcGraph (Fin (2 ^ o)) (2 ^ e), (arcSupportGraph G.multiplicity).Connected ∧
      ∀ (J : Type) [Fintype J] (F : SpectralPoint k J),
        letI := F.wirePseudoMetric
        HasPoincareBound J (normalizeArcs G.multiplicity (2 ^ e)) γ

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionBoundedBind
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of bounded compressor histories

When each branch of one compressor execution continues with a second execution,
the records of the combined execution consist of the original records of both
stages. Uniform local bounds are preserved and the selected chain lengths add.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open NetworkKernel

variable {R : Type*} [CommSemiring R] {a b g n b' n' : ℕ} {X : State a g}

namespace StateExecution

omit [CommSemiring R] in
theorem length_cast {N Y Z : Network} (h : N = Y) (chain : TermChain R Y Z) :
    (h.symm ▸ chain : TermChain R N Z).length = chain.length := by cases h; rfl

end StateExecution
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StatePassHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Field records for the actual slots of a compression pass

At each output site, keep the local motif records, both half-fields of every
placed old vertex in every slot, and the new site's incoming and outgoing fields.
Outgoing fields in these records cover the entire output width profile.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open NetworkKernel
open scoped Classical

variable {a b g n : ℕ}

/-- An outgoing slot reads its own arc and an incoming slot recovers its
source by the inverse of the actual slot permutation. -/
def State.halfWidth (X : State a g) (v : X.network.Site) (direction : Bool) (j : Fin (2 ^ a)) : ℕ :=
  let e := ((v.1, j), v.2)
  X.width (if direction then X.slots.actualTarget.symm e else e)

theorem State.halfWidth_le_max (X : State a g) (v : X.network.Site) (dir : Bool) (j : Fin (2 ^ a)) :
    X.halfWidth v dir j ≤ X.maxWireWidth := X.width_le_maxWireWidth _

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionTemplates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The fixed equations for one compressor block

The shrinking identities all use the same six-party template, independently
of the base degree. The degree refresh uses one template on the chosen
port graph. Tagging their parameter and equation indices gives a single
finite system over the integers, fixed before the input network or the
number of iterations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.BlockSchedule

open MotifBlocks MotifGrid MotifConversion

variable {k : Type*} [Field k] (S : BlockSchedule k)

namespace Templates

variable {S} (P : S.Templates)

instance instFiniteEntry : Finite P.Entry := by unfold Entry; infer_instance
instance instFiniteEquationIndex : Finite P.EquationIndex := by unfold EquationIndex; infer_instance

theorem exists_solution : ∃ f : P.Entry → k, P.IsSolution f := by
  obtain ⟨f, hf⟩ := MotifConversion.exists_solution P.shrink
  obtain ⟨g, hg⟩ := MotifConversion.exists_solution P.refresh
  exact ⟨Sum.elim f g, (P.solution_iff _).2 ⟨hf, hg⟩⟩

end Templates
end Compression.BlockSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkFieldBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem splitWidth_le_width (b q : ℕ) (i : Fin q) :
    splitWidth b q i ≤ b := by
  have h := Finset.single_le_sum (f := splitWidth b q) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)
  simpa only [sum_splitWidth b q (Nat.zero_lt_of_lt i.isLt)] using h

end PackingData

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Distinct occurrences of the six local matrix entries assigned to a site. -/
abbrev ResidentMap := {z : P.Motif × Fin 6 // P.shrinkPartySite l z.1 z.2 = s}

/-- A matrix argument at party `j` reads the half-word of each incident
demand and supply edge. -/
def readsArgument (j : Fin 6) : Bool ⊕ Bool × Fin 4 → Prop
  | .inl e => demandSource e = j ∨ demandTarget e = j
  | .inr e => supply.src e = j ∨ supply.dst e = j

instance instDecidableReadsArgument (j : Fin 6) (e : Bool ⊕ Bool × Fin 4) : Decidable (readsArgument j e) := by
  cases e <;> unfold readsArgument <;> infer_instance

/-- Map argument occurrences retain both their resident map and edge label. -/
abbrev ResidentArgument := {z : P.ResidentMap l s × (Bool ⊕ Bool × Fin 4) //
  readsArgument z.1.1.2 z.2}

/-- The locally summed fields and local matrix arguments at each new site.
The bounds assigned to each map are the lengths of the conversion entry
descriptions, before parameter specialization. -/
noncomputable def shrinkSiteRecords : SiteRecords where
  Field := {e : P.Motif × Fin 4 // P.shrinkInternalOwner l e = s} ⊕ P.ResidentArgument l s
  fieldFintype := inferInstance
  width
    | .inl e => P.shrinkSupplyWidths number w B e.1.1 (sel e.1.1) (!l,e.1.2)
    | .inr z => match z.1.2 with
      | .inl e => P.shrinkDemandWidths number w z.1.1.1.1 e
      | .inr e => P.shrinkSupplyWidths number w B z.1.1.1.1 (sel z.1.1.1.1) e
  Map := P.ResidentMap l s
  mapFintype := inferInstance
  degree z := repetitions B (P.shrinkDemandWidths number w z.1.1)

omit [AddCommGroup H] [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
  [DecidableEq V] [DecidableEq Tag] [DecidableEq L] in
/-- Reassembling the old lane fields and promoting the tag into the new
base both preserve the exact immediate-preimage count. -/
theorem card_reindexed_shrinkPlace [Finite V] [Finite H] [Finite Tag] [Finite L]
    {U : Type}
    (inputSites : Position V H Tag L c ≃ U) (hc : 0 < c) :
    Nat.card {u : U // s = P.shrinkPlace l (inputSites.symm u)} = 2 ^ c * d := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite H
  let := Fintype.ofFinite Tag
  let := Fintype.ofFinite L
  let e := inputSites.symm.subtypeEquiv
    (p := fun u ↦ s = P.shrinkPlace l (inputSites.symm u))
    (q := fun x ↦ P.placement l x = packedSiteEquiv.symm s)
    (fun u ↦ by rw [Equiv.eq_symm_apply]; exact eq_comm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  exact P.card_placement hc l _

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleLists
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The filtered physical identifiers are exactly those earlier than the cursor
which map to the row's owner. -/
theorem mem_preimagePrefix_iff (place : Word w → Word w) (owner i : Word w)
    (k : ℕ) (hk : k ≤ 2 ^ w) :
    i ∈ preimagePrefix place owner k ↔ i.val < k ∧ place i = owner := by
  simp only [preimagePrefix, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt (hj.trans_le hk)] using hj
  · intro hi
    exact ⟨i.val, hi, Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩

/-- In a representable range, filtering the consecutive word identifiers keeps
their strict numeric order. -/
theorem preimagePrefix_pairwise (place : Word w → Word w) (owner : Word w)
    (k : ℕ) (hk : k ≤ 2 ^ w) :
    (preimagePrefix place owner k).Pairwise (· < ·) := by
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  refine List.pairwise_lt_range.imp_of_mem ?_
  intro a b ha hb hab
  change a % (2 ^ w) < b % (2 ^ w)
  simpa only [Nat.mod_eq_of_lt ((List.mem_range.mp ha).trans_le hk),
    Nat.mod_eq_of_lt ((List.mem_range.mp hb).trans_le hk)] using hab

end CompressorRecords.BundleLists

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedCounterGuessWord
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {p r k w : ℕ}

variable {M : Machine w p r k}
  {c c' c'' : Config w p r}

/-- Eight fixed instruction slots. Register zero is the result, register one
is the binary weight, and register two is zero. -/
def instruction (w : ℕ) (pc : Fin 8 → Fin p) (reg : Fin 3 ↪ Fin r) (done : Fin p) :
    Fin 8 → Instr w p r k :=
  ![.constant (reg 2) 0 (pc 1), .constant (reg 0) 0 (pc 2), .constant (reg 1) 1 (pc 3),
    .jumpLt (reg 2) (reg 1) (pc 4) done, .choose (pc 5) (pc 6),
    .binary .add (reg 0) (reg 0) (reg 1) (pc 7), .binary .add (reg 0) (reg 0) (reg 2) (pc 7),
    .binary .add (reg 1) (reg 1) (reg 1) (pc 3)]

/-- The host machine implements the eight word-guess instructions at the specified labels and
registers with the specified continuation. -/
def Contains (M : Machine w p r k) (pc : Fin 8 → Fin p) (reg : Fin 3 ↪ Fin r) (done : Fin p) : Prop :=
  ∀ i, M.code (pc i) = instruction w pc reg done i

end PrimedCounter.GuessWord

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {d initial phases w : ℕ}

def fullSlot {p r : ℕ} (T : Template p r 5) : Slot := ⟨⟨p,r,5,T⟩,id⟩

end CompressorRecords.Schedule.Online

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

/-- Runtime cursor parameters are produced before the first calendar visit.
They occupy eight persistent scalar cells in the initial level. This bank
survives subsequent launches that overwrite the active frame. -/
def cursor (frame : Expr) : Visit :=
  let src (i : ℕ) := Expr.load (frame.add (.lit i))
  let count := (((src 3).mul (src 4)).mul (src 5)).mul (src 2)
  let col (c : Fin 6) := (src 7).add ((Expr.lit c.val).mul count)
  ⟨Schedule.cursorPass,.lit 0,count,Fin.append (fun j : Fin 5 ↦ src (j.val+2)) col⟩

end CompressorRecords.BlockPlanner

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initial and per-substep header visits

The initial cursor frame occupies scalar offsets six through thirteen.
Every level starts with a scalar visit and an array-head visit. At block
boundaries the next level is published with terminal metadata. Starting
another block relabels the same header in place, so a last block can end
with no residual lanes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockHeaderPlan

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe BlockPlanner DescriptorSpace
open scoped Fin.CommRing

/-- Address expression for the persistent cursor frame, beginning six words into the first
level header. -/
def persistentFrame := firstHeader.add (.lit 6)

end CompressorRecords.BlockHeaderPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceTransport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transporting native source runs across scheduler writes

The online calendar changes its control cells between calls. If the
original reports read only data cells, the same worker produces exactly
the same reports in any memory agreeing on those cells. Every prefix of
the run preserves the data agreement. A separate write condition preserves
the scheduler's control cells throughout the source scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceTransport

open BurstRAM
variable {w : ℕ}

/-- The two memories return the same word at every address satisfying the data predicate. -/
def Agree (data : ℕ → Prop) (m m' : Memory w) : Prop := ∀ i, data i → m i = m' i

end CompressorRecords.SourceTransport

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlowFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Event support of the private compressor computations

An accepting flow with an empty choice tape fixes its entire event list.
A flow containing only register operations and control transfers accesses
no external cells, including when its finite execution takes loop branches.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.FlowFootprint

open BurstRAM PrimedInputRAM PrimedStackRAM SourceTransport

variable {w r k : ℕ}

/-- Test whether an instruction avoids external memory reads and writes. -/
def privateOp : Op r k → Bool
  | .read .. | .write .. => false
  | _ => true

end CompressorRecords.FlowFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open Compression Compression.SurvivingSlots Compression.PackingData BurstRAM

variable {V H Tag L : Type*} {d c N J nL : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)
variable (subdiv : Fin 4 → ℕ)

/-- Forget the absolute lane but retain the entire original CD arc, type and subdivision. -/
def baseId (i : Id P.Motif subdiv) : Id P.BaseMotif subdiv :=
  ⟨i.1, P.baseMotif i.2.1, i.2.2⟩

open BurstRAM.PrivateRAM PrimedStackRAM

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotFrames
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The persistent cursor and memory frame of the preimage pass

Every successful call checks the owner and the current row length before its two
writes. Thus a scan in one descriptor level preserves other levels' tables, even
when the initial contents of the latter are arbitrary. The persistent cursor
advances once per call, including in a partial scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- The two writable intervals of the preimage pass are the count column and the
rectangular row data. Space between these intervals is also preserved. -/
def OutsidePreimageWrites (pub : Fin 6 → Word w) (addr : ℕ) : Prop :=
  (addr < (pub 3).val ∨ (pub 3).val + (pub 2).val ≤ addr) ∧
  (addr < (pub 5).val ∨ (pub 5).val + (pub 2).val * (pub 4).val ≤ addr)

end CompressorRecords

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

/-- Both address intervals fit in a word and are disjoint. Either order is allowed. -/
structure Regions (pub : Fin 2 → Word w) (n capacity : ℕ) : Prop where
  fieldsFit : (pub 0).val + n ≤ 2 ^ w
  inverseFit : (pub 1).val + capacity ≤ 2 ^ w
  disjoint : (pub 0).val + n ≤ (pub 1).val ∨ (pub 1).val + capacity ≤ (pub 0).val

/-- At cursor `k` precisely the fields of incidences below `k` have been written. -/
structure Prefix (base : ℕ) (field : Fin n ↪ Fin capacity)
    (initial mem : Memory w) (k : ℕ) : Prop where
  inverse : ∀ i : Fin n, i.val < k → mem (base + (field i).val) = Fin.ofNat _ i.val
  frame : ∀ addr, (∀ i : Fin n, i.val < k → addr ≠ base + (field i).val) → mem addr = initial addr

end CompressorRecords.SlotScatter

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

abbrev divWord := @BinaryOp.eval w .div
abbrev modWord := @BinaryOp.eval w .mod

/-- The original arc keeps its lane as its least significant digit, even though
the subdivision digit lies between the old base arc and lane in the candidate ID. -/
def digits (p : Fin 8 → Word w) (i : Word w) : Digits (Word w) :=
  let arc := divWord i 2
  let key := divWord arc (p 0)
  let typeAndBase := divWord key (p 1)
  ⟨modWord i 2, divWord typeAndBase (p 2), modWord key (p 1),
    modWord typeAndBase (p 2) * p 0 + modWord arc (p 0)⟩

/-- Address of the role selector for the candidate's edge type and endpoint side. -/
def roleAddress (p : Fin 8 → Word w) (f : Digits (Word w)) := p 4 + (2 * f.edgeType + f.side)

/-- Start of the candidate's four-word old arc record, containing the role sites and CD flag. -/
def oldAddress (p : Fin 8 → Word w) (f : Digits (Word w)) := p 3 + ((2+2) * f.oldArc)

/-- Address of the subdivision count for the candidate's role edge type. -/
def subdivAddress (p : Fin 8 → Word w) (f : Digits (Word w)) := p 5 + f.edgeType

def below (j n : Word w) : Word w :=
  let q := divWord n (j+1)
  divWord q q

def select (b x y : Word w) : Word w := x + b * (y-x)

/-- Word written for a genuine candidate, including candidates that decode to holes. -/
def genuineOwner (p : Fin 8 → Word w) (m : Memory w) (i : Word w) : Word w :=
  let f := digits p i
  let a := oldAddress p f
  let site := m (a + m (roleAddress p f).val).val
  let cd := m (a+3).val
  let n := m (subdivAddress p f).val
  select (cd * below f.subdivision n) (p 6+i) (2*site+f.side)

/-- Recover the padding arc's source site from its field cursor by removing the side and
dummy-slot digits. -/
def dummySource (p : Fin 3 → Word w) (i : Word w) := divWord (divWord i 2) (p 0)

/-- Encode the source site and outgoing side for a dummy source field or the cyclic successor
and incoming side for its target field. -/
def dummyOwner (p : Fin 3 → Word w) (m : Memory w) (i : Word w) :=
  let s := dummySource p i
  let side := modWord i 2
  2 * select side s (m (p 1+s).val) + side

/-- Input words and lookup addresses used by one genuine field. The old record
has three packed sites and a CD indicator. The role lookup always chooses one
of the three site fields, even on a candidate that ultimately becomes a hole. -/
structure GenuineInput (p : Fin 8 → Word w) (m : Memory w) (i : Word w) : Prop where
  twoFits : 2 < 2^w
  subdivPositive : 0 < (p 1).val
  oldFits : let f := natDigits (p 0).val (p 1).val (p 2).val i.val
            (p 3).val + 4*f.oldArc + 3 < 2^w
  roleFits : let f := natDigits (p 0).val (p 1).val (p 2).val i.val
             (p 4).val + (2*f.edgeType + f.side) < 2^w
  subdivFits : let f := natDigits (p 0).val (p 1).val (p 2).val i.val
               (p 5).val + f.edgeType < 2^w
  roleValid : let f := natDigits (p 0).val (p 1).val (p 2).val i.val
              (m ((p 4).val + (2*f.edgeType + f.side))).val < 3
  cdBit : let f := natDigits (p 0).val (p 1).val (p 2).val i.val
          (m ((p 3).val + 4*f.oldArc + 3)).val ≤ 1

/-- Numeric owner prior to conversion to a RAM word. The hole owner is unique
to the absolute field and starts just beyond the real endpoint owners. -/
def natGenuineOwner (p : Fin 8 → Word w) (m : Memory w) (i : ℕ) : ℕ :=
  let f := natDigits (p 0).val (p 1).val (p 2).val i
  let base := (p 3).val + 4*f.oldArc
  let role := (m ((p 4).val + (2*f.edgeType + f.side))).val
  if (m (base+3)).val = 1 ∧ f.subdivision < (m ((p 5).val+f.edgeType)).val
  then 2*(m (base+role)).val + f.side
  else (p 6).val+i

/-- The dummy source is recovered by stripping the side and padding-copy
digits. The incoming field reads the next site in the cyclic tag order. -/
def natDummyOwner (p : Fin 3 → Word w) (m : Memory w) (i : ℕ) : ℕ :=
  let s := i / 2 / (p 0).val
  let side := i % 2
  2 * (if side = 0 then s else (m ((p 1).val+s)).val) + side

end CompressorRecords.SlotOwners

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
open scoped Fin.CommRing

variable {w : ℕ}

/-- Straight-line instruction lists for the demand worker, which uses 24 registers and 11
public operands. -/
abbrev Ops := List (Op 24 11)

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing the genuine old-arc inputs of the slot compiler

Starting with the previous level's incidence and the selected layout's placement
columns, scan every directed old port once. The output occupies four consecutive
words per absolute old-arc ID. The CD flag and selected role cells then have exactly
the types and indexing read by the genuine-slot worker.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandRAM

open Compression Compression.SurvivingSlots BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w a g : ℕ} (X : State a (packingLaneBits a g))

/-- Number of directed old slots visited in site-major order, counting every base vertex,
packing lane and outgoing port. -/
abbrev oldCount := Fintype.card X.Base * 2^(packingLaneBits a g) * 2^a

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordScores
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing the common layout from two word counters

In the second descriptor scan of Appendix E, each term contributes its squared supply
widths to two totals. Clearing the fixed denominators yields nonnegative integers, and
the common positive arc mass cancels. One native word block accumulates an edge's
contribution with two probes. One comparison of the two counters picks the same layout
as the real energy comparison of §7.2, including the tie case.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression.ShrinkEnergy

variable {M T : Type*} [Fintype M] [Fintype T]

/-- Integral score accumulated for the selected payloads in one layout. -/
def layoutScore (q : T → ℚ) (width : M → Bool → T → ℕ) (l : Bool) : ℕ :=
  ∑ m, MotifAdmission.energy q (width m l)

/-- The finite program chooses `true` only on strict improvement. -/
def selectLayout (q : T → ℚ) (width : M → Bool → T → ℕ) : Bool :=
  decide (layoutScore q width true < layoutScore q width false)

/-- A word counter gives the exact natural score while the final sum fits in one word. -/
theorem scoreWord_exact {w : ℕ} (old weight width : Word w)
    (hfit : old.val + weight.val * width.val ^ 2 < 2 ^ w) :
    (old + weight * (width * width)).val = old.val + weight.val * width.val ^ 2 := by
  simp only [Fin.val_add, Fin.val_mul, Nat.mul_mod_mod, Nat.add_mod_mod, pow_two]
  exact Nat.mod_eq_of_lt (by simpa [pow_two] using hfit)

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorChoiceRoot
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native computation of the number of motif copies

Binary search on the integer interval from zero to the demand energy computes
the least integer whose square, multiplied by the fixed denominator, reaches
that energy. The search runs the same native instruction table for all inputs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RepetitionRAM

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w k : ℕ}

def update (rs : Regs w 8) (i : Fin 8) (v : Word w) := Function.update rs i v

end CompressorRecords.RepetitionRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorChoiceGrid
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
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

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM MotifAdmission
open scoped Fin.CommRing

variable {D : Type*} {d t w : ℕ}

/-- Word-fit conditions on the final products, allowing modular intermediate
products because the register arithmetic is a ring. -/
def OperandsFit [Fintype D] (order : Fin d ≃ D) (p : D → ℚ) (rows : Fin t → D → ℚ)
    (b : D → ℕ) (w : ℕ) : Prop :=
  ∀ j i, b (order i)^2 * ((rows j (order i)).den^2 * denominator p) < 2^w ∧
    energy p b * (rows j (order i)).num.natAbs^2 < 2^w

/-- This grid-dependent coefficient bounds all comparison operands after
multiplication by the squared input-width scale. -/
def operandConstant [Fintype D] (order : Fin d ≃ D) (p : D → ℚ) (rows : Fin t → D → ℚ) : ℕ :=
  ∑ j, ∑ i, ((rows j (order i)).den^2 * denominator p +
    (∑ e, weight p e) * (rows j (order i)).num.natAbs^2)

def coversRow [Fintype D] (p : D → ℚ) (b : D → ℕ) (r : D → ℚ) : Bool :=
  decide (∀ e, coversCoordinate p b e (r e) = true)

theorem all_coversRow [Fintype D] (order : Fin d ≃ D) (p : D → ℚ) (b : D → ℕ)
    (r : D → ℚ) :
    (List.finRange d).all (fun i => coversCoordinate p b (order i) (r (order i))) = coversRow p b r := by
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true,coversRow, Equiv.forall_congr_left order]

/-- Row number returned by the grid instruction table. -/
def firstRow [Fintype D] (p : D → ℚ) (b : D → ℕ) (rows : Fin t → D → ℚ) : ℕ :=
  (List.ofFn rows).findIdx (coversRow p b)

theorem firstRow_getElem? [Fintype D] (p : D → ℚ) (b : D → ℕ) (rows : Fin t → D → ℚ) :
    (List.ofFn rows)[firstRow p b rows]? = selectGrid p b (List.ofFn rows) := by
  change (List.ofFn rows)[(List.ofFn rows).findIdx (coversRow p b)]? = (List.ofFn rows).find? (coversRow p b)
  generalize List.ofFn rows = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : coversRow p b a = true <;> simp [List.findIdx_cons,ha,ih]

end CompressorRecords.GridRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedCounterRename
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Register and public-word placement for the pair counter

The input passes and the preorder parser use their own local operand numbers.
Relabeling the operands embeds each finite block into the common auxiliary
machine. A native write to a register still has exactly the specified effect
on the embedded register file.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM

variable {r k R K w : ℕ}

theorem restrict_update (rs : Regs w R) (reg : Fin r ↪ Fin R) (dst : Fin r) (v : Word w) :
    (Function.update rs (reg dst) v) ∘ reg = Function.update (rs ∘ reg) dst v := by
  funext i
  by_cases hi : i = dst <;> simp [hi, Function.comp_apply]

end PrimedCounter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorChoiceGridStage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing rounded-grid selection and outer term choice on demand records

The demand scanner and the fixed grid tests share a register file in one
compiled call. The call returns the first covering grid row. The term reader
computes its repetition count from the same demand records and chooses the
outer supply vector. The code uses the ordered grid fixed by Theorem 6.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandGridRAM

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM PrimedCounter

variable {w r l k : ℕ}


variable {D : Type*} [Fintype D] {d t : ℕ}


open MotifGrid MotifBlocks MotifConversion MotifSelector

variable {k₀ : Type*}
  [_root_.Field k₀]
  {J D₀ S : Type}
  [Fintype J]
  [Fintype D₀]
  [Fintype S]
variable {a b₀ : D₀ → J} {P : Supply J S} {p : D₀ → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k₀ a b₀ P (realWidths p) (realWidths q) H H')

/-- Rows are ordered exactly as in the fixed rounded demand grid. -/
noncomputable def fixedRows : Fin B.grid.demands.toList.length → D₀ → ℚ := B.grid.demands.toList.get

theorem fixedRows_list : List.ofFn (fixedRows B) = B.grid.demands.toList := List.ofFn_get _

end CompressorRecords.DemandGridRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPayloadCall
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A native descriptor call from a stored repetition count

The persistent word gives the first payload address. Its predecessor holds
the repetition word computed for this motif. The call reads that word, sets
the bounds, admits the outer vector, and writes all of its supply coordinates.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PayloadWrite

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM
open MotifChoiceRAM
open scoped Fin.CommRing

variable {w n : ℕ}

open MotifGrid MotifBlocks MotifConversion MotifSelector

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

abbrev factor := B.scale * B.radius.num.natAbs
abbrev denominator (_B : FixedBlock k a b P (realWidths p) (realWidths q) H H') :=
  MotifAdmission.denominator q

end CompressorRecords.PayloadWrite

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermRecordScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordered native term-record scans for a compressor pass

Each motif has a contiguous input demand row and a disjoint output descriptor.
The scan threads the post-call memory into the next motif. Every legal outer
choice is therefore counted once and all emitted rows are still available to
the later score and slice scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermRecordScan

open BurstRAM MotifGrid MotifBlocks MotifConversion MotifSelector

variable {m d n w : ℕ}

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable (order : Fin d ≃ D)
  (supply : Fin n ≃ S)

/-- Instruction cap for computing the repetition count from `d` demand widths bounded by `M`. -/
def prepFuel (d M : ℕ) := 6*d+7*((∑ i, MotifAdmission.weight p i).size+2*Nat.clog 2 (M+1))+10

/-- Probe bound for constructing one term record, including grid search, repetition
preparation, and payload stores. -/
noncomputable def probesPerRow (d n : ℕ) := d+B.grid.demands.toList.length*d+d+n+3


/-- Supply-index assignments for all motifs in the pass, with independently
admitted sets defined by each actual demand row. -/
noncomputable abbrev Choices (demand : Fin m → D → ℕ) := ∀ i, ↥(outerIndices B (demand i))

end CompressorRecords.TermRecordScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Enumerate each base arc's bundles in increasing order of the remaining lane. -/
def bundleOrder (g : ℕ) (base : V × Fin (2^a) ≃ Fin n) :
    (V × BitWord g) × Fin (2^a) ≃ Fin (n * 2^g) :=
  let perm : (V × BitWord g) × Fin (2^a) ≃ (V × Fin (2^a)) × BitWord g :=
    ⟨fun ((x,l),j) => ((x,j),l), fun ((x,j),l) => ((x,l),j), fun _ => rfl, fun _ => rfl⟩
  perm.trans ((base.prodCongr (bitWordFinEquiv g)).trans finProdFinEquiv)

namespace BundleDirectory

variable (X : LiftedSlots V (2^a) (BitWord a × BitWord g)) (base : V × Fin (2^a) ≃ Fin n)
  (p : Fin 8 → Word bits)

/-- Parameter zero is the lane count. Tables one and five are the old base target and
displacement. Tables two, three and four are the output columns shared with the segment scan. -/
def visit : List (Op 9 8) :=
  [.stateWord 0, .publicWord 1 0, .binary .div 2 0 1, .binary .mod 3 0 1,
   .publicWord 4 1, .binary .add 4 4 2, .read 5 4,
   .publicWord 4 5, .binary .add 4 4 2, .read 6 4,
   .binary .div 7 6 1, .binary .mod 6 6 1, .binary .bitXor 3 3 6,
   .binary .mul 5 5 1, .binary .add 5 5 3,
   .publicWord 4 2, .binary .add 4 4 0, .write 4 5,
   .publicWord 4 3, .binary .add 4 4 0, .write 4 7,
   .constant 6 0, .publicWord 4 4, .binary .add 4 4 0, .write 4 6,
   .constant 8 1, .binary .add 0 0 8]

/-- Read a word at the indexed offset from a refresh column's public base address. -/
abbrev cell := @RefreshRAM.cell

/-- Decode a bundle ordinal to its old base arc by dividing out the residual lanes. -/
def sourceArc (i : Word bits) := BinaryOp.div.eval i (p 0)

/-- Read the old base arc's packed binary displacement from the shift column. -/
def shiftWord (m : Memory bits) (i : Word bits) := cell p m 5 (sourceArc p i)

/-- Extract the high-order port shift from the packed displacement by dividing by the residual
lane count. -/
def portShift (m : Memory bits) (i : Word bits) := BinaryOp.div.eval (shiftWord p m i) (p 0)

/-- Encode the destination bundle from the old base mate and the residual lane translated by
XOR. -/
def targetWord (m : Memory bits) (i : Word bits) :=
  cell p m 1 (sourceArc p i) * p 0 + BinaryOp.bitXor.eval (BinaryOp.mod.eval i (p 0))
    (BinaryOp.mod.eval (shiftWord p m i) (p 0))

/-- The base displacement is stored as a port in the high bits and a residual-lane shift
in the low bits. These columns are shared by all the lanes of a base arc. -/
structure BaseTables (m : Memory bits) : Prop where
  lanes : (p 0).val = 2^g
  target : ∀ e, (cell p m 1 (Fin.ofNat _ (base e).val)).val = (base (X.base.target e)).val
  displacement : ∀ e, (cell p m 5 (Fin.ofNat _ (base e).val)).val =
    (bitWordFinEquiv a (X.displacement e).1).val * 2^g + (bitWordFinEquiv g (X.displacement e).2).val

/-- The two base columns have one entry per old base arc. Each output column has
one entry per bundle. Only overlaps involving a write need to be ruled out. -/
structure Layout (p : Fin 8 → Word bits) (n lanes : ℕ) : Prop where
  fits : n * lanes ≤ 2^bits
  apart : ∀ (t u : Fin 8) (x i : Word bits), 1 ≤ t.val → t.val ≤ 5 → 2 ≤ u.val → u.val ≤ 4 →
    x.val < (if t = 1 ∨ t = 5 then n else n * lanes) → i.val < n * lanes →
    ((p t + x).val = (p u + i).val ↔ t = u ∧ x = i)

/-- Addresses outside the output columns through a given cursor. -/
def Outside (k addr : ℕ) : Prop :=
  ∀ i : Word bits, i.val < k →
    addr ≠ (p 2 + i).val ∧ addr ≠ (p 3 + i).val ∧ addr ≠ (p 4 + i).val

/-- The constructed rows through the cursor, together with the surviving base tables. -/
structure Prefix (m : Memory bits) (k : ℕ) : Prop where
  inputs : BaseTables X base p m
  rows : ∀ b, (bundleOrder g base b).val < k →
    let i : Word bits := Fin.ofNat _ (bundleOrder g base b).val
    (cell p m 2 i).val = (bundleOrder g base (bundleTarget X b)).val ∧
      (cell p m 3 i).val = (bitWordFinEquiv a (X.displacement (b.1.1,b.2)).1).val ∧ cell p m 4 i = 0

end BundleDirectory
end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshNewSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Load the base vertex (register 4), port (5), and lane (6) from the site cursor. -/
def decode : List (Op 12 13) :=
  [.stateWord 0, .publicWord 7 3, .binary .div 4 0 7, .binary .mod 6 0 7,
    .publicWord 8 0, .binary .mod 5 4 8, .binary .div 4 4 8, .binary .mul 4 4 8]

/-- Register 5 now carries the target port. Restore the target site (register 2)
while preserving the lane. -/
def restore : List (Op 12 13) :=
  [.binary .add 2 4 5, .binary .mul 2 2 7, .binary .add 2 2 6]

section Pass

variable {N : ℕ}
  (kind : Kind)
  (ref : Memory bits)

/-- Choose the native table for each slot class. -/
def kindOf {dH d₀ : ℕ} : RefreshSlot dH d₀ → Kind
  | .inl _ => .external
  | .inr (.inl _) => .expander
  | .inr (.inr _) => .padding

end Pass


end CompressorRecords.PortRefresh.NewSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAllSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def localCopy {dH d₀ : ℕ} : RefreshSlot dH d₀ → ℕ
  | .inl _ => 0
  | .inr (.inl k) => k.val
  | .inr (.inr k) => k.val

section Dyadic

open SpectralGeometry MotifConversion

variable {a g a₀ dH : ℕ}
  {K : Type*}
  [_root_.Field K]
  {c₁ c₂ : ℝ}
  (X : State a (a+g))
  (E : RegularArcGraph (Fin (2^a)) dH)
  (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock K (expanderSupply E hdH conn) (2^a₀) c₁ c₂)
  (hD : 1 < 2^a)
  (hd : dH+1 ≤ 2^a₀)
  (ref : Memory bits)

local notation "Nₛ" => Fintype.card X.Base * 2^a * 2^g
local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)

/-- Word-size bounds for port count, residual lane count, refreshed degree, and all packed
actual slot identifiers. -/
structure Fits (bits : ℕ) : Prop where
  ports : 2^a < 2^bits
  lanes : 2^g < 2^bits
  degree : 2^a₀ < 2^bits
  ids : Nₛ * 2^a₀ ≤ 2^bits

/-- Recover the source arc from its two scan counters. -/
def source (k : Fin (2^a₀)) (i : Fin Nₛ) : ActualArc X.Base (BitWord g) (2^a) (2^a₀) :=
  (promotedSites ((O).symm i),k)

end Dyadic

end CompressorRecords.PortRefresh.AllSlots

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

/-- The seven public words are the new field count, the old field count, the output
frame base, and the count and reference bases for the old and new fields in order. -/
def adjFrameLength (pub : Fin 7 → Word w) (k : Word w) : Word w := pub 2 + 3 * k + 2

/-- Address of the number of retained slice frames for source field `i`. -/
def adjOldCount (pub : Fin 7 → Word w) (i : Word w) : Word w := pub 3 + i

/-- First reference cell in the adjacency row for source field `i`. -/
def adjOldRow (pub : Fin 7 → Word w) (i : Word w) : Word w := pub 4 + i * pub 0

/-- Address of the number of retained slice frames for target field `j`. -/
def adjNewCount (pub : Fin 7 → Word w) (j : Word w) : Word w := pub 5 + j

/-- First reference cell in the adjacency row for target field `j`. -/
def adjNewRow (pub : Fin 7 → Word w) (j : Word w) : Word w := pub 6 + j * pub 1

/-- One fresh call reads the frame length, handles both nonempty adjacency writes
and returns the next candidate number. Register eight is zero at call entry. -/
def adjTemplate : Template 36 9 7 where
  literalWidth := 2
  entry := 0
  code pc := match pc.val with
    | 0 => .stateWord 0 1
    | 1 => .constant 1 1 2
    | 2 => .constant 2 3 3
    | 3 => .binary .mul 2 2 0 4
    | 4 => .publicWord 3 2 5
    | 5 => .binary .add 3 3 2 6
    | 6 => .constant 2 2 7
    | 7 => .binary .add 3 3 2 8
    | 8 => .readExternal 4 3 9
    | 9 => .jumpEq 4 8 34 10
    | 10 => .publicWord 2 0 11
    | 11 => .binary .div 3 0 2 12
    | 12 => .binary .mod 4 0 2 13
    | 13 => .publicWord 5 3 14
    | 14 => .binary .add 5 5 3 15
    | 15 => .readExternal 6 5 16
    | 16 => .binary .mul 3 3 2 17
    | 17 => .publicWord 7 4 18
    | 18 => .binary .add 7 7 3 19
    | 19 => .binary .add 7 7 6 20
    | 20 => .writeExternal 7 0 21
    | 21 => .binary .add 6 6 1 22
    | 22 => .writeExternal 5 6 23
    | 23 => .publicWord 2 1 24
    | 24 => .publicWord 5 5 25
    | 25 => .binary .add 5 5 4 26
    | 26 => .readExternal 6 5 27
    | 27 => .binary .mul 4 4 2 28
    | 28 => .publicWord 7 6 29
    | 29 => .binary .add 7 7 4 30
    | 30 => .binary .add 7 7 6 31
    | 31 => .writeExternal 7 0 32
    | 32 => .binary .add 6 6 1 33
    | 33 => .writeExternal 5 6 34
    | 34 => .binary .add 0 0 1 35
    | _ => .returnState 0

open Fin.NatCast

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceAdjacencyRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Endpoint rows of the copy-slice scan

A bounded row records all nonempty frame identifiers at an endpoint in scan order.
For a rectangular table the opposite coordinate injects the retained frames of
one row into its slot range.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM

open BurstRAM

variable {w : ℕ}

/-- Nonempty frames incident to endpoint `v` among the first `k` frames. -/
def adjPrefix (w : ℕ) (length owner : ℕ → ℕ) (v k : ℕ) : List (Word w) :=
  ((List.range k).filter fun t => length t ≠ 0 ∧ owner t = v).map (Fin.ofNat (2^w))

theorem adjPrefix_le {length owner : ℕ → ℕ} {v k cap : ℕ} (slot : ℕ → ℕ)
    (hfit : ∀ t, t < k → owner t = v → slot t < cap)
    (hinj : ∀ a b, owner a = v → owner b = v → slot a = slot b → a = b) :
    (adjPrefix w length owner v k).length ≤ cap := by
  let xs := (List.range k).filter fun t => decide (length t ≠ 0 ∧ owner t = v)
  have hs {t : ℕ} (h : t ∈ xs.toFinset) : t < k ∧ owner t = v := by
    have ht : t < k ∧ length t ≠ 0 ∧ owner t = v := by simpa [xs] using h
    exact ⟨ht.1, ht.2.2⟩
  simp only [adjPrefix, List.length_map]
  change xs.length ≤ cap
  rw [← List.toFinset_card_of_nodup (l := xs) (List.nodup_range.filter _), ← Finset.card_range cap]
  exact Finset.card_le_card_of_injOn slot
    (fun t ht => Finset.mem_range.mpr (hfit t (hs ht).1 (hs ht).2))
    (fun a ha b hb h => hinj a b (hs ha).2 (hs hb).2 h)

/-- At an old endpoint, remainders are distinct slots below the number of new endpoints. -/
theorem adjPrefix_old_le (length : ℕ → ℕ) {m n v k : ℕ} (hk : k ≤ m*n) :
    (adjPrefix w length (· / n) v k).length ≤ n := by
  apply adjPrefix_le (fun t => t % n)
  · intro t ht _
    exact Nat.mod_lt _ (by by_contra! h; simp [show n = 0 by omega] at hk; omega)
  · intro a b ha hb he
    simpa only [Nat.mod_add_div] using
      (show a % n + n * (a / n) = b % n + n * (b / n) by rw [ha, hb, he])

/-- At a new endpoint, quotients are distinct slots below the number of old endpoints. -/
theorem adjPrefix_new_le (length : ℕ → ℕ) {m n v k : ℕ} (hk : k ≤ m*n) :
    (adjPrefix w length (· % n) v k).length ≤ m := by
  apply adjPrefix_le (fun t => t / n)
  · intro t ht _
    exact (Nat.div_lt_iff_lt_mul (by by_contra! h; simp [show n = 0 by omega] at hk; omega)).mpr
      (lt_of_lt_of_le ht hk)
  · intro a b ha hb he
    calc a = a % n + n * (a / n) := (Nat.mod_add_div ..).symm
         _ = b % n + n * (b / n) := by rw [ha, hb, he]
         _ = b := Nat.mod_add_div ..

/-- The counter array followed by the fixed-capacity rows of one endpoint class. -/
structure AdjBank (w : ℕ) where
  /-- Base address of the per-endpoint reference counts. -/
  countHead : Word w
  /-- Base address of the rectangular array of frame-reference rows. -/
  refHead : Word w
  /-- Number of endpoints represented by this adjacency directory. -/
  size : Word w
  /-- Number of reference slots reserved for each endpoint. -/
  cap : Word w

namespace AdjBank

/-- Address of endpoint `v`'s live reference count. -/
def count (B : AdjBank w) (v : Word w) := B.countHead + v
/-- Address of the first reference slot for endpoint `v`. -/
def row (B : AdjBank w) (v : Word w) := B.refHead + v * B.cap
/-- Exclusive natural-number end address of the reference array. -/
def stop (B : AdjBank w) := B.refHead.val + B.size.val * B.cap.val

/-- The counter and reference arrays may have an unrelated table between them. -/
def Inside (B : AdjBank w) (x : ℕ) : Prop :=
  (B.countHead.val ≤ x ∧ x < B.countHead.val + B.size.val) ∨
    (B.refHead.val ≤ x ∧ x < B.stop)

/-- The count array ends before the reference array and the reference array fits in the address
space. -/
structure Fits (B : AdjBank w) : Prop where
  countsBeforeRows : B.countHead.val + B.size.val ≤ B.refHead.val
  rowsFit : B.stop ≤ 2^w

/-- Each endpoint row contains exactly its positive-length frame ordinals among the first `k`
candidates, in scan order. -/
def Represents (B : AdjBank w) (mem : Memory w) (length owner : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ v : Word w, v < B.size → rowRepresents mem (B.count v) (B.row v) (adjPrefix w length owner v.val k)

theorem count_val {B : AdjBank w} (h : B.Fits) {v : Word w} (hv : v < B.size) :
    (B.count v).val = B.countHead.val + v.val := by
  have := h.countsBeforeRows
  have := B.refHead.isLt
  change v.val < B.size.val at hv
  rw [count, Fin.val_add, Nat.mod_eq_of_lt (by omega)]

theorem row_bound {B : AdjBank w} {v : Word w} (hv : v < B.size) :
    B.refHead.val + v.val * B.cap.val + B.cap.val ≤ B.stop := by
  have h := Nat.mul_le_mul_right B.cap.val (show v.val+1 ≤ B.size.val from hv)
  rw [Nat.succ_mul] at h
  dsimp [stop]
  omega

theorem row_val {B : AdjBank w} (h : B.Fits) {v : Word w} (hv : v < B.size) :
    (B.row v).val = B.refHead.val + v.val * B.cap.val := by
  have h1 := row_bound hv
  have h2 := h.rowsFit
  by_cases hc : B.cap.val = 0
  · simp [row, Fin.val_add, Fin.val_mul, hc, Nat.mod_eq_of_lt B.refHead.isLt]
  · rw [row, Fin.val_add, Fin.val_mul, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- Cells outside the bank do not enter its row interpretation. -/
theorem represents_congr {B : AdjBank w} (hf : B.Fits) {length owner : ℕ → ℕ} {k : ℕ}
    {mem mem' : Memory w} (h : B.Represents mem length owner k)
    (cap : ∀ v : Word w, v < B.size → (adjPrefix w length owner v.val k).length ≤ B.cap.val)
    (heq : ∀ x, B.Inside x → mem' x = mem x) :
    B.Represents mem' length owner k := by
  intro v hv
  have hr := h v hv
  have hc := cap v hv
  have h1 := hf.countsBeforeRows
  have h2 := row_bound hv
  have h3 := count_val hf hv
  have h4 := row_val hf hv
  change v.val < B.size.val at hv
  constructor
  · rw [heq _ (Or.inl ⟨by omega, by omega⟩)]
    exact hr.1
  · intro i
    have := i.isLt
    rw [heq _ (Or.inr ⟨by omega, by omega⟩)]
    exact hr.2 i

end AdjBank

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSliceAdjacency
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open BurstRAM BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Source-field adjacency directory, with one row per old field and one slot per new field. -/
def oldBank (pub : Fin 7 → Word w) : AdjBank w := ⟨pub 3, pub 4, pub 1, pub 0⟩
/-- Target-field adjacency directory, with one row per new field and one slot per old field. -/
def newBank (pub : Fin 7 → Word w) : AdjBank w := ⟨pub 5, pub 6, pub 0, pub 1⟩

/-- Counters precede the raw frames, which precede both reference arrays.
The inequalities allow gaps between arrays. -/
structure AdjRegions (pub : Fin 7 → Word w) : Prop where
  oldBeforeNewCounts : (pub 3).val + (pub 1).val ≤ (pub 5).val
  countsBeforeFrames : (pub 5).val + (pub 0).val ≤ (pub 2).val
  framesBeforeRefs : (pub 2).val + 3 * ((pub 1).val * (pub 0).val) ≤ (pub 4).val
  oldBeforeNewRefs : (oldBank pub).stop ≤ (pub 6).val
  refsFit : (newBank pub).stop ≤ 2^w

/-- Both directories represent the same prefix of the scan. -/
structure AdjAt (pub : Fin 7 → Word w) (length : ℕ → ℕ) (initial mem : Memory w) (k : ℕ) : Prop where
  oldRows : (oldBank pub).Represents mem length (· / (pub 0).val) k
  newRows : (newBank pub).Represents mem length (· % (pub 0).val) k
  outside : ∀ x, ¬ (oldBank pub).Inside x → ¬ (newBank pub).Inside x → mem x = initial x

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

/-- Public words contain the new field count, four array bases in source/target
and start/width order, and the base of the three-word output slots. -/
def table : Template 41 15 6 where
  literalWidth := 2
  entry := 17
  code pc := match pc.val with
    | 0 => .binary .add 4 0 1 1
    | 1 => .binary .add 5 2 3 2
    | 2 => .jumpLt 0 2 3 4
    | 3 => .copy 6 2 5
    | 4 => .copy 6 0 5
    | 5 => .jumpLt 4 5 6 7
    | 6 => .copy 7 4 8
    | 7 => .copy 7 5 8
    | 8 => .jumpLt 6 7 9 16
    | 9 => .binary .sub 8 6 0 10
    | 10 => .binary .sub 9 6 2 11
    | 11 => .binary .sub 10 7 6 12
    | 12 => .writeExternal 11 8 13
    | 13 => .writeExternal 12 9 14
    | 14 => .writeExternal 13 10 15
    | 15 => .returnState 14
    | 16 => .constant 10 0 14
    | 17 => .stateWord 14 18
    | 18 => .publicWord 4 0 19
    | 19 => .binary .div 5 14 4 20
    | 20 => .binary .mod 6 14 4 21
    | 21 => .publicWord 7 1 22
    | 22 => .binary .add 7 7 5 23
    | 23 => .readExternal 0 7 24
    | 24 => .publicWord 7 2 25
    | 25 => .binary .add 7 7 5 26
    | 26 => .readExternal 1 7 27
    | 27 => .publicWord 7 3 28
    | 28 => .binary .add 7 7 6 29
    | 29 => .readExternal 2 7 30
    | 30 => .publicWord 7 4 31
    | 31 => .binary .add 7 7 6 32
    | 32 => .readExternal 3 7 33
    | 33 => .constant 8 3 34
    | 34 => .binary .mul 8 8 14 35
    | 35 => .publicWord 11 5 36
    | 36 => .binary .add 11 11 8 37
    | 37 => .constant 8 1 38
    | 38 => .binary .add 12 11 8 39
    | 39 => .binary .add 13 12 8 40
    | _ => .binary .add 14 14 8 0

/-- Source field of a pair ordinal, obtained by division by the number of target fields. -/
def oldIndex (p : Fin 6 → Word w) (k : Word w) : Word w := BinaryOp.div.eval k (p 0)

/-- Target field of a pair ordinal, obtained by reduction modulo the number of target fields. -/
def newIndex (p : Fin 6 → Word w) (k : Word w) : Word w := BinaryOp.mod.eval k (p 0)

/-- First word of the slot assigned to this ordered pair. -/
def base (p : Fin 6 → Word w) (k : Word w) : Word w := p 5 + 3 * k

/-- Compute the interval copy for the selected pair using both start and width arrays in
memory. -/
def slice (p : Fin 6 → Word w) (k : Word w) (m : Memory w) : CopySlice :=
  let i := oldIndex p k
  let j := newIndex p k
  copySlice (m (p 1 + i).val).val (m (p 2 + i).val).val
    (m (p 3 + j).val).val (m (p 4 + j).val).val

def registers (p : Fin 6 → Word w) (k : Word w) (m : Memory w) : Fin 15 → Word w :=
  let i := oldIndex p k
  let j := newIndex p k
  let a := base p k
  ![m (p 1+i).val, m (p 2+i).val, m (p 3+j).val, m (p 4+j).val, p 0, i, j, p 4+j,
    1, 0, 0, a, a+1, a+1+1, k+1]

end CompressorRecords.SliceRAM.IndexedPair

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotLevel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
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

/-- Number of dummy slots per packed site needed to bring the surviving degree up to the new
degree. -/
def pad := s.newDegree-survivingDegree s.oldDegree s.colors s.subdivisions

/-- Number of endpoint fields in the dummy range, two per padding slot at every packed site. -/
def dummyCount := (sites s * pad s)*2
/-- Total number of absolute endpoint field addresses in the genuine candidate and dummy
ranges. -/
def fields := RecordCount s.bases s.tags s.lanes s.oldDegree s.colors (pad s) s.subdivisions*2

/-- First word of the rectangular endpoint rows, after the field owner column and all append
counters. -/
def rowsHead := h.scratch+fields s+(owners s+fields s)
/-- Start of the table mapping absolute field IDs back to rectangular slots, after the reserved
row space. -/
def inverseHead := rowsHead s h+(owners s+fields s)*s.newDegree
/-- Start of the base-target column, immediately after the inverse field table. -/
def targetsHead := inverseHead s h+fields s
/-- Start of the base arc displacement column, immediately after the base targets. -/
def shiftsHead := targetsHead s h+baseArcs s
/-- First free address after the base-target and displacement columns built by the five slot
passes. -/
def stopAddress := shiftsHead s h+baseArcs s

theorem counts_add : genuineCount s+dummyCount s = fields s := by
  dsimp [genuineCount,dummyCount,sites,fields,RecordCount] <;> ring

/-- Exclusive cursor stop for the selected owner, append, inverse, or base-matching scan. -/
def limit : Phase → ℕ
  | .genuineOwners => genuineCount s
  | .dummyOwners => dummyCount s
  | .appendFields => fields s
  | .invertFields => owners s*s.newDegree
  | .baseMatching => baseArcs s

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

/-- Exact readback of both base tables under their common numeric base-arc enumeration. -/
structure BaseMatching (G : LiftedSlots (V × Tag) degree L) (target shift : ℕ) (mem : Memory w) : Prop where
  targetAt : ∀ e, (mem (target+(baseIndex vertices tags e).val)).val = (baseIndex vertices tags (G.base.target e)).val
  shiftAt : ∀ e, (mem (shift+(baseIndex vertices tags e).val)).val = (lanes (G.displacement e)).val

end CompressorRecords.SlotLevel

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

/-- Counts, term-table dimensions and placement operands used to score both shrinking layouts
and build the chosen layout’s placement, arc-role and child tables. -/
structure Inputs where
  /-- Expression for the number of old sites. It sets the length of each placement column and
  the number of calls to the preimage collector. -/
  oldSites : Expr
  /-- Expression for the number of packed sites after shrinking. Each packed site receives a
  child count and one row of old-site indices. -/
  newSites : Expr
  /-- Expression for the number of old arc slots. The role pass visits each slot and reserves
  four words per absolute arc. -/
  oldSlots : Expr
  /-- Expression for the number of motif term records scanned on each of the eight score
  coordinates. -/
  motifs : Expr
  /-- Address expression for the first motif’s selected term record. The score passes read the
  repetition and supply fields relative to this base. -/
  termBase : Expr
  /-- Distance in words between successive motif term records, used to locate each record and
  the score cells following the last one. -/
  termStride : ℕ
  /-- Number of selector bits per repetition. Each score pass adds the repetition count times
  this width to its coordinate’s payload width. -/
  selectorBits : ℕ
  /-- The fourteen operand expressions for the preliminary placement pass. The selected pass
  reuses its dimensions and input columns, supplying the chosen layout bit and fresh output
  addresses. -/
  preliminary : Fin 14 → Expr
  /-- Address expression for the old incidence directory’s actual-out column, used by the role
  pass to find the target of each old arc. -/
  oldActualOut : Expr

variable (I : Inputs)

/-- Start of the two layout-score accumulators, immediately after the strided array of motif
term records. -/
def scoreBase := I.termBase.add (I.motifs.mul (.lit I.termStride))
/-- Address of the chosen-layout bit, two words past the start of the score accumulators. -/
def layoutCell := (scoreBase I).add (.lit 2)
/-- Load the chosen-layout bit from the cell written by the score comparison. -/
def layout := Expr.load (layoutCell I)
/-- Start of the selected placement columns, immediately after the two scores and their
comparison bit. -/
def placementBase := (scoreBase I).add (.lit 3)
/-- Base address of column `c` in the selected placement table. In order, the columns store the
owner, thick-site bit, assigned bundle and bundle target, with one word per old site. -/
def placementColumn (c : Fin 4) := (placementBase I).add ((Expr.lit c.val).mul I.oldSites)
/-- Start of the four-word demand-role records indexed by absolute old arc, following the four
placement columns. -/
def roleBase := (placementBase I).add ((Expr.lit 4).mul I.oldSites)
/-- First address after the old-arc role records and base of the child-count array indexed by
packed site. -/
def roleEnd := (roleBase I).add ((Expr.lit 4).mul I.oldSlots)
/-- Base of the rectangular child table, just past the count word for the last packed site. -/
def childRows := (roleEnd I).add I.newSites

/-- Operands for recomputing placement. Slot 5 reads the winning layout bit, slots 10 through
13 point to the selected output columns, and the other slots come from preliminary
placement. -/
def placementBank : Fin 14 → Expr :=
  ![I.preliminary 0,I.preliminary 1,I.preliminary 2,I.preliminary 3,I.preliminary 4,layout I,
    I.preliminary 6,I.preliminary 7,I.preliminary 8,I.preliminary 9,
    placementColumn I 0,placementColumn I 1,placementColumn I 2,placementColumn I 3]

/-- Operands for the absolute arc-role pass, combining the preliminary dimensions, old
actual-out column, selected placement columns and role-table destination. -/
def rolesBank : Fin 11 → Expr :=
  ![I.preliminary 2,I.preliminary 0,I.preliminary 1,I.preliminary 3,.lit 0,I.oldActualOut,
    placementColumn I 1,placementColumn I 0,placementColumn I 2,placementColumn I 3,roleBase I]

/-- Six operands for collecting preimages comprise the old-site count, selected owner column,
packed-site count, child-count base, row capacity at exponent `a`, and child-row base. -/
def childBank (a : ℕ) : Fin 6 → Expr :=
  ![I.oldSites,placementColumn I 0,I.newSites,roleEnd I,.lit
    (ShrinkPreimages.capacity a),childRows I]

end CompressorRecords.SelectedPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshDemandScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable (ref : Memory w)

section Graph

variable {a g : ℕ}
  (X : State a (a+g))
  (ties : Fin t ≃ Tie (2^a))

local notation "B" => (Fintype.card X.Base * 2^g)

/-- Enumerate blocks by old base vertex and residual lane, with the residual lane varying
fastest. -/
def blocks : X.Base × BitWord g ≃ Fin B :=
  (X.baseIndex.prodCongr (bitWordFinEquiv g)).trans finProdFinEquiv

theorem blocks_val (s : X.Base × BitWord g) :
    (blocks X s).val = (X.baseIndex s.1).val * 2^g + (bitWordFinEquiv g s.2).val := by
  change (bitWordFinEquiv g s.2).val + 2^g * (X.baseIndex s.1).val = _
  ring

end Graph

end CompressorRecords.PortRefresh.DemandScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshPhases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native external descriptor construction from an old compressor state

The old outgoing slots index the width column directly. The old base table supplies a target
and a binary lane displacement per arc. Three scans with shared external memory gather the
actual widths, translate the base table into a bundle directory and write the two endpoint
segment tables. The resulting totals and segment rows refer to the same old state and the
same kernel intervals. The resource count includes all three scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression Compression.Refresh Compression.DegreeRefresh BurstRAM PrimedStackRAM RefreshRAM

variable {a g n bits : ℕ} (X : State a (a+g)) (base : X.Base × Fin (2^a) ≃ Fin n)

/-- The gather and directory tables use the array bases of the ensuing external pass. -/
def gatherWords (p : Fin 8 → BurstRAM.Word bits) (lanes oldWidth : BurstRAM.Word bits) : Fin 4 → BurstRAM.Word bits :=
  ![p 0, lanes, oldWidth, p 1]

/-- Assemble the bundle-directory operands from the residual lane count, old base columns, and
three scratch destinations. -/
def directoryWords (p : Fin 8 → BurstRAM.Word bits) (lanes target shift : BurstRAM.Word bits) :
    Fin 8 → BurstRAM.Word bits := ![lanes,target,p 2,p 3,p 4,shift,0,0]

variable (p : Fin 8 → BurstRAM.Word bits) (lanes oldWidth target shift : BurstRAM.Word bits)

/-- The old base columns also remain live through the gather's width writes. -/
def baseOutsideGather : Prop :=
  ∀ e (j : BurstRAM.Word bits), j.val < n * 2^g * 2^a →
    (target + Fin.ofNat (2^bits) (base e).val).val ≠ (p 1 + j).val ∧
    (shift + Fin.ofNat (2^bits) (base e).val).val ≠ (p 1 + j).val

/-- A physical address outside all seven arrays at this level. -/
def outsideLevel (p : Fin 8 → BurstRAM.Word bits) (S addr : ℕ) : Prop :=
  ∀ t : Fin 8, t ≠ 0 → ∀ i : BurstRAM.Word bits, i.val < S → addr ≠ (p t + i).val

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshSupplyScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

section Dyadic

open SpectralGeometry MotifConversion

variable {a g a₀ dH : ℕ}
  {K : Type*}
  [_root_.Field K]
  {c₁ c₂ : ℝ}
  (X : State a (a+g))
  (E : RegularArcGraph (Fin (2^a)) dH)
  (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock K (expanderSupply E hdH conn) (2^a₀) c₁ c₂)
  (termBase : BurstRAM.Word bits)
  (stride : ℕ)
  (supplyBase : BurstRAM.Word bits)

local notation "Nₛ" => Fintype.card X.Base * 2^a * 2^g

/-- Dimension and output-index bounds for the sweep. -/
structure Fits (bits : ℕ) : Prop where
  ports : 2^a < 2^bits
  lanes : 2^g < 2^bits
  degree : dH < 2^bits
  rows : Nₛ*dH ≤ 2^bits

end Dyadic
end CompressorRecords.PortRefresh.SupplyScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAdmitted
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem massPos (e : Fin (2^a) × Fin dH) : 0 < expanderMass (2^a₀) e :=
  div_pos (Nat.cast_pos.mpr (Nat.two_pow_pos a)) (Nat.cast_pos.mpr (Nat.two_pow_pos a₀))

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshBaseOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {w a l : ℕ}
  (X : State a l)

variable (p : Fin 6 → Word w)

/-- Number of base slots, counting every local port of each base vertex. -/
abbrev baseCount := Fintype.card X.Base * 2^a

/-- Number of actual slots, including all binary lanes at each base vertex and port. -/
abbrev actualCount := Fintype.card X.Base * 2^l * 2^a

end CompressorRecords.BaseOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry NewSlots

/-- Compute the refresh allocation dimensions from the old state, restored degree exponent,
expander degree, and record sizes. -/
def plan {a g : ℕ} (X : State a (a+g)) (a₀ dH tieCount termStride start : ℕ) : Plan :=
  ⟨start,Fintype.card X.Base * 2^a * 2^g,Fintype.card X.Base * 2^g,2^a,dH,2^a₀,tieCount,termStride⟩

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
  (ties : Fin t ≃ Tie (2^a))
  (start stride : ℕ)

/-- A coefficient depending only on the fixed refresh motif and degrees. -/
noncomputable def chargeFactor (tiesCount : ℕ) := 6 + 12*2^a + 3*tiesCount +
  (1+TermRecordScan.probesPerRow F tiesCount (2^a*dH)) + 4*dH + 3*dH +
  (6+7*dH+4*(2^a₀-(dH+1))) + 5*2^a₀

end CompressorRecords.PortRefresh.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed planner operands for the motif worker

The four physical address formulas are supplied by the level planner. Every
remaining operand is the reduction of a fixed natural coefficient. The word
reader determines the width by doubling a one-bit mask until it vanishes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM PhaseRecipe MotifGrid MotifBlocks MotifConversion MotifSelector

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable {d n t w : ℕ}

def demandLiterals (order : Fin d ≃ D) (p : D → ℚ) (scale : ℕ) : Fin (d+1) → Expr :=
  Fin.lastCases (.lit (scale^2 * MotifAdmission.denominator p))
    (fun i => .lit (MotifAdmission.weight p (order i)))

def gridLiterals (order : Fin d ≃ D) (p : D → ℚ) (rows : Fin t → D → ℚ)
    (x : Fin (t*d*3)) : Expr :=
  let (ji,f) := finProdFinEquiv.symm x
  let (j,i) := finProdFinEquiv.symm ji
  let u := rows j (order i)
  .lit (if f = 0 then i.val else if f = 1 then u.den^2 * MotifAdmission.denominator p else u.num.natAbs^2)

end CompressorRecords.TermWorker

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

variable (s : Shape)

variable {s} (tags : Tags) (hd : s.dH+1 ≤ s.degree)

/-- Selects the dispatch tag for a stage, distinguishing the external, expander and padding
cases of a slot. -/
def Stage.tag : Stage s → ℕ
  | .gather => tags.gather
  | .bundles => tags.bundles
  | .offsets => tags.offsets
  | .demand _ => tags.demand
  | .term => tags.term
  | .supply => tags.supply
  | .rom _ => tags.rom
  | .slot k => match kindOf ((refreshSlots hd).symm k) with
    | .external => tags.external
    | .expander => tags.expander
    | .padding => tags.padding
  | .base => tags.base

/-- Number of public operand words used by a stage's native worker, parameterized by the motif
worker's arity. -/
def Stage.arity (termPorts : ℕ) : Stage s → ℕ
  | .gather => 4
  | .bundles | .offsets | .demand _ => 8
  | .term => termPorts
  | .supply => 7
  | .rom _ => 5
  | .slot _ => 13
  | .base => 6

/-- Planner expression for the initial worker cursor, equal to the entry ordinal on a ROM stage
and zero on the other stages. -/
def Stage.initial : Stage s → Expr
  | .rom i => .lit i.val
  | _ => .lit 0

def copy {dH d₀ : ℕ} : RefreshSlot dH d₀ → ℕ
  | .inl _ => 0
  | .inr (.inl k) | .inr (.inr k) => k.val

variable {termPorts G : ℕ}
  (E : RegularArcGraph (Fin s.ports) s.dH) (tieOrder : Fin s.ties ≃ Tie s.ports)
  (termBank : (Fin 4 → Expr) → Fin termPorts → Expr)

def opPass {r k : ℕ} (ops : List (PrimedStackRAM.Op r k)) (result : Fin r) : Schedule.Pass :=
  ⟨_,_,_,PrimedStackRAM.template ops result⟩

variable {w g : ℕ}

variable (X : State s.a (s.a+g))
  (start : ℕ)

/-- The natural starting cursor used by the native stage, with a ROM entry starting at its own
ordinal. -/
def Stage.first : Stage s → ℕ
  | .rom i => i.val
  | _ => 0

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

/-- Dynamic bases, node and site operands of the address calculation. -/
structure Input where
  /-- Expression for the first address of the private node argument arena. -/
  arenaBase : Expr
  /-- Expression for the number of words reserved for each node's argument frame. -/
  stride : Expr
  /-- Expression for the node index selecting an argument frame. -/
  node : Expr
  /-- Expression for the physical site ordinal used to index the incidence columns. -/
  siteOrd : Expr
  /-- Expression for the base of the inverse actual-incidence column. -/
  actualIn : Expr
  /-- Expression for the base of the widths indexed by outgoing actual slots. -/
  width : Expr

/-- Compute a node's frame address from the arena base, node index, and frame stride. -/
def Input.nodeBase (I : Input) := I.arenaBase.add (I.node.mul I.stride)

/-- Pack the runtime site ordinal and a fixed local slot number into an actual-slot index. -/
def Input.port (I : Input) (i : Fin d) := (I.siteOrd.mul (.lit d)).add (.lit i.val)

/-- Load one slot's width, looking up its outgoing mate first when the slot is incoming. -/
def Input.half (I : Input) (incoming : Bool) (i : Fin d) : Expr :=
  let port := I.port i
  let src := if incoming then Expr.load (I.actualIn.add port) else port
  .load (I.width.add src)

/-- Sum a list of word-valued address expressions, using zero for the empty list. -/
def sum : List Expr → Expr
  | [] => .lit 0
  | x::xs => x.add (sum xs)

/-- Skip the outgoing fields when addressing the incoming half of a frame by summing all
outgoing widths. -/
def outgoing (d : ℕ) (I : Input) (incoming : Bool) : Expr :=
  if incoming then sum ((List.finRange d).map (I.half false)) else .lit 0

/-- Static-slot version, reading just the preceding fields on the selected side. -/
def fieldStatic (I : Input) (incoming : Bool) (j : Fin d) : Expr :=
  I.nodeBase.add ((outgoing d I incoming).add
    (sum (((List.finRange d).take j.val).map (I.half incoming))))

end CompressorRecords.PortRefresh.ArgumentAddress

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationEntryWork
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Work of a recorded map occurrence

At a shrink or refresh site, the descriptor records the number of repeated
base lookups as the map's degree. The fixed selector and base-entry tables
therefore give a bound in terms of that individual degree on every input,
including a syntactic zero. Successful lists additionally cost seven native
counter instructions per label and the loop's final test.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression MotifGrid MotifBlocks MotifConversion MotifDemandPadding MotifSelector

universe u
variable {k : Type u} [Field k] {J D S : Type} [Fintype J] [Fintype D] [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

/-- Complete arguments of a recorded template lookup, including arbitrary
incident coordinates in their declared half-wire widths. -/
structure EntryInput where
  /-- Number of input bits requested on each demand edge. -/
  demand : D → ℕ
  /-- Number of payload bits requested on each supply edge. -/
  payload : S → ℕ
  /-- Party at which the interpreter looks up the local tensor entry. -/
  party : J
  /-- Input coordinates on the demand half-wires incident to the party. -/
  demandBits : HalfBits a b demand party
  /-- Input coordinates on the supply half-wires at the template's computed widths. -/
  supplyBits : Half P (fun e ↦ Word (supplyWidths B demand payload e)) party

end PairSimulation.LocalHistory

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

/-- Compute the first old slot of the site by multiplying its ordinal by the old degree. -/
def oldFirst (D : ℕ) (z : Expr) : Expr := z.mul (.lit D)

/-- External segment in the current bundle's source-port order. -/
def segment (D : ℕ) (z j : Expr) : Expr := (oldFirst D z).add j

end CompressorRecords.PortRefresh.ArgumentSite

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshOperandInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
open PairSimulation.NodeArguments

/-- Address expressions for a refresh site's old child and promoted parent argument buffers,
external segment tables, demand row and selected term record. -/
structure Input where
  /-- Address plan for the child's private arguments at the old site, using the input state's
  incidence directory. -/
  child : ArgumentAddress.Input
  /-- Address plan for the promoted parent's private arguments, using the output state's
  incidence directory. -/
  parent : ArgumentAddress.Input
  /-- Expression for the number of residual lane positions, equal to two to the residual lane
  exponent. -/
  lanes : Expr
  /-- Head of the outgoing segment-offset array, supplied by word five of the segment bank. -/
  offOut : Expr
  /-- Head of the incoming segment-offset array, supplied by word six of the segment bank. -/
  offIn : Expr
  /-- Head of the outgoing segment-width array, supplied by word one of the segment bank. -/
  widthOut : Expr
  /-- Head of the incoming segment-width array, supplied by word seven of the segment bank. -/
  widthIn : Expr
  /-- Expression evaluating to the base address of the gathered demand records. -/
  demandBase : Expr
  /-- Expression evaluating to the base address of the selected refresh term records. -/
  termBase : Expr

end CompressorRecords.PortRefresh.OperandInputs

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshArgumentPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing the refresh argument bank from level and traversal addresses

The two node numbers, their common site ordinal, the private arena and the old inverse
column are traversal inputs. The segment and term heads and the next incidence columns
are evaluated from the same packed level plan used by the native refresh builder. Its
interval frame preserves the old incidence columns through the complete execution.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.OperandInputs

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh NewSlots PhaseRecipe SpectralGeometry
open PairSimulation.NodeArguments

/-- Expressions supplied by the traversal to locate the old and new node arguments at a shared
site ordinal. -/
structure Traversal where
  /-- Expression for the base address of the private node argument arena. -/
  arena : Expr
  /-- Expression for the number of arena words reserved per node. -/
  stride : Expr
  /-- Expression for the child node number indexing the old half of the refresh argument. -/
  child : Expr
  /-- Expression for the parent node number indexing the refreshed half of the argument. -/
  parent : Expr
  /-- Expression for the ordinal shared by the old site and its promoted site. -/
  site : Expr
  /-- Expression for the base of the old actual incoming incidence column. -/
  oldIn : Expr

end CompressorRecords.PortRefresh.OperandInputs

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMProcessorFlow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linking burst-processor stages with named exits

The call interpreter must return to one of several program counters, request
an external read or write, or finish its call. A fragment's local rows can
name both local continuations and arbitrary exits. Linking selects the entry
of the destination immediately, with no added step on these transfers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- A finite stack-code block whose instructions can continue at a local state or transfer to a
named exit. -/
structure Fragment (K L : Type) where
  /-- Finite set of instruction states internal to this fragment. -/
  State : Type
  [finiteState : Fintype State]
  /-- Initial local instruction state on entry to the fragment. -/
  entry : State
  /-- Instruction at each local state, with successors selected from local states and named
  exits. -/
  code : State → StackOp K (State ⊕ L)

attribute [instance] Fragment.finiteState

end RAMTape

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMProcessorBank
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared stack bank of the physical burst-site controller

The instruction interpreter and credit routines read the same fuel tally.
The site tests read the same cost and persistent state as the call controller.
Record fields three and four directly name the saved start cost and current
probe ordinal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteProcessor

open BurstRAM PrivateRAM

/-- Stacks of the physical site controller for instruction execution, credit accounting, tests,
record emission and temporary work. -/
inductive Port (r k : ℕ) where
  | isa (i : ISA.Port r k)
  | credit (i : CallCredit.Port)
  | test (i : SiteTests.Port)
  | record (i : RecordBuffer.Port)
  | scratch (i : Fin 8)
  deriving DecidableEq, Fintype

end RAMTape.SiteProcessor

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
open OperandInputs PairSimulation PairSimulation.NodeArguments DescriptorSpace
open scoped Fin.CommRing

/-- Load the field at the given offset in the successor level header whose base is public
operand two. -/
def current (offset : ℕ) : Expr := .load ((Expr.publicWord 2).add (.lit offset))

end CompressorRecords.PortRefresh.TraversalHeaders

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

variable {w r k : ℕ}

/-- One affine parameter takes seven lines, with the fifth line a single
read for indirect operands and a register copy for direct operands. -/
def operand (r : ℕ) (load : Fin (k+1) → Bool) (j : Fin (k+1)) : List (Op (Registers r k) (Params k)) :=
  let tmp := scratch r k 1
  let dst := slot r j
  [.publicWord tmp (field j 1), .binary .mul dst (scratch r k 0) tmp,
   .publicWord tmp (field j 0), .binary .add dst tmp dst,
   if load j then .read dst dst else .copy dst dst,
   .publicWord tmp (field j 2), .binary .add dst dst tmp]

end CompressorRecords.FlatRows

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

/-- Straight-line instructions for the old-port rank worker, with nine private registers and
six public operands. -/
abbrev Ops := List (Op 9 6)

end CompressorRecords.PortRankRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkKernelSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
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


/-- A singleton supply word intersects each subdivision in that entire
subdivision. Its local source offset is the sum of preceding widths. -/
theorem surviving_sliceAt (b q : ℕ) (hq : 0 < q) (j : Fin q) :
    let ws := List.ofFn (splitWidth b q)
    sliceAt [b] ws j.val = ⟨(ws.take j.val).sum,0,splitWidth b q j⟩ := by
  intro ws
  have hj : j.val < ws.length := by simp [ws]
  have hn : ws.sum = b := List.sum_ofFn.trans (sum_splitWidth _ _ hq)
  have hval : ws[j.val] = splitWidth b q j := List.getElem_ofFn ..
  have hsum := congrArg List.sum (List.take_append_drop (j.val+1) ws)
  rw [List.sum_append,List.sum_take_succ _ _ hj,hval,hn] at hsum
  have hbound : (ws.take j.val).sum + splitWidth b q j ≤ b := by omega
  have pair := sliceAt_pair [b] ws 0 ⟨j.val,hj⟩
  simp only [Nat.zero_mul,Nat.zero_add] at pair
  rw [pair]
  simp [fieldAt,copySlice,hj,hval,Nat.min_eq_right hbound]

end CompressorRecords.ShrinkSliceArrays

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM PhaseRecipe BlockPlanner
open IndexedStarts ShrinkABSliceTable SliceRAM
open scoped Fin.CommRing

variable {w : ℕ}

/-- Layout scalars read by the online planner. -/
structure Inputs where
  /-- Recipe expression for the number of bundle rows visited in each whole-level AB scan. -/
  rows : Expr
  /-- Base-address expression of the old thick fields' starting offsets. -/
  oldStarts : Expr
  /-- Base-address expression of the sorted old thick-field widths. -/
  oldWidths : Expr
  /-- Distance in words between consecutive bundle rows of the old width and start columns. -/
  oldStride : Expr
  /-- Base-address expression of the starting offsets of the new AB pieces. -/
  newStarts : Expr
  /-- Base-address expression of the new AB piece widths. -/
  newWidths : Expr
  /-- Distance in words between consecutive bundle rows of the AB width and start columns. -/
  newStride : Expr
  /-- Recipe expression for the address of the first bundle's intersection and
  endpoint-reference bank. -/
  firstBank : Expr

/-- Global-row address and stride of one local operand. All AB reads use
direct affine operands, so the worker prologue itself uses zero probes. -/
abbrev Affine := Expr × Expr

/-- Represent a constant flat-row operand by its literal base and a zero bundle stride. -/
def constant (x : ℕ) : Affine := (.lit x,.lit 0)
/-- An operand at a fixed offset inside each bundle's AB bank, with the full bank capacity as
its inter-bundle stride. -/
def bankField (I : Inputs) (m n off : ℕ) : Affine := (I.firstBank.add (.lit off),.lit (capacity m n))

/-- Encode the local affine operands and fixed field cursor as flat-row prologue parameters,
with a base, stride and zero bias for each. -/
def arguments {k : ℕ} (localParams : Fin k → Affine) (cursor : ℕ) : Fin (FlatRows.Params k) → Expr :=
  fun j =>
    let digit := finProdFinEquiv.symm j
    let e := Fin.snoc (α := fun _ => Affine) localParams (constant cursor) digit.1
    ![e.1,e.2,.lit 0] digit.2

/-- The per-bundle base address from which the clearing worker zeros the endpoint counts. -/
def clearParams (I : Inputs) (m n : ℕ) : Fin 1 → Affine := fun _ => bankField I m n 0

/-- Operands for computing a field-pair intersection, including the new field count, both
width/start column pairs, and the frame destination. -/
def pairParams (I : Inputs) (m n : ℕ) : Fin 6 → Affine :=
  ![constant n,(I.oldStarts,I.oldStride),(I.oldWidths,I.oldStride),(I.newStarts,I.newStride),
    (I.newWidths,I.newStride),bankField I m n (m+n)]

/-- The field counts, intersection frames, endpoint counts and reference arrays used to link
positive intersections into the two directories. -/
def refParams (I : Inputs) (m n : ℕ) : Fin 7 → Affine :=
  ![constant n,constant m,bankField I m n (m+n),bankField I m n 0,
    bankField I m n (m+n+3*(m*n)),bankField I m n m,bankField I m n (m+n+4*(m*n))]

end CompressorRecords.ShrinkABSliceRecipe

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

/-- A compressor state whose lane width supplies the packing fields required by shrinking at
the given degree and residual width. -/
abbrev ShrinkingState (a g : ℕ) := State a (packingLaneBits a g)

end CompressorRecords.GreedyArena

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

/-- Total number of old outgoing ports to rank, counting every outgoing slot of every old
position. -/
abbrev slots (n a g : ℕ) := n*2^(packingLaneBits a g)*2^a

namespace Shape

variable (s : Shape)

/-- Number of old outgoing ports, and hence the length of each column indexed by absolute port
ID. -/
abbrev A := slots s.vertices s.degreeBits s.residualBits
/-- Base address of the sorting key column indexed by old port ID, immediately after the owner
column. -/
def key := s.origin+s.A
/-- Base address of the live entry counts for all thick-wire buckets followed by all motif
buckets. -/
def counts := s.origin+2*s.A

end Shape

end CompressorRecords.ShrinkRankSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkPlacement
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {a g w : ℕ}
  (X : State a (packingLaneBits a g))
local notation "N" => Fintype.card X.Base
local notation "S" => N*2^(packingLaneBits a g)

/-- The first address after the four placement columns, each of which has one entry per old
site. -/
def stop (base : ℕ) := base+4*S

end CompressorRecords.ShrinkPlacement

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkRankArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
local notation "N" => Fintype.card X.Base

/-- Set the rank arena's dimensions from the state's base vertex count, degree exponent, and
residual lane width, with allocation beginning at the supplied origin. -/
abbrev shape (origin : ℕ) : Shape := ⟨N,a,g,origin⟩

end CompressorRecords.ShrinkRankArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Dynamic scalars and addresses read by the two planners. -/
structure Inputs where
  /-- Expression for the number of input base vertices at the selected shrinking level. -/
  vertices : Expr
  /-- Expression for the input degree used to count bundles and old port slots. -/
  degree : Expr
  /-- Expression for the number of input lanes per base vertex before shrinking. -/
  lanes : Expr
  /-- Expression for the residual lane count used to enumerate packed bundles. -/
  residualLanes : Expr
  /-- Base-address expression for the two sorted thick and CD width rectangles. -/
  sortedWidth : Expr
  /-- The row stride expression shared by the per-bundle sorted-width rectangles. -/
  sortedStride : Expr
  /-- The starting address expression for the balanced AB pieces, ahead of the dense pair and
  term tables. -/
  abStart : Expr

variable (a stride : ℕ) (I : Inputs)

/-- Number of CD motif ranks per bundle, computed from the input degree and the shrinking color
count. -/
def ranks (a : ℕ) := pieceCount (2^a) (Shrink.colors a)

variable {k : Type*} [_root_.Field k] {H' : ℝ} (F : FixedBlock k ShrinkMotif.demandSource ShrinkMotif.demandTarget
  ShrinkMotif.supply (realWidths ShrinkMotif.demandMass) (realWidths ShrinkMotif.supplyMass) (31/16) H')
variable (supply : Fin 8 ≃ Bool × Fin 4)

variable {a} {g w : ℕ} (X : State a (packingLaneBits a g))

/-- Number of base vertices in the input state used by the term recipe's address formulas. -/
abbrev N := Fintype.card X.Base

end CompressorRecords.ShrinkTermRecipe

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

noncomputable local instance instDecidableEqBase_p0 : DecidableEq X.Base := Classical.decEq _

/-- Slot directory dimensions for this shrink, using the current base vertices and residual
lanes and the subdivisions chosen for the outgoing degree. -/
noncomputable abbrev levelShape : Shape :=
  ⟨Fintype.card X.Base,2^(packingTagBits (2^a)),2^g,2^a,2*2^a+1,subdivisions (2^a) (2*2^a+1) (2^b),2^b⟩

end CompressorRecords.ShrinkSlots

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

/-- Calculate the natural-number slot counts and physical table addresses from the level shape
and input heads. -/
def countValues (s : Shape) (h : Heads) : Counts ℕ :=
  ⟨sites s, pad s, oldBaseArcCount s.bases s.tags s.oldDegree s.colors,
    keyCount s.bases s.tags s.oldDegree s.colors s.subdivisions * s.lanes,
    genuineCount s, dummyCount s, fields s, owners s, baseArcs s, rowsHead s h,
    inverseHead s h, targetsHead s h, shiftsHead s h, stopAddress s h⟩

end CompressorRecords.SlotLevel.Recipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOutputLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- First address after the base displacement table, reserved for the inverse base matching. -/
def inverseBaseHead := stopAddress s h
/-- Start of the outgoing actual mate column, immediately after the inverse base matching. -/
def outHead := inverseBaseHead s h+baseArcs s
/-- Start of the incoming actual mate column, immediately after the outgoing actual mates. -/
def inHead := outHead s h+actualCount s
/-- Start of the outgoing actual width column, immediately after the incoming actual mates. -/
def widthHead := inHead s h+actualCount s
/-- First free address following the last outgoing width in the shrinking output directory. -/
def finish := widthHead s h+actualCount s

end CompressorRecords.ShrinkSlots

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

/-- Translate a row-recipe register assignment to its corresponding burst operation. -/
def op (a : Assign r k) : Op r k := match a.rhs with
  | .literal v => .constant a.dst v
  | .publicWord i => .publicWord a.dst i
  | .state => .stateWord a.dst
  | .copy i => .copy a.dst i
  | .binary f i j => .binary f a.dst i j
  | .read i => .read a.dst i

/-- Run all register assignments, then emit the ordered external writes from the selected
register pairs. -/
def ops (code : List (Assign r k)) (writes : List (Fin r × Fin r)) : List (Op r k) :=
  code.map op ++ writes.map (fun (i,j) => .write i j)

/-- Resolve address and value register pairs to a list of word-addressed stores. -/
def stores (rs : Regs w r) (writes : List (Fin r × Fin r)) :=
  writes.map (fun (i,j) => (rs i,rs j))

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

/-- A list of register assignments for the worker with 64 private registers and eleven public
operands. -/
abbrev Lines := List (Assign 64 11)

/-- Planner heads for four passes, with one runtime ordinal per live piece. -/
structure Heads where
  /-- Recipe expression for the number of dense motifs scanned at this level. -/
  motifs : Expr
  /-- Recipe expression for the base address of the selected motif records. -/
  terms : Expr
  /-- Recipe expression for the spacing in words between successive selected motif records. -/
  termStride : Expr
  /-- Recipe expression for the base of the table mapping dense motif numbers to absolute arc
  IDs. -/
  absolute : Expr
  /-- Recipe expression for the address of the common layout word used to select payload
  columns. -/
  layout : Expr
  /-- Recipe expression for the selector width contributed by each repetition. -/
  selectors : Expr
  /-- Recipe expression for the base of the output width rows indexed by absolute arc and role. -/
  widthBase : Expr
  /-- Recipe expression for the start of the interval records indexed by dense motif and role. -/
  intervalBase : Expr

end CompressorRecords.ShrinkSliceSweep.SurvivingNative

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDescriptorTableFits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Exact allocation bound per current site of an elementary degree refresh. -/
theorem refresh_plan_bound {a g : ℕ} (X : State a (a+g)) (a₀ dH t stride start : ℕ) :
    let P := plan X a₀ dH t stride start
    P.stop ≤ start + P.sites * (7*2^a + t + stride + 3*dH + 6*2^a₀) := by
  intro P
  have blocks : P.blocks ≤ P.sites := by
    change Fintype.card X.Base * 2^g ≤ Fintype.card X.Base * 2^a * 2^g
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a))
  have ports : P.ports ≤ P.sites := by
    change 2^a ≤ Fintype.card X.Base * 2^a * 2^g
    exact (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g))
  have ht := Nat.mul_le_mul_right t blocks
  have hs := Nat.mul_le_mul_right stride blocks
  have hr := Nat.mul_le_mul_right dH ports
  change start + 7*(P.sites*2^a) + P.blocks*t + P.blocks*stride + P.sites*dH + P.ports*dH + P.ports*dH +
    6*(P.sites*2^a₀) ≤ _
  ring_nf at *
  omega

end CompressorRecords.DescriptorSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermPhases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Number of directed packed bundles, counting each base vertex, packing tag, residual lane
and outgoing port. -/
abbrev bundles := Fintype.card X.Base * (2^(packingTagBits (2^a)) * 2^g) * 2^a
/-- Number of motif ranks or balanced pieces in one shrinking bundle at input degree exponent
`a`. -/
abbrev ranks (a : ℕ) := pieceCount (2^a) (2*2^a+1)

end CompressorRecords.ShrinkTermSelection

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidthState
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
noncomputable local instance instDecidableEqBase_p1 : DecidableEq X.Base := Classical.decEq _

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

variable {a b g w : ℕ}
  {δ factor : ℝ}
  {k : Type*}
  [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)
noncomputable local instance instDecidableEqBase_p3 : DecidableEq X.Base := Classical.decEq _

end CompressorRecords.ShrinkSlots.Build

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

theorem scratch_le_finish (s : Shape) (h : Heads) : h.scratch ≤ finish s h := by
  unfold finish widthHead inHead outHead inverseBaseHead stopAddress shiftsHead targetsHead inverseHead rowsHead
  omega

end CompressorRecords.ShrinkOutput

end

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

/-- Number of occurrence slots reserved per packed site in the selected field or map directory,
accounting for degree, pieces and occurrences per motif. -/
def rowCapacity (a : ℕ) (maps : Bool) := radix maps*(2^a*pieceCount (2^a) (Shrink.colors a))

end CompressorRecords.ShrinkResidentLayout

end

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

def chooseReg (flag lo hi dst : Fin 20) : List (Op 20 4) :=
  [.binary .sub 15 hi lo,.binary .mul 15 flag 15,.binary .add dst lo 15]

/-- Registers 11, 12 and 13 carry the three bits of the within-motif tag.
Register 8 carries the layout, register 9 is two, and register 14 is the
resulting role offset. -/
def roleOps (maps : Bool) : List (Op 20 4) := if maps then
  chooseReg 11 8 9 16 ++ chooseReg 12 11 16 14 ++
    [.binary .mul 16 9 8,.binary .sub 17 9 8] ++ chooseReg 11 16 17 18 ++ chooseReg 13 14 18 14
  else [.binary .mul 16 11 12] ++ chooseReg 16 8 9 14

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

/-- Number of dense resident IDs for the chosen kind, four per motif for hidden residents and
six per motif for maps. -/
def size (maps : Bool) := I.motifs.mul (.lit (radix maps))

/-- Planner expression for the start of the owner column. Hidden owners start at `first`, and
map owners start just after the hidden ID rows. -/
def owner (maps : Bool) :=
  if maps then ((first.add (size I false)).add I.newSites).add (size I false) else first

/-- Planner address of the per-site counters, immediately after the owner column for this
resident kind. -/
def counts (maps : Bool) := (owner I first maps).add (size I maps)

/-- Planner address of the resident ID rows, immediately after the count word for the last
packed site. -/
def rows (maps : Bool) := (counts I first maps).add I.newSites

/-- The six operand expressions for resident collection, giving the resident count, owner base,
site count, counter base, IDs per row, and ID row base. -/
def bank (a : ℕ) (maps : Bool) : Fin 6 → Expr :=
  ![size I maps,owner I first maps,I.newSites,counts I first maps,.lit (rowCapacity a maps),rows I first maps]

/-- The six directory bases in publication order, with owner, count, and ID row bases for
hidden residents followed by the same three bases for maps. -/
def heads : Fin 6 → Expr :=
  ![owner I first false,counts I first false,rows I first false,owner I first true,counts I first true,rows I first true]

end CompressorRecords.ShrinkResidentsPlan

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

private noncomputable local instance instDecidableEqBase_rf12d06_1 : DecidableEq X.Base := Classical.decEq _
/-- The total probe count for constructing the output slot directory, including genuine and
dummy slots and the base and actual arc scans. -/
def slotProbes (s : Shape) :=
  (24+2*sites s+2*(owners s+fields s)) +
    (6*genuineCount s+3*dummyCount s+5*fields s+3*(owners s*s.newDegree)+8*baseArcs s+12*actualCount s)

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingImage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closed form for the descriptor of a surviving wire

A source field of width `b` meets every target subdivision in the entire
target. Its live reference list is the initial segment of length `min b q`.
Each live target has exactly one reference, its own index.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM SliceRAM SliceSchedule ShrinkSliceArrays Compression

variable {w : ℕ}

def frameLength (b q : ℕ) (k : ℕ) :=
  (sliceAt [b] (List.ofFn (splitWidth b q)) k).length

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBaseFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses of the lane-zero base matching scan

Each base arc uses the real outgoing row to locate the adjacent incoming
field in the inverse table. Both lookups precede the output columns, so
the same sorted endpoint tables remain valid on every visit. The native
reports read within the row and inverse tables and write within the target
and displacement columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotLevel

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport
open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotSchedule
open scoped Fin.CommRing

variable {w : ℕ}

/-- The sorted endpoint rows and inverse field directory. -/
def BaseReadRegion (s : Shape) (h : Heads) (x : ℕ) : Prop :=
  rowsHead s h ≤ x ∧ x < targetsHead s h

/-- The target and displacement columns written by the base matching scan. -/
def BaseWriteRegion (s : Shape) (h : Heads) (x : ℕ) : Prop :=
  targetsHead s h ≤ x ∧ x < stopAddress s h

end CompressorRecords.SlotLevel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport SlotLevel Slots
open Compression Compression.PackingData

variable {w : ℕ}

/-- The trailing owner interval, immediately after the genuine fields, that receives owner
words for dummy fields. -/
def dummyWrite (s : Shape) (h : Heads) := interval (h.scratch+genuineCount s) (dummyCount s)

end CompressorRecords.SlotOwnerFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotCoreAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Access bounds of the five sorted-slot workers on the selected branch

Recover the owner records, zero counters and sorted fields at their actual
phase boundaries. This gives the addresses of every emitted probe, including
the indirect row and inverse-field lookups.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Build

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel SlotOwners SlotSchedule
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

/-- The physical inputs used by the branch and all intermediate slot arrays. -/
def readRegion (s : Shape) (h : Heads) (splitHead x : ℕ) :=
  min h.oldArc splitHead ≤ x ∧ x < finish s h

/-- Slot outputs including the small preparation tables. -/
def writeRegion (s : Shape) (h : Heads) (x : ℕ) := h.role ≤ x ∧ x < finish s h

/-- Bounds used to allocate and instantiate the native shrinking workers. -/
structure Space (s : Shape) (h : Heads) (splitHead w : ℕ) : Prop where
  old : h.oldArc + SlotOwnerFootprint.oldWords s ≤ h.role
  split : splitHead+(oldBaseArcCount s.bases s.tags s.oldDegree s.colors*s.lanes)*4*(∑t,s.subdivisions t) ≤ h.role
  roles : h.role+8 ≤ h.nextSite
  next : h.nextSite+sites s ≤ h.subdivisions
  subdiv : h.subdivisions+4 ≤ h.scratch
  fit : finish s h < 2^w
  lanes : s.lanes < 2^w
  tags : s.tags < 2^w
  profile : (∑t,s.subdivisions t) < 2^w
  degree : s.newDegree < 2^w

end CompressorRecords.ShrinkSlots.Build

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

open BurstRAM Compression BlockPlanner DescriptorSpace Schedule
open ShrinkSliceSweep CursorBounds Filter
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ}
variable (base : Word w) (positions blocks round : ℕ)

theorem finish_mono (s : SlotLevel.Shape) (r : ℕ) {u v : ℕ} (h : u ≤ v) :
    ShrinkSlots.finish s (heads s r u) ≤ ShrinkSlots.finish s (heads s r v) := by
  unfold ShrinkSlots.finish ShrinkSlots.widthHead ShrinkSlots.inHead ShrinkSlots.outHead
    ShrinkSlots.inverseBaseHead SlotLevel.stopAddress SlotLevel.shiftsHead SlotLevel.targetsHead
    SlotLevel.inverseHead SlotLevel.rowsHead heads
  dsimp only
  omega

end CompressorRecords.ShrinkOutput

end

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

/-- A physical copy uses three dynamic pointers and a statically known orientation. -/
structure Setup where
  /-- Expression that computes the base address of the source interval in private memory. -/
  source : Expr
  /-- Expression that computes the destination buffer's base address before the header supplies
  its offset. -/
  destination : Expr
  /-- Expression that locates the first word of the external three-word slice header. -/
  frame : Expr
  /-- When true, apply the first stored offset to the destination and the second to the source.
  When false, apply them in source–destination order. -/
  reverse : Bool

end PairSimulation.ResidentColumn

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkOldHalfAddresses
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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


variable (layout : Bool)

variable {A : Arena} {nodes : X.network.Site → ℕ} {priv : Word w → Word w}

namespace Physical

open CompressorRecords CompressorRecords.PhaseRecipe BurstRAM.PrivateRAM
open CompressorRecords.PortRefresh.ArgumentAddress

/-- Runtime addresses of the preceding descriptor layer and its old state
columns, together with the private argument arena parameters. -/
structure Header where
  /-- First private address of the argument arena in which the old node's packet is stored. -/
  arenaBase : Expr
  /-- Word stride between private argument frames for consecutive node addresses. -/
  arenaStride : Expr
  /-- External DFS row base of the old layer supplying the child packets. -/
  layerBase : Expr
  /-- Distance in external words between adjacent site rows in the old DFS layer. -/
  layerStride : Expr
  /-- Head of the forward incidence column mapping an old outgoing slot to its actual target
  slot. -/
  actualOut : Expr
  /-- Head of the inverse incidence column used to identify the outgoing arc of an incoming
  slot. -/
  actualIn : Expr
  /-- Head of the numbered old-arc widths used to locate a slot inside a packed half-wire
  argument. -/
  width : Expr

/-- Resolve the endpoint's own numerical port, using the forward incidence
column when the operand is at the destination. -/
def Header.port (H : Header) (arc : Expr) (dir : Bool) : Expr :=
  if dir then .load (H.actualOut.add arc) else arc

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

/-- Operands available at the entry of a resident AB copy. -/
structure Header where
  /-- Private argument-arena parameters and incidence heads for recovering an old endpoint's
  half-wire address. -/
  oldHalf : ShrinkOldHalves.Physical.Header
  /-- Dense ordinal of the selected CD motif. Division by the piece count gives its bundle
  number. -/
  motif : Expr
  /-- Start of the classified bundle rows containing original arc IDs in append order. -/
  lists : Expr
  /-- Distance in words between consecutive classified bundle rows. -/
  listStride : Expr
  /-- Head of the array mapping each old arc ID to its rank within its bundle. -/
  rankBase : Expr
  /-- Base of the consecutive AB frame banks, one bank per bundle. -/
  banks : Expr
  /-- Private staging address where this party gathers its AB demand word. -/
  destination : Expr

/-- Remainder of the dense motif ordinal modulo the bundle's piece count, used to select the
frame column. -/
def Header.piece (h : Header) (pieces : ℕ) := h.motif.mod (.lit pieces)

end PairSimulation.ShrinkAB.Physical

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCallFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The source party of a demand edge for an outgoing field and its target party for an
incoming field. -/
def demandParty (dir e : Bool) := if dir then demandTarget e else demandSource e

/-- The party incident to the specified supply role at its outgoing or incoming end. -/
def supplyParty (dir : Bool) (e : Bool × Fin 4) := if dir then supply.dst e else supply.src e

/-- Locate the endpoint at party `j` in its old CD, staged AB, surviving, or shared buffer. An
absent endpoint uses address zero. -/
def Scratch.fieldBase (s : Scratch) (ordinal : ℕ) (j : Fin 6) (layout : Bool)
    (cd : Bool → ℕ) : Endpoint → ℕ
  | .inl (dir, e) => if j = demandParty dir e then (if e then cd dir else s.staging) else 0
  | .inr (dir, e) => if j = supplyParty dir e then
      (if e.1 = layout then s.surviving dir e.2 else s.shared ordinal e.2) else 0

/-- Live operands: the canonical level header, the dense motif ordinal, the
private arena and the old CD source or target computed from its physical row. -/
structure Inputs where
  /-- Register expression for the producing level header from which the map loads its published
  addresses. -/
  level : Expr
  /-- Register expression for the selected motif number in the dense ordering. -/
  ordinal : Expr
  /-- Expression for the base of the shared absorbed-role buffers. -/
  hidden : Expr
  /-- Expression for the allocated width of each shared or staged buffer. -/
  stride : Expr
  /-- Expression for the number of motifs represented in the shared buffers. -/
  motifs : Expr
  /-- Expression for the private histogram base used to count selected map labels. -/
  hist : Expr
  /-- Expressions for the old CD half-wire buffers at the source and target of the demand edge. -/
  cd : Bool → Expr

namespace Inputs

/-- Load the word at a fixed offset from the producing level header. -/
def loadHead (I : Inputs) (offset : ℕ) : Expr := .load (I.level.add (.lit offset))

/-- Compute this motif’s term-row address using the published term base, row stride and dense
ordinal. -/
def term (I : Inputs) := (I.loadHead 36).add (I.ordinal.mul (I.loadHead 37))
/-- Read the copy count from the second word of the selected term row. -/
def copies (I : Inputs) := Expr.load ((I.term).add (.lit 1))
/-- Read the selected shrinking layout bit from offset 38 of the level header. -/
def layout (I : Inputs) := I.loadHead 38
/-- Load the AB or CD demand width in the two-word row for this motif. -/
def demand (I : Inputs) (e : Bool) :=
  Expr.load (((I.loadHead 47).add ((Expr.lit 2).mul I.ordinal)).add (.lit e.toNat))

/-- Load the selected payload width at the recorded role index after the two leading term
words. -/
def payload (I : Inputs) (e : Bool × Fin 4) :=
  Expr.load (((I.term).add (.lit 2)).add (.lit (ShrinkSliceArrays.supplyRoles.symm e).val))

/-- Compute the start of the AB staging interval beyond the four shared buffers for every
motif. -/
def staging (I : Inputs) := I.hidden.add (((Expr.lit 4).mul I.motifs).mul I.stride)
/-- Compute the shared buffer address for absorbed role `t` of the current motif. -/
def shared (I : Inputs) (t : Fin 4) :=
  I.hidden.add (((I.ordinal.mul (.lit 4)).add (.lit t.val)).mul I.stride)
/-- Compute the staged buffer address for one of four surviving roles at the selected source or
target end. -/
def surviving (I : Inputs) (dir : Bool) (t : Fin 4) :=
  I.staging.add ((Expr.lit (1 + dir.toNat * 4 + t.val)).mul I.stride)
/-- Compute the lookup directory address after the nine staging intervals. -/
def directory (I : Inputs) := I.staging.add ((Expr.lit 9).mul I.stride)
/-- Compute the descriptor address immediately after the sixteen directory words. -/
def descriptor (I : Inputs) := I.directory.add (.lit 16)
/-- Compute the start of the source-copy indices after the descriptor slots. -/
def source (I : Inputs) := I.descriptor.add (.lit (Fintype.card Arg))

/-- Selecting between the two field addresses works in the machine-word ring. -/
def select (bit yes no : Expr) := no.add ((yes.sub no).mul bit)

/-- Build the register expression selecting the actual input buffer for an incident endpoint,
using the recorded layout for supply roles. -/
def base (I : Inputs) (j : Fin 6) : Endpoint → Expr
  | .inl (dir, e) => if j = demandParty dir e then (if e then I.cd dir else I.staging) else .lit 0
  | .inr (dir, e) => if j = supplyParty dir e then
      if e.1 then select I.layout (I.surviving dir e.2) (I.shared e.2)
      else select I.layout (I.shared e.2) (I.surviving dir e.2)
    else .lit 0

/-- Supply each descriptor slot of the selected party with its buffer address, size, copy count
or histogram pointer. -/
def fields (I : Inputs) (j : Fin 6) : Arg → Expr
  | .base f => I.base j f
  | .demand e => I.demand e
  | .payload e => I.payload e
  | .copies => I.copies
  | .directory => I.directory
  | .source => I.source
  | .target => I.source.add I.copies
  | .hist => I.hist

end Inputs

end PairSimulation.ShrinkCallFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotSelectedAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Eventwise memory bounds for the full selected shrinking slot program

The 22-stage source walk records each chronological worker execution together
with every actual external address it read or wrote. The final six scans copy
the resulting graph into the canonical descriptor directory of the next level.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPlan.Scheduled

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel ShrinkSlots BurstRAM

variable {a b g w : ℕ} {δ factor : ℝ} {k : Type*} [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)

/-- An address writable by the selected slot schedule, either in its construction workspace or
in the six-column packed incidence destination. -/
def writeData (s : SlotLevel.Shape) (h : Heads) (start x : ℕ) :=
  Build.writeRegion s h x ∨ start ≤ x ∧ x < start+6*actualCount s

end CompressorRecords.ShrinkSlotPlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSiteEndpointWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact endpoint words for a processor's cost interval

A site numbered `v` with bucket capacity `2^e` checks the two endpoints
`v * 2^e` and `(v+1) * 2^e`. Padding the site address before incrementing it
retains the carry of the final site, whose end word equals the global cap.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteEndpoints

open BurstRAM TapeWord

variable {d : ℕ}

/-- Word encoding the start of the site’s cost interval, its address multiplied by the
power-of-two bucket capacity. -/
def startWord (e w : ℕ) (v : Word d) (h : d+e < w) : Word w :=
  ⟨v.val * 2^e, (Nat.mul_le_mul_right _ v.isLt.le).trans_lt
    ((pow_add 2 d e) ▸ Nat.pow_lt_pow_right (by decide : 1 < 2) h)⟩

/-- Word encoding the end of the site’s cost interval, `(v.val + 1) * 2^e` for site address
`v`. -/
def endWord (e w : ℕ) (v : Word d) (h : d+e < w) : Word w :=
  ⟨(v.val+1) * 2^e, (Nat.mul_le_mul_right _ v.isLt).trans_lt
    ((pow_add 2 d e) ▸ Nat.pow_lt_pow_right (by decide : 1 < 2) h)⟩

end RAMTape.SiteEndpoints

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSuccessorParameters
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the global cost cap on the processor's stack tape

The input parser retains the unary site logarithm `d`, bucket capacity `H`
and word width `w`. Compute `e = ⌈log₂ H⌉` on a copy of the tally, then set
bit `d+e` in a zero word. For `H = 2^e` this produces exactly the w-bit
global cost cap `SH`, and retains all the tallies needed by the site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorParameters

open BurstRAM

/-- The global cap word with value two to the sum of the site and bucket logarithms, when its
set bit fits the width. -/
def capWord (d e w : ℕ) (h : d + e < w) : Word w :=
  ⟨2^d * 2^e, by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) h⟩

end RAMTape.SuccessorParameters

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeProcessorPublic
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def fueled (base : Stacks SiteSetup.Port) (n H w u : ℕ) : Stacks Port
  | .inl j => base j
  | .inr .fuel => List.replicate (n^u) true
  | .inr .callCredit => List.replicate (2*H-1) true
  | .inr .choiceBudget => List.replicate (2*H*(n^u+w)) true
  | _ => []

def capped (base : Stacks SiteSetup.Port) (n d e w u : ℕ) (h : d+e<w) : Stacks Port :=
  Function.update (Function.update (fueled base n (2^e) w u) bucketLogPort (List.replicate e true))
    capPort (BurstRAM.wordBits (SuccessorParameters.capWord d e w h))

end RAMTape.ProcessorPublic

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePublicGeometryPorts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading parsed public geometry into the arithmetic interpreter

The physical parser supplies the four unary parameters and its zero-bit
template. The converter writes the four public operands of the ISA bank,
copies the template into its persistent word, and initializes its padded
register words and empty private log. The existing processor stacks are
available throughout the expression evaluation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.PublicGeometry.Physical

open BurstRAM LiveProgram PublicExprMachine

/-- Joint bank of parsed processor data and the four-public-input arithmetic interpreter. -/
abbrev Port (r : ℕ) := ProcessorPublic.Port ⊕ ISA.Port r 4

end RAMTape.PublicGeometry.Physical

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePublicOperandStartup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.LiveProgram.instAddPublicExpr _root_.OAI.Computability.VPVNP.LiveProgram.instMulPublicExpr _root_.OAI.Computability.VPVNP.LiveProgram.instOfNatPublicExpr _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the live table's public operands from the original site input

The geometry parser, word initialization and expression interpreter form one
fixed finite control. It retains the processor's record fields and leaves the
operand vector at the front of its arithmetic register bank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.PublicOperandStartup

open BurstRAM LiveProgram RAMLayout ProcessorInput PublicExprMachine

variable {k : ℕ}

/-- Port bank of the physical geometry parser and the register file sized for the expression
vector. -/
abbrev Source (expr : Fin k → PublicExpr) := PublicGeometry.Physical.Port (registerCount expr)

end RAMTape.PublicOperandStartup

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePublicOperandPorts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.LiveProgram.instAddPublicExpr _root_.OAI.Computability.VPVNP.LiveProgram.instMulPublicExpr _root_.OAI.Computability.VPVNP.LiveProgram.instOfNatPublicExpr _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing the evaluated public operands in the actual processor bank

The first arithmetic registers are the instruction interpreter's public-word
ports. The arithmetic program reads and writes those ports directly. Its
temporary registers and the retained input fields have separate labels.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.PublicOperandStartup

open BurstRAM LiveProgram RAMLayout ProcessorInput PublicExprMachine

variable {k : ℕ}

/-- Port space combining the site interpreter and the arithmetic source of its public operands. -/
abbrev Port (r : ℕ) (expr : Fin k → PublicExpr) := SiteProcessor.Port r k ⊕ Source expr

end RAMTape.PublicOperandStartup

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeSiteProcessorPorts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.LiveProgram.instAddPublicExpr _root_.OAI.Computability.VPVNP.LiveProgram.instMulPublicExpr _root_.OAI.Computability.VPVNP.LiveProgram.instOfNatPublicExpr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical port names shared by the live processor passes

The call loop reads the same fuel and cost stacks prepared by the parser and the same two
cut words just checked by the guard. Separate stacks hold the predecessor records, the
unconsumed incident vector, and the read-only slot count needed by the sorting pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteProcessorPorts
set_option synthInstance.maxSize 10000

open BurstRAM LiveProgram

variable {k : ℕ}

/-- Full site bank combining operand initialization and native execution with guard and sorting
workspaces. -/
abbrev Port (r : ℕ) (expr : Fin k → PublicExpr) :=
  PublicOperandStartup.Port r expr ⊕ (SiteCutBank.Aux ⊕ SitePost.Port)

end RAMTape.SiteProcessorPorts

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationLeafStartup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
open RAMTape.SiteProcessorPorts

variable {d e w k r : ℕ}

/-- The private stack ports of a site processor with `r` machine registers and `k` public
operand positions. -/
abbrev Port (r k : ℕ) := SiteProcessorPorts.Port r (expr k)

end PairSimulation.LeafStartup

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable (base stride : ℕ) {e e' : X.packingData.Motif × Fin 4}

section Incidences

open NetworkKernel PackingData ShrinkMotif

variable {b pad : ℕ} (layout : Bool) (subdiv : Fin 4 → ℕ)
variable (widths : X.packingData.Motif → Bool × Fin 4 → ℕ)
variable {next : Equiv.Perm (X.Base × BitWord (packingTagBits (2 ^ a)))}
variable (I : X.packingData.ShrinkIndex layout subdiv next (2 ^ b) pad) (hpos : ∀ t, 0 < subdiv t)

/-- The party reading an absorbed edge at the indicated end. -/
def party (layout : Bool) (t : Fin 4) : Bool → Fin 6
  | false => supply.src (!layout,t)
  | true => supply.dst (!layout,t)

end Incidences

end PairSimulation.ShrinkHiddenSlots

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingFrames
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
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

/-- Bit offset of a subdivision in its unsplit word. -/
def start (b q : ℕ) (j : Fin q) : ℕ := ((List.ofFn (splitWidth b q)).take j.val).sum

theorem bit_position (b q : ℕ) (pos : 0 < q) (j : Fin q) (i : Fin (splitWidth b q j)) :
    (sliceBits b q pos ⟨j, i⟩).val = start b q j + i.val := by
  rw [sliceBits_offset]
  simp [start, ← Fin.ofFn_take_eq_take_ofFn j.isLt.le, List.sum_ofFn, Fin.take]

theorem end_le (b q : ℕ) (pos : 0 < q) (j : Fin q) :
    start b q j + splitWidth b q j ≤ b := by
  let ws := List.ofFn (splitWidth b q)
  have hi : j.val < ws.length := by simp [ws]
  have full : ws.sum = b := List.sum_ofFn.trans (sum_splitWidth b q pos)
  have pieces := congrArg List.sum (List.take_append_drop (j.val + 1) ws)
  rw [List.sum_append, List.sum_take_succ _ _ hi, full] at pieces
  change (ws.take j.val).sum + splitWidth b q j ≤ b
  rw [show ws[j.val] = splitWidth b q j from List.getElem_ofFn ..] at pieces
  omega

end PairSimulation.ShrinkSurvivingFrames

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingBuffer
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reassembling a surviving wire in private memory

Writing the numbered subdivisions at their frame offsets stores the entire
unsplit word, including when some subdivisions have width zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingBuffer

open BurstRAM Compression Compression.ShrinkPayload ShrinkSurvivingFrames
open scoped Fin.CommRing

variable {w : ℕ}

theorem slice_eq (b q : ℕ) (pos : 0 < q) (word : Fin b → Bool) (j : Fin q) :
    List.ofFn (sliceWords b q pos word j) =
      ((List.ofFn word).drop (start b q j)).take (splitWidth b q j) := by
  have h := end_le b q pos j
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, List.length_drop]
    omega
  · intro i hi _
    have bound : i < splitWidth b q j := by simpa using hi
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    change word (sliceBits b q pos ⟨j, ⟨i, bound⟩⟩) = word _
    exact congrArg word (Fin.ext (bit_position b q pos j ⟨i, bound⟩))

end PairSimulation.ShrinkSurvivingBuffer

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

/-- Runtime heads and dimensions of the retained shrinking tables. -/
structure Inputs where
  /-- Dense motif ordinal indexing both the absolute CD lookup and the four role-specific
  interval records. -/
  dense : Expr
  /-- Head of the table mapping each dense motif ordinal to its original CD arc number. -/
  absoluteHead : Expr
  /-- Head of the inverse sorted-slot table indexed by a surviving arc number and endpoint
  orientation. -/
  inverseHead : Expr
  /-- Number of remaining lanes used to split and reassemble the absolute CD arc address. -/
  lanes : Expr
  /-- Count of old base arcs used to displace a surviving arc's base number by its role
  ordinal. -/
  oldBases : Expr
  /-- Start of the dense motif-by-role records containing the subdivision interval frames. -/
  intervalHead : Expr

/-- Read the original CD arc number at the dense motif's entry in the absolute-index table. -/
def Inputs.absolute (H : Inputs) : Expr := .load (H.absoluteHead.add H.dense)

/-- Dense ordinal and role address the interval bank. Its header includes
two totals, two singleton cells and two subdivision columns. -/
def Inputs.frame (H : Inputs) (subdiv : Fin 4 → ℕ) (t : Fin 4) (j : Fin (subdiv t)) : Expr :=
  let id := (H.dense.mul (.lit 4)).add (.lit t.val)
  let base := H.intervalHead.add (id.mul (.lit (5 + 7 * ∑ i, subdiv i)))
  base.add (.lit (5 + 2 * subdiv t + 3 * j.val))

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

/-- Common runtime parameters of the column. The node and private destination
are supplied by the enclosing map job. -/
structure Inputs where
  /-- Runtime heads and dimensions used to recover the surviving endpoint's port and
  subdivision frame. -/
  tables : ShrinkSurvivingPointers.Inputs
  /-- Argument-arena geometry and incidence columns of the state containing the subdivided
  endpoint. -/
  half : ShrinkOldHalves.Physical.Header
  /-- DFS node expression selecting the private packet that contains this endpoint's
  subdivision. -/
  node : Expr
  /-- Private base expression of the unsplit supply word being reconstructed. -/
  destination : Expr

end PairSimulation.ShrinkSurvivingColumn

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationLeafScalarStartup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initializing all scalar stacks of the actual auxiliary RAM

Starting at the first allocation row, the only data-dependent inputs are
the real source registers, the arena base and capacity. The resulting
private memory function is determined on every address. The incident
stack is empty for the ensuing half-wire copy.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LeafStartup

open BurstRAM PrivateRAM RAMTape PrimedCounter.GuessWord
open scoped Fin.CommRing

set_option synthInstance.maxSize 10000

variable {n a H s w d e p r k : ℕ}
variable (hw : 2 ≤ w)
  (hc : 2^d*2^e < 2^w)
  (v : CursorNetwork.Position d)

/-- A private stack port of the concrete leaf site processor with 52 registers and 34 public
operands. -/
abbrev ScalarPort := LeafStartup.Port 52 34

end PairSimulation.LeafStartup

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyVisitAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Addresses accessed by the greedy record reader

Every forbidden operand is fetched in two reads, first from the pointer row
and then from the addressed cell. The search repeats those reads from the
same first pointer. At the end it reads the two header words and writes the
chosen value to the destination named in the header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport

variable {w : ℕ}

abbrev PointerReads (m : Memory w) (rd : ℕ → Prop) (ptr : Word w) (n : ℕ) :=
  ∀ j < n, rd (advance ptr j).val ∧ rd (m (advance ptr j).val).val

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshScheduledRuns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Source runs of the physical degree-refresh calendar

The external segments, internal term choice, selected supplies, expander
records and final lane-zero outputs run in order in the same memory. The
decomposition identifies every report of the complete refresh with the
corresponding finite recipe's source table, operand bank and tape.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open BurstRAM Schedule Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry

namespace PortRefresh.Scheduled

open LevelRecipe NewSlots Allocation
open scoped Fin.CommRing

variable {w a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g))
  (E : RegularArcGraph (Fin (2^a)) dH)
  (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a)
  (hd : dH+1 ≤ 2^a₀)
  (ties : Fin t ≃ Tie (2^a))
  (start stride : ℕ)

/-- Compile the input and refreshed degree exponents, expander degree, tie count, record stride
and selector bit count into the stage recipe. -/
abbrev shape := (⟨a,a₀,dH,t,stride,F.selectorBits⟩ : LevelRecipe.Shape)

end PortRefresh.Scheduled
end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledSlotRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Charged work of the complete shrinking slot program

The seven preparation segments, nine slot and incidence segments, and six
canonical copy segments form the 22 visits of the fixed slot plan.
The copy also applies to the output of a port refresh.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledRates

open Compression BurstRAM SlotLevel ShrinkSlots

variable {w : ℕ}

/-- Coefficient per packed site, including the temporary owner holes, zeroed
counters, lane-lifted incidence columns and the six transfers. -/
def slotRate (s : Shape) :=
  let U := 4*s.oldDegree*(2^s.colors*s.oldDegree)*(∑ t, s.subdivisions t)
  30+26*U+20*pad s+44*s.newDegree

open Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion

end CompressorRecords.ScheduledRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PhysicalPaths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Length of a complete descriptor history on a binary input tape -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords BurstRAM DyadicBudget Filter Algorithms.SubexponentialSAT
open scoped Classical
noncomputable section

/-- Include call boundaries and the end marker. This encoding supports
empty choice tapes even when consecutive deterministic calls occur. -/
def pathCode (bits : List (List Bool)) := Encoding.encodeList id bits

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial bit-tape reads of the finite motif table coordinates -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code Carry Strip VPVNP StackInterpreter
noncomputable section

def digit (a : ℕ) (q : Bool × Label (Fin (2^a))) : Label (Fin (2^(a+1))) :=
  ⟨⟨q.1.toNat + 2*q.2.val.val,by
    have h := q.2.val.isLt
    have b := Bool.toNat_le q.1
    rw [pow_succ]; omega⟩⟩

end
end OAI.Computability.MultitapeWeakETH.MotifFields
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

abbrev prev (t : ℕ) (i : I) := BlockHistory.previous (Uses touch) t i

abbrev Edge := {p : Port touch // ∃ u : Fin V, prev touch p.1.val p.2.val = some u.val}

namespace Edge
variable {touch}
def dst (e : Edge touch) : Fin V := e.val.1
def key (e : Edge touch) : I := e.val.2.val
def src (e : Edge touch) : Fin V := e.property.choose

theorem previous (e : Edge touch) : prev touch e.dst.val e.key = some e.src.val := e.property.choose_spec
theorem at_dst (e : Edge touch) : e.key ∈ touch e.dst := e.val.2.property
end Edge

def edgeEquiv : Edge touch ≃ Fin (Fintype.card (Edge touch)) := Fintype.equivFin _

def network (width : I → ℕ) (input output : Fin (n ⌈/⌉ b) ↪ Fin V) : Network n b where
  vertices := V
  edges := Fintype.card (Edge touch)
  src e := ((edgeEquiv touch).symm e).src
  dst e := ((edgeEquiv touch).symm e).dst
  width e := width ((edgeEquiv touch).symm e).key
  input := input
  output := output

variable (width : I → ℕ) (input output : Fin (n ⌈/⌉ b) ↪ Fin V)

local notation "G" => network touch width input output

/-- A stage may inspect its incoming blocks and external bits and choose its outgoing blocks. -/
abbrev Stage := (v : Fin V) → Local touch width v → Local touch width v →
  ((G).localBits input v → Bool) → ((G).localBits output v → Bool) → Prop

end
end OAI.Computability.MultitapeWeakETH.TraceNetwork
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PhysicalEpoch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

structure PhaseAgrees (cells : M.Tapes → Set ℤ) (p q : Phase M) : Prop where
  flag : stopped p = stopped q
  cfg : AgreesOn cells (config p) (config q)

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PinBudget
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

def rowPin (fits : L ≤ n) (high : Fin (2^(n-L))) (low : A → Fin (2^L))
    (z : A → Fin 4 → Word n) (target : A → Fin 4 → Fin (2^n)) (v : Site G N) (x : A) : Pin G v :=
  pinFor G (residueWord n (joinPayload n L fits (high,low x))) (errorMasks b (z x) (target x)) v

end
end OAI.Computability.MultitapeWeakETH.FoldedNetwork
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationMapResidentRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The number of map occurrences at each packed site. -/
abbrev capacity (a : ℕ) := ShrinkResidentLayout.rowCapacity a true

end PairSimulation.MapResidentRows

end

end VPVNP
end Computability
end OAI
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

variable {k : Type}
  [_root_.Field k]
  {S : BlockSchedule k}
  (B : S.Templates)
  (i : Fin S.steps)
  {g w : ℕ}
  (base : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  (positions blocks n cur : ℕ)
  (mem : Memory w)

variable (p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w)

theorem term_count_le {endPtr count limit : ℕ} (h : endPtr + 2*count + count*10 < limit) : count ≤ limit := by omega

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TraceSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypePin _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeRaw _root_.OAI.Computability.MultitapeWeakETH.FoldedNetwork.instFintypeVarying _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed trace schedule, its clock and its network bounds -/

namespace OAI.Computability.MultitapeWeakETH.PhysicalBlocks

open scoped Classical
noncomputable section

variable (M : Machine)

variable (n b T : ℕ)

attribute [local instance] OAI.Computability.MultitapeWeakETH.PhysicalBlocks.instFintypeTapes_1
def traceNetwork (base : ℕ → M.Tapes → ℤ) : Network n b :=
  TraceNetwork.network (schedule M n b T base) (fun _ => widthFactor M * b)
    (inVertex n b T) (outVertex n b T)

end
end OAI.Computability.MultitapeWeakETH.PhysicalBlocks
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
open PhaseRecipe NewSlots OperandInputs PairSimulation PairSimulation.NodeArguments MapLookup
open MotifSelector MotifConversion SpectralGeometry
open scoped Fin.CommRing

variable {D d₀ dH t bits : ℕ}

/-- A source or target endpoint field of a demand tie or a directed expander supply incidence. -/
abbrev FieldId (D dH : ℕ) := LabelField (Tie D) (Fin D × Fin dH)

end CompressorRecords.PortRefresh.MapFrameFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_VariableSetup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building the actual padded inputs from the canonical formula alone -/

namespace OAI.Computability.MultitapeWeakETH.VariableSetup

open IntegerMultiplication Code Bits Strip Carry DyadicBudget VariableClock
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse
open scoped Classical
noncomputable section

abbrev Case := (n : ℕ) × {F : SAT.CNF (Fin n) // SAT.WidthAtMost 3 F}

def input (i : Case) := Encoding.encodeCNF i.2.val
def base (i : Case) := 1+i.1+(input i).length

def charge (cut K d q : ℕ) (i : Case) := base i+2^(exponent cut K d q i.1)

theorem input_le (cut K d q : ℕ) : Dom (charge cut K d q) (fun i => (input i).length) :=
  (Dom.base _).mono (fun i => (Nat.le_add_left _ (1+i.1)).trans (Nat.le_add_right _ _))

def raw (i : Case) := ExecCNF.normalize SAT.Literal.negate (ExecQuantitativeSparsify.formulaList i.2.val)

end
end OAI.Computability.MultitapeWeakETH.VariableSetup
end


