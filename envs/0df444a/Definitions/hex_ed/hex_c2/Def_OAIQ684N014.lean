-- Prove2me | Definitions.hex_ed.hex_c2.Def_OAIQ684N014
-- name    : OAIQ684N014
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:30:15.719386+00:00
-- url     : https://prove2.me/theorems/edc2eaef-be6c-54db-8710-daddde66bbc0
-- title:
--   Definitions bundle OAIQ684N014 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 739 declarations of OpenAI's Lean: 268 definitions, 18 inductive types or structures, 1 instance and 452 theorems. The definitions and types are `OAI.Computability.NearSquareRoot.CRTTable.capacity`, `OAI.Computability.NearSquareRoot.CRTTable.fieldDesc`, `OAI.Computability.NearSquareRoot.CRTTable.volume`, `OAI.Computability.NearSquareRoot.ChunkFallback.schoolbook`, `OAI.Computability.NearSquareRoot.Controlled.ChunkSwap.view`, `OAI.Computability.NearSquareRoot.Controlled.Effective.BeadSwap`, `OAI.Computability.NearSquareRoot.Controlled.Effective.RectangleProgram`, `OAI.Computability.NearSquareRoot.Controlled.Effective.Stock`, `OAI.Computability.NearSquareRoot.Controlled.Effective.rectContract`, `OAI.Computability.NearSquareRoot.Controlled.PositionCmd.SwapCase`, `OAI.Computability.NearSquareRoot.Controlled.PositionCmd.SwapCase.cost`, `OAI.Computability.NearSquareRoot.Controlled.PositionPreparation.execute`, `OAI.Computability.NearSquareRoot.Controlled.PositionPreparation.executeRound`, `OAI.Computability.NearSquareRoot.Controlled.PositionPreparation.nativeBorrow`, `OAI.Computability.NearSquareRoot.Controlled.PositionPreparation.nativeBoth`, `OAI.Computability.NearSquareRoot.Controlled.PositionPreparation.roundSpec`, `OAI.Computability.NearSquareRoot.Controlled.PositionPreparation.runTables`, `OAI.Computability.NearSquareRoot.Controlled.PositionPreparation.runTail`, `OAI.Computability.NearSquareRoot.Controlled.PositionPreparation.transposition`, `OAI.Computability.NearSquareRoot.Controlled.PositionProgram.OpFamily`, `OAI.Computability.NearSquareRoot.Controlled.PositionProgram.TableShape.key`, `OAI.Computability.NearSquareRoot.Controlled.PositionProgram.TableShape.stream`, `OAI.Computability.NearSquareRoot.Controlled.PositionProgram.WellFormed`, `OAI.Computability.NearSquareRoot.Controlled.PositionProgram.directed`, `OAI.Computability.NearSquareRoot.Controlled.PositionProgram.packedRead`, `OAI.Computability.NearSquareRoot.Controlled.PositionProgram.run`, `OAI.Computability.NearSquareRoot.Controlled.PositionProgram.tableHeader`, `OAI.Computability.NearSquareRoot.Controlled.PositionProgram.tableRegime`, `OAI.Computability.NearSquareRoot.Controlled.PositionProgram.tailPair`, `OAI.Computability.NearSquareRoot.Controlled.Reflections.seen`, `OAI.Computability.NearSquareRoot.Controlled.ReservePack.cells`, `OAI.Computability.NearSquareRoot.Controlled.ReservePack.grouped`, `OAI.Computability.NearSquareRoot.Controlled.ReservePack.localData`, `OAI.Computability.NearSquareRoot.Controlled.ReservePack.packedCells`, `OAI.Computability.NearSquareRoot.Controlled.ReservePack.raw`, `OAI.Computability.NearSquareRoot.Controlled.ReservePack.restoreRulers`, `OAI.Computability.NearSquareRoot.Controlled.ReservePack.volume`, `OAI.Computability.NearSquareRoot.Controlled.ReserveProgram.applyPair`, `OAI.Computability.NearSquareRoot.Controlled.ReserveProgram.encode`, `OAI.Computability.NearSquareRoot.Controlled.ReserveProgram.inverseTable` and 246 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `FiniteFourier_PrimeCommonChartAgreement`, `FiniteFourier_PrimeEndpointFactor`, `NearSquareRoot_CRTControlledCross`, `NearSquareRoot_CRTControlledEffectiveRect`, `NearSquareRoot_CRTControlledEffectiveRectPrep`, `NearSquareRoot_CRTControlledEffectiveRectangle`, `NearSquareRoot_CRTControlledEffectiveTemplate`, `NearSquareRoot_CRTControlledEffectiveXor`, `NearSquareRoot_CRTControlledElementaryRun`, `NearSquareRoot_CRTControlledFlatGate`, `NearSquareRoot_CRTControlledFlatGateKey`, `NearSquareRoot_CRTControlledFlatNumber`, `NearSquareRoot_CRTControlledFlatSwapKey`, `NearSquareRoot_CRTControlledMask`, `NearSquareRoot_CRTControlledPrefixCommand`, `NearSquareRoot_CRTControlledPrefixFlatten`, `NearSquareRoot_CRTControlledPrefixStage`, `NearSquareRoot_CRTControlledRepair`, `NearSquareRoot_CRTControlledReserveAddress`, `NearSquareRoot_CRTControlledReserveCompiler`, `NearSquareRoot_CRTControlledReserveConjugate`, `NearSquareRoot_CRTControlledReserveIndex`, `NearSquareRoot_CRTControlledReserveMiddle`, `NearSquareRoot_CRTControlledReserveMoves`, `NearSquareRoot_CRTControlledReserveNative`, `NearSquareRoot_CRTControlledReservePack`, `NearSquareRoot_CRTControlledReserveRulers`, `NearSquareRoot_CRTControlledReserveShort`, `NearSquareRoot_CRTControlledReserveShortTape`, `NearSquareRoot_CRTControlledReserveSmall`, `NearSquareRoot_CRTControlledReserveSmallTape`, `NearSquareRoot_CRTControlledReserveTile`, `NearSquareRoot_CRTControlledResidues`, `NearSquareRoot_CRTControlledRotate`, `NearSquareRoot_CRTControlledRow`, `NearSquareRoot_CRTControlledThree`, `NearSquareRoot_CRTControlledTrimmed`, `NearSquareRoot_CRTPositionChunkSwap`, `NearSquareRoot_CRTPositionChunkView`, `NearSquareRoot_CRTPositionCompilation`, `NearSquareRoot_CRTPositionCompiledAction`, `NearSquareRoot_CRTPositionDescriptor`, `NearSquareRoot_CRTPositionDescriptorEval`, `NearSquareRoot_CRTPositionDispatchSum`, `NearSquareRoot_CRTPositionEvaluation`, `NearSquareRoot_CRTPositionFourCommandSwaps`, `NearSquareRoot_CRTPositionLayerTable`, `NearSquareRoot_CRTPositionNativeOp`, `NearSquareRoot_CRTPositionPackedDispatch`, `NearSquareRoot_CRTPositionPreparation`, `NearSquareRoot_CRTPositionProgram`, `NearSquareRoot_CRTPositionProgramGates`, `NearSquareRoot_CRTPositionProgramGather`, `NearSquareRoot_CRTPositionProgramLift`, `NearSquareRoot_CRTPositionProgramNative`, `NearSquareRoot_CRTPositionProgramPassAction`, `NearSquareRoot_CRTPositionProgramPasses`, `NearSquareRoot_CRTPositionProgramRowTransport`, `NearSquareRoot_CRTPositionProgramStream`, `NearSquareRoot_CRTPositionProgramTable`, `NearSquareRoot_CRTPositionProgramTableHeader`, `NearSquareRoot_CRTPositionProgramTableRate`, `NearSquareRoot_CRTPositionProgramTableRawRate`, `NearSquareRoot_CRTPositionReadRows`, `NearSquareRoot_CRTPositionRoundAction`, `NearSquareRoot_CRTPositionRowCommandRaw`, `NearSquareRoot_CRTPositionRowCommandScan`, `NearSquareRoot_CRTPositionSingletonStage`, `NearSquareRoot_CRTPositionTableAction`, `NearSquareRoot_CRTPositionTailTable`, `NearSquareRoot_CRTTableCoefficients`, `NearSquareRoot_CRTTableElimination`, `NearSquareRoot_CRTTablePrefixProgram`, `NearSquareRoot_FixedCandidateAdmissible`, `NearSquareRoot_FixedCandidateArrays`, `NearSquareRoot_FixedCandidateBoxCutoff`, `NearSquareRoot_FixedCandidateCRTBatchKernel`, `NearSquareRoot_FixedCandidateCRTBudgetNative`, `NearSquareRoot_FixedCandidateCRTCloth`, `NearSquareRoot_FixedCandidateCRTHalfStageModel`, `NearSquareRoot_FixedCandidateCRTJoint`, `NearSquareRoot_FixedCandidateCRTJointBudget`, `NearSquareRoot_FixedCandidateCRTKernelCases`, `NearSquareRoot_FixedCandidateCRTSweep`, `NearSquareRoot_FixedCandidateEffectiveInterface`, `NearSquareRoot_FixedCandidateFrame`, `NearSquareRoot_FixedCandidateJointParameters`, `NearSquareRoot_FixedCandidateNativeFiles`, `NearSquareRoot_FixedLayerSweep`, `NearSquareRoot_FixedLayerTickets`, `NearSquareRoot_FixedLayerWalshTemplate`, `NearSquareRoot_InterchangeBeadConvert`, `NearSquareRoot_InterchangeCalls`, `NearSquareRoot_InterchangeDependentStars`, `NearSquareRoot_InterchangeFatRecursion`, `NearSquareRoot_InterchangeOpcode`, `NearSquareRoot_InterchangeOpcodeCodec`, `NearSquareRoot_InterchangeOpcodeTypes`, `NearSquareRoot_InterchangePackedRequest`, `NearSquareRoot_InterchangePivot`, `NearSquareRoot_InterchangeROMAffineModulus`, `NearSquareRoot_InterchangeROMBinaryBudget`, `NearSquareRoot_InterchangeROMBinaryHaloAuto`, `NearSquareRoot_InterchangeROMBinaryHaloRip`, `NearSquareRoot_InterchangeROMBinaryHeader`, `NearSquareRoot_InterchangeROMBinaryInterface`, `NearSquareRoot_InterchangeROMBinaryParts`, `NearSquareRoot_InterchangeROMBinaryRequest`, `NearSquareRoot_InterchangeROMBinarySelectedCore`, `NearSquareRoot_InterchangeROMBinaryWidth`, `NearSquareRoot_InterchangeROMFamily`, `NearSquareRoot_InterchangeROMFrame`, `NearSquareRoot_InterchangeROMFrontBound`, `NearSquareRoot_InterchangeROMLeaf`, `NearSquareRoot_InterchangeRationalVerifier`, `NearSquareRoot_InterchangeRequestHeader`, `NearSquareRoot_InterchangeSlots`, `NearSquareRoot_InterchangeSpecialization`, `NearSquareRoot_InterchangeStarCompile`, `NearSquareRoot_InterchangeStarFamily`, `NearSquareRoot_InterchangeStarGather`, `NearSquareRoot_InterchangeStarOrder`, `NearSquareRoot_InterchangeTriangular`, `NearSquareRoot_KernelAutomatonAdd`, `NearSquareRoot_KernelAutomatonCompose`, `NearSquareRoot_KernelBinaryTemplate`, `NearSquareRoot_KernelComputableTemplateSearch`, `NearSquareRoot_KernelComputableWidthCheck`, `NearSquareRoot_KernelFrequencyStage`, `NearSquareRoot_KernelPassAxes`, `NearSquareRoot_KernelPassBridge`, `NearSquareRoot_KernelPassCertificate`, `NearSquareRoot_KernelPassCharged`, `NearSquareRoot_KernelPassChargedLabels`, `NearSquareRoot_KernelPassCorrectedBatch`, `NearSquareRoot_KernelPassCutoff`, `NearSquareRoot_KernelPassEndpointPair`, `NearSquareRoot_KernelPassEndpoints`, `NearSquareRoot_KernelPassFactors`, `NearSquareRoot_KernelPassFreeGeometry`, `NearSquareRoot_KernelPassFrequency`, `NearSquareRoot_KernelPassGeometry`, `NearSquareRoot_KernelPassLabelBank`, `NearSquareRoot_KernelPassLabelRepair`, `NearSquareRoot_KernelPassMix`, `NearSquareRoot_KernelPassOuterCorrection`, `NearSquareRoot_KernelPassPartial`, `NearSquareRoot_KernelPassRational`, `NearSquareRoot_KernelPassRectBinary`, `NearSquareRoot_KernelPassRectBudget`, `NearSquareRoot_KernelPassRectCharged`, `NearSquareRoot_KernelPassRectFree`, `NearSquareRoot_KernelPassRectPencil`, `NearSquareRoot_KernelPassRectSpectrum`, `NearSquareRoot_KernelPassRectSum`, `NearSquareRoot_KernelPassRepairAssembly`, `NearSquareRoot_KernelPassStageFrequency`, `NearSquareRoot_KernelPencilDyadicMix`, `NearSquareRoot_KernelPencilSpectralTable`, `NearSquareRoot_KernelScaleIndex`, `NearSquareRoot_KernelScaleLayout`, `NearSquareRoot_KernelScaleRecord`, `NearSquareRoot_KernelScaleStream`, `NearSquareRoot_KernelSelectorDecode`, `NearSquareRoot_NamedPackedRate`, `NearSquareRoot_PhysicalWalshAgendaOps`, `NearSquareRoot_PhysicalWalshBase`, `NearSquareRoot_PhysicalWalshCompileDispatch`, `NearSquareRoot_PhysicalWalshCompileSelected`, `NearSquareRoot_PhysicalWalshContext`, `NearSquareRoot_PhysicalWalshGatherAccuracy`, `NearSquareRoot_PhysicalWalshGatherProgram`, `NearSquareRoot_PhysicalWalshGrid`, `NearSquareRoot_PhysicalWalshGridLeaves`, `NearSquareRoot_PhysicalWalshGrouped`, `NearSquareRoot_PhysicalWalshNode`, `NearSquareRoot_PhysicalWalshNodeGuard`, `NearSquareRoot_PhysicalWalshNodeMachine`, `NearSquareRoot_PhysicalWalshNodeRate`, `NearSquareRoot_PhysicalWalshNodeRouteIO`, `NearSquareRoot_PhysicalWalshNodeSpec`, `NearSquareRoot_PhysicalWalshPieceExecution`, `NearSquareRoot_PhysicalWalshPositionCloth`, `NearSquareRoot_PrecisionActualWalshRow`, `NearSquareRoot_PrecisionDigitCloth`, `NearSquareRoot_PrecisionEffectiveFactor`, `NearSquareRoot_PrecisionEffectiveTemplate`, `NearSquareRoot_PrecisionGrid`, `NearSquareRoot_PrecisionGridDigits`, `NearSquareRoot_PrecisionGridQuantization`, `NearSquareRoot_PrecisionRecordArithmetic`, `NearSquareRoot_ProductMatrixLayers`, `NearSquareRoot_ScheduleChunkFallback`, `NearSquareRoot_ScheduleRegisterSelectRoute`, `NearSquareRoot_ScheduleRegisterTable`, `NearSquareRoot_ScheduleSchoolIO`, `NearSquareRoot_ScheduleSchoolPrograms`, `NearSquareRoot_ScheduleSchoolStack`, `NearSquareRoot_ScheduleSchoolStep`, `NearSquareRoot_ScheduleSchoolbook`, `NearSquareRoot_ScheduleStagingControl`, `NearSquareRoot_ScheduleStagingOpen`, `NearSquareRoot_ScheduleStagingOuter`, `NearSquareRoot_ScheduleStagingOuterOutput`, `NearSquareRoot_ScheduleStagingProtection`, `NearSquareRoot_ScheduleStagingSerialize`.
--
--   **Imports.** It imports the published bundles `Def_OAIIntMulTapeModel`, `Def_OAIIntMulTapes`, `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002` and `Def_OAIQ684E003`; the bundles `OAIQ684N005`, `OAIQ684N006`, `OAIQ684N007`, `OAIQ684N008` and `OAIQ684N009` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N018`, `OAIQ684N020` and `OAIQ684N021`; the statements `OAI_Computability_NearSquareRoot_FixedPoint_preparedSynchronizedPhasePass`, `OAI.Computability.NearSquareRoot.FixedPoint.preparedSynchronizedPhasePass_q684`, `OAI_Computability_NearSquareRoot_PhysicalWalshCompile_Dispatch_primrec_dimensions` and `OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.primrec_dimensions_q684`; the proofs of `OAI_Computability_NearSquareRoot_PhysicalWalshCompile_Dispatch_primrec_dimensions` and `OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.primrec_dimensions_q684`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory at commit 3344da5

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Finite
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_dc.hex_68.Def_OAIQ684N005
import Definitions.hex_93.hex_de.Def_OAIQ684N006
import Definitions.hex_1e.hex_49.Def_OAIQ684N007
import Definitions.hex_a5.hex_b2.Def_OAIQ684N008
import Definitions.hex_cf.hex_95.Def_OAIQ684N009

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCommonChartAgreement
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform spectator coordinates for the ordinary prime queries

CNumbering the distinguished coordinates other than `j` by `j.succAbove`
identifies the common-kernel chart with the physical chart of the endpoint
factorization. In this ordering all query indices use the same address type.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {ℓ m : ℕ} {C J U E L : Type*}

/-- The two ordinary kernels agree after any bijection on the spectator
index, because the spectator only contributes an equality test. -/
theorem primeCommonKernel_reindex_spectator {K T T' : Type*} [CommRing K]
    [NeZero ℓ] [Invertible (ℓ : K)] [Fintype C] [AddCommGroup E] [Module (ZMod ℓ) E]
    {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) (B : E →ₗ[ZMod ℓ] E →ₗ[ZMod ℓ] ZMod ℓ)
    (a : (ZMod ℓ)ˣ) (D : ℕ) (e : T ≃ T') :
    let r := (Equiv.refl ((C → E) × (C → E))).prodCongr e
    (primeCommonKernel (C := C) (T := T') hζ B a D).submatrix r r =
      primeCommonKernel (T := T) hζ B a D := by
  ext o i
  classical
  change (if e i.2 = e o.2 then _ else (0 : K)) = _
  rw [show e i.2 = e o.2 ↔ i.2 = o.2 from e.injective.eq_iff]
  rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeEndpointFactor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Separation of the free-rectangle query kernel

In charts adapted to the input and output summation spaces, the cross phase
splits into two Fourier phases and a phase of the coset representatives.
The input and output chirps on the distinguished digit depend only on those
representatives. They can therefore be included in the intervening monomial.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {ℓ : ℕ} {V C : Type*} [Fintype C] [AddCommGroup V] [Module (ZMod ℓ) V]

variable {K H P S T U : Type*} [CommRing K] [NeZero ℓ] [Invertible (ℓ : K)]
variable [Fintype H] [Fintype P] [Fintype S] [Fintype T]
variable {ζ : K}

/-- Given the two residual-coordinate permutations, apply the Fourier kernels
of the two summation spaces only at the endpoints. The bridge is a zero-gate
scaled permutation. All assumptions on the phases are identities in the digit
field, so scalar specialization of the resulting formula is exact. -/
theorem primeCommonKernel_free_factor (hζ : IsPrimitiveRoot ζ ℓ)
    (B : LinearMap.BilinForm (ZMod ℓ) V) (a : (ZMod ℓ)ˣ) (D : ℕ)
    (x : H × S → PrimeCommonAddress C V U) (z : P × T → PrimeCommonAddress C V U)
    (s : S ≃ P × U) (t : T ≃ H × U)
    (f : H → H → ZMod ℓ) (g : P → P → ZMod ℓ) (r : S → T → ZMod ℓ)
    (auxX : H × S → ZMod ℓ) (auxZ : P × T → ZMod ℓ) (dX : S → ZMod ℓ) (dZ : T → ZMod ℓ)
    (hs : ∀ i, (x i).2 = (s i.2).2) (ht : ∀ o, (z o).2 = (t o.2).2)
    (hx : ∀ i, endpointSelfPair B (x i).1 = auxX i + dX i.2)
    (hz : ∀ o, endpointSelfPair B (z o).1 = auxZ o + dZ o.2)
    (hc : ∀ i o, endpointCrossPair B (x i).1 (z o).1 =
      f (t o.2).1 i.1 + g o.1 (s i.2).1 + r i.2 o.2) :
    let e := (↑(a⁻¹) : ZMod ℓ)
    let F : Matrix H H K := fun freq h => digitPhase hζ (e * f freq h)
    let G : Matrix P P K := fun p μ => digitPhase hζ (e * g p μ)
    let w := fun (o : P × T) =>
      let u := s.symm (o.1, (t o.2).2)
      (⅟(ℓ : K)) ^ (Fintype.card C * D) * digitPhase hζ (e * (r u o.2 - dX u - dZ o.2))
    let source := endpointPartial F S * Matrix.diagonal (fun i => digitPhase hζ (-e * auxX i))
    let dest := Matrix.diagonal (fun o => digitPhase hζ (-e * auxZ o)) * endpointPartial G T
    (primeCommonKernel hζ B a D).submatrix z x = dest * (endpointBridge s t w * source) := by
  classical
  intro e F G w source dest
  ext o i
  change (primeCommonKernel hζ B a D).submatrix z x o i =
    ((Matrix.diagonal (fun o => digitPhase hζ (-e * auxZ o)) * endpointPartial G T) *
      (endpointBridge s t w * (endpointPartial F S *
        Matrix.diagonal (fun i => digitPhase hζ (-e * auxX i))))) o i
  refine Eq.trans ?_ (endpoint_weighted_chain (endpointPartial G T) (endpointBridge s t w) (endpointPartial F S)
    (fun i => digitPhase hζ (-e * auxX i)) (fun o => digitPhase hζ (-e * auxZ o)) o i).symm
  rw [endpointPartial_bridge_partial_apply]
  simp only [Matrix.submatrix_apply, primeCommonKernel, hs, ht]
  by_cases h : (s i.2).2 = (t o.2).2
  · have hsi : s.symm ((s i.2).1, (t o.2).2) = i.2 := by rw [← h]; simp
    simp only [ite_eq_left h, w, hsi, endpointPair_quadratic, hx, hz, hc]
    -- Combine the five phases while keeping the common normalization outside the character.
    let ψ := digitPhase hζ
    let b := (↑(a⁻¹) : ZMod ℓ)
    let n := (⅟(ℓ : K)) ^ (Fintype.card C * D)
    let u := f (t o.2).1 i.1
    let v := g o.1 (s i.2).1
    let k := r i.2 o.2
    change n * ψ (b * (u + v + k - (auxX i + dX i.2) - (auxZ o + dZ o.2))) =
      ψ (-b * auxZ o) * ((ψ (b * v) * (n * ψ (b * (k - dX i.2 - dZ o.2)) * ψ (b * u))) *
        ψ (-b * auxX i))
    rw [show b * (u + v + k - (auxX i + dX i.2) - (auxZ o + dZ o.2)) =
      (-b * auxZ o) + b * v + b * (k - dX i.2 - dZ o.2) + b * u + (-b * auxX i) by ring]
    simp only [AddChar.map_add_eq_mul]
    ring
  · simp [h]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledRow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Eight shifts with an external control word

Only the two target/auxiliary chunks occupy dimensions of the row. The first argument of
the P192 eight-shift gadget is held fixed as part of the row program's input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Packed
noncomputable section

variable {A B : Type}

variable {H L i : ℕ}
noncomputable abbrev Row (H L i : ℕ) := Queue H L i × Queue H L i

attribute [local irreducible] Packed.order

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledRotate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rotation of a guarded address chunk from a virtual control word

The external control word is computed from each prefix. Reading the remote chunk from
the actual address permits a whole-chunk rotation with a signed displacement. Composing
these rotations and charged two-chunk interchanges carries out the eight-turn walk.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
open IntegerMultiplication.Code IntegerMultiplication.Loom IntegerMultiplication.Adic
open IntegerMultiplication.Packed IntegerMultiplication.Port

noncomputable section

variable {X : Type} {r : Regime X} {l : X → ℕ}
variable (H L i : X → ℕ) (shape : r.Has fun x => signs (H x) (L x) (i x))
variable (extentReady : r.Has (tally ∘ extent H L i))
variable (t : Turn) (ht : t.shift = 1 ∨ t.shift = -1)

include shape extentReady ht

omit shape extentReady ht

/-- Physical order of the two chunks in all the rows. -/
noncomputable abbrev rotationLayout (P G S : X → Tape) (x : X) :=
  Path (P x) (Qt H L i x) (G x) (Qt H L i x) (S x)

variable (P G S : X → Tape) (ρ : ℝ) {U : X → Type} (u : (x : X) → Series (U x))

noncomputable abbrev replaceRow {T : Type} {P G S : Tape} (a : SpanKey P G S T)
    (newRow : T × T) : SpanKey P G S T :=
  (a.1, newRow.1, a.2.2.1, newRow.2, a.2.2.2.2)

noncomputable abbrev sourceRow {T : Type} {P G S : Tape} (a : SpanKey P G S T) : T × T :=
  (a.2.1,a.2.2.2.1)

variable (hP : Told r P) (hG : Told r G) (hS : Told r S)
variable (guard : ∀ x j, j ∈ P x ++ G x ++ S x → j ≤ Net.Shuttle.base)
variable (hρ : 0 ≤ ρ)
variable (z : ∀ x, (u x).count ≤ l x)

include extentReady hP hG hS in
theorem rotationStation : Station r (rotationLayout H L i P G S) := by
  let q := (initiative H L i extentReady).valid
  exact hP.station.product (q.product (hG.station.product (q.product hS.station)))

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledRepair
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sparse tape repair for two chunks with an external control

Each addressed record is a pair of chunks. The control word is read from the current
row's descriptor. The sort compares full destination keys and only transports the
exceptional records, preserving all unmarked records.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Packed IntegerMultiplication.Strip
open IntegerMultiplication.Code IntegerMultiplication.Fix IntegerMultiplication.Loom
open IntegerMultiplication.Strip.Optic

noncomputable section

variable {X : Type} {r : Regime X} (H L i : X → ℕ)
variable (ctrl : (x : X) → Queue (H x) (L x) (i x))

attribute [local irreducible] repair 

set_option synthInstance.maxSize 1000


noncomputable def window {G S Q : Type} [DecidableEq Q] (q : Series Q) (g : Series G) (s : Series S) :
    File (q.cart (g.cart (q.cart s))) (Q × Q)
      (Series.one.cart (g.cart (Series.one.cart s))) :=
  let f := (File.look q).unite ((File.shade g).unite ((File.look q).unite (File.shade s)))
  f.selectCongr {
    toFun a := (a.1,a.2.2.1)
    invFun a := (a.1,(),a.2,())
    left_inv _ := rfl
    right_inv _ := rfl }

open Dims

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed XOR of a computed Boolean control vector

The virtual chunk encodes one Boolean per segment and has zero in every other
position. A polynomial-time program constructs its actual P192 badge. Supplying
this program to the two-chunk row operation gives simultaneous XOR at the
designated target bits, preserving all other address fields.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Packed IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
open IntegerMultiplication.Loom

noncomputable def maskBadge (v : Tally × Tally × List Bool) : Raw 2 :=
  Packed.flatten_ (zeroDigits v.1 ++ [0],
    v.2.2.map (fun b => zeroDigits v.2.1 ++ zeroDigits v.1 ++ [maskDigit b]), zeroDigits v.2.1)

theorem poly_maskBadge : Poly maskBadge := by
  have zd : Easy zeroDigits := by unfold zeroDigits; fun_prop
  have d : Easy maskDigit := Easy.finite maskDigit
  let part := fun v : Raw 2 × Bool => v.1 ++ [maskDigit v.2]
  have p : Easy part := by unfold part; fun_prop
  let input := fun v : Tally × Tally × List Bool => (zeroDigits v.2.1 ++ zeroDigits v.1, v.2.2)
  have setup : Easy input := by unfold input; fun_prop
  have body := setup.poly.compose (Poly.push [] false p.poly)
  let head := fun v : Tally × Tally × List Bool => zeroDigits v.1 ++ [0]
  let tail := fun v : Tally × Tally × List Bool => zeroDigits v.2.1
  have h : Easy head := by unfold head; fun_prop
  have t : Easy tail := by unfold tail; fun_prop
  exact (h.poly.pair (body.pair t.poly)).compose Packed.easy_flat.poly


end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledResidues
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing a scattered group of cross-chunk XORs

Low destination positions are grouped by residue modulo the guard width. Each group
occupies a single equally spaced guarded pair of chunks. The highest positions are
handled individually. Source selectors are read from an actual list on tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

theorem poly_selectBits : Code.Poly selectBits := by
  have h := (easy_cut (Easy.exchange (X := List Bool) (Y := Tally))).sndCompose.compose Benes.easyWordHead
  exact h.poly.push ([] : List Bool) ([] : Tally)

/-- Attach the actual source-bit lookup program to the prefix stream. -/
theorem selectedTrace {X : Type} {r : Regime X} {A : X → Type} {s : (x : X) → Series (A x)}
    (bits : (x : X) → A x → List Bool) (selectors : X → List Tally)
    (hb : Strip.Trace r s (fun x a => send (bits x a))) (hp : r.Has selectors) :
    Strip.Trace r s (fun x a => send (selectBits (bits x a, selectors x))) := by
  let signal := fun x (a : A x) => send (bits x a)
  let reg := onboard r signal hb.meter
  apply hb.tune
  have source : reg.Has (fun z : Sigma A => bits z.1 z.2) := onboard_hat signal hb.meter
  have indices : reg.Has (fun z : Sigma A => selectors z.1) := onboard_small signal hb.meter _ hp
  exact (source.pair indices).thenDo poly_selectBits

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledTrimmed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Controlled XOR on residue classes within two full-width chunks

Both physical chunks retain the slice beginning at residual offset `r`. The
high unused bits of the first chunk follow the original prefix. Its source
selectors are shifted by that many bits in the little-endian prefix trace.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Packed IntegerMultiplication.Adic
open IntegerMultiplication.Code IntegerMultiplication.Loom IntegerMultiplication.Strip

noncomputable section

noncomputable def trimSource {p i : ℕ} (top : ℕ) (src : Fin i → Option (Fin p))
    (a : Block 2 (p+top)) (j : Fin i) : Bool :=
  ((src j).map (fun q => prefixBit a (trimPort top q))).getD false

theorem castPrefixSymm {n m : ℕ} (e : n = m) (x : Block 2 m) (j : Fin n) :
    prefixBit ((castN 2 n m e).cast.symm x) j = prefixBit x (j.cast e) := by
  subst m
  rfl

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledCross
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A compiled residue pass between three contiguous chunks

In MSB order the chunks are source, destination and spectator. The bit numbering
inside each chunk is little-endian. Slots in the guarded row are stored in the
opposite order, which is accounted for by the selector on its input tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Packed IntegerMultiplication.Adic
open IntegerMultiplication.Code IntegerMultiplication.Loom IntegerMultiplication.Strip

noncomputable section

noncomputable def crossBits {N : ℕ} (y : Block 2 (crossWidth N)) (cj : Fin 3 × Fin N) :=
  prefixBit y (crossPort N cj)

open IntegerMultiplication.Staff

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledElementaryRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear time and space for a two-position operation on whole records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Thin
open NearSquareRoot.Space

theorem boundedOfCarries {I : Type*} {V : I → ℕ} {input output : I → Tree}
    (h : Carries (fun i => (V i : ℝ)) input output) : BoundedTask V V input output := by
  obtain ⟨C, cap⟩ := h.small
  have t : Code.Task V input output := by simpa only [Nat.ceil_natCast] using h.runs.release
  apply (BoundedTask.of_time t).bound 1 (C+1)
  · intro i; simp
  · intro i
    have hc := cap i
    change ((input i).count : ℝ) ≤ C * (V i : ℝ) at hc
    have h₁ : (input i).count ≤ C * V i := by exact_mod_cast hc
    rw [Nat.succ_mul, Nat.mul_add, Nat.mul_one]
    omega

/-- Recover three dimension tallies from the shared packet and call a linear array
routine. Only the header is inspected to obtain the range markers. -/
theorem withRulers {I : Type} (p g b V : I → ℕ) (payload output : I → Tree)
    (positive : ∀ i, 0 < p i ∧ 0 < g i ∧ 0 < b i) (area : ∀ i, p i * g i * b i ≤ V i)
    (inputCap : ∀ i, (payload i).count ≤ V i)
    (act : ∀ (src : I → Tree) (w : I → ℝ),
      let P := fun i => Series.natural (p i)
      let G := fun i => Series.natural (g i)
      let B := fun i => Series.natural (b i)
      Rim w src P → Rim w src G → Rim w src B →
      (∃ D : ℕ, ∀ i, ((P @@ G @@ B) i).count ≤ (D:ℝ)*w i) →
      Carries w src payload → Carries w src output) :
    BoundedTask V V (fun i => .fork (send (elementRulers p g b i)) (payload i)) output := by
  let w := fun i => (V i : ℝ)
  let src := fun i => Tree.fork (send (elementRulers p g b i)) (payload i)
  let P := fun i => Series.natural (p i)
  let G := fun i => Series.natural (g i)
  let B := fun i => Series.natural (b i)
  have dims (i : I) : 1 ≤ V i ∧ p i ≤ V i ∧ g i ≤ V i ∧ b i ≤ V i := by
    obtain ⟨hp,hg,hb⟩ := positive i
    have h := area i
    have xp : p i ≤ p i * g i * b i :=
      (Nat.le_mul_of_pos_right _ hg).trans (Nat.le_mul_of_pos_right _ hb)
    have xg : g i ≤ p i * g i * b i :=
      (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_mul_of_pos_right _ hb)
    have xb : b i ≤ p i * g i * b i := Nat.le_mul_of_pos_left _ (Nat.mul_pos hp hg)
    omega
  have hw (i) : 1 ≤ w i := by dsimp [w]; exact_mod_cast (dims i).1
  have hhead : Volume w (fun i => send (elementRulers p g b i)) := by
    refine ⟨12,fun i => ?_⟩
    change (size (elementRulers p g b i) : ℝ) ≤ _
    have h : size (elementRulers p g b i) ≤ 12*V i := by
      simp only [elementRulers,size_prod,size_tally,tally_length]
      obtain ⟨h₁,h₂,h₃,h₄⟩ := dims i
      omega
    dsimp [w]
    exact_mod_cast h
  have hdata : Volume w payload := by
    exact ⟨1,fun i => by simpa only [Nat.cast_one,one_mul,w] using Nat.cast_le.mpr (inputCap i)⟩
  have header := Carries.dropRight hw hhead hdata
  have get (proj : Tally × Tally × Tally → Tally) (easy : Easy proj) :=
    header.chain (Carries.func hw hhead proj easy)
  have hp : Rim w src P :=
    ⟨by simpa only [Roll, P, Series.count_natural, src, elementRulers] using get (fun a => a.1) Easy.fst,
     fun i => by simpa only [P,Series.count_natural] using Nat.succ_le_of_lt (positive i).1⟩
  have hg : Rim w src G :=
    ⟨by simpa only [Roll, G, Series.count_natural, src, elementRulers] using get (fun a => a.2.1) (Easy.snd.compose Easy.fst),
     fun i => by simpa only [G,Series.count_natural] using Nat.succ_le_of_lt (positive i).2.1⟩
  have hb : Rim w src B :=
    ⟨by simpa only [Roll, B, Series.count_natural, src, elementRulers] using get (fun a => a.2.2) (Easy.snd.compose Easy.snd),
     fun i => by simpa only [B,Series.count_natural] using Nat.succ_le_of_lt (positive i).2.2⟩
  have fit : ∃ D : ℕ, ∀ i, ((P @@ G @@ B) i).count ≤ (D:ℝ)*w i := by
    refine ⟨1,fun i => ?_⟩
    simp only [fusion,P,G,B,Series.count_cart,Series.count_natural,Nat.cast_one,one_mul,w]
    exact_mod_cast (by simpa only [Nat.mul_assoc] using area i : p i * (g i * b i) ≤ V i)
  exact boundedOfCarries (act src w hp hg hb fit (Carries.dropLeft hw hhead hdata))

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGrid
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

noncomputable abbrev value (k : ℕ) (x : Record k) :=
  Grid.meaning (fractionBits k) (componentBits k) x

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridDigits
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact digit records and the phase-stream seed -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

/-- Nonnegative radix digit with the binary point shifted by the fractional width. -/
noncomputable def digitRecord (k n : ℕ) : Record k :=
  Grid.wrapMap (componentBits k) ⟨(n * 2 ^ fractionBits k : ℕ), 0⟩

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleSchoolIO
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateBool _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Delimited input and fixed-width output for the schoolbook candidate

The commands operate on register zero. A Boolean pair enters in raw tape order
with a single separator. The length of each input is preserved by encoding, so
the same command handles every leading-zero pattern.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Schoolbook
open IntegerMultiplication IntegerMultiplication.Code

open _root_.OAI.Computability.IntegerMultiplication.Interface (go)
open _root_.OAI.Computability.IntegerMultiplication.Interface (outList)
open _root_.OAI.Computability.IntegerMultiplication.Interface (unload)

theorem load_run (x y : List Bool) (env : Env) :
    Prog.Run env loadCmd (raw (x.map Ltr.bit ++ .sep :: y.map Ltr.bit))
      (17 + 11 * (x.length + y.length)) (raw (send (x, y)).spell) :=
  Interface.load x y env

end Schoolbook

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Data packets and resource accounting for a fixed multiplication candidate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Bits DigitPacking FixedPoint Space

noncomputable abbrev LargeInput (N : ℕ) := {i : MultiplicationInput // N ≤ i.width}

noncomputable abbrev Array (n : ℕ) := Fin (capacity n) → Record (addressBits n)

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_NamedPackedRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed computation bounds for a specified physical command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace NamedPacked

open IntegerMultiplication Code Strip

variable {X Y : Type} {c d : Cmd} {a b : X → ℝ} {u v w : X → Tree}

namespace BreezeAt

variable {f g : X → ℝ} {r : Regime X} {n l : X → ℕ}

theorem launch (h : Rip r n l u v) (pos : ∀ x,1 ≤ f x) : ∃ c : Cmd, BreezeAt c f r n l u v :=
  exists_of_breeze (Breeze.launch h pos)

theorem next (h : BreezeAt c f r n l u v) (q : BreezeAt d f r n l v w) :
    BreezeAt (c.join d) f r n l u w := by
  obtain ⟨pos,A,go⟩ := h
  obtain ⟨_,B,run⟩ := q
  exact ⟨pos,A+B,(go.larger fun x => rate_higher x (pos x) (Nat.le_add_right ..)).next
    (run.larger fun x => rate_higher x (pos x) (Nat.le_add_left ..))⟩

end BreezeAt
end NamedPacked

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveTemplate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed strip programs with a rectangular interchange parameter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace NamedPacked
open IntegerMultiplication Code Strip KernelEffectiveFamily

theorem BreezeAt.right {X : Type} {a : X → ℝ} {r : Regime X} {n l : X → ℕ} {u v h : X → Tree} {c : Cmd}
    (run : BreezeAt c a r n l u v) (park : Alive r n l h) :
    BreezeAt (rightCmd c) a r n l (together h u) (together h v) := by
  obtain ⟨pos,m,go⟩ := run
  obtain ⟨d,stay⟩ := park
  have le (x : X) : mass r n l d x ≤ runrate a r n l (m+d) x :=
    (mass_le (show d ≤ m+d by omega) x).trans (le_mul_of_one_le_right (by unfold mass; positivity) (pos x))
  refine ⟨pos,m+d,(go.larger fun x => rate_higher x (pos x) (show m ≤ m+d by omega)).right ?_⟩
  exact (stay.larger le).small

end NamedPacked

namespace Controlled.Effective

open IntegerMultiplication Code Strip KernelEffectiveFamily NamedPacked CommonRegisters GeneratorSyntax Filter

namespace Program
variable {X : Type} {rect : Cmd → ℝ → Prop} {width n l : X → ℕ} {r : Regime X} {u v w : X → Tree}

theorem ofRip (h : Rip r n l u v) : Program rect width r n l u v :=
  fixed (Strip.Breeze.launch h (Spindle.belly _ le_rfl))

theorem next (h : Program rect width r n l u v) (g : Program rect width r n l v w) :
    Program rect width r n l u w := by
  obtain ⟨a,go⟩ := h
  obtain ⟨b,run⟩ := g
  exact ⟨.next a b,fun c ρ hρ hc => (go c ρ hρ hc).next (run c ρ hρ hc)⟩

theorem right (h : Program rect width r n l u v) {a : X → Tree} (ha : Alive r n l a) :
    Program rect width r n l (together a u) (together a v) := by
  obtain ⟨t,run⟩ := h
  exact ⟨.right t,fun c ρ hρ hc => (run c ρ hρ hc).right ha⟩

/-- Preserve the original header while the first subroutine consumes its input,
then pass its result and header into the second subroutine. -/
theorem pipe (h : Program rect width r n l (together r.header u) v)
    (g : Program rect width r n l (together r.header v) w)
    (pos : ∀ x, 1 ≤ n x) (data : Alive r n l u) :
    Program rect width r n l (together r.header u) w := by
  have start := Drive.started (l := l) (r := r) pos
  have copy := (Drive.fetch pos data).twice (Rip.alivePair start data)
  exact ((ofRip copy).next (h.right start)).next g

end Program
end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryInterface
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A named command contract for the binary rectangle

The public header contains the common moving width followed by the three
spectator dimension lists. The same command acts on all record streams.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary

open IntegerMultiplication Code Strip Strip.Dims Loom Adic

structure Packet where
  P : Tape
  G : Tape
  B : Tape
  n : ℕ
  w : ℕ
  admissible : ∀ d ∈ P ++ G ++ B, 2 ≤ d ∧ d ≤ Net.Shuttle.base
  bits : SpanKey P G B (Block 2 n) → List Bool
  exactWidth : ∀ u, (bits u).length = w

namespace Packet

noncomputable abbrev rows (x : Packet) := stock 2 x.P x.G x.B x.n
noncomputable abbrev description (x : Packet) := header x.n x.P x.G x.B

noncomputable def input (x : Packet) := Tree.fork x.description (stripe x.rows (send ∘ x.bits))

noncomputable def output (x : Packet) := stripe x.rows (fun u => send (x.bits (swapper _ _ _ u)))

noncomputable def mass (D : ℕ) (x : Packet) := charge x.rows.count x.w x.description.count D

end Packet

/-- One time and space constant applies to all geometries and all payloads. -/
noncomputable def RectPhysical (c : Cmd) (ρ : ℝ) (D : ℕ) := PhysicalWalsh.ClosedRuns c
  (fun x : Packet => time ρ (x.mass D) x.n) (Packet.mass D) Packet.input Packet.output

/-- Specialize the single physical program to any family of ordinary bead stripes. -/
theorem RectPhysical.beads {c : Cmd} {ρ : ℝ} {D : ℕ} (h : RectPhysical c ρ D)
    {I : Type} (n : I → ℕ) (P G B : I → Tape)
    (good : ∀ i d, d ∈ P i ++ G i ++ B i → 2 ≤ d ∧ d ≤ Net.Shuttle.base)
    {T : I → Type} (u : (i : I) → Series (T i))
    (v : (i : I) → SpanKey (P i) (G i) (B i) (Block 2 (n i)) → T i → Bead) :
    let s i := stock 2 (P i) (G i) (B i) (n i)
    let M i := charge (s i).count (u i).count (header (n i) (P i) (G i) (B i)).count D
    PhysicalWalsh.ClosedRuns c (fun i => time ρ (M i) (n i)) M
      (fun i => Tree.fork (header (n i) (P i) (G i) (B i)) (cloth s u v i))
      (cloth s u fun i => v i ∘ swapper _ _ _) := by
  let x (i : I) : Packet := ⟨P i,G i,B i,n i,(u i).count,good i,
    fun a => (u i).tab (notify ∘ v i a),fun a => (u i).card _⟩
  have row (i : I) (a) : send ((x i).bits a) = strip (u i) (v i a) := by
    change send ((u i).tab (notify ∘ v i a)) = stripe (u i) (send ∘ v i a)
    exact (stripe_eq' (u i) (notify ∘ v i a)).symm
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun i env deck base ok => ?_⟩
  have h' := hC (x i) env deck base ok
  unfold Packet.input Packet.output at h'
  rw [show (send ∘ (x i).bits) = (fun a => strip (u i) (v i a)) from funext (row i)] at h'
  simp only [row] at h'
  exact h'

end InterchangeROMBinary

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveRectPrep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed rectangle-header prelude_ for arbitrary data streams

Only the represented geometry determines the prelude_. The record family, its
width bound, and the physical interchange implementation are supplied later.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace NamedPacked

open IntegerMultiplication Code Strip KernelEffectiveFamily

theorem BreezeAt.left {X : Type} {a : X → ℝ} {r : Regime X} {n l : X → ℕ} {u v h : X → Tree} {c : Cmd}
    (run : BreezeAt c a r n l u v) (park : Alive r n l h) :
    BreezeAt (leftCmd c) a r n l (together u h) (together v h) := by
  obtain ⟨pos,m,go⟩ := run
  obtain ⟨d,stay⟩ := park
  have le (x : X) : mass r n l d x ≤ runrate a r n l (m+d) x :=
    (mass_le (show d ≤ m+d by omega) x).trans (le_mul_of_one_le_right (by unfold mass; positivity) (pos x))
  refine ⟨pos,m+d,(go.larger fun x => rate_higher x (pos x) (show m ≤ m+d by omega)).left ?_⟩
  exact (stay.larger le).small

end NamedPacked

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveRect
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calling a named physical rectangle from a packed swap

Only the header program is chosen from the represented geometry. The subsequent
matrix of calls accepts any emitted rectangle implementation and acts on every
record type, packed stream, and admissible payload.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.Effective

open IntegerMultiplication Code Strip Strip.Dims Loom Adic NamedPacked InterchangeROMBinary
open CommonRegisters GeneratorSyntax Filter

noncomputable abbrev Stock {X : Type} (P G B : X → Tape) (n : X → ℕ) (x : X) := stock 2 (P x) (G x) (B x) (n x)

noncomputable def BeadSwap {X : Type} (r : Regime X) (P G B : X → Tape) (n : X → ℕ) (c : Cmd) (ρ : ℝ) : Prop :=
  ∀ (l : X → ℕ) {T : X → Type} (u : (x : X) → Series (T x)), (∀ x, (u x).count ≤ l x) →
    ∀ v : (x : X) → SpanKey (P x) (G x) (B x) (Block 2 (n x)) → T x → Bead,
    let s := Stock P G B n
    BreezeAt c (Spindle.modes n (τ := ρ)) r (fun x => (s x).count) l
      (together r.header (cloth s u v)) (cloth s u fun x a => v x (swapper _ _ _ a))

end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveRectangle
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing the binary rectangle header in a packed program

A fixed header pass prepares the physical interchange request. The registry
command occupies the rectangle leaf, uniformly over its descriptor exponent.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.Effective

open IntegerMultiplication Code Strip Strip.Dims Loom Adic NamedPacked InterchangeROMBinary

/-- The single physical binary interchange file may use its own polynomial
exponent for header processing. -/
noncomputable def rectContract (c : Cmd) (ρ : ℝ) : Prop := ∃ D, RectPhysical c ρ D

end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveXor
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single command context for the prepared XOR with two physical chunks

The eight rotations, signed displacements, table construction, radix-sort repair,
and header copies are selected on the entire input domain. Only the rectangular
interchange calls are substituted when the outer exponent changes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.Effective

open IntegerMultiplication Code Strip Strip.Dims Loom Adic Packed

noncomputable section

variable {X : Type} {r : Regime X} {l : X → ℕ} {U : X → Type}
variable (rect : Cmd → ℝ → Prop) (H L i : X → ℕ) (P G S : X → Tape)
variable (u : (x : X) → Series (U x))

/-- Rectangular subroutine with the regime header already adapted to the
named rectangle's canonical packet. -/
noncomputable abbrev RectangleProgram (n : X → ℕ) :=
  ∀ f : (x : X) → SpanKey (P x) (G x) (S x) (Block 2 (n x)) → U x → Bead,
    let s x := stock 2 (P x) (G x) (S x) (n x)
    Program rect n r (fun x => (s x).count) l (together r.header (cloth s u f))
      (cloth s u fun x a => f x (swapper _ _ _ a))

end
end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlatGateKey
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical dimension markers for a two-position gate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits NearSquareRoot.Space

/-- Expand a unary bit count to a unary field cardinality. The shifted binary
one occupies only a linear number of bits before unary expansion. -/
theorem expandGateWidth {I : Type*} (d V : I → ℕ) (h : ∀ i, 2 ^ d i ≤ V i) :
    Carries (fun i => (V i : ℝ)) (fun i => send (tally (d i)))
      (fun i => send (tally (2 ^ d i))) := by
  let field := fun t : Tally => shift (t, [true])
  have easy : Easy field := easy_shift (Easy.identity.pair (Easy.const [true]))
  have val (i : I) : value (field (tally (d i))) = 2 ^ d i := by simp [field]
  have len (i : I) : (field (tally (d i))).length = d i + 1 := by
    simp [field, shift, fill_eq]
  have pos (i : I) : 1 ≤ (V i : ℝ) := by
    exact_mod_cast (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ d i).trans_le (h i)
  have vol : Volume (fun i => (V i : ℝ)) (fun i => send (tally (d i))) := by
    refine ⟨3,fun i => ?_⟩
    change (size (tally (d i)) : ℝ) ≤ _
    rw [size_tally,tally_length]
    change ((2 * d i + 1 : ℕ) : ℝ) ≤ 3 * (V i : ℝ)
    have hd := (Nat.lt_two_pow_self (n := d i)).trans_le (h i)
    exact_mod_cast (by omega : 2 * d i + 1 ≤ 3 * V i)
  have binary := Carries.func pos vol field easy
  apply binary.sequence
  have expand := Sized.natural (Carry.rice.on (fun i => field (tally (d i))))
  simp only [val] at expand
  apply expand.adapts pos 5
  intro i
  simp only [size_word,len]
  have h₁ := h i
  have h₂ := (Nat.lt_two_pow_self (n := d i)).trans_le h₁
  exact_mod_cast (by omega : 2 * (d i + 1) + 1 + 2 ^ d i + 1 ≤ 5 * V i)

/-- Read the three bit counts in the gate descriptor and materialize each
dimension, keeping the record stream alongside the descriptor. -/
theorem prepareFlatGateKey {I : Type} (p g b V : I → ℕ) (payload : I → Tree)
    (area : ∀ i, 2 ^ p i * 2 ^ g i * 2 ^ b i ≤ V i)
    (inputCap : ∀ i, (payload i).count ≤ V i) :
    BoundedTask V V (fun i => .fork (send (elementRulers p g b i)) (payload i))
      (fun i => .fork (send (elementRulers (fun i => 2 ^ p i)
        (fun i => 2 ^ g i) (fun i => 2 ^ b i) i)) (payload i)) := by
  have hp (i : I) : 0 < 2 ^ p i := Nat.pow_pos (by decide)
  have hg (i : I) : 0 < 2 ^ g i := Nat.pow_pos (by decide)
  have hb (i : I) : 0 < 2 ^ b i := Nat.pow_pos (by decide)
  have P := expandGateWidth p V (fun i =>
    ((Nat.le_mul_of_pos_right _ (hg i)).trans (Nat.le_mul_of_pos_right _ (hb i))).trans (area i))
  have G := expandGateWidth g V (fun i =>
    ((Nat.le_mul_of_pos_left _ (hp i)).trans (Nat.le_mul_of_pos_right _ (hb i))).trans (area i))
  have B := expandGateWidth b V (fun i =>
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (hp i) (hg i))).trans (area i))
  have inner := (G.first B.small).chain (B.second G.out)
  have outer := (P.first inner.small).chain (inner.second P.out)
  apply boundedOfCarries
  apply outer.first
  exact ⟨1,fun i => by simpa only [Nat.cast_one, one_mul] using Nat.cast_le.mpr (inputCap i)⟩

/-- Starting from the register width and ordered little-endian positions,
generate the gate markers while preserving the entire record stream. -/
theorem prepareFlatGatePositions {I : Type} (k hi lo V : I → ℕ) (payload : I → Tree)
    (ordered : ∀ i, lo i < hi i) (fits : ∀ i, hi i < k i)
    (area : ∀ i, 2 ^ k i ≤ V i) (inputCap : ∀ i, (payload i).count ≤ V i) :
    BoundedTask V V (fun i => .fork (send (elementRulers k hi lo i)) (payload i))
      (fun i => .fork (send (elementRulers (fun i => 2 ^ (k i - hi i - 1))
        (fun i => 2 ^ (hi i - lo i - 1)) (fun i => 2 ^ lo i) i)) (payload i)) := by
  have hk i := (Nat.lt_two_pow_self (n := k i)).trans_le (area i)
  have hv (i : I) : (1 : ℝ) ≤ V i := by exact_mod_cast Nat.zero_lt_of_lt (hk i)
  have hd : Volume (fun i => (V i : ℝ)) (fun i => send (elementRulers k hi lo i)) := by
    refine ⟨12,fun i => ?_⟩
    change (size (elementRulers k hi lo i) : ℝ) ≤ 12 * (V i : ℝ)
    have bound : size (elementRulers k hi lo i) ≤ 12 * V i := by
      simp only [elementRulers,size_prod,size_tally,tally_length]
      have := hk i
      have := ordered i
      have := fits i
      omega
    exact_mod_cast bound
  have hp := Carries.func hv hd flatGatePositionWidths flatGatePositionWidths_easy
  have saved : Volume (fun i => (V i : ℝ)) payload :=
    ⟨1,fun i => by simpa only [Nat.cast_one,one_mul] using Nat.cast_le.mpr (inputCap i)⟩
  have pre := boundedOfCarries (hp.first saved)
  simp only [elementRulers,flatGatePositionWidths_values] at pre
  have cap (i : I) : 2 ^ (k i-hi i-1) * 2 ^ (hi i-lo i-1) * 2 ^ lo i ≤ V i := by
    rw [← pow_add, ← pow_add]
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans (area i)
    have := ordered i
    have := fits i
    omega
  have expand := prepareFlatGateKey _ _ _ V payload cap inputCap
  exact (pre.compose expand).bound 2 1 (fun i => by omega) (fun i => by simp)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlatNumber
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical coordinates in a flat record stream -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Packed
open IntegerMultiplication.Strip IntegerMultiplication.Loom

theorem line_tab_addresses {A : Type} (b k : ℕ) (f : Fin (b^k) → A) :
    (line b k).tab (f ∘ flatAddress b k) = List.ofFn f := by
  apply List.ext_getElem
  · rw [Series.card,List.length_ofFn,lineSize]
  · intro i hi hj
    have h : i < (line b k).count := by simpa using hi
    rw [(line b k).get (f ∘ flatAddress b k) ⟨i,h⟩ hi]
    simp [flatAddress]

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlatGate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two selected bits of a flat address

The existing two-bit gate expects three natural spectator ranges. Rebracketing
the physical address into five binary fields identifies each spectator with its
ordered ordinal range. These changes of index preserve the encoded tape stream.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code
open IntegerMultiplication.Packed IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
open IntegerMultiplication.Loom NearSquareRoot.Space

noncomputable section

/-- Natural enumeration of all `n`-bit words, in the same most-significant-first
order used for a contiguous physical file. -/
noncomputable def binaryNatural (n : ℕ) : Adopt (Series.natural (2^n)) (line 2 n) :=
  (lineSize 2 n) ▸ (line 2 n).native.back

theorem at_prefixBit {k : ℕ} (y : Block 2 k) (j : Fin k) :
    title (((least y)[j.val]?).getD 0) = prefixBit y j := by
  rw [List.getElem?_eq_getElem (by simpa only [length'] using j.isLt)]
  rfl

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlatSwapKey
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Materializing the headers of a flat swap program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.Space

theorem prepareFlatSwaps (backwards : Bool) {I : Type} (k : I → ℕ)
    (moves : (i:I) → List (Fin (k i) × Fin (k i))) (V : I → ℕ) (data : I → Tree)
    (D : ℕ) (hlen : ∀ i, (moves i).length ≤ D*(k i+1)) (hV : ∀ i, 2^(k i) ≤ V i)
    (hdata : ∀ i, (data i).count ≤ V i) :
    BoundedTask V V (fun i => .fork (send (flatSwapInput (k i) (moves i))) (data i))
      (fun i => .fork (send (flatSwapKeys (k i) (if backwards then (moves i).reverse else moves i))) (data i)) := by
  let header i := flatSwapInput (k i) (moves i)
  have src : Dom k (fun i => size (header i)) := by
    refine ⟨2,4*D+3,fun i => ?_⟩
    calc
      _ ≤ (4*k i+4)*(moves i).length + 2*k i+3 := flatSwapInput_size ..
      _ ≤ (4*k i+4)*(D*(k i+1)) + 2*k i+3 := by gcongr; exact hlen i
      _ ≤ _ := by nlinarith only [Nat.zero_le ((k i)^2), Nat.zero_le (k i)]
  have charge {t : I → ℕ} (h : Dom k t) : ∃ A : ℕ, ∀ i, t i ≤ A*V i := by
    obtain ⟨d,C,hh⟩ := h
    obtain ⟨E,he⟩ := polynomial_le_multiple_array_length d
    refine ⟨C*E,fun i => ?_⟩
    rw [Nat.mul_assoc]
    exact (hh i).trans (Nat.mul_le_mul_left _ ((he (k i)).trans (Nat.mul_le_mul_left _ (hV i))))
  obtain ⟨t,ht,prog⟩ := (buildSwapKeys_poly backwards).on (q := header) src
  obtain ⟨A,htime⟩ := charge ht
  obtain ⟨B,hsmall⟩ := charge src
  have hpos (i : I) : 1 ≤ V i := (Nat.two_pow_pos _).trans_le (hV i)
  have hh : Carries (fun i => (V i : ℝ)) (fun i => send (header i))
      (fun i => send (buildSwapKeys backwards (header i))) := by
    refine ⟨(Sized.natural prog).adapts (fun i => by exact_mod_cast hpos i) (A+1) ?_,B,?_⟩
    · intro i
      have := htime i
      have := hpos i
      exact_mod_cast (by rw [Nat.succ_mul]; omega : t i + 1 ≤ (A+1)*V i)
    · intro i
      change (size (header i) : ℝ) ≤ (B : ℝ) * (V i : ℝ)
      exact_mod_cast hsmall i
  have saved : Volume (fun i => (V i : ℝ)) data :=
    ⟨1,fun i => by simpa only [Nat.cast_one,one_mul] using Nat.cast_le.mpr (hdata i)⟩
  simpa only [header,buildSwapKeys_values] using boundedOfCarries (hh.first saved)

theorem prepareFlatSwapList {I : Type} (k : I → ℕ)
    (moves : (i:I) → List (Fin (k i) × Fin (k i))) (V : I → ℕ) (data : I → Tree)
    (D : ℕ) (hlen : ∀ i, (moves i).length ≤ D*(k i+1)) (hV : ∀ i, 2^(k i) ≤ V i)
    (hdata : ∀ i, (data i).count ≤ V i) :
    BoundedTask V V (fun i => .fork (send (flatSwapInput (k i) (moves i))) (data i))
      (fun i => .fork (send (flatSwapKeys (k i) (moves i))) (data i)) :=
  prepareFlatSwaps false k moves V data D hlen hV hdata

theorem prepareFlatSwapListReverse {I : Type} (k : I → ℕ)
    (moves : (i:I) → List (Fin (k i) × Fin (k i))) (V : I → ℕ) (data : I → Tree)
    (D : ℕ) (hlen : ∀ i, (moves i).length ≤ D*(k i+1)) (hV : ∀ i, 2^(k i) ≤ V i)
    (hdata : ∀ i, (data i).count ≤ V i) :
    BoundedTask V V (fun i => .fork (send (flatSwapInput (k i) (moves i))) (data i))
      (fun i => .fork (send (flatSwapKeys (k i) (moves i).reverse)) (data i)) :=
  prepareFlatSwaps true k moves V data D hlen hV hdata

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledPrefixStage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying a flat address pass below a binary prefix -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
open IntegerMultiplication.Adic IntegerMultiplication.Packed IntegerMultiplication.Loom
open IntegerMultiplication.Code

theorem prefixView_least {p n k : ℕ} (size : p+n=k) (a : Block 2 p) (b : Block 2 n) :
    least ((prefixView size).cast (a,b)) = least b ++ least a := by
  subst k
  change (most ((tile 2 p n).cast (a,b))).reverse = _
  rw [tile_most, List.reverse_append]
  rfl

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledPrefixFlatten
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed physical command for concatenating the rows of a prefix pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PrefixCommand

open IntegerMultiplication Code Strip Loom

variable {P B U : Type} (s : Series P) (t : Series B) (u : Series U)
    (v : P × B → U → Bead)

/-- The flat forest stores each bit strip with a single list delimiter. -/
theorem flat_size : (stripe (s.cart t) (fun a => strip u (v a))).count ≤
    (s.count*t.count)*(2*u.count+2)+1 := by
  simpa only [Series.count_cart] using
    stripe_size (s.cart t) _ (2*u.count+1) (fun a => bulk u (v a))

/-- The forest before concatenation stores a delimiter and a terminal for each row. -/
theorem nested_size : (stripe s (fun a => stripe t (fun b => strip u (v (a,b))))).count ≤
    s.count*(t.count*(2*u.count+2)+2)+1 :=
  stripe_size s _ _ (fun a => stripe_size t _ (2*u.count+1) (fun b => bulk u (v (a,b))))

end Controlled.PrefixCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledPrefixCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named physical routing under a binary prefix

Two unary lengths accompany the shared header on entry. The command carves
out each low-field array, passes its original header to the supplied opcode,
and concatenates the returned rows in their original high-field order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PrefixCommand

open IntegerMultiplication Code Strip Loom Adic NamedPacked CommonRegisters GeneratorSyntax Filter

/-- Physically group an arbitrary tree-valued rectangular array. Each inner
invocation sees the same shared header and a whole contiguous low-digit row. -/
theorem prefixPass {X H : Type} [Codec H] {r : Regime X} {width : X → ℕ} {rate : X → ℝ}
    (p n : X → ℕ) (head : X → H) (hp : r.Has (tally ∘ p)) (hn : r.Has (tally ∘ n))
    (hh : r.Has head) (hr : ∀ i,1 ≤ rate i)
    (src dst : (i : X) → Block 2 (p i) × Block 2 (n i) → Tree)
    (cell : ∀ i a, (src i a).count ≤ 2*width i+1) {inner : Cmd}
    (step : BreezeAt inner (fun z : (i : X) × Block 2 (p i) => rate z.1) (r.pull Sigma.fst)
      (fun z => (line 2 (n z.1)).count) (fun z => width z.1)
      (fun z => .fork (send (head z.1)) (stripe (line 2 (n z.1)) (fun b => src z.1 (z.2,b))))
      (fun z => stripe (line 2 (n z.1)) (fun b => dst z.1 (z.2,b)))) :
    let whole i := (line 2 (p i)).cart (line 2 (n i))
    BreezeAt (command H inner) rate r (fun i => (whole i).count) width
      (together (fun i => send ((tally (p i),tally (n i)),head i)) (stackRun whole src)) (stackRun whole dst) := by
  intro whole
  let z (i : X) : World H := ⟨p i,n i,width i,head i,src i,cell i⟩
  let key (i : X) := size (descriptor (z i))
  let N (i : X) := (whole i).count
  have dom : Dom r.scale key := ((hp.pair hn).pair hh).extent
  have ps := Adic.terminal (p := 2) (by decide) p hp
  have ns := Adic.terminal (p := 2) (by decide) n hn
  have pn (i : X) : 1 ≤ N i := (ps.product ns).1 i
  obtain ⟨d,C,hC⟩ := rebase (n := N) (w := width) key dom (degree H)
  let G := runrate rate r N width d
  have gpos i : 1 ≤ G i := one_le_mul_of_one_le_of_one_le (unit_mass pn d i) (hr i)
  have fit i : mass (regime H) count World.w (degree H) (z i) ≤ (C:ℝ)*G i :=
    (hC i).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (zero_le_one.trans (unit_mass pn d i)) (hr i)) (Nat.cast_nonneg C))
  have front := reprice ((preparedAt H).on z) C gpos fit
  have a : BreezeAt (prepare H) rate r N width (input ∘ z) (output ∘ z) := ⟨hr,d,front⟩
  exact a.next (rowPass _ _ r width rate ps.1 ns.1 hr (send ∘ head) src dst step)

/-- The low field may have a different rank at every physical invocation.
The variation in ranks is encoded by two unary fields on the input packet. -/
theorem binaryPrefixPassFor {X H : Type} [Codec H] {r : Regime X} {width : X → ℕ} {rate : X → ℝ}
    (p n k : X → ℕ) (eq : ∀ i,p i+n i=k i) (head : X → H) (key : ∀i,r.header i=send (head i))
    (hp : r.Has (tally ∘ p)) (hn : r.Has (tally ∘ n)) (hr : ∀ i,1 ≤ rate i)
    {U : X → Type} (u : (i : X) → Series (U i)) (hu : ∀i,(u i).count ≤ width i)
    (move : (i : X) → Block 2 (n i) → Block 2 (n i)) {c : Cmd}
    (f : (i : X) → Block 2 (k i) → U i → Bead)
    (inner : let fs := fun (z : (i : X) × Block 2 (p i)) a => f z.1 ((prefixView (eq z.1)).cast (z.2,a))
      let ys := fun (z : (i : X) × Block 2 (p i)) => line 2 (n z.1)
      let rr := r.pull (Sigma.fst : ((i : X) × Block 2 (p i)) → X)
      let su := fun z : (i : X) × Block 2 (p i) => u z.1
      BreezeAt c (fun z => rate z.1) rr (fun z => (ys z).count) (fun z => width z.1)
        (together rr.header (cloth ys su fs)) (cloth ys su (fun z a => fs z (move z.1 a))))
    :
    let flat i := line 2 (k i)
    BreezeAt (command H c) rate r (fun i => (flat i).count) width
      (together (fun i => send ((tally (p i),tally (n i)),head i)) (cloth flat u f))
      (cloth flat u (fun i a => f i (underPrefix (eq i) (move i) a))) := by
  intro flat
  let P i := line 2 (p i)
  let T i := line 2 (n i)
  let C i := (P i).cart (T i)
  let v i := prefixView (eq i)
  let fs := fun (z : (i : X) × Block 2 (p i)) a => f z.1 ((v z.1).cast (z.2,a))
  let inp := fun i (a : Block 2 (p i) × Block 2 (n i)) => strip (u i) (fs ⟨i,a.1⟩ a.2)
  let out := fun i (a : Block 2 (p i) × Block 2 (n i)) => strip (u i) (fs ⟨i,a.1⟩ (move i a.2))
  have hh : r.Has head := by
    change r.Small (send ∘ head)
    rw [show send ∘ head = r.header from (funext key).symm]
    exact Regime.self
  have run := prefixPass (width := width) p n head hp hn hh hr inp out (fun i a => (bulk (u i) _).trans (by have := hu i; omega))
    (by
      have h := inner
      change BreezeAt c _ (r.pull Sigma.fst) _ _
        (fun z : (i : X) × Block 2 (p i) => .fork (r.header z.1)
          (stripe (line 2 (n z.1)) (fun b => inp z.1 (z.2,b))))
        (fun z => stripe (line 2 (n z.1)) (fun b => out z.1 (z.2,b))) at h
      simpa only [key] using h)
  have put (q : (i:X) → Block 2 (k i) → U i → Bead) :
      cloth flat u q = cloth C u (fun i a => q i ((v i).cast a)) := by
    funext i; exact (v i).packet _
  rw [← funext (fun i => (v i).cost),put f,put]
  convert run using 1
  all_goals try with_reducible_and_instances rfl
  apply congrArg (stackRun C)
  funext i a
  change strip (u i) (f i (underPrefix (eq i) (move i) ((v i).cast a))) = _
  unfold underPrefix
  change strip (u i) (f i ((v i).cast (((v i).cast.symm ((v i).cast a)).1,move i ((v i).cast.symm ((v i).cast a)).2))) = _
  rw [Equiv.symm_apply_apply]

end Controlled.PrefixCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionDescriptor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial preparation of the two cycle reflections

The permutation table stores one unary successor index per position. From every
starting position a scan advances two cursors at speeds one and two. Whenever
the first cursor reaches a new minimum, the program saves both cursors. At the
end of the scan the saved second cursor is the first reflected position. Its
successor is the second reflected position.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication.Code

namespace Reflections

theorem array_size (k : ℕ) (t : Table) (h : ∀ a ∈ t, a.length ≤ k) :
    size t ≤ (2*k+2)*t.length+1 := by
  induction t with
  | nil => simp
  | cons a t ih =>
    have head := h a List.mem_cons_self
    have tail := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [size_cons,size_tally,List.length_cons,Nat.mul_succ]
    omega

theorem table_size {k : ℕ} (p : Equiv.Perm (Fin k)) : size (table p) ≤ 2*(k+1)^2 := by
  have b := array_size k (table p) (fun a ha => by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    simpa only [tally_length] using (p j).isLt.le)
  simp only [table,List.length_ofFn] at b ⊢
  nlinarith

end Reflections
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveMiddle
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restricting a matching to the unreserved middle of an address

A permutation which fixes both end intervals acts on the intervening positions.
Its image table is obtained by dropping the low and high rows and subtracting
the low offset from each remaining unary image.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveMiddle
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

variable {k : ℕ} (q : Equiv.Perm (Fin k)) (lo hi : ℕ)
variable (fix : ∀ x : Fin k, x.val < lo ∨ k - hi ≤ x.val → q x = x)

theorem crop_table :
    crop (tally lo, tally hi, Reflections.table q) = Reflections.table (middle q lo hi fix) := by
  have slice :
      midRows (tally lo, tally hi, Reflections.table q) =
        ((Reflections.table q).drop lo).take (k - lo - hi) := by
    simp [midRows, rest, cutLists, Reflections.table]
  unfold crop polyPush
  dsimp only
  rw [slice]
  apply List.ext_getElem
  · simp [Reflections.table]
  · intro j h₁ h₂
    rw [List.getElem_map, List.getElem_take, List.getElem_drop]
    simp only [Reflections.table, List.getElem_ofFn, cutLists, tally_length]
    change (tally _).drop lo = tally _
    rw [← recover_tally ((tally _).drop lo), List.length_drop, tally_length]
    rfl

end Controlled.ReserveMiddle

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveShortTape
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing two short matchings on the unary position table

The program lists the smaller endpoint of each pair in ascending order. Its first
output handles the first ceiling-quarter of these endpoints. The second output
handles the remaining pairs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveShort

open IntegerMultiplication IntegerMultiplication.Code
open NearSquareRoot.Controlled.Reflections (Table table next next_table)

theorem addresses_table {k : ℕ} (p : Equiv.Perm (Fin k)) :
    addresses (table p) = (List.finRange k).map (fun j => tally j.val) := by
  unfold addresses
  rw [← recover_tally (ruler (table p)), ruler_length, show (table p).length = k by simp [table],
    Iter.lined, ← List.ofFn_id k, List.map_ofFn]
  rfl

theorem quota_length (t : Table) : (quota t).length = (t.length+3)/4 := by
  unfold quota
  rw [← recover_tally (ruler t ++ tally 3), List.length_append, ruler_length, tally_length,
    Staff.quot_r, tally_length]

theorem kept_value {k : ℕ} (p : Equiv.Perm (Fin k)) :
    kept (table p) = (((List.finRange k).filter (fun j => decide (j < p j))).take ((k+3)/4)).map
      (fun j => tally j.val) := by
  have ht : (table p).length = k := by simp [table]
  simp only [kept, quota_length, filterWith, addresses_table, List.filter_map, List.map_take,
    smaller, next_table, Iter.small, tally_length, Function.comp_def, ht]
  rfl

theorem allot_value {k : ℕ} (p : Equiv.Perm (Fin k)) (j : Fin k) :
    allot (kept (table p),tally j.val,tally (p j).val) =
      if min j (p j) ∈ ((List.finRange k).filter (fun a => decide (a < p a))).take ((k+3)/4) then
        (tally (p j).val,tally j.val) else (tally j.val,tally (p j).val) := by
  have hm : minor (tally j.val,tally (p j).val) = tally (min j (p j)).val := by
    by_cases h : j < p j
    · simp [minor, Iter.small, min_eq_left h.le, show j.val < (p j).val from h]
    · simp [minor, Iter.small, min_eq_right (le_of_not_gt h), show ¬j.val < (p j).val from h]
  rw [allot, hm, kept_value]
  have inj : Function.Injective (fun i : Fin k => tally i.val) := by
    intro x y h
    apply Fin.ext
    simpa only [tally_length] using congrArg List.length h
  unfold contains
  simp only [List.mem_map_of_injective inj, Bool.cond_decide]

theorem split_value {k : ℕ} (p : Equiv.Perm (Fin k)) :
    let selected j := min j (p j) ∈ ((List.finRange k).filter fun a => decide (a < p a)).take ((k+3)/4)
    split (table p) =
      (List.ofFn fun j => if selected j then tally (p j).val else tally j.val,
       List.ofFn fun j => if selected j then tally j.val else tally (p j).val) := by
  dsimp only
  simp only [split, successors, addresses_table, polyPush, ← List.ofFn_id k, List.map_ofFn,
    Function.comp_def, id_eq, next_table, allot_value]
  apply Prod.ext <;> apply congrArg List.ofFn <;> funext j <;> split_ifs <;> rfl

end Controlled.ReserveShort

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionDescriptorEval
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the executable bit-position reflection tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.Reflections

open IntegerMultiplication.Code

variable {k : ℕ} (p : Equiv.Perm (Fin k)) (x : Fin k)

noncomputable def seen (n : ℕ) : Pair := (tally ((p^n) x).val,tally ((p^(2*n)) x).val)

theorem next_cursors (n : ℕ) (saved : Pair) :
    cursors (table p,seen p x n,saved) = seen p x (n+1) := by
  simp only [cursors,seen,next_table]
  rw [show 2*(n+1) = (2*n+1)+1 by omega]
  simp only [pow_succ',Equiv.Perm.mul_apply]

theorem scan_invariant (n : ℕ) :
    ∃ j ≤ n, (∀ t ≤ n, (p^j) x ≤ (p^t) x) ∧
      (fun s => step (table p,s))^[n]
        ((tally x.val,tally x.val),tally x.val,tally x.val) = (seen p x n,seen p x j) := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun _ h => (Nat.eq_zero_of_le_zero h) ▸ le_rfl,rfl⟩
  | succ n ih =>
    obtain ⟨j,hj,least,state⟩ := ih
    rw [Function.iterate_succ_apply',state]
    simp only [step,next_cursors]
    by_cases h : (p^(n+1)) x < (p^j) x
    · refine ⟨n+1,le_rfl,?_,?_⟩
      · intro t ht
        rcases Nat.lt_or_ge n t with ht' | ht'
        · rw [show t = n+1 by omega]
        · exact h.le.trans (least _ ht')
      · simp [record,seen,Iter.small,h]
    · refine ⟨j,by omega,?_,?_⟩
      · intro t ht
        rcases Nat.lt_or_ge n t with ht' | ht'
        · rw [show t = n+1 by omega]
          exact le_of_not_gt h
        · exact least _ ht'
      · simp [record,seen,Iter.small,h]

/-- The executable program returns both images of a given position. -/
theorem reflectPair_spec :
    reflectPair (table p,tally x.val) = (tally (forwardMirror p x).val, tally (p (forwardMirror p x)).val) := by
  obtain ⟨j,hj,least,state⟩ := scan_invariant p x k
  obtain ⟨t,ht,hit⟩ := orbitMin_hit p x
  have eq : (p^j) x = orbitMin p x :=
    le_antisymm (hit ▸ least t ht) (orbitMin_le_power p x ⟨j, by omega⟩)
  have m : (p^(2*j)) x = forwardMirror p x := by
    rw [forwardMirror_of_power p x j eq,← eq,two_mul,pow_add,Equiv.Perm.mul_apply]
  have run : scan (table p,tally x.val) = (seen p x k,seen p x j) := by
    simpa only [scan,table,List.length_ofFn] using state
  simp only [reflectPair,run,seen,m,next_table]

/-- P192's compiled table agrees with both reflection permutations at every position. -/
theorem make_spec : make (table p) =
    List.ofFn (fun x : Fin k => (tally (forwardMirror p x).val, tally (p (forwardMirror p x)).val)) := by
  have r : ruler (table p) = tally k := by
    rw [← recover_tally (ruler (table p)),ruler_length,table,List.length_ofFn]
  simp only [make,polyPush,r,Iter.lined,List.map_ofFn,Function.comp_def,reflectPair_spec]

theorem prepare_spec : prepare (table p) = (table (first p),table (second p)) := by
  simp only [prepare,make_spec,List.map_ofFn]
  rfl

end Controlled.Reflections

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveShort
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical short matching factors

The first factor uses the first `⌈k/4⌉` lower endpoints in address order.
The second factor uses the remaining transpositions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveShort

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

variable {k : ℕ}

theorem split_table (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p) :
    split (Reflections.table p) = (Reflections.table (first p hp), Reflections.table (second p hp)) := by
  rw [split_value]
  apply Prod.ext <;> apply congrArg List.ofFn <;> funext j
  · simp only [first, portion_apply, firstEnds, lowerList, List.mem_toFinset]
    split_ifs <;> rfl
  · simp only [second, portion_apply, Finset.mem_compl, firstEnds, lowerList, List.mem_toFinset]
    split_ifs <;> rfl

theorem fourTables_table (p : Equiv.Perm (Fin k)) :
    fourTables (Reflections.table p) = (four p).map Reflections.table := by
  simp only [fourTables, four, Reflections.prepare_spec, split_table (Reflections.first p) (forwardMirror_involutive p),
    split_table (Reflections.second p) (shiftedMirror_involutive p), List.map_cons, List.map_nil]

open Filter

end Controlled.ReserveShort

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionChunkView
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.swapWord_bulk _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.swapWord_tail _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native chunk positions and the binary prefix view -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication.Adic IntegerMultiplication.Strip

theorem lowPrefixBit {p n k : ℕ} (size : p+n=k) (a : Block 2 p) (b : Block 2 n)
    (j : Fin n) : prefixBit ((prefixView size).cast (a,b)) ⟨j.val,by omega⟩ = prefixBit b j := by
  simp only [prefixBit,prefixView_least,List.getElem_append_left (by simp : j.val < (least b).length)]

theorem highPrefixBit {p n k : ℕ} (size : p+n=k) (a : Block 2 p) (b : Block 2 n)
    (j : Fin p) : prefixBit ((prefixView size).cast (a,b)) ⟨n+j.val,by omega⟩ = prefixBit a j := by
  simp only [prefixBit,prefixView_least,List.getElem_append_right (by simp : (least b).length ≤ n+j.val),length',
    Nat.add_sub_cancel_left]

theorem bulkPrefixBit (k : ℕ) (a : Block 2 (k%3)) (b : Block 2 (crossWidth (k/3)))
    (c : Fin 3) (j : Fin (k/3)) :
    prefixBit ((prefixView (chunkFactor k)).cast (a,b)) ((threeChunksWithTail k).symm (.inl (c,j))) =
      crossBits b (c.rev,j) := by
  have e : ((threeChunksWithTail k).symm (.inl (c,j))) =
      (⟨(crossPort (k/3) (c.rev,j)).val,by have := (crossPort (k/3) (c.rev,j)).isLt; have := chunkFactor k; omega⟩ : Fin k) := by
    apply Fin.ext
    rw [threeChunksWithTail_bulk]
    fin_cases c <;> simp [crossPort,Fin.rev,Nat.mul_comm,Nat.add_comm]
  rw [e]
  exact lowPrefixBit (chunkFactor k) a b (crossPort _ (c.rev,j))

theorem tailPrefixBit (k : ℕ) (a : Block 2 (k%3)) (b : Block 2 (crossWidth (k/3)))
    (j : Fin (k%3)) :
    prefixBit ((prefixView (chunkFactor k)).cast (a,b)) ((threeChunksWithTail k).symm (.inr j)) = prefixBit a j := by
  have e : ((threeChunksWithTail k).symm (.inr j)) =
      (⟨crossWidth (k/3)+j.val,by have := chunkFactor k; omega⟩ : Fin k) := by
    apply Fin.ext; rw [threeChunksWithTail_tail]; simp [crossWidth]; omega
  rw [e]
  exact highPrefixBit (chunkFactor k) a b j

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveTile
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realizing a middle-address permutation between two fixed fields -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveTile
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Strip

variable {k lo hi : ℕ} (fit : lo + hi ≤ k)

/-- The high and low fields remain in physical order around the middle word. -/
noncomputable def view :
    Adopt ((line 2 hi).cart ((line 2 (k - lo - hi)).cart (line 2 lo))) (line 2 k) :=
  ((Adopt.same _).split (prefixView (p := k - lo - hi) (n := lo) rfl)).thenDo
    (prefixView (by omega))

/-- The middle address permutation lifted through the physical packing. -/
noncomputable def lift (e : Equiv.Perm (Block 2 (k - lo - hi))) : Equiv.Perm (Block 2 k) :=
  (view fit).cast.symm.trans
    (((Equiv.refl _).prodCongr (e.prodCongr (Equiv.refl _))).trans (view fit).cast)

theorem lift_view (e : Equiv.Perm (Block 2 (k - lo - hi))) (a : Block 2 hi)
    (b : Block 2 (k - lo - hi)) (c : Block 2 lo) :
    lift fit e ((view fit).cast (a, b, c)) = (view fit).cast (a, e b, c) := by
  simp [lift]

variable (a : Block 2 hi) (b : Block 2 (k - lo - hi)) (c : Block 2 lo)

theorem low_bit (j : Fin lo) :
    prefixBit ((view fit).cast (a, b, c)) (lowPort fit j) = prefixBit c j := by
  let v := prefixView (p := k - lo - hi) (n := lo) rfl
  have size : hi + (k - lo - hi + lo) = k := by omega
  exact (lowPrefixBit size a (v.cast (b, c)) ⟨j.val, by have := j.isLt; omega⟩).trans
    (lowPrefixBit rfl b c j)

theorem middle_bit (j : Fin (k - lo - hi)) :
    prefixBit ((view fit).cast (a, b, c)) (ReserveMiddle.embed k lo hi j) = prefixBit b j := by
  let v := prefixView (p := k - lo - hi) (n := lo) rfl
  have size : hi + (k - lo - hi + lo) = k := by omega
  exact (lowPrefixBit size a (v.cast (b, c)) ⟨lo + j.val, by have := j.isLt; omega⟩).trans
    (highPrefixBit rfl b c j)

theorem high_bit (j : Fin hi) :
    prefixBit ((view fit).cast (a, b, c)) (highPort fit j) = prefixBit a j := by
  have size : hi + (k - lo - hi + lo) = k := by omega
  exact highPrefixBit size a ((prefixView (p := k - lo - hi) (n := lo) rfl).cast (b, c)) j

/-- A little-endian position in the middle reads through its local map. Every
reserved high and low position reads its own original bit. -/
theorem lift_prefixBit (e : Equiv.Perm (Block 2 (k - lo - hi)))
    (m : Equiv.Perm (Fin (k - lo - hi)))
    (h : ∀ y j, prefixBit (e y) j = prefixBit y (m j)) (y : Block 2 k) (j : Fin k) :
    prefixBit (lift fit e y) j = prefixBit y (ReserveMiddle.extend lo hi m j) := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := (view fit).cast.surjective y
  rw [lift_view]
  unfold ReserveMiddle.extend
  split_ifs with inside
  · let t : Fin (k - lo - hi) := ⟨j.val - lo, by omega⟩
    have hj : j = ReserveMiddle.embed k lo hi t := by
      apply Fin.ext
      change j.val = lo + (j.val - lo)
      omega
    change _ = prefixBit _ (ReserveMiddle.embed k lo hi (m t))
    rw [middle_bit, hj, middle_bit, h]
  · by_cases low : j.val < lo
    · let t : Fin lo := ⟨j.val, low⟩
      have hj : j = lowPort fit t := rfl
      rw [hj, low_bit, low_bit]
    · let t : Fin hi := ⟨j.val - (k - hi), by have := j.isLt; omega⟩
      have hj : j = highPort fit t := by
        apply Fin.ext
        change j.val = (k - lo - hi + lo) + (j.val - (k - hi))
        omega
      rw [hj, high_bit, high_bit]

end Controlled.ReserveTile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveAddress
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical record addresses for the reserved-position schedule -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication.Adic
noncomputable section

variable {k lo hi : ℕ}

/-- Read position `q j` of an input block at output position `j`. -/
noncomputable def flatBitPullback (q : Equiv.Perm (Fin k)) : Equiv.Perm (Block 2 k) :=
  (flatAddress 2 k).trans ((BoxFin.bitAddress q.symm).trans (flatAddress 2 k).symm)

theorem flatBitPullback_prefixBit (q : Equiv.Perm (Fin k)) (y : Block 2 k) (j : Fin k) :
    prefixBit (flatBitPullback q y) j = prefixBit y (q j) := by
  rw [flatBitPullback, Equiv.trans_apply, Equiv.trans_apply, prefixBit_address,
    prefixBit_number, ← flatAddress_val]
  simpa only [Equiv.symm_apply_apply] using
    BoxFin.bitAddress_testBit q.symm (flatAddress 2 k y) (q j)

/-- Agreement on all bit lookups identifies the permutation of complete record addresses. -/
theorem eq_flatBitPullback (q : Equiv.Perm (Fin k)) (e : Equiv.Perm (Block 2 k))
    (reads : ∀ y j, prefixBit (e y) j = prefixBit y (q j)) : e = flatBitPullback q := by
  ext y
  apply prefixBit_injective k
  funext j
  rw [reads, flatBitPullback_prefixBit]

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveConjugate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling conjugation by a list of position transpositions

Each cursor is unary. A swap changes it only to another endpoint already in the
stored list; the fold therefore has a uniform polynomial intermediate-size bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveProgram
open IntegerMultiplication IntegerMultiplication.Code
open NearSquareRoot.Controlled.Reflections

theorem conjugate_value {k : ℕ} (p : Equiv.Perm (Fin k)) (l : List (Fin k × Fin k)) :
    conjugate (encodedMoves l,table p) =
      table (((positionExchanges l).trans p).trans (positionExchanges l).symm) := by
  have e : ruler (table p) = tally k := by rw [← recover_tally (ruler (table p)),ruler_length]; simp [table]
  change (Iter.lineup (ruler (table p))).map (fun j => image ((encodedMoves l,table p),j)) =
    List.ofFn _
  rw [e, Iter.lined, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  change sweep (encodedMoves l, next (table p,sweep ((encodedMoves l).reverse,tally j.val))) = _
  rw [show (encodedMoves l).reverse = encodedMoves l.reverse from List.map_reverse.symm,
    sweep_value,exchange_reverse,Equiv.symm_symm, next_table,sweep_value]
  rfl

end Controlled.ReserveProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveMoves
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Producing the reserve exchanges from a unary position table

The program enumerates all positions in order, looks up their images and keeps
the occupied end positions and fixed interior positions in two lists. The
result pairs the lists up to the length of the shorter one.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open NearSquareRoot.Controlled.Reflections (Pair Table table next next_table)

theorem enumeration_value {k : ℕ} (p : Equiv.Perm (Fin k)) :
    Iter.lineup (ruler (table p)) = (List.finRange k).map (fun j => tally j.val) := by
  rw [← recover_tally (ruler (table p)), ruler_length, show (table p).length = k by simp [table],
    Iter.lined, ← List.ofFn_id k, List.map_ofFn]
  rfl

theorem keep_value {k : ℕ} (p : Equiv.Perm (Fin k)) (lo hi : ℕ) (j : Fin k) (bad : Bool) :
    keep bad ((tally lo,tally hi,table p),tally j.val) =
      (bif bad then endPosition lo hi j && decide (p j ≠ j)
       else !(endPosition lo hi j) && decide (p j = j)) := by
  have endEq : onEnd ((tally lo,tally hi,table p),tally j.val) = endPosition lo hi j := by
    simp only [onEnd, endPosition, Iter.small, starts, cutLists, table, List.length_drop, ruler_length,
      List.length_ofFn, tally_length, Bool.decide_or, ← decide_not, not_lt]
  have fixEq : stays ((tally lo,tally hi,table p),tally j.val) = decide (p j = j) := by
    simp only [stays,next_table,tally_length,Fin.val_inj]
  cases bad <;> simp [keep,endEq,fixEq]

theorem endpoints_value {k : ℕ} (p : Equiv.Perm (Fin k)) (lo hi : ℕ) (bad : Bool) :
    endpoints bad (tally lo,tally hi,table p) =
      (bif bad then misplaced p lo hi else available p lo hi).map (fun j => tally j.val) := by
  simp only [endpoints, polyPush, enumeration_value, List.map_map, List.filter_map, Function.comp_def, id_eq,
    keep_value]
  cases bad <;> rfl

theorem gather_value {k : ℕ} (p : Equiv.Perm (Fin k)) (lo hi : ℕ) :
    gather (tally lo,tally hi,table p) =
      encodedMoves (reserveMoves p lo hi) := by
  simp only [encodedMoves, gather, endpoints_value, Bool.cond_true, Bool.cond_false, reserveMoves,
    List.zip_map]
  apply List.map_congr_left
  intro xy _
  cases xy
  rfl

end Controlled.ReserveProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveCompiler
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform four-stage position descriptors with logarithmic reserves

One pass of the P192 metadata compiler produces the exact exchange list and
the local image table for each of the four matchings.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open NearSquareRoot.Controlled.Reflections (Pair Table table)

noncomputable def encode {k lo hi : ℕ} (s : ReserveStage k lo hi) : Descriptor :=
  (encodedMoves s.moves, table s.inner)

theorem stage_value {k lo hi : ℕ} (p : Equiv.Perm (Fin k)) (fit : lo+hi ≤ k)
    (free : lo+hi ≤ (fixedPositions p).card) :
    stage (tally lo,tally hi,table p) = encode (ReserveStage.ofPerm p fit free) := by
  rw [stage,gather_value,conjugate_value]
  exact congrArg (Prod.mk _) (ReserveMiddle.crop_table (reservedMatching p lo hi) lo hi
    (reservedMatching_fixed p fit free))

theorem compiler_value {k lo hi : ℕ} (p : Equiv.Perm (Fin k)) (cap : lo+hi ≤ k/2-2) :
    compiler (tally lo,tally hi,table p) = (ReserveStage.four p cap).map encode := by
  simp only [compiler,polyPush,ReserveShort.fourTables_table,List.map_map,ReserveStage.four]
  conv_lhs => rw [← List.attach_map_subtype_val (ReserveShort.four p), List.map_map]
  apply List.map_congr_left
  intro q _
  exact stage_value q.val (by omega) (cap.trans (ReserveShort.four_short p q.val q.property).2.2)

theorem compiler_uniform {X : Type*} {r : Regime X} (k lo hi : X → ℕ)
    (p : ∀ x, Equiv.Perm (Fin (k x))) (cap : ∀ x, lo x+hi x ≤ k x/2-2)
    (low : r.Has (fun x => tally (lo x))) (high : r.Has (fun x => tally (hi x)))
    (tab : r.Has (fun x => table (p x))) :
    r.Has (fun x => (ReserveStage.four (p x) (cap x)).map encode) := by
  simpa only [fun x => compiler_value (p x) (cap x)] using
    (low.pair (high.pair tab)).thenDo compiler_poly

end Controlled.ReserveProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveIndex
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addressing the four-stage descriptor list on a shared header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open NearSquareRoot.Controlled.Reflections (Table table)

theorem atStage_uniform {I : Type} {r : Regime I} {k lo hi : I → ℕ}
    (p : ∀ i, Equiv.Perm (Fin (k i))) (cap : ∀ i, lo i+hi i ≤ k i/2-2)
    (prepared : r.Has (fun i => (ReserveStage.four (p i) (cap i)).map encode)) (j : Fin 4) :
    r.Has (fun i => encode (atStage (p i) (cap i) j)) := by
  have look := (prepared.pair (Regime.fixed (tally j.val))).ez (Iter.facile (([],[]) : Descriptor))
  have eq (i : I) :=
    Iter.search ((ReserveStage.four (p i) (cap i)).map encode) (([],[]) : Descriptor) j.val
      (by simp)
  simpa only [eq, List.getElem_map, atStage] using look

end Controlled.ReserveProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionLayerTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.swapWord_bulk _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.swapWord_tail _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the bit-position XOR descriptors from a permutation table

The input contains a width, the starts of the two chunks, and one unary image for
each address position. A row in the output is either the local index of its partner
in the source chunk or an empty entry.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Code

theorem localIndex_tally (m lo y : ℕ) :
    localIndex (tally m,tally lo,tally y) =
      if lo ≤ y ∧ y < lo + m then some (tally (y-lo)) else none := by
  by_cases hl : y < lo
  · simp [localIndex, Iter.small, hl, Nat.not_le_of_gt hl]
  · have h : lo ≤ y := by omega
    by_cases hh : y < lo + m
    · simp [localIndex, Iter.small, hl, h, hh, cutLists]
      rw [← recover_tally ((tally y).drop lo)]
      simp
    · simp [localIndex, Iter.small, hl, h, hh]

/-- Encoding of a permutation by the unary images of successive positions. -/
noncomputable def positionImages {k : ℕ} (v : Equiv.Perm (Fin k)) : List Tally :=
  List.ofFn (fun j : Fin k => tally (v j).val)

theorem partner_value {k m s d : ℕ} (hd : d + m ≤ k) (v : Equiv.Perm (Fin k))
    (j : Fin m) :
    partner ((tally m,tally s,tally d,positionImages v),tally j.val) =
      let y := (v ⟨d+j.val, by omega⟩).val
      if s ≤ y ∧ y < s+m then some (tally (y-s)) else none := by
  have ht : tally d ++ tally j.val = tally (d+j.val) := by
    rw [← recover_tally (tally d ++ tally j.val)]
    simp
  unfold partner positionImages
  dsimp only
  rw [ht, Iter.entry (fun j : Fin k => tally (v j).val) ⟨d+j.val,by omega⟩]
  exact localIndex_tally ..

theorem crossDescriptor_value {k m s d : ℕ} (hd : d+m ≤ k) (v : Equiv.Perm (Fin k)) :
    crossDescriptor (tally m,tally s,tally d,positionImages v) =
      List.ofFn fun j : Fin m =>
        let y := (v ⟨d+j.val, by omega⟩).val
        if s ≤ y ∧ y < s+m then some (tally (y-s)) else none := by
  simp only [crossDescriptor,polyPush,Iter.lined,List.map_ofFn]
  exact congrArg List.ofFn (funext (partner_value hd v))

theorem localDefault_tally (m s y i : ℕ) :
    localDefault ((tally m,tally s,tally y),tally i) = tally (if s ≤ y ∧ y < s+m then y-s else i) := by
  by_cases hl : y < s
  · simp [localDefault, Iter.small, hl, Nat.not_le_of_gt hl]
  · have h : s ≤ y := by omega
    by_cases hh : y < s + m
    · simp [localDefault, Iter.small, hl, h, hh, cutLists]
      rw [← recover_tally ((tally y).drop s)]
      simp
    · simp [localDefault, Iter.small, hl, h, hh]

theorem borrowedDescriptor_value {k m s : ℕ} (hs : s+m ≤ k) (v : Equiv.Perm (Fin k))
    (hv : Function.Involutive v) :
    let q := withinChunk v hv hs
    borrowedDescriptor (tally m,tally s,positionImages v) = List.ofFn fun i : Fin m =>
      (unaryPort (borrowIdRead q i), unaryPort (borrowUpRead q i), unaryPort (borrowDownRead q i)) := by
  simp only [borrowedDescriptor,polyPush,Iter.lined,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  have ht : tally s ++ tally i.val = tally (chunkAt hs i).val := by
    rw [← recover_tally (tally s ++ tally i.val)]
    simp [chunkAt]
  change ports (tally i.val,localDefault ((tally m,tally s,Iter.pick ([] : Tally)
       (positionImages v,tally s ++ tally i.val)),tally i.val)) = _
  rw [ht,positionImages,Iter.entry,localDefault_tally]
  have val : ((withinChunk v hv hs) i).val =
      if s ≤ (v (chunkAt hs i)).val ∧ (v (chunkAt hs i)).val < s+m then
        (v (chunkAt hs i)).val-s else i.val := by
    change (localValue hs v i).val = _
    unfold localValue
    by_cases h : s ≤ (v (chunkAt hs i)).val ∧ (v (chunkAt hs i)).val < s+m
    · rw [dite_eq_left h, ite_eq_left h]
    · rw [dite_eq_right h, ite_eq_right h]
  rw [← val]
  by_cases up : i < withinChunk v hv hs i <;> by_cases down : withinChunk v hv hs i < i <;>
    simp [ports, Iter.small, borrowIdRead, borrowUpRead, borrowDownRead, unaryPort,
      up, down]

theorem crossDescriptor_native {k : ℕ} (v : Equiv.Perm (Fin k)) (s d : Fin 3) :
    let m := k/3
    crossDescriptor (tally m,tally (m*s.val),tally (m*d.val),positionImages v) =
      List.ofFn fun i => unaryPort (chunkRead v s d i) := by
  let m := k/3
  let e := threeChunksWithTail k
  have hd : m*d.val+m ≤ k := by
    have h := Nat.mul_le_mul_left m (show d.val+1 ≤ 3 by omega)
    simp only [Nat.mul_succ] at h
    omega
  dsimp only
  rw [crossDescriptor_value hd v]
  apply congrArg List.ofFn
  funext i
  let x := e.symm (.inl (d,i))
  have hx : chunkAt hd i = x := by
    apply Fin.ext
    simp [chunkAt,x,e,m,Nat.add_comm]
  change (if m*s.val ≤ (v (chunkAt hd i)).val ∧ (v (chunkAt hd i)).val < m*s.val+m then
    some (tally ((v (chunkAt hd i)).val-m*s.val)) else none) = _
  rw [hx]
  unfold chunkRead
  change _ = unaryPort (match e (v x) with
    | .inl (c,j) => if c = s then some j else none
    | .inr _ => none)
  generalize hh : e (v x) = p
  have image : v x = e.symm p := (e.symm_apply_apply _).symm.trans (congrArg e.symm hh)
  rw [image]
  cases p with
  | inl cj =>
    obtain ⟨c,j⟩ := cj
    change (if m*s.val ≤ j.val + m*c.val ∧ j.val + m*c.val < m*s.val+m then
      some (tally (j.val + m*c.val - m*s.val)) else none) = unaryPort (if c=s then some j else none)
    have hj := j.isLt
    change j.val < m at hj
    rcases lt_trichotomy c s with h | h | h
    · have hc := Nat.mul_le_mul_left m (show c.val+1 ≤ s.val by exact h)
      rw [Nat.mul_succ] at hc
      rw [ite_eq_right (by omega), ite_eq_right h.ne]
      rfl
    · subst c
      rw [ite_eq_left (by omega), ite_eq_left rfl]
      simp [unaryPort]
    · have hc := Nat.mul_le_mul_left m (show s.val+1 ≤ c.val by exact h)
      rw [Nat.mul_succ] at hc
      rw [ite_eq_right (by omega), ite_eq_right h.ne']
      rfl
  | inr j =>
    have h := Nat.mul_le_mul_left m (show s.val+1 ≤ 3 by omega)
    rw [Nat.mul_succ] at h
    change (if m*s.val ≤ 3*m+j.val ∧ 3*m+j.val < m*s.val+m then _ else none) = none
    rw [ite_eq_right (by omega)]

theorem nativeWithin_read {k : ℕ} (v : Equiv.Perm (Fin k)) (hv : Function.Involutive v)
    (c : Fin 3) (i : Fin (k/3)) :
    nativeWithin v hv c i = (chunkRead v c c i).getD i := by
  let m := k/3
  let s := m*c.val
  let hs := chunkFits k c
  let y := (v (chunkAt hs i)).val
  have tables := (crossDescriptor_value (s := s) hs v).symm.trans (crossDescriptor_native v c c)
  have atPort := congrFun (List.ofFn_injective tables) i
  change (if s ≤ y ∧ y < s+m then some (tally (y-s)) else none) = unaryPort (chunkRead v c c i) at atPort
  apply Fin.ext
  change (localValue hs v i).val = _
  by_cases hy : s ≤ y ∧ y < s+m
  · rw [localValue,dite_eq_left hy]
    cases h : chunkRead v c c i with
    | none => simp [h,hy,unaryPort] at atPort
    | some j =>
      simp [h,hy,unaryPort] at atPort
      change y-s = j.val
      exact (tally_length _).symm.trans ((congrArg List.length atPort).trans (tally_length _))
  · rw [localValue,dite_eq_right hy]
    cases h : chunkRead v c c i with
    | none => rfl
    | some _ => simp [h,hy,unaryPort] at atPort

theorem borrowWord_value {k : ℕ} (v : Equiv.Perm (Fin k)) (hv : Function.Involutive v)
    (c d : Fin 3) (w : Fin k → Bool) (x : Fin k) :
    borrowWord v hv c d w x =
      if chunkOf x = some c ∧ chunkOf (v x) = some c then w (v x) else w x := by
  let q := nativeWithin v hv c
  have hq : Function.Involutive q := withinChunk_involutive v hv (chunkFits k c)
  have select (i : Fin (k/3)) : chunkWord w c (q i) =
      copyFrom (chunkRead v c c) (chunkWord w c) (chunkWord w c) i := by
    rw [show q i = _ from nativeWithin_read v hv c i]
    cases h : chunkRead v c c i <;> simp [copyFrom,h]
  let e := threeChunksWithTail k
  obtain ⟨p,rfl⟩ := e.symm.surjective x
  unfold borrowWord
  dsimp only
  rw [borrowRows_correct _ hq]
  cases p with
  | inr i => simp [e,chunkOf]
  | inl p =>
    obtain ⟨a,i⟩ := p
    by_cases ac : a=c
    · subst a
      simp [e,chunkOf,Function.comp_def,select,copyChunk]
      split <;> simp_all
    · by_cases ad : a=d
      · subst d
        simp [e,chunkOf,chunkWord,ac]
      · simp [e,chunkOf,ac,ad]

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionPreparation
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the directed XOR reads for all three address chunks

The first tuple contains both read directions for each of the ordered pairs
of chunks (0,1), (0,2), and (1,2). The second contains the borrowing reads
for transpositions within each of the three chunks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionPreparation

set_option synthInstance.maxSize 5000

open IntegerMultiplication.Code
open Reflections

theorem third_tally (k : ℕ) : third (tally k) = tally (k/3) :=
  congrArg Prod.fst (IntegerMultiplication.Staff.quot_r k 3)

end Controlled.PositionPreparation

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionReadRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interpreting unary position read tables on full address words

Each direction is represented by one optional unary source index per destination
bit. The row operations read only these tables and the original address word.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication.Code

/-- Execute three XORs. The first table describes reads by the second chunk
from the first, and the second table describes the opposite direction. -/
noncomputable def crossFromRows {k : ℕ} (codes : List (Option Tally) × List (Option Tally))
    (s d : Fin 3) (w : Fin k → Bool) : Fin k → Bool :=
  writeRows s d (exchangeRows (decodePort codes.2) (decodePort codes.1) (chunkWord w s,chunkWord w d)) w

/-- Execute nine XORs using the diagonal borrow, forward-partner and backward-partner ports. -/
noncomputable def borrowFromRows {k : ℕ} (codes : List BorrowPorts) (c d : Fin 3) (w : Fin k → Bool) :
    Fin k → Bool :=
  let idRead := decodePort (m := k/3) (codes.map Prod.fst)
  let upRead := decodePort (m := k/3) (codes.map (Prod.fst ∘ Prod.snd))
  let downRead := decodePort (m := k/3) (codes.map (Prod.snd ∘ Prod.snd))
  let aux := exchangeRows idRead idRead
  let middle := exchangeRows downRead upRead
  writeRows c d (aux (middle (aux (chunkWord w c,chunkWord w d)))) w

theorem crossFromRows_encoded {k : ℕ} (v : Equiv.Perm (Fin k)) (s d : Fin 3) (w : Fin k → Bool) :
    crossFromRows (List.ofFn (fun i => unaryPort (chunkRead v s d i)),
      List.ofFn (fun i => unaryPort (chunkRead v d s i))) s d w = crossWord v s d w := by
  simp only [crossFromRows,decodePort_encoded]
  rfl

theorem borrowFromRows_encoded {k : ℕ} (v : Equiv.Perm (Fin k)) (hv : Function.Involutive v)
    (c d : Fin 3) (w : Fin k → Bool) :
    let q := nativeWithin v hv c
    borrowFromRows (List.ofFn fun i => (unaryPort (borrowIdRead q i), unaryPort (borrowUpRead q i),
      unaryPort (borrowDownRead q i))) c d w = borrowWord v hv c d w := by
  simp only [borrowFromRows,List.map_ofFn,Function.comp_def,decodePort_encoded]
  rfl

/-- Decoding both concrete outputs of the table compiler yields the intended cross-chunk move. -/
theorem crossFromRows_tables {k : ℕ} (v : Equiv.Perm (Fin k)) (s d : Fin 3) (w : Fin k → Bool) :
    let m := k/3
    crossFromRows (crossDescriptor (tally m,tally (m*s.val),tally (m*d.val),positionImages v),
      crossDescriptor (tally m,tally (m*d.val),tally (m*s.val),positionImages v)) s d w = crossWord v s d w := by
  dsimp only
  rw [crossDescriptor_native,crossDescriptor_native,crossFromRows_encoded]

/-- Decoding the concrete three-port rows yields the intended within-chunk move. -/
theorem borrowFromRows_tables {k : ℕ} (v : Equiv.Perm (Fin k)) (hv : Function.Involutive v)
    (c d : Fin 3) (w : Fin k → Bool) :
    let m := k/3
    borrowFromRows (borrowedDescriptor (tally m,tally (m*c.val),positionImages v)) c d w =
      borrowWord v hv c d w := by
  dsimp only
  rw [borrowedDescriptor_value (chunkFits k c) v hv]
  exact borrowFromRows_encoded v hv c d w

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRoundAction
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One native round on three equal chunks

The six unordered chunk pairs determine a fixed sequence of native word
operations. Cross-chunk pairs exchange their matched bits with three XORs.
A diagonal pair borrows a distinct chunk and restores all of its bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.NativeRound

theorem stage_eq {m : ℕ} (v : Equiv.Perm (Fin (3*m))) (hv : Function.Involutive v)
    (q : Fin 3 × Fin 3) (w : Fin (3*m) → Bool) :
    stage v hv q w = w ∘ FixedSchedule.restrict v hv tag q.1 q.2 := by
  rcases q with ⟨s,d⟩
  funext x
  by_cases h : s=d
  · subst d
    simp only [stage,ite_true, if_true,borrowWord_value,chunk_eq_tag,Option.some.injEq,Function.comp_apply,
      FixedSchedule.restrict_apply,or_self]
    split <;> rfl
  · simp only [stage,ite_eq_right h,crossWord_value v hv s d h,chunk_eq_tag,Option.some.injEq,
      Function.comp_apply,FixedSchedule.restrict_apply]
    split <;> rfl

/-- Executing the three cross-chunk and three borrowed-chunk native operators
in schedule order implements the specified involution on every bit. -/
theorem bulkAction_value {m : ℕ} (v : Equiv.Perm (Fin (3*m))) (hv : Function.Involutive v)
    (w : Fin (3*m) → Bool) : bulkAction v hv w = w ∘ v := by
  unfold bulkAction
  simp_rw [stage_eq]
  exact FixedSchedule.word_action v hv tag w

end Controlled.NativeRound

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionTableAction
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.gates_length _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running a serialized round of position switches

The interpreter uses only the supplied tables of unary indices and the word.
It reads the six table groups in fixed chunk-pair order. Each pair of
cross-chunk tables drives three XORs, and each diagonal triple drives nine.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionPreparation

open IntegerMultiplication.Code

/-- Execute the six supplied read tables in pair order 00, 01, 02, 11, 12, 22. -/
noncomputable def runTables {k : ℕ} (t : RoundTables) (w : Fin k → Bool) : Fin k → Bool :=
  let a := borrowFromRows t.2.1 0 (NativeRound.auxiliary 0) w
  let b := crossFromRows t.1.1 0 1 a
  let c := crossFromRows t.1.2.1 0 2 b
  let d := borrowFromRows t.2.2.1 1 (NativeRound.auxiliary 1) c
  let e := crossFromRows t.1.2.2 1 2 d
  borrowFromRows t.2.2.2 2 (NativeRound.auxiliary 2) e

noncomputable def nativeBoth {k : ℕ} (v : Equiv.Perm (Fin k)) (s d : Fin 3) : Both :=
  let m := k/3
  both (tally m,tally (m*s.val),tally (m*d.val),positionImages v)

noncomputable def nativeBorrow {k : ℕ} (v : Equiv.Perm (Fin k)) (c : Fin 3) : Borrow :=
  let m := k/3
  borrowedDescriptor (tally m,tally (m*c.val),positionImages v)

theorem nativeTables {k : ℕ} (v : Equiv.Perm (Fin k)) :
    roundTables (tally (k/3),Reflections.table v) =
      ((nativeBoth v 0 1,nativeBoth v 0 2,nativeBoth v 1 2),
        nativeBorrow v 0,nativeBorrow v 1,nativeBorrow v 2) := by
  have dbl (n : ℕ) : twice (tally n) = tally (n+n) := by
    rw [← recover_tally (twice (tally n))]
    simp [twice]
  simp [roundTables,nativeBoth,nativeBorrow,dbl,Nat.mul_two,Reflections.table,positionImages,show tally 0 = [] from rfl]

theorem nativeBoth_action {k : ℕ} (v : Equiv.Perm (Fin k)) (s d : Fin 3) (w : Fin k → Bool) :
    crossFromRows (nativeBoth v s d) s d w = crossWord v s d w :=
  crossFromRows_tables v s d w

theorem nativeBorrow_action {k : ℕ} (v : Equiv.Perm (Fin k)) (hv : Function.Involutive v)
    (c d : Fin 3) (w : Fin k → Bool) :
    borrowFromRows (nativeBorrow v c) c d w = borrowWord v hv c d w :=
  borrowFromRows_tables v hv c d w

/-- The read maps emitted by the compiler drive exactly the six native operators
even when the outer word includes a remainder after the three complete chunks. -/
theorem runTables_native {k : ℕ} (v : Equiv.Perm (Fin k)) (hv : Function.Involutive v)
    (w : Fin k → Bool) :
    runTables (roundTables (tally (k/3),Reflections.table v)) w = NativeRound.bulkAction v hv w := by
  rw [nativeTables]
  simp only [runTables,nativeBoth_action,nativeBorrow_action v hv]
  rfl

/-- On three complete chunks the decoded tables implement the source permutation
on the entire word, including all positions used as temporary storage. -/
theorem runTables_value {m : ℕ} (v : Equiv.Perm (Fin (3*m))) (hv : Function.Involutive v)
    (w : Fin (3*m) → Bool) : runTables (roundTables (tally m,Reflections.table v)) w = w ∘ v := by
  have h := runTables_native v hv w
  rw [show 3*m/3 = m by omega] at h
  exact h.trans (NativeRound.bulkAction_value v hv w)

end Controlled.PositionPreparation

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramGates
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.swapWord_bulk _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.swapWord_tail _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A round of 36 directed XOR gates

Each gate carries the source chunk, the destination chunk and a table giving
the selected source index for every bit of the destination. The same compiler
handles arbitrary tables, including those with disabled ports.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication.Code PositionPreparation

set_option synthInstance.maxSize 5000

/-- Apply a single directed XOR gate to a full position word. -/
noncomputable def directed {k : ℕ} (a : Gate) (w : Fin k → Bool) (x : Fin k) : Bool :=
  match threeChunksWithTail k x with
  | .inl (c,i) => if c = a.2.1 then
      xorFrom (decodePort a.2.2) (chunkWord w a.1) (chunkWord w a.2.1) i else w x
  | .inr _ => w x

noncomputable def run {k : ℕ} (program : List Gate) (w : Fin k → Bool) : Fin k → Bool :=
  program.foldl (fun word a => directed a word) w

theorem run_append {k : ℕ} (a b : List Gate) (w : Fin k → Bool) :
    run (a++b) w = run b (run a w) := List.foldl_append

theorem gates_distinct (t : RoundTables) : ∀ a ∈ gates t, a.1 ≠ a.2.1 := by
  simp [gates,borrow,triple,NativeRound.auxiliary]

theorem put_initial {k : ℕ} (s d : Fin 3) (w : Fin k → Bool) :
    writeRows s d (chunkWord w s,chunkWord w d) w = w := by
  funext x
  obtain ⟨u,rfl⟩ := (threeChunksWithTail k).symm.surjective x
  cases u with
  | inr _ => simp [writeRows]
  | inl z =>
    rcases z with ⟨c,i⟩
    by_cases cs : c=s
    · subst c
      simp [writeRows,chunkWord]
    · by_cases cd : c=d
      · subst d
        simp [writeRows,chunkWord,cs]
      · simp [writeRows,cs,cd]

theorem read_first {k : ℕ} (s d : Fin 3) (rows) (w : Fin k → Bool) :
    chunkWord (writeRows s d rows w) s = rows.1 := by
  funext i
  simp [chunkWord,writeRows]

theorem read_second {k : ℕ} (s d : Fin 3) (h : s ≠ d) (rows) (w : Fin k → Bool) :
    chunkWord (writeRows s d rows w) d = rows.2 := by
  funext i
  simp [chunkWord,writeRows,h.symm]

theorem target_second {k : ℕ} (s d : Fin 3) (sd : s ≠ d) (codes : ReadTable) (rows)
    (w : Fin k → Bool) :
    directed (s,d,codes) (writeRows s d rows w) =
      writeRows s d (rows.1,xorFrom (decodePort codes) rows.1 rows.2) w := by
  funext x
  obtain ⟨u,rfl⟩ := (threeChunksWithTail k).symm.surjective x
  cases u with
  | inr _ => simp [directed,writeRows]
  | inl z =>
    rcases z with ⟨c,i⟩
    by_cases cd : c=d
    · subst c
      simp [directed,read_first,read_second s d sd,writeRows,sd.symm]
    · simp [directed,writeRows,cd]

theorem target_first {k : ℕ} (s d : Fin 3) (sd : s ≠ d) (codes : ReadTable) (rows)
    (w : Fin k → Bool) :
    directed (d,s,codes) (writeRows s d rows w) =
      writeRows s d (xorFrom (decodePort codes) rows.2 rows.1,rows.2) w := by
  funext x
  obtain ⟨u,rfl⟩ := (threeChunksWithTail k).symm.surjective x
  cases u with
  | inr _ => simp [directed,writeRows]
  | inl z =>
    rcases z with ⟨c,i⟩
    by_cases cs : c=s
    · subst c
      simp [directed,read_first,read_second s d sd,writeRows]
    · simp [directed,writeRows,cs]

theorem run_triple_put {k : ℕ} (s d : Fin 3) (sd : s ≠ d) (t : Both)
    (rows) (w : Fin k → Bool) :
    run (triple s d t) (writeRows s d rows w) =
      writeRows s d (exchangeRows (decodePort t.2) (decodePort t.1) rows) w := by
  simp only [run,triple,List.foldl_cons,List.foldl_nil,target_second s d sd,target_first s d sd,exchangeRows]

theorem run_triple {k : ℕ} (s d : Fin 3) (sd : s ≠ d) (t : Both)
    (w : Fin k → Bool) : run (triple s d t) w = crossFromRows t s d w := by
  unfold crossFromRows
  simpa only [put_initial] using run_triple_put s d sd t (chunkWord w s,chunkWord w d) w

theorem run_borrow {k : ℕ} (c d : Fin 3) (cd : c ≠ d) (t : Borrow) (w : Fin k → Bool) :
    run (borrow c d t) w = borrowFromRows t c d w := by
  conv_lhs => rw [← put_initial c d w]
  simp only [borrow,run_append,run_triple_put c d cd]
  rfl

/-- Executing the 36 serialized gates equals execution of the complete round,
including on words with residual positions after the three chunks. -/
theorem run_gates {k : ℕ} (t : RoundTables) (w : Fin k → Bool) :
    run (gates t) w = runTables t w := by
  simp only [gates,run_append,run_borrow _ _ (NativeRound.auxiliary_ne _).symm,
    run_triple (0 : Fin 3) 1 (by decide),run_triple (0 : Fin 3) 2 (by decide),
    run_triple (1 : Fin 3) 2 (by decide),runTables]

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramPasses
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Serialized residue and singleton passes for a gathered XOR

The gathered source is the most significant native chunk and the destination is
the middle chunk. A packed pass contains its residue and one unary read per
destination position. A read equal to the chunk width disables that position.
The upper positions with insufficient guard space emit individual CNOTs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code

theorem normalize_value {n : ℕ} (t : List (Option Tally)) :
    normalize (tally n,t) = List.ofFn fun j : Fin n =>
      tally (((decodePort t j).map Fin.val).getD n) := by
  simp only [normalize,polyPush,Iter.lined,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply,normEntry,decodePort,tally_length]
  cases eq : Iter.pick none (t,tally j.val) with
  | none => rfl
  | some b =>
    by_cases h : b.length < n
    · simp [optBits,h,Nat.not_le_of_lt h,ruler,tally,List.map_const']
    · simp [optBits,h,Nat.le_of_not_gt h]

theorem upperIndex_length (z : PassInput) :
    (upperIndex z).length = z.1.1.length - ((z.2.length - z.1.2.1.length)+1) := by
  simp [upperIndex,cutLists]

theorem pass_value (n g r : ℕ) (t : List Tally) :
    pass ((tally n,tally g,t),tally r) =
      if r < g then [packed (tally r,t)] else
        let j := n-((r-g)+1)
        let b := Iter.pick (tally n) (t,tally j)
        if r-g<n ∧ n<j+2*g ∧ b.length<n then [highCnot (b,tally j)] else [] := by
  have h : upperIndex ((tally n,tally g,t),tally r) = tally (n-((r-g)+1)) := by
    rw [← recover_tally (upperIndex _),upperIndex_length]
    simp only [tally_length]
  simp only [pass,h,tally_length]

theorem passes_range (n g : ℕ) (t : List Tally) :
    passes (tally n,tally g,t) =
      (List.range (3*g)).flatMap (fun r => pass ((tally n,tally g,t),tally r)) := by
  have clock : tally g ++ tally g ++ tally g = tally (3*g) := by
    rw [← recover_tally (tally g ++ tally g ++ tally g)]
    apply congrArg tally
    simp only [List.length_append,tally_length]
    omega
  simp only [passes,polyPush,clock,Iter.lined,List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem <;> simp

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramPassAction
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Action of the serialized passes of a gathered XOR

The source is chunk two, the destination is chunk one and the residual positions
stay in place. Each destination index occurs in exactly one residue or singleton
pass. Missing and out-of-bounds reads disable the affected bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code PositionPreparation

variable {k n : ℕ}

theorem read_normalized (t : ReadTable) (j : Fin n) :
    readRow (normalize (tally n,t)) j = decodePort t j := by
  simp only [readRow,normalize_value,Iter.pick,tally_length,List.headD_eq_head?_getD,
    List.head?_drop,List.getElem?_ofFn, j.isLt, ↓reduceDIte,Option.getD_some]
  cases h : decodePort t j with
  | none => simp [port]
  | some v => simp [port, v.isLt]

theorem passAction_highCnot (g : ℕ) (s d : Fin (k/3)) (w : Fin k → Bool) :
    passAction g w (highCnot (tally s.val,tally d.val)) =
      gathered (fun j => if j = d then some s else none) w := by
  simp only [passAction,tally_length,port,s.isLt,↓reduceDIte,Fin.mk_val,Fin.val_inj]

theorem highRead (n g r : ℕ) (hg : 0 < g) (hr : g ≤ r) (tab : List Tally) (j : Fin n) :
    let i := n - ((r-g)+1)
    let b := Iter.pick (tally n) (tab,tally i)
    (if r-g < n ∧ n < i + 2*g ∧ b.length < n then
       (if j.val=i then port n b.length else none) else none) =
      if residuePass g j = r then readRow tab j else none := by
  dsimp only
  let i := n - ((r-g)+1)
  let b := Iter.pick (tally n) (tab,tally i)
  change (if r-g < n ∧ n < i + 2*g ∧ b.length < n then
    (if j.val=i then port n b.length else none) else none) = _
  by_cases ej : residuePass g j = r
  · have high : ¬ j.val+2*g ≤ n := by
      intro e
      rw [residuePass, ite_eq_left e] at ej
      have hm := Nat.mod_lt j.val hg
      omega
    have eq : r = g+(n-1-j.val) := by simpa only [residuePass, ite_eq_right high] using ej.symm
    have ji : j.val = i := by dsimp [i]; omega
    have ir : r-g < n := by omega
    have upper : n < i + 2*g := by omega
    have read : readRow tab j = port n b.length := by simp only [readRow,b,ji]
    by_cases hh : b.length < n <;> simp [ej,ji,ir,upper,read,hh,port]
  · by_cases active : r-g < n ∧ n < i + 2*g ∧ b.length < n
    · have diff : j.val ≠ i := by
        intro he
        apply ej
        rw [residuePass,ite_eq_right (by omega)]
        dsimp [i] at he
        omega
      simp [ej,active,diff]
    · simp [ej,active]

theorem pass_filtered (g r : ℕ) (hg : 0 < g) (tab : List Tally) (w : Fin k → Bool) :
    (pass ((tally (k/3),tally g,tab),tally r)).foldl (passAction g) w =
      gathered (fun j => if residuePass g j = r then readRow tab j else none) w := by
  rw [pass_value]
  by_cases er : r < g
  · simp [er,passAction]
  · simp only [ite_eq_right er]
    let n := k/3
    let i := n-((r-g)+1)
    let b := Iter.pick (tally n) (tab,tally i)
    have at_bit := highRead n g r hg (by omega) tab
    change List.foldl _ w (if r-g < n ∧ n < i + 2*g ∧ b.length < n then [highCnot (b,tally i)] else []) = _
    by_cases test : r-g < n ∧ n < i + 2*g ∧ b.length < n
    · rw [ite_eq_left test]
      simp only [List.foldl_cons,List.foldl_nil,passAction,tally_length]
      apply congrArg (fun read => gathered read w)
      funext j
      exact (ite_eq_left test).symm.trans (at_bit j)
    · rw [ite_eq_right test]
      change w = _
      calc
        w = gathered (fun _ => none) w := (gathered_none w).symm
        _ = _ := by
          apply congrArg (fun read => gathered read w)
          funext j
          exact (ite_eq_right test).symm.trans (at_bit j)

/-- All generated passes realize the directed operation on the entire address word. -/
theorem passes_action (g : ℕ) (hg : 0 < g) (t : ReadTable) (w : Fin k → Bool) :
    (passes (tally (k/3),tally g,normalize (tally (k/3),t))).foldl (passAction g) w =
      directed (2,1,t) w := by
  let n := k/3
  let tab := normalize (tally n,t)
  have all (m : ℕ) : ((List.range m).flatMap (fun r => pass ((tally n,tally g,tab),tally r))).foldl
      (passAction g) w = gathered (fun j => if residuePass g j < m then readRow tab j else none) w := by
    induction m with
    | zero => simpa using (gathered_none w).symm
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.foldl_append, ih]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [pass_filtered g m hg]
      exact collect g m (readRow tab) w
  rw [passes_range]
  change ((List.range (3*g)).flatMap (fun r => pass ((tally n,tally g,tab),tally r))).foldl _ _ = _
  rw [all]
  simp only [residuePass_lt hg, ite_true, if_true, tab, n, read_normalized]
  rfl

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionTailTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the bulk restriction and its remaining individual exchanges

A boundary splits the position indices into a bulk prefix and a short suffix.
The program enumerates only the suffix when issuing individual exchanges. An edge
within the suffix is emitted by its smaller endpoint, and an edge crossing the
boundary is emitted by its suffix endpoint.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.TailTable
open IntegerMultiplication IntegerMultiplication.Code
open Reflections (Table Pair table next next_table)

variable {n k : ℕ} (p : Equiv.Perm (Fin k)) (h : n ≤ k)

theorem add_tally (a b : ℕ) : tally a ++ tally b = tally (a+b) := by
  rw [← recover_tally (tally a ++ tally b)]
  simp

theorem bulkImage_eval (x : Fin n) :
    bulkImage ((tally n,table p),tally x.val) = tally (bulkVal p h x).val := by
  change (bif Iter.small (next (table p,tally (Fin.castLE h x).val),tally n)
    then next (table p,tally (Fin.castLE h x).val) else tally x.val) = _
  rw [next_table]
  by_cases hy : (p (Fin.castLE h x)).val < n <;> simp [bulkVal,Iter.small,hy]

theorem tailImage_eval (z : Fin (k-n)) :
    let j := tailIndex z
    tailImage ((tally n,table p),tally z.val) =
      if (p j).val < n ∨ j < p j then [(tally j.val,tally (p j).val)] else [] := by
  dsimp only
  let j : Fin k := tailIndex z
  unfold tailImage
  dsimp only
  rw [add_tally]
  change tailRow (tally n,tally j.val,next (table p,tally j.val)) = _
  rw [next_table]
  by_cases lo : (p j).val < n <;> by_cases lt : j < p j <;>
    simp [tailRow,Iter.small,lo,lt,j] at *

/-- Exact images computed by the bulk and individual-exchange tables. -/
theorem prepare_spec (hp : Function.Involutive p) :
    prepare (tally n,table p) =
      (table (residual p h hp),
        (owners (n := n) p).map (fun j => (tally j.val,tally (p j).val))) := by
  have clk : (cutLists (tally n,ruler (table p))).2 = tally (k-n) := by
    rw [← recover_tally ((cutLists (tally n,ruler (table p))).2)]
    simp [cutLists,table]
  simp only [prepare,clk,polyPush,Iter.lined]
  apply Prod.ext
  · rw [List.map_ofFn]
    exact congrArg List.ofFn (funext (bulkImage_eval p h))
  · simp only [List.map_ofFn,Function.comp_def,tailImage_eval]
    simpa only [owners,List.map_ofFn,Function.comp_def] using
      packRows (List.ofFn (tailIndex (k := k) (n := n)))
        (fun j => (p j).val < n ∨ j < p j) (fun j => (tally j.val,tally (p j).val))


end Controlled.TailTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionCompilation
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.gates_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform preparation of both bit-position routing rounds

The sole input is the position-image table. Each output round contains the
six pairs' XOR read tables and the individual transpositions involving the
remainder positions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionPreparation

set_option synthInstance.maxSize 5000

open IntegerMultiplication.Code Reflections

noncomputable def roundSpec {k : ℕ} (f : Equiv.Perm (Fin k)) (hf : Function.Involutive f) : RoundCode :=
  let m := k/3
  let v := TailTable.residual f (show 3*m ≤ k by omega) hf
  (roundTables (tally m,table v),
    (TailTable.owners (n := 3*m) f).map (fun j => (tally j.val,tally (f j).val)))

theorem completeRound_value {k : ℕ} (f : Equiv.Perm (Fin k)) (hf : Function.Involutive f) :
    completeRound (tally (k/3),table f) = roundSpec f hf := by
  have n : twice (tally (k/3)) ++ tally (k/3) = tally (3*(k/3)) := by
    rw [← recover_tally (twice (tally (k/3)) ++ tally (k/3))]
    apply congrArg tally
    simp [twice]
    omega
  simp only [completeRound,n,TailTable.prepare_spec f (show 3*(k/3) ≤ k by omega) hf,roundSpec]

theorem compilePositions_value {k : ℕ} (p : Equiv.Perm (Fin k)) :
    compilePositions (table p) =
      (roundSpec (first p) (forwardMirror_involutive p), roundSpec (second p) (shiftedMirror_involutive p)) := by
  have r : ruler (table p) = tally k := by rw [← recover_tally (ruler (table p)),ruler_length,table,List.length_ofFn]
  simp only [compilePositions,r,third_tally,prepare_spec,completeRound_value (first p) (forwardMirror_involutive p),
    completeRound_value (second p) (shiftedMirror_involutive p)]

end Controlled.PositionPreparation

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionEvaluation
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.gates_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Evaluation of emitted swaps and the two reflected matching rounds -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionPreparation

open IntegerMultiplication.Code Reflections

noncomputable def transposition {k : ℕ} (q : Pair) (w : Fin k → Bool) (x : Fin k) : Bool :=
  if h : q.1.length < k ∧ q.2.length < k then
    w (Equiv.swap ⟨q.1.length,h.1⟩ ⟨q.2.length,h.2⟩ x)
  else w x

noncomputable def runTail {k : ℕ} (swaps : List Pair) (w : Fin k → Bool) : Fin k → Bool :=
  swaps.foldr transposition w

theorem runTail_image {k : ℕ} (p : Equiv.Perm (Fin k)) (t : List (Fin k))
    (w : Fin k → Bool) (x : Fin k) :
    runTail (t.map (fun j => (tally j.val,tally (p j).val))) w x =
      w (t.foldl (fun y j => Equiv.swap j (p j) y) x) := by
  induction t generalizing x with
  | nil => rfl
  | cons j t ih =>
    change transposition (tally j.val,tally (p j).val)
      (runTail (t.map _) w) x = w (t.foldl _ (Equiv.swap j (p j) x))
    simpa only [transposition,tally_length,j.isLt,(p j).isLt,and_self,↓reduceDIte] using
      ih (Equiv.swap j (p j) x)

/-- Decode a full-width round by applying the emitted transpositions and
giving the bulk interpreter exactly the three contiguous chunks. -/
noncomputable def executeRound (bulkRun : {k : ℕ} → RoundTables → (Fin k → Bool) → Fin k → Bool)
    {k : ℕ} (code : RoundCode) (w : Fin k → Bool) (x : Fin k) : Bool :=
  let n := 3*(k/3)
  let h : n ≤ k := by dsimp [n]; omega
  let v := runTail code.2 w
  if hx : x.val < n then bulkRun code.1 (fun j : Fin n => v (Fin.castLE h j)) ⟨x.val,hx⟩ else v x

theorem executeRound_value (bulkRun : {k : ℕ} → RoundTables → (Fin k → Bool) → Fin k → Bool)
    (good : ∀ {m : ℕ} (p : Equiv.Perm (Fin (3*m))), Function.Involutive p → ∀ w,
      bulkRun (roundTables (tally m,table p)) w = w ∘ p)
    {k : ℕ} (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p) (w : Fin k → Bool) :
    executeRound @bulkRun (roundSpec p hp) w = w ∘ p := by
  let m := k/3
  let n := 3*m
  let h : n ≤ k := by dsimp [n,m]; omega
  let v := TailTable.residual p h hp
  have inv : Function.Involutive v := TailTable.bulkVal_involutive p h hp
  let t := TailTable.owners (n := n) p
  let word := runTail (t.map (fun j => (tally j.val,tally (p j).val))) w
  have bulk := congrFun (good v inv (fun j => word (Fin.castLE h j)))
  funext x
  change (if hx : x.val < n then bulkRun (roundTables (tally m,table v))
    (fun j : Fin n => word (Fin.castLE h j)) ⟨x.val,hx⟩ else word x) = w (p x)
  have target := congrArg w (TailTable.run_owners (n := n) p hp x)
  by_cases hx : x.val < n
  · rw [dite_eq_left hx,bulk]
    let j : Fin n := ⟨x.val,hx⟩
    have ext := TailTable.extended_bulk p h j hp
    change word (Fin.castLE h (v j)) = _
    rw [← ext]
    exact (runTail_image p t w _).trans target
  · rw [dite_eq_right hx]
    rw [TailTable.extended_tail p x (Nat.le_of_not_lt hx)] at target
    exact (runTail_image p t w _).trans target

end Controlled.PositionPreparation

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionCompiledAction
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness and setup cost of the serialized bit-position schedule -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionPreparation

set_option synthInstance.maxSize 5000

open IntegerMultiplication.Code Reflections

/-- Execute the two serialized rounds on a word. Applying the second reflected
lookup first gives the pullback along the original position permutation. -/
noncomputable def execute {k : ℕ} (code : RoundCode × RoundCode) (w : Fin k → Bool) : Fin k → Bool :=
  executeRound @runTables code.1 (executeRound @runTables code.2 w)

/-- The returned instructions, interpreted without access to the original
permutation, carry every address bit to its specified position. -/
theorem execute_compilePositions {k : ℕ} (p : Equiv.Perm (Fin k)) (w : Fin k → Bool) :
    execute (compilePositions (table p)) w = w ∘ p := by
  have firstInv : Function.Involutive (first p) := forwardMirror_involutive p
  have secondInv : Function.Involutive (second p) := shiftedMirror_involutive p
  have good {m : ℕ} (v : Equiv.Perm (Fin (3*m))) (hv : Function.Involutive v) (z : Fin (3*m) → Bool) :=
    runTables_value v hv z
  rw [compilePositions_value]
  change executeRound @runTables (roundSpec (first p) firstInv)
    (executeRound @runTables (roundSpec (second p) secondInv) w) = _
  rw [executeRound_value @runTables (@good) (second p) secondInv w,
      executeRound_value @runTables (@good) (first p) firstInv]
  funext x
  exact congrArg (fun q : Equiv.Perm (Fin k) => w (q x)) (factor p)

theorem tail_count {k : ℕ} (p : Equiv.Perm (Fin k)) :
    let code := compilePositions (table p)
    code.1.2.length + code.2.2.length ≤ 4 := by
  simp only [compilePositions_value,roundSpec,List.length_map]
  have a := TailTable.three_chunks_count (first p)
  have b := TailTable.three_chunks_count (second p)
  omega

end Controlled.PositionPreparation

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramGather
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Moving the two named chunk rows to the physical instruction positions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication.Code PositionPreparation

theorem directed_reindex {k : ℕ} (p : Equiv.Perm (Fin 3)) (s d : Fin 3) (t : ReadTable)
    (w : Fin k → Bool) :
    directed (s,d,t) (reindex p w) = reindex p (directed (p s,p d,t) w) := by
  funext x
  obtain ⟨v,rfl⟩ := (threeChunksWithTail k).symm.surjective x
  cases v with
  | inl cj =>
    obtain ⟨c,j⟩ := cj
    by_cases h : c = d <;> simp [directed,reindex_chunk,reindex,h]
  | inr j => simp [directed,reindex]

theorem gather_correct {k : ℕ} (s d : Fin 3) (h : s ≠ d) (t : ReadTable) (w : Fin k → Bool) :
    (gather s d).reverse.foldl (fun z q => swapWord q z)
      (directed (2,1,t) ((gather s d).foldl (fun z q => swapWord q z) w)) = directed (s,d,t) w := by
  have fixed : layout (gather s d) 2 = s ∧ layout (gather s d) 1 = d := by decide +revert
  have eq : (layout (gather s d).reverse).trans (layout (gather s d)) = Equiv.refl _ := by
    ext c
    revert c
    decide +revert
  rw [swapFold,swapFold,directed_reindex,reindex_trans,eq,reindex_id,fixed.1,fixed.2]

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramLift
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.swapWord_bulk _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.swapWord_tail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running three-chunk programs at the native word width

Deleting the residual positions keeps every chunk port at the same index.
Consequently any list of directed gates acts identically on the bulk at both
widths and preserves the native tail. This permits all gate and swap operations
of a reflected round to execute on the same full-width word.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open PositionPreparation

theorem xor_cast {m n : ℕ} (h : m = n) (t : ReadTable)
    (s d : Fin m → Bool) (s' d' : Fin n → Bool)
    (hs : ∀ i, s i = s' (Fin.cast h i)) (hd : ∀ i, d i = d' (Fin.cast h i)) (i : Fin m) :
    xorFrom (decodePort t) s d i = xorFrom (decodePort t) s' d' (Fin.cast h i) := by
  subst n
  rw [funext hs, funext hd]
  rfl

theorem directed_chunk {k : ℕ} (a : Gate) (w : Fin k → Bool) (c : Fin 3)
    (i : Fin (k/3)) :
    chunkWord (directed a w) c i =
      if c = a.2.1 then xorFrom (decodePort a.2.2) (chunkWord w a.1) (chunkWord w a.2.1) i
      else chunkWord w c i := by
  simp only [chunkWord, directed, Equiv.apply_symm_apply]

theorem agrees_directed {k n : ℕ} {h : k/3 = n/3} {w : Fin k → Bool} {v : Fin n → Bool}
    (hv : agrees h w v) (a : Gate) : agrees h (directed a w) (directed a v) := by
  intro c i
  rw [directed_chunk, directed_chunk]
  split
  · exact xor_cast h a.2.2 _ _ _ _ (hv a.1) (hv a.2.1) i
  · exact hv c i

theorem agrees_run {k n : ℕ} {h : k/3 = n/3} (ls : List Gate)
    {w : Fin k → Bool} {v : Fin n → Bool} (hv : agrees h w v) : agrees h (run ls w) (run ls v) := by
  induction ls generalizing w v with
  | nil => exact hv
  | cons a ls ih => exact ih (agrees_directed hv a)

theorem run_tail {k : ℕ} (ls : List Gate) (w : Fin k → Bool) (j : Fin (k%3)) :
    run ls w ((threeChunksWithTail k).symm (.inr j)) = w ((threeChunksWithTail k).symm (.inr j)) := by
  induction ls generalizing w with
  | nil => rfl
  | cons a ls ih =>
    change run ls (directed a w) _ = w _
    rw [ih]
    simp only [directed, Equiv.apply_symm_apply]

/-- Every native gate program restricts to the same program on the three
complete chunks and fixes every remaining bit. -/
theorem run_extendBulk {k : ℕ} (program : List Gate) (w : Fin k → Bool) :
    run program w = extendBulk (run program) w := by
  let n := 3 * (k/3)
  have hn : n ≤ k := by dsimp [n]; omega
  have h : k/3 = n/3 := by dsimp [n]; omega
  let v (j : Fin n) := w (Fin.castLE hn j)
  have hv : agrees h w v := by
    intro c i
    unfold chunkWord v
    apply congrArg w
    apply Fin.ext
    simp [← h]
  have same := agrees_run program hv
  funext x
  obtain ⟨a,rfl⟩ := (threeChunksWithTail k).symm.surjective x
  cases a with
  | inr j =>
    rw [run_tail]
    simp [extendBulk, threeChunksWithTail_tail]
  | inl ci =>
    obtain ⟨c,i⟩ := ci
    have small : ((threeChunksWithTail k).symm (.inl (c,i))).val < n := by
      have ci := c.isLt
      have ii := i.isLt
      simp only [threeChunksWithTail_bulk, n]
      have hc : c.val ≤ 2 := by omega
      have mul := Nat.mul_le_mul_left (k/3) hc
      omega
    rw [extendBulk, dite_eq_left small]
    apply (same c i).trans
    apply congrArg (run program v)
    apply Fin.ext
    simp [← h]

/-- Running the emitted swaps in reverse list order followed by all 36 native
gates gives the round interpreter for every serialized round. -/
theorem nativeRound_eq_executeRound {k : ℕ} (code : RoundCode) (w : Fin k → Bool) :
    run (gates code.1) (code.2.reverse.foldl (fun z q => swapPair q z) w) =
      executeRound @runTables code w := by
  rw [run_extendBulk, List.foldl_reverse]
  have e : (@run (3 * (k/3)) (gates code.1)) = runTables code.1 := funext (run_gates code.1)
  rw [e]
  rfl

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial tape assembly of the position-permutation stream -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code PositionPreparation Reflections
set_option synthInstance.maxSize 5000

noncomputable def WellFormed (k G : ℕ) : Op → Prop
  | .inl q => q.1 ≠ q.2
  | .inr (.inl (r,t)) => r.length < G ∧ ∃ read : Fin (k/3) → Option (Fin (k/3)),
      t = List.ofFn fun j => tally (((read j).map Fin.val).getD (k/3))
  | .inr (.inr (.inl (s,d))) => s.length < k/3 ∧ d.length < k/3
  | .inr (.inr (.inr (a,b))) => a.length < k ∧ b.length < k ∧ a.length ≠ b.length ∧ 3*(k/3) ≤ a.length

theorem passes_length (n g : ℕ) (t : List Tally) : (passes (tally n,tally g,t)).length ≤ 3*g := by
  rw [passes_range]
  simpa only [List.length_range,Nat.mul_one] using length_flatMap_le (List.range (3*g)) _ 1
    (fun a _ => by
      rw [pass_value]
      split
      · simp
      · dsimp only
        split <;> simp)

theorem expand_length (n g : ℕ) (a : Gate) :
    (expand ((tally n,tally g),a)).length ≤ 4+3*g := by
  have p := passes_length n g (normalize (tally n,a.2.2))
  have h := gather_length a.1 a.2.1
  simp only [expand,List.length_append,List.length_map,List.length_reverse]
  omega

theorem roundStream_length (n g : ℕ) (c : RoundCode) :
    (roundStream ((tally n,tally g),c)).length ≤ c.2.length+36*(4+3*g) := by
  have h := length_flatMap_le (gates c.1) (fun a => expand ((tally n,tally g),a)) (4+3*g)
    (fun a _ => expand_length n g a)
  simpa only [roundStream,List.length_append,List.length_map,List.length_reverse,polyPush,← List.flatMap_def,gates_length]
    using Nat.add_le_add_left h c.2.length

theorem assemble_length {k : ℕ} (G : ℕ) (p : Equiv.Perm (Fin k)) :
    (assemble (tally G,table p)).length ≤ 72*(4+3*G)+4 := by
  have clock : ruler (table p) = tally k := by rw [← recover_tally (ruler (table p)),ruler_length,table,List.length_ofFn]
  simp only [assemble,clock,third_tally,List.length_append]
  have a := roundStream_length (k/3) G (compilePositions (table p)).1
  have b := roundStream_length (k/3) G (compilePositions (table p)).2
  have tail := PositionPreparation.tail_count p
  omega

theorem passes_valid {k G : ℕ} (t : PositionPreparation.ReadTable) (q : Op)
    (h : q ∈ passes (tally (k/3),tally G,normalize (tally (k/3),t))) : WellFormed k G q := by
  rw [passes_range] at h
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp h
  rw [pass_value] at ha
  split at ha
  · rename_i hr
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨by simpa using hr,_,normalize_value t⟩
  · dsimp only at ha
    split at ha
    · rename_i hi
      obtain rfl := List.mem_singleton.mp ha
      refine ⟨hi.2.2,?_⟩
      rw [tally_length]
      omega
    · contradiction

theorem expand_valid {k G : ℕ} (a : Gate) (q : Op)
    (hq : q ∈ expand ((tally (k/3),tally G),a)) : WellFormed k G q := by
  simp only [expand,List.mem_append,List.mem_map,List.mem_reverse] at hq
  rcases hq with (⟨b,hb,rfl⟩ | h) | ⟨b,hb,rfl⟩
  · exact gather_distinct _ _ _ hb
  · exact passes_valid _ _ h
  · exact gather_distinct _ _ _ hb

theorem round_valid {k G : ℕ} (p : Equiv.Perm (Fin k)) (hp : Function.Involutive p)
    (q : Op) (hq : q ∈ roundStream ((tally (k/3),tally G),roundSpec p hp)) : WellFormed k G q := by
  simp only [roundStream,List.mem_append] at hq
  rcases hq with h | h
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    rw [List.mem_reverse] at hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    obtain ⟨high,low | different⟩ := (TailTable.mem_owners p j).mp hj
    all_goals
      simp only [WellFormed,tally_length]
      exact ⟨j.isLt,(p j).isLt, by omega, high⟩
  · obtain ⟨l,hl,hq⟩ := List.mem_flatten.mp h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
    exact expand_valid _ _ hq

theorem assemble_valid {k G : ℕ} (p : Equiv.Perm (Fin k)) (q : Op)
    (h : q ∈ assemble (tally G,table p)) : WellFormed k G q := by
  have clk : ruler (table p) = tally k := by rw [← recover_tally (ruler (table p)),ruler_length,table,List.length_ofFn]
  simp only [assemble,clk,third_tally,compilePositions_value,List.mem_append] at h
  exact h.elim (round_valid (second p) (shiftedMirror_involutive p) q)
    (round_valid (first p) (forwardMirror_involutive p) q)

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Execution and preparation cost of the emitted position-permutation stream -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code PositionPreparation Reflections
set_option synthInstance.maxSize 5000

/-- Every emitted elementary address movement is its own inverse, including
the safe interpretation of malformed unary indices. -/
theorem act_twice {k : ℕ} (G : ℕ) (op : Op) (w : Fin k → Bool) :
    act G (act G w op) op = w := by
  rcases op with q | (⟨r,t⟩ | (⟨s,d⟩ | q))
  · exact swapWord_twice q w
  · exact gathered_twice _ w
  · exact gathered_twice _ w
  · funext x
    by_cases h : q.1.length < k ∧ q.2.length < k <;> simp [act,swapPair,h]

theorem passes_act {k : ℕ} (g : ℕ) (hg : 0 < g) (t : ReadTable) (w : Fin k → Bool) :
    (passes (tally (k/3),tally g,normalize (tally (k/3),t))).foldl (act g) w = directed (2,1,t) w := by
  refine (foldl_agree _ _ ?_).trans (passes_action g hg t w)
  intro a ha v
  rw [passes_range] at ha
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp ha
  rw [pass_value] at hr
  split at hr
  · obtain rfl := List.mem_singleton.mp hr
    rfl
  · dsimp only at hr
    split at hr
    · obtain rfl := List.mem_singleton.mp hr
      rfl
    · contradiction

theorem expand_action {k : ℕ} (g : ℕ) (hg : 0 < g) (a : Gate) (h : a.1 ≠ a.2.1)
    (w : Fin k → Bool) :
    (expand ((tally (k/3),tally g),a)).foldl (act g) w = directed a w := by
  obtain ⟨s,d,t⟩ := a
  simp only [expand,List.foldl_append,List.foldl_map]
  rw [passes_act g hg]
  exact gather_correct s d h t w

theorem roundStream_action {k : ℕ} (g : ℕ) (hg : 0 < g) (c : RoundCode) (w : Fin k → Bool) :
    (roundStream ((tally (k/3),tally g),c)).foldl (act g) w = executeRound @runTables c w := by
  rw [← nativeRound_eq_executeRound]
  simp only [roundStream,List.foldl_append,List.foldl_flatten,polyPush,List.foldl_map,run]
  apply foldl_agree
  exact fun a ha v => expand_action g hg a (gates_distinct _ a ha) v

theorem assemble_action {k G : ℕ} (hG : 0 < G) (p : Equiv.Perm (Fin k)) (w : Fin k → Bool) :
    (assemble (tally G,table p)).foldl (act G) w = w ∘ p := by
  have h : ruler (table p) = tally k := by rw [← recover_tally (ruler (table p)),ruler_length,table,List.length_ofFn]
  simp only [assemble,h,third_tally,List.foldl_append,roundStream_action G hG]
  exact execute_compilePositions p w

theorem rows_forward {k : ℕ} {B : Type*} (G : ℕ) (l : List Op) (f : (Fin k → Bool) → B)
    (w : Fin k → Bool) :
    (l.foldl (fun b op => b ∘ fun v => act G v op) f) (l.foldl (act G) w) = f w := by
  induction l generalizing f w with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons,ih,Function.comp_apply,act_twice]

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionNativeOp
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native binary address semantics for the physical instruction stream -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Strip

theorem nativeOp_twice (k G : ℕ) (q : Op) : Function.Involutive (nativeOp k G q) := by
  intro a
  apply prefixBit_injective k
  rw [nativeOp_bits,nativeOp_bits,act_twice]

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Position programs on native binary blocks

The bits of the destination address are the original bits read through the
position permutation. A payload found at a given destination therefore comes
from the address obtained by reading its bits through the inverse permutation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic Reflections

variable {k G : ℕ} (op : Op → Block 2 k → Block 2 k)

/-- One native implementation of a correctly interpreted opcode is involutive. -/
theorem native_involutive_of_bits (q : Op)
    (bits : ∀ b, prefixBit (op q b) = act G (prefixBit b) q) : Function.Involutive (op q) := by
  intro b
  apply prefixBit_injective k
  rw [bits, bits, act_twice]

theorem native_fold_bits (qs : List Op) (b : Block 2 k)
    (bits : ∀ q ∈ qs, ∀ a, prefixBit (op q a) = act G (prefixBit a) q) :
    prefixBit (qs.foldl (fun a q => op q a) b) = qs.foldl (act G) (prefixBit b) := by
  induction qs generalizing b with
  | nil => rfl
  | cons q qs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (op q b) (fun j hj => bits j (List.mem_cons_of_mem _ hj)),
      bits q List.mem_cons_self]

theorem row_at_image {Y : Type*} (qs : List Op) (f : Block 2 k → Y) (b : Block 2 k)
    (inv : ∀ q ∈ qs, Function.Involutive (op q)) :
    qs.foldl (fun z q => z ∘ op q) f (qs.foldl (fun a q => op q a) b) = f b := by
  induction qs generalizing f b with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.foldl_cons, ih _ _ (fun j hj => inv j (List.mem_cons_of_mem _ hj)),
      Function.comp_apply, inv q List.mem_cons_self b]

/-- The assembled stream sends each native block to the prescribed address.
The semantic hypothesis is needed only for opcodes that the assembler emits. -/
theorem assemble_native_forward_of_mem (hG : 0 < G) (p : Equiv.Perm (Fin k))
    (bits : ∀ q ∈ assemble (tally G,table p), ∀ a, prefixBit (op q a) = act G (prefixBit a) q)
    (b : Block 2 k) :
    (assemble (tally G,table p)).foldl (fun a q => op q a) b = permuteNative p b := by
  apply prefixBit_injective k
  rw [native_fold_bits op _ b bits, assemble_action hG p, permuteNative_bits]

/-- The sequential physical updates give the inverse pullback on native rows
for arbitrary payloads. -/
theorem assemble_native_rows_of_mem {Y : Type*} (hG : 0 < G) (p : Equiv.Perm (Fin k))
    (bits : ∀ q ∈ assemble (tally G,table p), ∀ a, prefixBit (op q a) = act G (prefixBit a) q)
    (f : Block 2 k → Y) :
    (assemble (tally G,table p)).foldl (fun z q => z ∘ op q) f = f ∘ (permuteNative p).symm := by
  funext b
  have h := row_at_image op _ f ((permuteNative p).symm b)
    (fun q h => native_involutive_of_bits op q (bits q h))
  simpa only [assemble_native_forward_of_mem op hG p bits, Equiv.apply_symm_apply, Function.comp_apply] using h

theorem assemble_native_rows_of_bits {Y : Type*}
    (bits : ∀ q a, prefixBit (op q a) = act G (prefixBit a) q)
    (hG : 0 < G) (p : Equiv.Perm (Fin k)) (f : Block 2 k → Y) :
    (assemble (tally G,table p)).foldl (fun z q => z ∘ op q) f = f ∘ (permuteNative p).symm :=
  assemble_native_rows_of_mem op hG p (fun q _ => bits q) f

theorem assemble_native_rows {Y : Type*} (hG : 0 < G) (p : Equiv.Perm (Fin k)) (f : Block 2 k → Y) :
    (assemble (tally G,table p)).foldl (fun z q => z ∘ nativeOp k G q) f =
      f ∘ (permuteNative p).symm :=
  assemble_native_rows_of_bits _ (nativeOp_bits k G) hG p f

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Orienting a row schedule for a physical address pullback -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
noncomputable section

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

theorem permuteNative_symm_pullback {k : ℕ} (q : Equiv.Perm (Fin k)) :
    (PositionProgram.permuteNative q).symm = flatBitPullback q.symm :=
  eq_flatBitPullback _ _ fun y j => congrFun (PositionProgram.permuteNative_symm_bits q y) j

end
namespace ReserveProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open Reflections (Table table next next_table)

noncomputable def applyPair (u : (Table × Table) × Tally) := next (u.1.1,next (u.1.2,u.2))

/-- To invert the input table, the tape program enumerates its positions and
reads the two computed reflection tables in reverse order. -/
noncomputable def inverseTable (t : Table) : Table :=
  polyPush applyPair (Reflections.prepare t, Iter.lineup (ruler t))

theorem inverseTable_poly : Poly inverseTable :=
  (Reflections.poly_prepare.pair ((Easy.ruler (Easy.identity (X := Table))).poly.compose Iter.poly_line)).compose
    (Poly.push ([],[]) [] (show Poly applyPair by unfold applyPair; fun_prop))

theorem inverseTable_value {k : ℕ} (q : Equiv.Perm (Fin k)) :
    inverseTable (table q) = table q.symm := by
  have e : ruler (table q) = tally k := by rw [← recover_tally (ruler (table q)),ruler_length]; simp [table]
  unfold inverseTable
  rw [Reflections.prepare_spec,e,Iter.lined]
  change (List.ofFn (fun j : Fin k => tally j.val)).map _ = List.ofFn _
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply,applyPair,next_table]
  have inverse := congrArg Equiv.symm (Reflections.factor q)
  exact congrArg (fun e : Equiv.Perm (Fin k) => tally (e j).val) inverse

theorem inverseTable_has {I : Type*} {r : Regime I} {k : I → ℕ}
    (q : ∀ i, Equiv.Perm (Fin (k i))) (tab : r.Has (fun i => table (q i))) :
    r.Has (fun i => table (q i).symm) := by
  simpa only [inverseTable_value] using tab.thenDo inverseTable_poly

end ReserveProgram
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveRulers
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating a unary field ruler within the full record volume -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveRulers
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Strip
open IntegerMultiplication.Loom IntegerMultiplication.Code

variable {X : Type} {r : Regime X} {n l : X → ℕ}

/-- Generate the physical low-field ruler directly from its unary bit width. -/
theorem binary {b : X → ℕ} (hb : r.Has (tally ∘ b)) (pos : ∀ x, 1 ≤ n x)
    (volume : ∀ x, 2 ^ b x ≤ n x * (l x + 1)) :
    Rip r n l r.header (fun x => send (tally (2 ^ b x))) := by
  have room (x : X) : Dims.room (field 2 (b x)) = 2 ^ b x :=
    (Dims.space (field 2 (b x))).symm.trans (lineSize 2 (b x))
  simpa only [room] using tape (Told.carrier (q := 2) (by decide) b hb) pos
    (fun x => (room x).le.trans (volume x))

end Controlled.ReserveRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReservePack
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing the low address suffix into each middle record -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReservePack
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Loom

variable {X Z : Type} [Codec Z] {S T U : X → Type}
variable (s : (x : X) → Series (S x)) (t : (x : X) → Series (T x)) (u : (x : X) → Series (U x))
variable (v : (x : X) → S x × T x → U x → Z)

/-- A physical list of original records, each storing its own symbol strip. -/
noncomputable def cells := stackRun (fun x => (s x).cart (t x)) (fun x a => strip (u x) (v x a))

/-- Each outer record holds all symbols of its complete low suffix, in order. -/
noncomputable def packedCells := stackRun s fun x a => strip ((t x).cart (u x)) (fun z => v x (a,z.1) z.2)

variable {w : X → ℝ} {src : X → Tree}

theorem carveLow (data : Carries w src (cells s t u v))
    (dims : Carries w src (fun x => rulers (s x) (t x)))
    (geometry : ∃ E : ℕ, ∀ x, ((s x).count + 1 : ℝ) * ((t x).count + 1) ≤ E * w x) :
    Carries w src (packedCells s t u v) := by
  let vals x := (s x).tab (fun a => (t x).tab (fun b => (u x).tab (v x (a,b))))
  have body := Strip.carve s t (fun x a => strip (u x) (v x a)) data dims geometry
  change Carries w src (fun x => stripe (s x) (fun a => stripe (t x) (fun b => strip (u x) (v x (a,b))))) at body
  simp only [strip, stripe_eq'] at body
  have flat := Carries.func (y := vals) body.budget body.out
    (List.map (List.flatten (α := Z))) Easy.flatten.mapping
  apply body.chain
  convert flat using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  simp only [packedCells, stackRun, strip, stripe_eq', vals, Series.grouped, Series.map_tab]
  rfl

theorem restoreLow (data : Carries w src (packedCells s t u v))
    (dims : Carries w src (fun x => rulers ((s x).cart (t x)) (u x)))
    (geometry : ∃ E : ℕ, ∀ x, (((s x).cart (t x)).count + 1 : ℝ) * ((u x).count + 1) ≤ E * w x) :
    Carries w src (cells s t u v) := by
  let leaf x (a : S x × (T x × U x)) := send (v x (a.1,a.2.1) a.2.2)
  have flat := Strip.flatten s (fun x => (t x).cart (u x)) leaf data
  have flat' : Carries w src (fun x => stripe (((s x).cart (t x)).cart (u x))
      (fun a => send (v x a.1 a.2))) := by
    convert flat using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    exact ((Adopt.rotate (s x) (t x) (u x)).packet (leaf x)).symm
  exact Strip.carve (fun x => (s x).cart (t x)) u (fun x a => send (v x a.1 a.2))
    flat' dims geometry

/-- The physical record and symbol rulers can be sampled before running the
middle program, including when the symbol width exceeds the header scale. -/
theorem readRulers (nonempty : ∀ x, 0 < ((s x).cart (t x)).count)
    (data : Carries w src (cells s t u v)) :
    Carries w src (fun x => rulers ((s x).cart (t x)) (u x)) := by
  let rows x := ((s x).cart (t x)).tab (fun a => (u x).tab (v x a))
  have d : Carries w src (fun x => send (rows x)) := by
    change Carries w src (fun x => stripe ((s x).cart (t x)) (fun a => strip (u x) (v x a))) at data
    simpa only [strip, stripe_eq', rows] using data
  let sample (l : List (List Z)) := (ruler l, ruler (l.headD []))
  have e : Easy sample := by unfold sample; fun_prop
  apply d.chain
  convert Carries.func (y := rows) d.budget d.out sample e using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  have top : (rows x).length = ((s x).cart (t x)).count := Series.card ..
  have first : ((rows x).headD []).length = (u x).count := by
    obtain ⟨a,ls,hs⟩ := List.exists_cons_of_ne_nil (l := rows x) (fun h => by
      have := nonempty x; rw [h, List.length_nil] at top; omega)
    have ha : a ∈ rows x := hs ▸ List.mem_cons_self
    obtain ⟨b,hb⟩ := (Series.elements ..).mp ha
    simp only [hs, List.headD_cons, ← hb, Series.card]
  have tallyR {Y : Type} (l : List Y) : ruler l = tally l.length := by
    rw [← ruler_length l]
    exact (recover_tally _).symm
  simp only [sample, send_prod, tallyR, top, first]

variable (n B : X → ℕ)
variable (f : (x : X) → Block 2 (n x + B x) → U x → Z)

noncomputable def raw := stackRun (fun x => line 2 (n x + B x)) (fun x a => strip (u x) (f x a))

noncomputable def grouped := stackRun (fun x => line 2 (n x)) fun x a =>
  strip ((line 2 (B x)).cart (u x)) (fun z => f x ((prefixView rfl).cast (a,z.1)) z.2)

noncomputable def localData (x : X) (a : Block 2 (n x) × Block 2 (B x)) := f x ((prefixView rfl).cast a)

theorem raw_cells : raw u n B f =
    cells (fun x => line 2 (n x)) (fun x => line 2 (B x)) u (localData n B f) := by
  funext x
  exact (prefixView (p := n x) (n := B x) rfl).packet _

noncomputable def restoreRulers (x : X) := rulers ((line 2 (n x)).cart (line 2 (B x))) (u x)

variable {r : Regime X} (m : X → ℕ) (hm : ∀ x, 0 < m x) (hu : ∀ x, (u x).count ≤ m x)

include hm hu in
theorem raw_alive (C : ℕ) (symbol : ∀ x a i, (send (f x a i)).count ≤ C) :
    Alive r (records n) (packed B m) (raw u n B f) := by
  refine ⟨0, Carries.idles (unit_mass (fun _ => Nat.two_pow_pos _) _) ⟨C + 4, fun x => ?_⟩⟩
  have leaf (a) : (strip (u x) (f x a)).count ≤ m x * (C+3) := by
    apply (stripe_size _ _ C (symbol x a)).trans
    have big := Nat.mul_le_mul_right (C+1) (hu x)
    calc
      _ ≤ m x * (C+1) + 1 := Nat.add_le_add_right big 1
      _ ≤ m x * (C+1) + m x * 2 := by have := hm x; omega
      _ = _ := by ring
  have h := stripe_size (line 2 (n x+B x)) _ _ leaf
  change (raw u n B f x).count ≤ _ at h
  rw [lineSize, pow_add] at h
  have bound : (raw u n B f x).count ≤ (C+4) * (2^n x * (2^B x * m x + 1)) := by
    let N := 2^n x
    let T := 2^B x
    have ht := hm x
    have hp : 0 < N*T := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    have hs : 1 ≤ N := Nat.two_pow_pos _
    change (raw u n B f x).count ≤ N*T*(m x*(C+3)+1)+1 at h
    change _ ≤ (C+4)*(N*(T*m x+1))
    have v := Nat.le_mul_of_pos_right (N*T) ht
    nlinarith only [h,v,hs,Nat.zero_le (C*N)]
  simpa only [mass, pow_zero, records, packed, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr bound

include hm in
theorem geometry {r : Regime X} (d : ℕ) (x : X) :
    ((line 2 (n x)).count + 1 : ℝ) * ((line 2 (B x)).count + 1) ≤
      4 * mass r (records n) (packed B m) d x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_le (r := r) (n := records n)
    (l := packed B m) (Nat.zero_le d) x) (by norm_num))
  simp only [mass, pow_zero, records, packed, lineSize]
  exact_mod_cast bounds (a := 2^n x) (b := 2^B x) (M := 2^B x) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    le_rfl (Nat.mul_le_mul_left _ (by have h := Nat.le_mul_of_pos_right (2^B x) (hm x); omega))

variable (hn : r.Has (tally ∘ n)) (hB : r.Has (tally ∘ B))

include hm hn hB in
/-- Carve the low suffix, emit the requested middle-program header, and save
the two rulers needed to restore arbitrary original record widths. -/
theorem prepare {head : X → Tree} (hh : r.Small head)
    (live : Alive r (records n) (packed B m) (raw u n B f)) :
    Drive r (records n) (packed B m) (raw u n B f)
      (together (restoreRulers u n B) (together head (grouped u n B f))) := by
  let s x := line 2 (n x)
  let t x := line 2 (B x)
  have pos (x : X) : 1 ≤ records n x := Nat.two_pow_pos _
  have roomT (x : X) : 2^B x ≤ records n x * (packed B m x + 1) :=
    (Nat.le_mul_of_pos_right _ (hm x)).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (pos x)))
  have roomS (x : X) : 2^n x ≤ records n x * (packed B m x + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have ds := (ReserveRulers.binary hn pos roomS).twice (ReserveRulers.binary hB pos roomT)
  have dims : Rip r (records n) (packed B m) r.header (fun x => rulers (s x) (t x)) := by
    change Rip r _ _ r.header (fun x => Tree.fork (send (tally (s x).count)) (send (tally (t x).count)))
    simpa only [s,t,lineSize] using ds
  have dc := (Drive.fetch pos live).chain dims
  have physical := Drive.self pos live
  obtain ⟨a,rawData⟩ := physical
  have data := (congrArg (Carries (mass r (records n) (packed B m) a)
    (together r.header (raw u n B f))) (raw_cells u n B f)).mp rawData
  obtain ⟨b,rules⟩ := dc
  have stored := readRulers s t u (localData n B f)
    (fun x => by simp only [s,t,Series.count_cart,lineSize] <;> positivity) data
  have groupedRun := carveLow s t u (localData n B f)
    (data.larger
      (mass_le (r := r) (n := records n) (l := packed B m) (by omega : a ≤ a+b)))
    (rules.larger (mass_le (by omega : b ≤ a+b)))
    ⟨4, geometry (r := r) n B m hm (a+b)⟩
  exact (show Drive r (records n) (packed B m) _ _ from ⟨a, stored⟩).twice
    ((Drive.small pos live hh).twice (show Drive r (records n) (packed B m) _ _ from ⟨a+b, groupedRun⟩))

/-- The original row volume measured in ungrouped payload symbols. -/
noncomputable def volume (n B m : X → ℕ) (x : X) : ℕ := records n x * packed B m x

include hm hu in
/-- The stored record and symbol rulers suffice to unpack the output in linear
time and space, independently of the size or cost of the middle program. -/
theorem restoreBounded (C : ℕ) (symbol : ∀ x a i, (send (f x a i)).count ≤ C) :
    Space.BoundedTask (volume n B m) (volume n B m)
      (together (restoreRulers u n B) (grouped u n B f)) (raw u n B f) := by
  let w (x : X) : ℝ := volume n B m x
  have pos (x : X) : 0 < volume n B m x :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _) (hm x))
  have wp (x : X) : 1 ≤ w x := by
    dsimp only [w]
    exact_mod_cast (show 1 ≤ volume n B m x from pos x)
  have addr (x : X) : 2^n x * 2^B x ≤ volume n B m x := by
    unfold volume records packed
    rw [← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (hm x)
  have bead (x : X) : (u x).count ≤ volume n B m x :=
    (hu x).trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))
  have rv : Volume w (restoreRulers u n B) := by
    refine ⟨7,fun x => ?_⟩
    have h : (restoreRulers u n B x).count ≤ 7 * volume n B m x := by
      change size (tally _) + size (tally _) + 1 ≤ _
      simp only [size_tally, tally_length, Series.count_cart, lineSize]
      have a := addr x
      have b := bead x
      have p := pos x
      omega
    dsimp only [w]
    exact_mod_cast h
  have gv : Volume w (grouped u n B f) := by
    refine ⟨C+4, fun x => ?_⟩
    let p := packed B m x
    let N := records n x
    have hp : 0 < p := Nat.mul_pos (Nat.two_pow_pos _) (hm x)
    have hN : 0 < N := Nat.two_pow_pos _
    have leaf (a) :
        (strip ((line 2 (B x)).cart (u x))
          (fun z => f x ((prefixView rfl).cast (a,z.1)) z.2)).count ≤ p*(C+1)+1 := by
      apply (stripe_size _ _ C (fun _ => symbol ..)).trans
      simp only [Series.count_cart, lineSize]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hu x))) _
    have hh := stripe_size (line 2 (n x)) _ _ leaf
    change (grouped u n B f x).count ≤ _ at hh
    rw [lineSize] at hh
    have hn : N ≤ N*p := Nat.le_mul_of_pos_right _ hp
    change (grouped u n B f x).count ≤ N*(p*(C+1)+1+1)+1 at hh
    have bound : (grouped u n B f x).count ≤ (C+4)*(N*p) := by nlinarith
    change (grouped u n B f x).count ≤ (((C+4 : ℕ) : ℝ) * ((N*p : ℕ) : ℝ))
    exact_mod_cast bound
  have left := Carries.dropRight wp rv gv
  have right := Carries.dropLeft wp rv gv
  apply boundedOfCarries
  rw [raw_cells u n B f]
  apply restoreLow (fun x => line 2 (n x)) (fun x => line 2 (B x)) u (localData n B f) right left
  refine ⟨4, fun x => ?_⟩
  simp only [Series.count_cart, lineSize]
  have h := bounds (a := 2^n x * 2^B x) (b := (u x).count) (M := m x)
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (hm x) (hu x)
    (show 2^n x * 2^B x * m x ≤ volume n B m x by simp only [volume,records,packed,Nat.mul_assoc,le_refl])
  dsimp only [w]
  exact_mod_cast h

end Controlled.ReservePack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveSmallTape
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling small permutation tables into elementary exchanges -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveSmall

open IntegerMultiplication IntegerMultiplication.Code
open Reflections (Table Pair table next next_table)

theorem compile_table {k : ℕ} (p : Equiv.Perm (Fin k)) :
    compile (table p) = ReserveProgram.encodedMoves
      (((List.finRange k).filter fun j => decide (j < p j)).map fun j => (j, p j)) := by
  have h : Iter.lineup (ruler (table p)) = (List.finRange k).map (fun j => tally j.val) := by
    rw [← recover_tally (ruler (table p)), ruler_length,
      show (table p).length = k by simp [table], Iter.lined, ← List.ofFn_id k, List.map_ofFn]
    rfl
  simp only [compile, h, polyPush, List.map_map, List.filter_map, Function.comp_def,
    next_table, Iter.small, tally_length, ReserveProgram.encodedMoves, ReserveProgram.endpointPair]
  rfl

theorem compileBoth_table {k : ℕ} (p : Equiv.Perm (Fin k)) :
    compileBoth (table p) = compile (table (Reflections.second p)) ++
      compile (table (Reflections.first p)) := by
  simp only [compileBoth, Reflections.prepare_spec]

end Controlled.ReserveSmall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveSmall
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Position exchanges for a permutation of bounded width -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveSmall

open IntegerMultiplication IntegerMultiplication.Code

variable {k : ℕ}

theorem fullHeader_spec (p : Equiv.Perm (Fin k)) :
    fullHeader (Reflections.table p) = flatSwapInput k (fullMoves p) := by
  have width : ruler (Reflections.table p) = tally k := by
    rw [← recover_tally (ruler _), ruler_length, Reflections.table, List.length_ofFn]
  simp only [fullHeader, width, compileBoth_table, compile_table, flatSwapInput, fullMoves,
    List.map_append, moves, ReserveShort.lowerList, ReserveProgram.encodedMoves]
  rfl

end Controlled.ReserveSmall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledThree
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Choosing source, target and auxiliary among three equal chunks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
open IntegerMultiplication.Adic IntegerMultiplication.Packed IntegerMultiplication.Loom
open IntegerMultiplication.Code

namespace ChunkSwap

noncomputable def view (s : ChunkSwap) (n : ℕ) :
    Adopt (stock 2 (field 2 (s.front n)) (field 2 (s.gap n)) (field 2 (s.back n)) n) (triple n) :=
  match s with
  | .leftMiddle => (Adopt.omitL _).thenDo ((Adopt.same _).split (Adopt.omitL _))
  | .leftRight => (Adopt.omitL _).thenDo ((Adopt.same _).split ((Adopt.same _).split (Adopt.skip _)))
  | .middleRight => (Adopt.same _).split ((Adopt.same _).split ((Adopt.omitL _).thenDo (Adopt.skip _)))

theorem view_apply (s : ChunkSwap) (n : ℕ)
    (a : SpanKey (field 2 (s.front n)) (field 2 (s.gap n)) (field 2 (s.back n)) (Block 2 n)) :
    (s.view n).cast (swapper _ _ _ a) = s.apply ((s.view n).cast a) := by
  cases s <;> rfl

end ChunkSwap
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTriangular
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Port.Lag.active_iff _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_selected _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.view_update _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descending-row implementation of a triangular address change

A row first scales its diagonal field and then adds rational multiples of
earlier fields. Executing the rows in descending address order preserves the
source values needed by every row. The resulting list consists entirely of
legal P192 scaling and controlled-shift instructions, uniformly in the digit
width, and has zero recursive interchange calls.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeTriangular

open IntegerMultiplication IntegerMultiplication.Port

noncomputable section

variable {J : Type} [DecidableEq J] {d p : ℕ}
variable (slot : Fin d → Spot J) (diag : Fin d → Span p)
    (sub : Fin d → Fin d → Pinpoint p)

noncomputable def gathers (i : Fin d) (cols : List (Fin d)) : List (Lag J p) :=
  cols.map fun k => Lag.gather (slot i) (slot k) (sub i k)

noncomputable def row (i : Fin d) : List (Lag J p) :=
  Lag.width (slot i) (diag i) :: gathers slot sub i (before i)

noncomputable def rows : ℕ → List (Lag J p)
  | 0 => []
  | k+1 => if hk : k < d then row slot diag sub ⟨k,hk⟩ ++ rows k else rows k

theorem gather_effect (hs : Function.Injective slot) (f : ℕ)
    (x : Duplex J (Tower p f)) (i : Fin d) (cols : List (Fin d)) (hi : i ∉ cols)
    (a : Spot J) :
    hear ((gathers slot sub i cols).foldl (Lag.fire f) x) a =
      if a = slot i then hear x (slot i) +
        (cols.map fun k => (sub i k).stamp f * hear x (slot k)).sum else hear x a := by
  induction cols generalizing x with
  | nil => by_cases e : a = slot i <;> simp [gathers,e]
  | cons k ks ih =>
    simp only [List.mem_cons,not_or] at hi
    simp only [gathers,List.map_cons,List.foldl_cons]
    rw [← gathers, ih _ hi.2]
    have hp (j : Fin d) (hj : j ∈ ks) : slot j ≠ slot i :=
      hs.ne (fun he => hi.2 (he ▸ hj))
    have hm : ks.map (fun j => (sub i j).stamp f *
        hear (Lag.fire f x (.gather (slot i) (slot k) (sub i k))) (slot j)) =
        ks.map (fun j => (sub i j).stamp f * hear x (slot j)) := by
      apply List.map_congr_left
      intro j hj
      simp [Lag.fire, hp j hj]
    rw [hm]
    by_cases ha : a = slot i
    · simp [ha, Lag.fire, add_assoc]
    · simp [ha, Lag.fire]

theorem row_effect (hs : Function.Injective slot) (f : ℕ)
    (x : Duplex J (Tower p f)) (i : Fin d) (a : Spot J) :
    hear ((row slot diag sub i).foldl (Lag.fire f) x) a =
      if a = slot i then rowValue slot diag sub f x i else hear x a := by
  simp only [row, List.foldl_cons]
  rw [gather_effect slot sub hs _ _ _ _ (by simp [before])]
  by_cases ha : a = slot i
  · simp only [ha, ite_true, if_true, rowValue, Lag.fire, placed, before]
    rw [Finset.sum_map_toList]
    apply congrArg (fun z => (diag i).land f * hear x (slot i) + z)
    apply Finset.sum_congr rfl
    intro k hk
    have hki := hs.ne (Finset.mem_Iio.mp hk).ne
    simp [hki]
  · simp [ha,Lag.fire]

theorem rows_effect (hs : Function.Injective slot) (f k : ℕ)
    (x : Duplex J (Tower p f)) :
    let y := (rows slot diag sub k).foldl (Lag.fire f) x
    (∀ i : Fin d, i.val < k → hear y (slot i) = rowValue slot diag sub f x i) ∧
    (∀ a : Spot J, (∀ i : Fin d, i.val < k → a ≠ slot i) → hear y a = hear x a) := by
  induction k generalizing x with
  | zero => simp [rows]
  | succ k ih =>
    by_cases hk : k < d
    · let j : Fin d := ⟨k,hk⟩
      let z := (row slot diag sub j).foldl (Lag.fire f) x
      have hrow (a : Spot J) : hear z a =
          if a = slot j then rowValue slot diag sub f x j else hear x a :=
        row_effect slot diag sub hs f x j a
      simp only [rows, dite_eq_left hk, List.foldl_append]
      change (∀ i : Fin d, i.val < k+1 → _ = _) ∧ _
      obtain ⟨before', outside⟩ := ih z
      constructor
      · intro i hi
        by_cases hit : i.val = k
        · have hij : i = j := Fin.ext hit
          subst i
          rw [outside (slot j) (fun i hi' => hs.ne (by intro e; subst i; change k < k at hi'; omega))]
          exact (hrow (slot j)).trans (ite_eq_left rfl)
        have hlt : i.val < k := by omega
        rw [before' i hlt]
        have hne {l : Fin d} (h : l ≤ i) : slot l ≠ slot j :=
          hs.ne (fun he => by have h' : l.val ≤ i.val := h; subst l; change k ≤ i.val at h'; omega)
        simp only [rowValue, hrow, hne (le_refl i), ite_false, if_false]
        apply congrArg (fun z => (diag i).land f * hear x (slot i) + z)
        apply Finset.sum_congr rfl
        intro l hl
        rw [ite_eq_right (hne (Finset.mem_Iio.mp hl).le)]
      · intro a ha
        rw [outside a (fun i hi => ha i (by omega))]
        exact (hrow a).trans (ite_eq_right (ha j (by change k < k+1; omega)))
    · simp only [rows, dite_eq_right hk]
      obtain ⟨h1,h2⟩ := ih x
      exact ⟨fun i _ => h1 i (by have := i.isLt; omega),
        fun a ha => h2 a (fun i hi => ha i (by omega))⟩

/-- A single finite list for all field widths. `order` is the physical order
of the P192 two-wing layout; any ordered subset of its fields may participate. -/
theorem compile (r : J → ℕ) (hs : Function.Injective slot)
    (order : ∀ i j, i < j → Lag.early r (slot i) (slot j)) :
    ∃ program : List (Lag J p), (∀ a ∈ program, a.legal r ∧ a.prices = 0) ∧
      ∀ f (x : Duplex J (Tower p f)),
        let y := program.foldl (Lag.fire f) x
        (∀ i, hear y (slot i) = rowValue slot diag sub f x i) ∧
        (∀ a, (∀ i, a ≠ slot i) → hear y a = hear x a) := by
  refine ⟨rows slot diag sub d, ?_, ?_⟩
  · suffices ∀ k a, a ∈ rows slot diag sub k → a.legal r ∧ a.prices = 0 from this d
    intro k
    induction k with
    | zero => simp [rows]
    | succ k ih =>
      intro a ha
      rw [rows] at ha
      split_ifs at ha with hk
      · rcases List.mem_append.mp ha with ha|ha
        · rcases List.mem_cons.mp ha with rfl|hm
          · exact ⟨trivial,rfl⟩
          · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
            exact ⟨order _ _ (by simpa [before] using hj), rfl⟩
        · exact ih a ha
      · exact ih a ha
  · intro f x
    obtain ⟨h₁,h₂⟩ := rows_effect slot diag sub hs f d x
    exact ⟨fun i => h₁ i i.isLt, fun a h => h₂ a (fun i _ => h i)⟩

end
end InterchangeTriangular

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeCalls
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Charged calls of the address program

Each P192 pivot issues exactly one call to the interchange of two fields at
the supplied digit width. Its query includes the new prefix, gap, and suffix
descriptors. The reindexing through the two chosen fields preserves the
physical stream order, so preparing and returning the payload involves no
implicit array permutation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Adic IntegerMultiplication.Loom

/-- A recursive request contains one stream. Its record bound is a proof
parameter; the shape and field width are sent to the program explicitly. -/
structure Request (b : ℕ) where
  before : Dims.Tape
  between : Dims.Tape
  after_ : Dims.Tape
  width : ℕ
  recordWidth : ℕ
  contents : SpanKey before between after_ (Block b width) → Tree

namespace Request

noncomputable abbrev rows {b} (a : Request b) := stock b a.before a.between a.after_ a.width
noncomputable abbrev header {b} (a : Request b) :=
  send (tally a.width, shape a.before, shape a.between, shape a.after_)

noncomputable abbrev job (b : ℕ) : Job (Request b) where
  issue a := Tree.fork a.header (stripe a.rows a.contents)
  reply a := stripe a.rows (a.contents ∘ swapper _ _ _)

end Request

end InterchangeAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRequestHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading and bounding the recursive interchange descriptor -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Adic IntegerMultiplication.Loom IntegerMultiplication.Staff

variable {I : Type} {b : ℕ}

noncomputable abbrev Admissible (a : Request b) :=
  ∀ d ∈ a.before ++ a.between ++ a.after_, 2 ≤ d ∧ d ≤ b

variable (xs : I → Request b)

noncomputable abbrev recordVolume (a : Request b) := a.rows.count * (a.recordWidth + 1)

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangePackedRequest
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recursive requests over the same packed alphabet at every level -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom

variable {I F : Type} {b : ℕ}

/-- The uniform domain of positive-width calls, before any padding threshold is chosen. -/
noncomputable def Packed (digit : F → Tree) (a : Request b) : Prop :=
  Admissible a ∧ 0 < a.width ∧ ∀ k, record digit a.recordWidth (a.contents k)

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFatRecursion
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing the literal recursive interchange on sufficiently wide records

The local program is first compiled on *all* admissible internal requests.
Only after it supplies its polynomial degree do we restrict the recursive
job to a domain closed under the actual children in that program's ledger.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Loom

variable {b : ℕ}

noncomputable def Thick (k : ℕ) (a : Request b) := (Nat.log 2 a.rows.count + 1) ^ k ≤ a.recordWidth + 1

noncomputable abbrev ThickRequest (valid : Request b → Prop) (k : ℕ) :=
  {a : Request b // valid a ∧ Thick k a}

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangePivot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Port.Lag.active_iff _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_selected _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.view_update _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Arbitrary field transpositions using the P192 opposite-wing pivot

For two fields on the same wing the pivot sequence passes through an occupied
field on the other wing and restores its original contents. There is no
requirement for a spare zero coordinate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangePivot

open IntegerMultiplication.Port

variable {J : Type} [DecidableEq J] {p : ℕ}

theorem pivot_hear (h d : J) (f : ℕ) (x : Duplex J (Tower p f)) (u : Spot J) :
    hear (Lag.fire f x (.pivot h d)) u =
      hear x (Equiv.swap (false,h) (true,d) u) := by
  by_cases e : u = (false,h)
  · simp [e,Lag.fire]
  by_cases e' : u = (true,d)
  · simp [e',Lag.fire]
  simp [Equiv.swap_apply_of_ne_of_ne e e',Lag.fire,e,e']

/-- A physical transposition with price at most three which works on all
occupied addresses for every width and restores the relay field. -/
theorem compile (r : J → ℕ) (s t : Spot J) :
    ∃ l : List (Lag J p), (∀ a ∈ l, a.legal r) ∧ (l.map Lag.prices).sum ≤ 3 ∧
      ∀ f (x : Duplex J (Tower p f)) u,
        hear (l.foldl (Lag.fire f) x) u = hear x (Equiv.swap s t u) := by
  by_cases h : s = t
  · subst t
    exact ⟨[], by simp, by simp, by simp⟩
  rcases s with ⟨_|_, i⟩ <;> rcases t with ⟨_|_, j⟩
  · refine ⟨[.pivot i i, .pivot j i, .pivot i i], by simp [Lag.legal], by simp [Lag.prices], ?_⟩
    intro f x u
    simp only [List.foldl_cons, List.foldl_nil, pivot_hear]
    rw [Equiv.swap_comm (false,j) (true,i), relay (Ne.symm h) (by simp)]
  · exact ⟨[.pivot i j], by simp [Lag.legal], by simp [Lag.prices], pivot_hear i j⟩
  · refine ⟨[.pivot j i], by simp [Lag.legal], by simp [Lag.prices], ?_⟩
    intro f x u
    rw [Equiv.swap_comm (true,i)]
    exact pivot_hear j i f x u
  · refine ⟨[.pivot i i, .pivot i j, .pivot i i], by simp [Lag.legal], by simp [Lag.prices], ?_⟩
    intro f x u
    simp only [List.foldl_cons, List.foldl_nil, pivot_hear]
    rw [Equiv.swap_comm (false,i) (true,i), relay (Ne.symm h) (by simp)]

end InterchangePivot

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpecialization
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Port.Lag.active_iff _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A single radix for the rational address instructions

The instruction set is finite once the shape of a stage is fixed. The prime
chosen here works for all positive field widths at once. Products,
inverse identities and zero entries of the address matrices are preserved.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open IntegerMultiplication.Port Finset Matrix

variable {I J K : Type*} {R : Type} [CommRing R]

/-- The finite program can store a single signed numerator/denominator pair
per rational entry. Its P192 interpretation is valid at every recursive width.
The option is empty precisely for rational zero, so invertible diagonals
supply a `Span` directly. -/
theorem exists_instruction_pinpoints (W : ℕ) (coeff : Finset ℚ) :
    ∃ b : ℕ, b.Prime ∧ W < b ∧ ∃ code : ℚ → Pinpoint b,
      ∀ x ∈ coeff, (code x = none ↔ x = 0) ∧ ∀ f, Token x ((code x).stamp f) := by
  classical
  obtain ⟨b, hb, _, hbound⟩ := eventually (insert (W : ℚ) coeff)
  have hW := (hbound _ (mem_insert_self ..)).2
  have hlookup (x : ℚ) (hx : x ∈ coeff) : ∃ c : Pinpoint b,
      (c = none ↔ x = 0) ∧ ∀ f, Token x (c.stamp f) := by
    by_cases hz : x = 0
    · subst x
      exact ⟨none, by simp, fun _ => Token.zero⟩
    have he := hbound x (mem_insert_of_mem hx)
    obtain ⟨c,hc⟩ := Pinpoint.from_rat x hb he.1 he.2
    refine ⟨c, ?_, hc⟩
    suffices c ≠ none by simp [this,hz]
    intro hc0
    have hr := recorded hb 1 x he.1 he.2 hz
    have hu := (hc 1).unique (match_denom hb 1 x he.1)
    rw [hc0] at hu
    have hb' : 1 < b^1 := by simpa using hb.one_lt
    have : Fact (1 < b^1) := ⟨hb'⟩
    rw [← hu] at hr
    exact not_isUnit_zero hr
  let code (x : ℚ) : Pinpoint b := if hx : x ∈ coeff then (hlookup x hx).choose else none
  refine ⟨b, hb, by simpa using hW, code, fun x hx => ?_⟩
  simpa [code, hx] using (hlookup x hx).choose_spec

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStarGather
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Port.Lag.active_iff _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_selected _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.view_update _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Performing an aligned transvection batch using controlled shifts

Matrices act on columns. Thus the transvections of a matrix product are
executed from right to left. Spectator fields are allowed to be occupied.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open IntegerMultiplication.Port Matrix

variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] {p : ℕ}

/-- The physical additions for an assigned layout, in execution order. -/
noncomputable def gatherProgram (slot : I → Spot J) (code : ℚ → Pinpoint p) :
    List (TransvectionStruct I ℚ) → List (Lag J p)
  | [] => []
  | a :: s => gatherProgram slot code s ++ [.gather (slot a.i) (slot a.j) (code a.c)]

omit [DecidableEq I] [DecidableEq J] [Fintype I] in
theorem gatherProgram_free (slot : I → Spot J) (rank : J → ℕ) (code : ℚ → Pinpoint p)
    (s : List (TransvectionStruct I ℚ))
    (h : ∀ a ∈ s, Lag.early rank (slot a.j) (slot a.i)) :
    (∀ a ∈ gatherProgram slot code s, a.legal rank) ∧
      ((gatherProgram slot code s).map Lag.prices).sum = 0 := by
  induction s with
  | nil => simp [gatherProgram]
  | cons a s ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun b hb => h b (.tail _ hb))
    exact ⟨fun b hb => (List.mem_append.mp hb).elim (h₁ b) (fun hb => by
      have he : b = .gather (slot a.i) (slot a.j) (code a.c) := List.mem_singleton.mp hb
      subst b
      exact h a (.head ..)), by simp [gatherProgram, h₂, Lag.prices]⟩

/-- Along selected fields the executed shifts realize the specialized matrix
product; every field outside the layout retains its original contents. -/
theorem gatherProgram_effect (slot : I → Spot J) (inj : Function.Injective slot)
    (code : ℚ → Pinpoint p) (s : List (TransvectionStruct I ℚ)) (f : ℕ)
    (x : Duplex J (Tower p f)) :
    let y := (gatherProgram slot code s).foldl (Lag.fire f) x
    (∀ i : I, hear y (slot i) =
      (((s.map (encodedTransvection code f)).prod) *ᵥ (fun j => hear x (slot j))) i) ∧
    (∀ w, (∀ i, w ≠ slot i) → hear y w = hear x w) := by
  induction s with
  | nil => simp [gatherProgram]
  | cons a s ih =>
    obtain ⟨ih₁,ih₂⟩ := ih
    simp only [gatherProgram, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.map_cons, List.prod_cons]
    constructor
    · intro i
      rw [← Matrix.mulVec_mulVec, encodedTransvection, Matrix.transvection, Matrix.add_mulVec,
        Matrix.one_mulVec, Matrix.single_mulVec]
      by_cases he : i = a.i
      · subst i
        simp [Lag.fire, ih₁]
      · simp [Lag.fire, inj.ne he, he, ih₁, Function.update_of_ne]
    · intro w hw
      simpa [Lag.fire, hw] using ih₂ w hw

/-- Conjugate a gather program by a physical layout swap. The swap is
charged twice, irrespective of the length of the batch. -/
theorem gatherProgram_conjugate (slot : I → Spot J) (inj : Function.Injective slot)
    (rank : J → ℕ) (code : ℚ → Pinpoint p) (s : List (TransvectionStruct I ℚ))
    (a b : Spot J) (l : List (Lag J p)) (hl : ∀ v ∈ l, v.legal rank)
    (hc : (l.map Lag.prices).sum ≤ 3)
    (he : ∀ f (x : Duplex J (Tower p f)) w,
      hear (l.foldl (Lag.fire f) x) w = hear x (Equiv.swap a b w))
    (hord : ∀ t ∈ s, Lag.early rank (Equiv.swap a b (slot t.j)) (Equiv.swap a b (slot t.i))) :
    ∃ program : List (Lag J p), (∀ v ∈ program, v.legal rank) ∧
      (program.map Lag.prices).sum ≤ 6 ∧
      ∀ f (x : Duplex J (Tower p f)),
        let y := program.foldl (Lag.fire f) x
        (∀ i : I, hear y (slot i) =
          ((s.map (encodedTransvection code f)).prod *ᵥ (fun j => hear x (slot j))) i) ∧
        (∀ w, (∀ i, w ≠ slot i) → hear y w = hear x w) := by
  let σ := Equiv.swap a b
  let slot' := σ ∘ slot
  have hss (w : Spot J) : σ (σ w) = w := Equiv.swap_apply_self a b w
  obtain ⟨h₁,h₂⟩ := gatherProgram_free slot' rank code s hord
  refine ⟨l ++ gatherProgram slot' code s ++ l, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · exact (List.mem_append.mp hv).elim (hl v) (h₁ v)
    · exact hl v hv
  · simp only [List.map_append, List.sum_append, h₂]
    omega
  · intro f x
    dsimp only
    rw [List.foldl_append, List.foldl_append]
    let z := l.foldl (Lag.fire f) x
    have hz : (fun i => hear z (slot' i)) = (fun i => hear x (slot i)) := by
      funext i
      exact (he f x (slot' i)).trans (congrArg (hear x) (hss (slot i)))
    obtain ⟨main, spec⟩ := gatherProgram_effect slot' (σ.injective.comp inj) code s f z
    rw [hz] at main
    constructor
    · intro i
      rw [he]
      exact main i
    · intro w hw
      rw [he]
      have eq : hear ((gatherProgram slot' code s).foldl (Lag.fire f) z) (σ w) =
          hear z (σ w) := spec (σ w) (fun i => σ.injective.ne (hw i))
      exact eq.trans ((he f x (σ w)).trans (congrArg (hear x) (hss w)))

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStarFamily
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Port.Lag.active_iff _root_.OAI.Computability.NearSquareRoot.Interchange.specializeAddress_apply _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One prime radix for a finite family of address changes

The choices of the elementary matrices, their coefficient encodings, and the
nonzero diagonal scalings precede the choice of field width. Their evaluated
product matches every entry of the original rational matrix via P192 tokens.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open Matrix IntegerMultiplication.Port Finset

variable {I : Type} [DecidableEq I] [Fintype I] {b : ℕ}

/-- Every matrix in the family gets a width-independent rational star program.
Only the finite table of coefficients and the prime radix are shared.
The optional additional coefficients allow several rectangular layouts to
reserve the same radix for subsequent instructions. -/
theorem exists_dependent_star_family {T : Type*} [Fintype T] {J : T → Type}
    [∀ t, DecidableEq (J t)] [∀ t, Fintype (J t)] (W : ℕ) (extra : Finset ℚ)
    (M : (t : T) → Matrix (J t) (J t) ℚ) (hM : ∀ t, IsUnit (M t)) :
    ∃ b : ℕ, b.Prime ∧ W < b ∧ ∃ code : ℚ → Pinpoint b,
      (∀ c ∈ extra, (code c = none ↔ c = 0) ∧ ∀ f, Token c ((code c).stamp f)) ∧
      ∀ t, ∃ (L R : List (List (TransvectionStruct (J t) ℚ))) (d : J t → Span b),
        (∀ s ∈ L, IsStar s) ∧ (∀ s ∈ R, IsStar s) ∧
        L.length + R.length ≤ 3 * Fintype.card (J t) ∧
        ∀ f, MatrixToken (M t) ((L.flatten.map (encodedTransvection code f)).prod *
          diagonal (fun i => (d i).land f) * (R.flatten.map (encodedTransvection code f)).prod) := by
  classical
  choose L R D hL hR hlen heq hn using fun t => factor_stars (M t)
  let coeff (t) := ((Finset.univ : Finset (J t)).image (D t)) ∪
    (((L t).flatten ++ (R t).flatten).map TransvectionStruct.c).toFinset
  let allCoeff := extra ∪ Finset.univ.biUnion coeff
  obtain ⟨b, hb, hW, code, hc⟩ := exists_instruction_pinpoints W allCoeff
  refine ⟨b, hb, hW, code, fun c hc' => hc c (mem_union_left _ hc'), fun t => ?_⟩
  have hc' (x : ℚ) (hx : x ∈ coeff t) :=
    hc x (mem_union_right _ (mem_biUnion.mpr ⟨t, mem_univ _, hx⟩))
  have hD (i : J t) := hc' (D t i) (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  have hd (i : J t) : ∃ d : Span b, code (D t i) = some d := by
    cases e : code (D t i) with
    | none => exact False.elim (hn t (hM t) i ((hD i).1.mp e))
    | some d => exact ⟨d, rfl⟩
  choose d hd using hd
  refine ⟨L t, R t, d, hL t, hR t, hlen t, fun f => ?_⟩
  have hstep (a : TransvectionStruct (J t) ℚ) (ha : a ∈ (L t).flatten ++ (R t).flatten) :
      MatrixToken a.toMatrix (encodedTransvection code f a) :=
    token_transvection code f a ((hc' a.c (mem_union_right _ (by
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)))).2 f)
  rw [heq t]
  apply MatrixToken.mul
  · apply MatrixToken.mul
    · exact MatrixToken.prod _ _ _ (fun a ha => hstep a (List.mem_append_left _ ha))
    · apply token_diagonal
      intro i
      simpa [hd, Pinpoint.stamp] using (hD i).2 f
  · exact MatrixToken.prod _ _ _ (fun a ha => hstep a (List.mem_append_right _ ha))

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStarOrder
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_selected _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.view_update
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moving a star centre to an extreme physical field

The H wing precedes the N wing, with both wings ordered by the supplied field
rank. One interchange moves an occupied centre to either extreme of any
finite set of selected positions, exchanging the two occupied fields.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open IntegerMultiplication.Port

variable {I J : Type} [Finite I] [DecidableEq J]

omit [DecidableEq J] in
theorem early_of_key_lt {rank : J → ℕ} {s t : Spot J}
    (h : physicalKey rank s < physicalKey rank t) : Lag.early rank s t := by
  rcases s with ⟨u, i⟩
  rcases t with ⟨v, j⟩
  change toLex (u, rank i) < toLex (v, rank j) at h
  rw [Prod.Lex.toLex_lt_toLex] at h
  cases u <;> cases v <;> simp_all (config := {decide := true}) [Lag.early]

/-- Conjugating by this swap makes every gather controlled by the centre legal. -/
theorem exists_first_swap (slot : I → Spot J) (rank : J → ℕ) (i₀ : I)
    (hs : Function.Injective slot) (hr : Function.Injective rank) :
    ∃ b : Spot J, ∀ i ≠ i₀,
      Lag.early rank (Equiv.swap (slot i₀) b (slot i₀)) (Equiv.swap (slot i₀) b (slot i)) := by
  classical
  let _ := Fintype.ofFinite I
  let key := physicalKey rank ∘ slot
  have hk : Function.Injective key := (physicalKey_injective hr).comp hs
  obtain ⟨e, _, hmin⟩ := Finset.exists_min_image Finset.univ key ⟨i₀, Finset.mem_univ _⟩
  refine ⟨slot e, fun i hi => ?_⟩
  obtain ⟨j, hj, heq⟩ := swap_other_slot hs i₀ e i hi
  rw [Equiv.swap_apply_left, heq]
  exact early_of_key_lt ((hmin j (Finset.mem_univ _)).lt_of_ne (hk.ne hj.symm))

/-- Conjugating by this swap makes every gather into the centre legal. -/
theorem exists_last_swap (slot : I → Spot J) (rank : J → ℕ) (i₀ : I)
    (hs : Function.Injective slot) (hr : Function.Injective rank) :
    ∃ b : Spot J, ∀ i ≠ i₀,
      Lag.early rank (Equiv.swap (slot i₀) b (slot i)) (Equiv.swap (slot i₀) b (slot i₀)) := by
  classical
  let _ := Fintype.ofFinite I
  let key := physicalKey rank ∘ slot
  have hk : Function.Injective key := (physicalKey_injective hr).comp hs
  obtain ⟨e, _, hmax⟩ := Finset.exists_max_image Finset.univ key ⟨i₀, Finset.mem_univ _⟩
  refine ⟨slot e, fun i hi => ?_⟩
  obtain ⟨j, hj, heq⟩ := swap_other_slot hs i₀ e i hi
  rw [Equiv.swap_apply_left, heq]
  exact early_of_key_lt ((hmax j (Finset.mem_univ _)).lt_of_ne (hk.ne hj))

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStarCompile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Port.Lag.active_iff _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_selected _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.view_update _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling batches of rational field operations

After moving the common source to the first position, or the common
destination to the last, each addition is an earlier-controlled shift.
Two swaps restore the layout. The six-call upper bound counts physical
cross-wing pivots and does not depend on the number of shifts in a batch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open IntegerMultiplication.Port Matrix

variable {I J : Type} [DecidableEq J] [DecidableEq I] [Fintype I] {p : ℕ}

/-- One program works for all prime-power digit widths. This property
requires the action on unselected occupied address fields as well. -/
noncomputable def CompilesOn (slot : I → Spot J) (rank : J → ℕ) (cost : ℕ)
    (M : (f : ℕ) → Matrix I I (Tower p f)) : Prop :=
  ∃ program : List (Lag J p), (∀ v ∈ program, v.legal rank) ∧
    (program.map Lag.prices).sum ≤ cost ∧
    ∀ f (x : Duplex J (Tower p f)),
      let y := program.foldl (Lag.fire f) x
      (∀ i : I, hear y (slot i) = (M f *ᵥ (fun j => hear x (slot j))) i) ∧
      (∀ w, (∀ i, w ≠ slot i) → hear y w = hear x w)

theorem compile_star (slot : I → Spot J) (inj : Function.Injective slot)
    (rank : J → ℕ) (jr : Function.Injective rank)
    (code : ℚ → Pinpoint p) (s : List (TransvectionStruct I ℚ)) (hstar : IsStar s) :
    CompilesOn slot rank 6 (fun f => (s.map (encodedTransvection code f)).prod) := by
  suffices h : ∃ a b : Spot J, ∀ t ∈ s,
      Lag.early rank (Equiv.swap a b (slot t.j)) (Equiv.swap a b (slot t.i)) by
    obtain ⟨a,b,ho⟩ := h
    obtain ⟨l,hl,hc,he⟩ := InterchangePivot.compile (p := p) rank a b
    exact gatherProgram_conjugate slot inj rank code s a b l hl hc he ho
  obtain ⟨i, ht⟩ | ⟨j, ht⟩ := hstar
  · obtain ⟨b, hb⟩ := exists_last_swap slot rank i inj jr
    refine ⟨slot i,b,fun t hm => ?_⟩
    have h := ht t hm
    simpa [← h] using hb t.j (h ▸ t.hij.symm)
  · obtain ⟨b, hb⟩ := exists_first_swap slot rank j inj jr
    refine ⟨slot j,b, fun t hm => ?_⟩
    have h := ht t hm
    simpa [← h] using hb t.i (h ▸ t.hij)

namespace CompilesOn

variable {slot : I → Spot J} {rank : J → ℕ}

omit [DecidableEq I] in
theorem mono {c d} {A : (f : ℕ) → Matrix I I (Tower p f)} (ha : CompilesOn slot rank c A)
    (hcd : c ≤ d) : CompilesOn slot rank d A := by
  obtain ⟨l,hl,hc,he⟩ := ha
  exact ⟨l,hl,hc.trans hcd,he⟩

theorem one : CompilesOn slot rank 0 (fun f => (1 : Matrix I I (Tower p f))) := by
  exact ⟨[], by simp, by simp, by simp⟩

omit [DecidableEq I] in
/-- A matrix product is executed in reverse order. -/
theorem mul {c d : ℕ} {A B : (f : ℕ) → Matrix I I (Tower p f)}
    (ha : CompilesOn slot rank c A) (hb : CompilesOn slot rank d B) :
    CompilesOn slot rank (c+d) (fun f => A f * B f) := by
  obtain ⟨l,hl,hc,he⟩ := ha
  obtain ⟨k,hk,hd,hg⟩ := hb
  refine ⟨k++l, fun v hv => (List.mem_append.mp hv).elim (hk v) (hl v), ?_, ?_⟩
  · simp only [List.map_append, List.sum_append]
    omega
  · intro f x
    dsimp only
    rw [List.foldl_append]
    let y := k.foldl (Lag.fire f) x
    have hx := hg f x
    have hy := he f y
    have hmain : (fun i => hear y (slot i)) = B f *ᵥ (fun j => hear x (slot j)) := funext hx.1
    constructor
    · intro i
      exact (hy.1 i).trans (by rw [hmain, Matrix.mulVec_mulVec])
    · intro w hw
      exact (hy.2 w hw).trans (hx.2 w hw)

end CompilesOn

/-- Concatenate the schedules in reverse to execute a product of star batches. -/
theorem compile_stars (slot : I → Spot J) (inj : Function.Injective slot)
    (rank : J → ℕ) (jr : Function.Injective rank) (code : ℚ → Pinpoint p)
    (s : List (List (TransvectionStruct I ℚ))) (h : ∀ b ∈ s, IsStar b) :
    CompilesOn slot rank (6*s.length) (fun f => (s.flatten.map (encodedTransvection code f)).prod) := by
  induction s with
  | nil => simpa using (CompilesOn.one (slot := slot) (rank := rank) (p := p))
  | cons b s ih =>
    have hb := compile_star slot inj rank jr code b (h b (.head ..))
    have hs := ih (fun u hu => h u (.tail _ hu))
    simpa [Nat.mul_add, Nat.add_comm] using hb.mul hs

noncomputable def diagProgram (slot : I → Spot J) (d : I → Span p) (s : List I) : List (Lag J p) :=
  s.map fun i => Lag.width (slot i) (d i)

omit [Fintype I] in
theorem diagProgram_effect (slot : I → Spot J) (inj : Function.Injective slot)
    (d : I → Span p) (s : List I) (hs : s.Nodup) (f : ℕ) (x : Duplex J (Tower p f)) :
    let y := (diagProgram slot d s).foldl (Lag.fire f) x
    (∀ i, hear y (slot i) =
      if i ∈ s then (d i).land f * hear x (slot i) else hear x (slot i)) ∧
    (∀ w, (∀ i, w ≠ slot i) → hear y w = hear x w) := by
  induction s generalizing x with
  | nil => simp [diagProgram]
  | cons j s ih =>
    obtain ⟨hj,hs'⟩ := List.nodup_cons.mp hs
    specialize ih hs' (Lag.fire f x (.width (slot j) (d j)))
    refine ⟨?_, ?_⟩
    · intro i
      by_cases e : i = j
      · subst i
        simpa [diagProgram, hj, Lag.fire] using ih.1 j
      · simpa [diagProgram, e, inj.ne e, Lag.fire] using ih.1 i
    · intro w hw
      simpa [diagProgram, Lag.fire, hw] using ih.2 w hw

/-- Scaling individual occupied fields does not require any interchange. -/
theorem compile_diagonal (slot : I → Spot J) (inj : Function.Injective slot)
    (rank : J → ℕ) (d : I → Span p) :
    CompilesOn slot rank 0 (fun f => diagonal (fun i => (d i).land f)) := by
  classical
  let s : List I := Finset.univ.toList
  refine ⟨diagProgram slot d s, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact trivial
  · simp [diagProgram, List.map_map, Function.comp_def, Lag.prices]
  · intro f x
    obtain ⟨hm,ho⟩ := diagProgram_effect slot inj d s (Finset.nodup_toList _) f x
    exact ⟨fun i => by simpa [s, Matrix.mulVec, diagonal_dotProduct] using hm i, ho⟩

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSlots
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_selected _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.view_update
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical positions for a shared rectangle layout

Both wings of a node have `a` reserve fields, `m` main fields, and `a` more
reserve fields. For one query we place the `c` common-complement coordinates
in the first wing, one main coordinate in each wing, and the `e` difference
coordinates in the final reserve of the second wing. The other fields retain
their positions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSlots

open IntegerMultiplication.Port

variable {a c e m : ℕ}

theorem early_iff_index_lt {n : ℕ} (u v : Spot (Fin n)) :
    Lag.early Fin.val u v ↔ physicalIndex u < physicalIndex v := by
  rcases u with ⟨_ | _, i⟩ <;> rcases v with ⟨_ | _, j⟩ <;>
    simp [Lag.early, physicalIndex] <;> omega

theorem active_order (hce : c + e = a) (j : Fin m) :
    ∀ i l, i < l → Lag.early Fin.val (active hce j i) (active hce j l) :=
  fun i l hi => (early_iff_index_lt (active hce j i) (active hce j l)).2 (active_strictMono hce j hi)

theorem active_complement (hce : c + e = a) (j : Fin m) (i : Fin c) :
    active hce j ⟨i.val, by omega⟩ = (false, ⟨i.val, by omega⟩) := by
  simp [active, i.isLt]

theorem active_difference (hce : c + e = a) (j : Fin m) (i : Fin e) :
    active hce j ⟨c + 2 + i.val, by omega⟩ = (true, lateReserve hce i) := by
  simp [active, show ¬ c + 2 + i.val < c by omega, show c + 2 + i.val ≠ c by omega,
    show c + 2 + i.val ≠ c + 1 by omega]

end InterchangeSlots

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeDependentStars
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling a family of address changes with different active slots

Each rational change is factored on its own finite active-slot type. The
common prime and token table work for all addresses and widths, while the
number of pivot calls depends only on the currently active dimension.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open IntegerMultiplication.Port Matrix

/-- Compile all members into the same prime radix. Each program fixes slots
outside its injection and charges at most eighteen pivots per active slot. -/
theorem compile_dependent_matrix_family {T : Type*} [Fintype T] {I : T → Type}
    [∀ t, DecidableEq (I t)] [∀ t, Fintype (I t)] (W : ℕ) (extra : Finset ℚ)
    (A : (t : T) → Matrix (I t) (I t) ℚ) (hA : ∀ t, IsUnit (A t)) :
    ∃ b : ℕ, b.Prime ∧ W < b ∧ ∃ code : ℚ → Pinpoint b,
      (∀ x ∈ extra, (code x = none ↔ x = 0) ∧ ∀ f, Token x ((code x).stamp f)) ∧
      ∀ t, ∃ M : (f : ℕ) → Matrix (I t) (I t) (Tower b f),
        (∀ f, MatrixToken (A t) (M f)) ∧
        ∀ {J : Type} [DecidableEq J] (slot : I t → Spot J) (_ : Function.Injective slot)
          (rank : J → ℕ) (_ : Function.Injective rank), CompilesOn slot rank (18 * Fintype.card (I t)) M := by
  obtain ⟨b, hb, hw, code, hex, hall⟩ := exists_dependent_star_family W extra A hA
  refine ⟨b, hb, hw, code, hex, fun t => ?_⟩
  obtain ⟨l,r,d,hl,hr,hc,he⟩ := hall t
  refine ⟨_, he, fun {J} _ slot inj rank jr => ?_⟩
  obtain lprog := compile_stars slot inj rank jr code l hl
  obtain rprog := compile_stars slot inj rank jr code r hr
  have dprog := compile_diagonal slot inj rank d
  apply ((lprog.mul dprog).mul rprog).mono
  omega

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionChunkSwap
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exchanging a compiled pair of chunks in the canonical array -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
open IntegerMultiplication.Adic IntegerMultiplication.Packed IntegerMultiplication.Loom
open IntegerMultiplication.Code

namespace PositionProgram

open IntegerMultiplication.Staff

theorem measuredChunk {X : Type} {r : Regime X} {q : X → Fin 3 × Fin 3} {n : X → ℕ}
    (hq : r.Has q) (hn : Realizes r n) (t : ChunkSwap)
    (dim : ChunkSwap → ℕ → ℕ) (agrees : ∀ s k, dim s k = if s = t then k else 0) :
    r.Has fun x => tally (dim (swapOf (q x)) (n x)) := by
  have test := hq.ez (Easy.finite (fun a : Fin 3 × Fin 3 => decide (swapOf a = t)))
  have dec : Classified r (fun x => swapOf (q x) = t) :=
    ⟨_, test, fun _ => by simp⟩
  simpa only [agrees,Realizes,Function.comp_def] using hn.select (Realizes.fix 0) dec

end PositionProgram
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionDispatchSum
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform branching on a finite position program opcode -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Staff
open IntegerMultiplication.Strip IntegerMultiplication.Loom IntegerMultiplication.Packed

noncomputable def OpFamily {T : Type} [Codec T] (ρ : ℝ) (wrap : T → Op) : Prop :=
  ∀ {X : Type} {R : Regime X} {l : X → ℕ} (k : X → ℕ) (q : X → T)
    (_ : Realizes R k) (_ : R.Has q) (_ : ∀ x, WellFormed (k x) (guardWidth (k x)) (wrap (q x)))
    {U : X → Type} (u : (x : X) → Series (U x)) (_ : ∀ x, (u x).count ≤ l x)
    (f : (x:X) → Block 2 (k x) → U x → Bead),
    let flat x := line 2 (k x)
    Breeze (Spindle.modes k (τ:=ρ)) R (fun x => (flat x).count) l
      (together R.header (cloth flat u f))
      (cloth flat u (fun x a => f x (nativeOp (k x) (guardWidth (k x)) (wrap (q x)) a)))

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandSwaps
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two fixed commands for the forward and reverse swap files

The universal input covers every width, table, and record stream satisfying the
volume and length estimates. Each direction therefore uses one command with a
constant register bound across the entire range of input parameters.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code IntegerMultiplication.Strip
open NearSquareRoot.Space NearSquareRoot.CommonRegisters NearSquareRoot.GeneratorSyntax
open NearSquareRoot.EffectiveBoundedTask Filter

noncomputable section

structure SwapCase where
  k : ℕ
  V : ℕ
  moves : List (Fin k × Fin k)
  distinct : ∀ p ∈ moves, p.1 ≠ p.2
  length_le : moves.length ≤ k
  records : Block 2 k → Tree
  fits : (stripe (line 2 k) records).count ≤ V

noncomputable def SwapCase.cost (x : SwapCase) := (x.moves.length+1)*x.V

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionPackedDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # P192 dispatch of a packed position opcode on a native binary word

The high remainder stays in its original place. The three complete native chunks
use the full read table and residue from the opcode. On an empty pass the finite
P192 program branches before invoking rectangular interchange.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Staff
open IntegerMultiplication.Strip IntegerMultiplication.Loom IntegerMultiplication.Packed
open PositionPreparation

noncomputable section

noncomputable def packedRead {n : ℕ} (t : List Tally) (j : Fin n) : Option (Fin n) :=
  let v := (Iter.pick (tally n) (t,tally j.val)).length
  if h : v < n then some ⟨v,h⟩ else none

theorem packedRead_codes {n : ℕ} (read : Fin n → Option (Fin n)) (j : Fin n) :
    packedRead (List.ofFn fun a => tally (((read a).map Fin.val).getD n)) j = read j := by
  simp only [packedRead,Iter.pick,tally_length,List.headD_eq_head?_getD,List.head?_drop,List.getElem?_ofFn,
    dite_eq_left j.isLt,Option.getD_some]
  have recover (v : Option (Fin n)) :
      (if h : (v.map Fin.val).getD n < n then some (⟨(v.map Fin.val).getD n,h⟩ : Fin n) else none) = v := by
    cases v with
    | none => simp
    | some a => simp [a.isLt]
  exact recover (read j)

theorem packedRead_table {k G : ℕ} {q : Tally × List Tally} (h : WellFormed k G (packed q)) :
    List.ofFn (fun j : Fin (k/3) => tally (((packedRead q.2 j).map Fin.val).getD (k/3))) = q.2 := by
  obtain ⟨r,t⟩ := q
  obtain ⟨_,read,rfl⟩ := h
  simp only [packedRead_codes]

theorem passAction_packedRead {k G : ℕ} (q : Tally × List Tally) (w : Fin k → Bool) :
    passAction G w (packed q) =
      gathered (fun j => if residuePass G j = q.1.length then packedRead q.2 j else none) w := rfl

/-- The packed payload is obtained by projecting off its two sum-constructor tags. -/
theorem packedPayload_has {X : Type} {R : Regime X} {q : X → Tally × List Tally}
    (h : R.Has (fun x => packed (q x))) : R.Has q := by
  have tagged : R.Has (fun x => (true,false,q x)) := h
  exact tagged.ez (Easy.snd.compose Easy.snd)

end
end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramRowTransport
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical payload coordinates and physical row size -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code
open IntegerMultiplication.Strip IntegerMultiplication.Loom

/-- A complete binary array of bead payloads has at most three physical tree nodes
per address and payload position counted with its row delimiter. -/
theorem position_row_count {A : Type} (k : ℕ) (u : Series A) (f : Block 2 k → A → Bead) :
    (stripe (line 2 k) (fun a => stripe u (fun i => send (f a i)))).count ≤
      3 * 2^k * (u.count+1) := by
  have h := stripe_size (line 2 k) (fun a => stripe u (fun i => send (f a i)))
    (2*u.count+1) (fun a => bulk u (f a))
  rw [lineSize] at h
  have pos : 0 < 2^k * (u.count+1) := by positivity
  nlinarith

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionSingletonStage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Singleton position opcodes from a shared physical descriptor -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Staff IntegerMultiplication.Strip IntegerMultiplication.Loom
open IntegerMultiplication.Packed NearSquareRoot.Space PositionPreparation

noncomputable section

theorem tailPayload_has {I : Type} {R : Regime I} {q : I → Tally × Tally}
    (h : R.Has (fun i => tailSwap (q i))) : R.Has q := by
  have t : R.Has (fun i => (true,true,true,q i)) := h
  exact t.ez (Easy.snd.compose (Easy.snd.compose Easy.snd))

theorem highPayload_has {I : Type} {R : Regime I} {q : I → Tally × Tally}
    (h : R.Has (fun i => highCnot (q i))) : R.Has q := by
  have t : R.Has (fun i => (true,true,false,q i)) := h
  exact t.ez (Easy.snd.compose (Easy.snd.compose Easy.snd))

theorem pairLengths {I : Type} {R : Regime I} {q : I → Tally × Tally} (hq : R.Has q) :
    Realizes R (fun i => (q i).1.length) ∧ Realizes R (fun i => (q i).2.length) := by
  change R.Has (fun i => tally (q i).1.length) ∧ R.Has (fun i => tally (q i).2.length)
  simp only [recover_tally]
  exact ⟨hq.ez Easy.fst,hq.ez Easy.snd⟩

noncomputable def tailPair {k G : ℕ} (q : Tally × Tally) (v : WellFormed k G (tailSwap q)) : Fin k × Fin k :=
  (⟨q.1.length,v.1⟩,⟨q.2.length,v.2.1⟩)

end
end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramTableHeader
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the physical dispatch header from a position table

The image table determines its width by its list length. The program computes
the logarithmic guard, assembles the opcodes, and supplies the original width
alongside each opcode.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Staff IntegerMultiplication.Carry Reflections

noncomputable def tableRegime_p1 : Regime Table := ⟨size,send,Dom.base _⟩

theorem realize_table_width : Realizes tableRegime_p1 (fun t : Table => t.length) := by
  change Poly (fun t : Table => tally t.length)
  have h := (Easy.identity (X := Table)).ruler.poly
  simpa only [ruler, tally, List.map_const', id_eq] using h

/-- Compute the guard width in unary using just the input image table. -/
theorem tableGuard_poly : Poly (fun t : Table => tally (guardWidth t.length)) := by
  have h := (Figure.of_spoken (realize_table_width.plus (Realizes.fix 1))).short_log
  exact (Realizes.fix 7).plus ((Realizes.fix 2).times h)

/-- Produce the complete chronological list of dispatch keys. -/
noncomputable def tableHeader (t : Table) : List (Tally × Op) :=
  polyPush id (ruler t,assemble (tally (guardWidth t.length),t))

theorem tableHeader_poly : Poly tableHeader := by
  have ops := (tableGuard_poly.pair Poly.identity).compose assemble_poly
  exact ((Easy.ruler Easy.identity).poly.pair ops).compose
    (Poly.push ([] : Tally) (swapChunks (0,1)) Poly.identity)

theorem encode_header {n : ℕ} (p : Equiv.Perm (Fin n)) :
    send (tableHeader (table p)) = Task.forest (fun q => send (tally n,q))
      (assemble (tally (guardWidth n),table p)) := by
  have len : (table p).length = n := List.length_ofFn
  have ruler_eq : ruler (table p) = tally n := by rw [← recover_tally (ruler (table p)),ruler_length,len]
  simp only [tableHeader,polyPush,id_eq,ruler_eq,len,← Task.forest_send,Task.forest_map]

variable {X : Type*} (k : X → ℕ) (p : (x : X) → Equiv.Perm (Fin (k x)))

theorem table_input_dom : Dom k (fun x => size (table (p x))) :=
  ⟨2,2, fun x => table_size (p x)⟩

/-- Uniform table-only setup of the width-annotated physical opcode forest. -/
theorem tableHeader_setup :
    Task.BT k (fun x => send (table (p x))) (fun x =>
      Task.forest (fun q => send (tally (k x),q)) (assemble (tally (guardWidth (k x)),table (p x)))) := by
  simp_rw [← encode_header]
  exact tableHeader_poly.on (table_input_dom k p)

/-- The size bound includes the copy of the width on every entry. -/
theorem tableHeader_dom :
    Dom k (fun x => (Task.forest (fun q => send (tally (k x),q))
      (assemble (tally (guardWidth (k x)),table (p x)))).count) :=
  (tableHeader_setup k p).length (table_input_dom k p)

/-- A shared polynomial bounds every dispatch key in the chronological list. -/
theorem tableHeader_keys :
    ∃ d C : ℕ, ∀ x, ∀ q ∈ assemble (tally (guardWidth (k x)),table (p x)),
      size (tally (k x),q) ≤ C * (k x+1)^d := by
  obtain ⟨d,C,bound⟩ := tableHeader_dom k p
  exact ⟨d,C,fun x _ h => (entry_count _ _ h).trans (bound x)⟩

theorem tableHeader_key_dom (q : X → Op)
    (hq : ∀ x, q x ∈ assemble (tally (guardWidth (k x)),table (p x))) :
    Dom k (fun x => size (tally (k x),q x)) := by
  obtain ⟨d,C,bound⟩ := tableHeader_keys k p
  exact ⟨d,C,fun x => bound x _ (hq x)⟩

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The uniform table regime for a flat position-permutation sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Adic IntegerMultiplication.Loom Reflections

namespace TableShape

noncomputable def stream (s : TableShape) := assemble (tally (guardWidth s.k),table s.p)
noncomputable def key (s : TableShape) (q : Op) := send (tally s.k,q)

end TableShape

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramTableRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Clock of the assembled position-table sweep

When the payload width covers both fixed polynomial degrees, it pays for the
initial descriptor preparation and the table work at every row. The assembled
stream contains at most a constant times the logarithm of the address width
many opcodes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

/-- A direct count of all emitted descriptors, including both reflected rounds
and the individual tail swaps. -/
theorem table_stream_length (s : TableShape) :
    s.stream.length ≤ 1804 * (1 + Nat.clog 2 (s.k+1)) := by
  apply (assemble_length (guardWidth s.k) s.p).trans
  unfold guardWidth
  omega

/-- Charge the setup clock, padded integer opcode clocks, and two boundary
steps to the same volume-times-logarithm estimate. -/
theorem table_clock_le {ρ : ℝ} (hρ : 0 ≤ ρ) (s : TableShape) (a d B C : ℕ)
    (ha : (s.k+1)^a ≤ s.width) (hd : (s.k+1)^d ≤ s.width) :
    ((B * (s.k+1)^a + s.stream.length * ((C+2)*⌈tableMass ρ s d⌉₊) + 2 : ℕ) : ℝ) ≤
      ((B + 5412*(C+2) + 2 : ℕ) : ℝ) * tableRate ρ s.k s.width := by
  have hw : 0 < s.width := lt_of_lt_of_le (by positivity) hd
  have h1 := one_le_rowRate hρ s.k hw
  have h2 := one_le_tableRate hρ s.k hw
  have hmass : 0 ≤ tableMass ρ s d := by unfold tableMass; positivity
  have round : (⌈tableMass ρ s d⌉₊ : ℝ) ≤ 3 * rowRate ρ s.k s.width := by
    linarith [Nat.ceil_lt_add_one hmass, tableMass_le_rowRate ρ s d hd]
  let J := 1 + Nat.clog 2 (s.k+1)
  have len : (s.stream.length : ℝ) ≤ 1804 * (J : ℝ) := by exact_mod_cast table_stream_length s
  have setup : (((s.k+1)^a : ℕ) : ℝ) ≤ tableRate ρ s.k s.width :=
    (show (((s.k+1)^a : ℕ) : ℝ) ≤ s.width by exact_mod_cast ha).trans
      ((width_le_rowRate hρ s.k s.width).trans (rowRate_le_tableRate ..))
  have sweep :
      (s.stream.length : ℝ) * (((C+2 : ℕ) : ℝ) * (⌈tableMass ρ s d⌉₊ : ℝ)) ≤
        ((5412 * (C+2) : ℕ) : ℝ) * tableRate ρ s.k s.width := by
    calc
      _ ≤ (1804 * (J : ℝ)) * (((C+2 : ℕ) : ℝ) * (3 * rowRate ρ s.k s.width)) :=
        mul_le_mul len (mul_le_mul_of_nonneg_left round (Nat.cast_nonneg _)) (by positivity) (by positivity)
      _ = _ := by unfold tableRate J; push_cast <;> ring
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at sweep
  linarith [mul_le_mul_of_nonneg_left setup (Nat.cast_nonneg B)]

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramTableRawRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging the physical sweep against a larger width

The emitted stream depends on the position table and address width alone.
Increasing the width in the clock bound can therefore pay for both polynomial
overheads while the machine operates on the original array of records.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

/-- Padding the bound alone pays for the preparation clock and the per-row
polynomial degree. The clock on the left uses the physical record width. -/
theorem table_raw_clock_le {ρ : ℝ} (hρ : 0 ≤ ρ) (s : TableShape) (a d D B C : ℕ)
    (ha : a ≤ D) (hd : d ≤ D) :
    ((B * (s.k+1)^a + s.stream.length * ((C+2)*⌈tableMass ρ s d⌉₊) + 2 : ℕ) : ℝ) ≤
      ((B + 5412*(C+2) + 2 : ℕ) : ℝ) * tableRate ρ s.k (s.width+(s.k+1)^D) := by
  let t := { s with width := s.width + (s.k+1)^D }
  have fit {j : ℕ} (h : j ≤ D) : (t.k+1)^j ≤ t.width :=
    (Nat.pow_le_pow_right (Nat.succ_pos s.k) h).trans (Nat.le_add_left _ _)
  have ceil : ⌈tableMass ρ s d⌉₊ ≤ ⌈tableMass ρ t d⌉₊ :=
    Nat.ceil_mono (tableMass_le_ghostWidth ρ s d D)
  refine le_trans ?_ (table_clock_le hρ t a d B C (fit ha) (fit hd))
  exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left s.stream.length
    (Nat.mul_le_mul_left (C+2) ceil)) (B*(s.k+1)^a)) 2

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshAgendaOps
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framing specified commands for a Walsh agenda -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.AgendaOps

open IntegerMultiplication Code Space EffectiveBoundedTask

variable {I : Type} {c d : Cmd} {t s t' s' : I → ℕ} {u v w : I → Tree}

theorem left (h : EffectiveBoundedTask.Runs c t s u v) (park : I → Tree) :
    EffectiveBoundedTask.Runs (KernelEffectiveFamily.leftCmd c) t (fun i => s i+(park i).count)
      (fun i => .fork (u i) (park i)) (fun i => .fork (v i) (park i)) :=
  (
      Exists.intro (Classical.choose h + 8)
        fun (i : I) (env : Env) (r : Deck) (base : ℕ) (hr : ∀ (j : ℕ), (letters r j).length ≤ base) =>
        let subcap := base + (park i).count + Classical.choose h * (s i + 1);
        let depth := (Classical.choose h + 8) * (s i + (park i).count + 1);
        let cap := base + depth;
        have sub :=
          Classical.choose_spec h i env (pile 0 (park i) r) (base + (park i).count)
            (DeckCap.pile
              (have this := hr;
              this)
              0 (park i));
        id
          (fun
              (sub :
                BoundedFits env c (pile 0 (u i) (pile 0 (park i) r)) (pile 0 (v i) (pile 0 (park i) r))
                  (Classical.choose h * (t i + 1)) subcap (Classical.choose h * (s i + 1))) =>
            have headroom :=
              id
                (id
                  (id
                    (Eq.mpr
                      (id
                        (congr
                          (congrArg LE.le
                            (congrFun'
                              (congrArg HAdd.hAdd
                                (congrArg (HAdd.hAdd (base + (park i).count))
                                  (Eq.trans (Nat.mul_add (Classical.choose h) (s i) 1)
                                    (congrArg (HAdd.hAdd (Classical.choose h * s i)) (Nat.mul_one (Classical.choose h))))))
                              1))
                          (congrArg (HAdd.hAdd base)
                            (Eq.trans (Nat.mul_add (Classical.choose h + 8) (s i + (park i).count) 1)
                              (congr
                                (congrArg HAdd.hAdd
                                  (Eq.trans (Nat.mul_add (Classical.choose h + 8) (s i) (park i).count)
                                    (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose h) 8 (s i)))
                                      (Nat.add_mul (Classical.choose h) 8 (park i).count))))
                                (Nat.mul_one (Classical.choose h + 8)))))))
                      ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : base + (park i).count + (Classical.choose h * s i + Classical.choose h) + 1 ≤ base + (Classical.choose h * s i + 8 * s i + (Classical.choose h * (park i).count + 8 * (park i).count) + (Classical.choose h + 8)))))));
            have ret :=
              id
                (Eq.mpr
                  (id
                    (congr
                      (congrArg LE.le
                        (congrFun'
                          (congrArg HAdd.hAdd
                            (Eq.trans (Nat.mul_add (Classical.choose h) (s i) 1)
                              (congrArg (HAdd.hAdd (Classical.choose h * s i)) (Nat.mul_one (Classical.choose h)))))
                          1))
                      (Eq.trans (Nat.mul_add (Classical.choose h + 8) (s i + (park i).count) 1)
                        (congr
                          (congrArg HAdd.hAdd
                            (Eq.trans (Nat.mul_add (Classical.choose h + 8) (s i) (park i).count)
                              (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose h) 8 (s i)))
                                (Nat.add_mul (Classical.choose h) 8 (park i).count))))
                          (Nat.mul_one (Classical.choose h + 8))))))
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose h * s i + Classical.choose h + 1 ≤ Classical.choose h * s i + 8 * s i + (Classical.choose h * (park i).count + 8 * (park i).count) + (Classical.choose h + 8))));
            have first :=
              BoundedFits.mono sub le_rfl ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + 1 ≤ cap → subcap ≤ cap) headroom) le_rfl;
            Exists.casesOn sub
              fun (w : ℕ)
                (h_1 :
                  w ≤ Classical.choose h * (t i + 1) ∧
                    BoundedRun subcap (Classical.choose h * (s i + 1)) env c (letters (pile 0 (u i) (pile 0 (park i) r))) w
                      (letters (pile 0 (v i) (pile 0 (park i) r)))) =>
              And.casesOn h_1
                fun (left : w ≤ Classical.choose h * (t i + 1))
                  (run :
                    BoundedRun subcap (Classical.choose h * (s i + 1)) env c (letters (pile 0 (u i) (pile 0 (park i) r))) w
                      (letters (pile 0 (v i) (pile 0 (park i) r)))) =>
                have initial := BoundedRun.start run;
                have finalCap := BoundedRun.finish run;
                have packRun := BoundedFits.pack (v i) (park i) r 0 env (DeckCap.mono (DeckCap.coverFork finalCap) headroom);
                have paired :=
                  BoundedFits.pair (BoundedFits.join first packRun ret) (DeckCap.mono (DeckCap.coverFork initial) headroom)
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose h * (s i + 1) + 1 ≤ depth → 1 ≤ depth) ret);
                BoundedFits.mono paired
                  (Eq.mpr
                    (id
                      (congrArg (fun (_a : ℕ) => Classical.choose h * (t i + 1) + 1 + 2 + 4 ≤ _a)
                        (Nat.add_mul (Classical.choose h) 8 (t i + 1))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose h * (t i + 1) + 1 + 2 + 4 ≤ Classical.choose h * (t i + 1) + 8 * (t i + 1))))
                  le_rfl le_rfl)
          sub)

end PhysicalWalsh.AgendaOps

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandScan
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The register program for the high-row scan

Only the current row is active. The emitted sweep carries the reversed output
prefix on a parked deck, and restores the original row order in one final pass.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.RowCommandScan
open IntegerMultiplication Code Strip CommonRegisters GeneratorSyntax NearSquareRoot.Space
open Code.Task (forest)
open Filter

theorem forest_entry {A : Type} (s : Series A) (f : A → Tree) :
    forest (entry s f) (List.range s.count) = stripe s f := by
  trans forest id ((List.range s.count).map (entry s f))
  · exact (Task.forest_map id (entry s f) _).symm
  unfold stripe
  apply congrArg (forest id)
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    have hj : j < s.count := by simpa using h₂
    simp [entry,Series.follow,Series.tab,hj]

/-- Charge the same row command and each parked prefix against the high reserve. -/
theorem seriesRows {I : Type} {A : I → Type} (c : Cmd) (s : (i : I) → Series (A i))
    (src dst : (i : I) → A i → Tree) (W V factor : I → ℕ)
    (localRun : EffectiveTask.Runs c (fun a : Sigma A => W a.1*factor a.1)
      (fun a => src a.1 a.2) (fun a => dst a.1 a.2))
    (H : ℕ) (hin : ∀ i, (stripe (s i) (src i)).count ≤ H*V i)
    (hout : ∀ i, (stripe (s i) (dst i)).count ≤ H*V i)
    (space : ∀ i, (s i).count * W i ≤ V i) (reserve : ∀ i, factor i ≤ (s i).count) :
    EffectiveBoundedTask.Runs (scanCmd c) (fun i => V i*(factor i+1)) V
      (fun i => stripe (s i) (src i)) (fun i => stripe (s i) (dst i)) := by
  let n i := (s i).count
  let inp i := entry (s i) (src i)
  let out i := entry (s i) (dst i)
  let vol i := (H+1)*V i
  have hIn i : (forest (inp i) (List.range (n i))).count ≤ H*V i := forest_entry .. ▸ hin i
  have hOut i : (forest (out i) (List.range (n i))).count ≤ H*V i := forest_entry .. ▸ hout i
  have run := localRun.on (fun z : (i : I) × Fin (n i) => ⟨z.1,(s z.1).follow z.2⟩)
  have h := execute c n vol inp out (fun i _ => W i*factor i)
    (run.conform (fun _ => rfl) (fun z => by simp [inp,entry,z.2.isLt,n])
      (fun z => by simp [out,entry,z.2.isLt,n]))
    (fun i => (hIn i).trans (Nat.mul_le_mul_right _ (by omega)))
    (fun i => (hOut i).trans (Nat.mul_le_mul_right _ (by omega))) (fun i j hj => by
      have hcell := Finset.single_le_sum (f := fun j => (inp i j).count+1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
      have row := hIn i
      rw [forest_cost] at row
      have clock := (Nat.mul_le_mul_right (W i) (reserve i)).trans (space i)
      dsimp only [vol]
      rw [Nat.succ_mul,Nat.mul_comm (W i) (factor i)]
      omega)
  refine PhysicalWalsh.AgendaOps.conform (h.bound (t' := fun i => V i*(factor i+1)) (s' := V)
    (3*H+6) (2*H+6) ?_ ?_) (fun _ => rfl) (fun _ => rfl) (fun i => forest_entry ..) (fun i => forest_entry ..)
  · intro i
    have q := hIn i
    rw [forest_cost] at q
    have fee := Nat.mul_le_mul_right (factor i) (space i)
    have total : (∑ j ∈ Finset.range (n i), (W i*factor i+(inp i j).count+1)) =
        n i * W i * factor i + ∑ j ∈ Finset.range (n i), ((inp i j).count+1) := by
      simp [Nat.add_assoc, Finset.sum_add_distrib, Nat.mul_assoc]
    rw [total]
    change n i * W i * factor i ≤ V i * factor i at fee
    rw [Nat.mul_assoc] at fee
    dsimp only [vol]
    simp only [Nat.mul_succ,Nat.succ_mul,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    omega
  · intro i
    dsimp only [vol]
    simp only [Nat.succ_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]
    omega

end Controlled.PositionRows.RowCommandScan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandRaw
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unrestricted correctness of the generated high-row command

A finite physical row stream admits a common step clock even when its size
does not pay the fast space bound. Both the fast and unrestricted contracts
refer to the identical scan and the identical grouped callback.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.RowCommand
open IntegerMultiplication Code Adic Strip Loom PositionProgram
open NearSquareRoot.Space

noncomputable section

theorem rawScan {I : Type} {A : I → Type} (s : (i : I) → Series (A i))
    (positive : ∀ i, 0 < (s i).count) (src dst : (i : I) → A i → Tree)
    (cmd : Cmd) (t : Sigma A → ℕ)
    (run : EffectiveTask.Runs cmd t (fun z => src z.1 z.2) (fun z => dst z.1 z.2)) :
    ∃ T S : I → ℕ, EffectiveBoundedTask.Runs (RowCommandScan.scanCmd cmd) T S
      (fun i => stripe (s i) (src i)) (fun i => stripe (s i) (dst i)) := by
  let W i := ((s i).explore.map (fun a => t ⟨i,a⟩)).sum
  let V i := (stripe (s i) (src i)).count + (stripe (s i) (dst i)).count + (s i).count * W i
  have hrow (z : Sigma A) : t z ≤ W z.1 := List.le_sum_of_mem <|
    List.mem_map.mpr ⟨z.2,(s z.1).complete z.2,rfl⟩
  refine ⟨_,_,RowCommandScan.seriesRows cmd s src dst W V (fun _ => 1)
    (run.bound 1 (fun z => by simpa using hrow z)) 1 ?_ ?_ ?_ positive⟩
  all_goals intro i; dsimp only [V]; omega

end
end Controlled.PositionRows.RowCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableCoefficients
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded setup for the triangular CRT coefficient table

The stack program builds row `i` in ascending column order. A column
uses a modular fold on the radices between its index and `i`. Every
intermediate residue fits in the unary modulus delimiter, including on
malformed input. Prefix place values appear only in the correctness proof.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication.Code


theorem residue_poly : Poly (residue) := by
  have hm : Poly (fun v : (Tally × Tally) × Tally => mulMod (v.1.2,v.2,v.1.1)) := by
    exact (show Poly (fun v : (Tally × Tally) × Tally => (v.1.2,v.2,v.1.1)) by fun_prop).compose mulMod_poly
  have ha : Poly (accumulate) := by
    have h := (show Easy (cutLists (X := Unit)) from easy_cut Easy.identity).poly
    exact Poly.fstCompose (Poly.fstCompose Poly.identity) |>.pair
      (((Poly.fstCompose (Poly.fstCompose Poly.identity)).pair hm).compose h.fstCompose)
  have hfold := Poly.fold_left ha 2 1 (by
    rintro ⟨z,m,r⟩ l _
    have hb (l : List Tally) (m r : Tally) :
        (l.foldl (fun s y => accumulate (s,y)) (m,r)).1 = m ∧
        (l.foldl (fun s y => accumulate (s,y)) (m,r)).2.length ≤ max m.length r.length := by
      induction l generalizing r with
      | nil => exact ⟨rfl,Nat.le_max_right _ _⟩
      | cons y l ih =>
        change _ ∧ (l.foldl _ (m,(cutLists (m,mulMod (r,y,m))).1)).2.length ≤ _
        obtain ⟨he,hb⟩ := ih (cutLists (m,mulMod (r,y,m))).1
        exact ⟨he, hb.trans (max_le (Nat.le_max_left _ _) (by simp [cutLists]))⟩
    obtain ⟨hm,hr⟩ := hb l m r
    rw [size_prod,hm]
    simp only [size_prod,size_tally,pow_one]
    omega)
  exact (show Poly (fun p : Tally × List Tally => (p.2,p.1,tally 1)) by fun_prop).compose hfold.sndCompose

theorem entry_poly :
    Poly (entry) := by
  have hcut : Poly (fun p : (Tally × List Tally) × Tally => (cutLists (p.2,p.1.2)).2) :=
    ((easy_cut (X := Tally) (by fun_prop)).sndCompose).poly
  have hm : Poly (fun p : (Tally × List Tally) × Tally => p.1.1) := by fun_prop
  exact (((hm.pair hcut).compose (residue_poly)).pair hm).compose inverse_poly

theorem row_poly :
    Poly (row) := by
  have hcut : Poly (fun p : List Tally × Tally => (cutLists (p.2,p.1)).1) :=
    ((easy_cut (X := Tally) (by fun_prop)).fstCompose).poly
  have h := (Iter.facile ([] : Tally)).poly
  exact (((h.pair hcut).pair (Easy.snd.poly.compose Iter.poly_line))).compose
    (Poly.push ([],[]) [] (entry_poly))

theorem coefficients_poly :
    Poly (coefficients) := by
  exact (Poly.identity.pair ((Easy.ruler Easy.identity).poly.compose Iter.poly_line)).compose
    (Poly.push [] [] (row_poly))

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableElimination
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Forward substitution for a CRT control setting

A row holds one modulus, its current residue, and the coefficients for
unprocessed control digits. Removing one pivot subtracts that digit's
contribution from every later row. Right-child rows start with residue zero,
so their final residues give the negative rotation offsets.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication.Code

/-- Potential reserves room for an arbitrary valid residue at each row,
including rows whose current residue is zero. -/
noncomputable def capacity (r : Row) : ℕ :=
  size r.1 + max (size r.2.1) (size r.1) + size r.2.2 + 2

noncomputable def volume : List Row → ℕ
  | [] => 1
  | r :: rs => capacity r + volume rs + 1

theorem size_le_volume (rs : List Row) : size rs ≤ volume rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [size_cons, size_prod, volume, capacity]
    omega

theorem volume_le_size (rs : List Row) : volume rs ≤ 2 * size rs := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    simp only [size_cons, size_prod, volume, capacity]
    omega

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePrefixProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the prefix reader's position fields from the padded widths

The input lists axes in increasing significance. A field's absolute MSF offset
is the sum of the widths of the axes following it. The balanced-tree split is
applied to these annotated fields to select the external reader's positions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication IntegerMultiplication.Code

variable {α : Type*} [DecidableEq α]

noncomputable def fieldDesc (width : α → ℕ) (xs : List α) (i : α) : ControlAxis :=
  (tally (width i), tally (fieldOffset width xs.reverse i))

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionRecordArithmetic
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering digit convolution in fixed-width records

The two coordinatewise multiplies below are P192's signed encoded complex
multiplication with its actual truncating shifts. The resulting norm bound supplies the quarter-unit margin used by the
add-half-then-shift routine in `PrecisionRecovery`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

variable {ι : Type*} [Fintype ι]

noncomputable def recordArray {k : ℕ} (r : ι → Record k) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => value k (r i))

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductMatrixLayers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological execution of a fixed-point transform

A factorization lists its leftmost factor first. Matrix-vector execution applies
its factors from right to left. For the adjoint transform the order reverses and
each individual matrix is replaced by its conjugate transpose.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open IntegerMultiplication FixedPoint
noncomputable section
variable {ι : Type} [Fintype ι]

/-- Exact and fixed-point actions of the layers in one direction of the transform. -/
structure Layers (ι : Type) [Fintype ι] (k : ℕ) where
  count : ℕ
  ideal : ℕ → EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι
  apply : ℕ → (ι → Record k) → (ι → Record k)

namespace Layers

variable {k : ℕ}

/-- Execute a prefix of the rounded program on its actual input records. -/
noncomputable def run (p : Layers ι k) (r : ι → Record k) : ℕ → (ι → Record k)
  | 0 => r
  | j+1 => p.apply j (p.run r j)

/-- Local error is required only on represented streams in the working range. -/
structure Approximates (p : Layers ι k) (U : Space ι →ₗᵢ[ℂ] Space ι) : Prop where
  depth : p.count ≤ 2 ^ (10*k)
  factorization : ∀ x, exactLayerPrefix p.ideal x p.count = U x
  localError : ∀ j < p.count, ∀ r : ι → Record k, ‖recordArray r‖ ≤ (2 : ℝ) ^ (13*k) →
    ‖recordArray (p.apply j r) - p.ideal j (recordArray r)‖ ≤ 1 / (2 : ℝ) ^ (50*k)

end Layers

end
end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridQuantization
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quantizing rational complex coefficients for the signed P192 record format

The source of a table entry is a pair of rationals, so component quantization is
executable even for a table prepared by a sequence approximation to a root of unity.
The separate comparison with the target coefficient accounts for that approximation.
For the final convolution scale, an encoded integer square-root program constructs
the signed record directly and incurs polynomial setup cost.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication


/-- The finite P192 record used for the final real scale factor. -/
noncomputable def sqrtRecord (p w S : ℕ) : Dusk.Grain w := encodeNumerator w (sqrtNumerator S p)

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateArrays
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered stream semantics of a fixed-exponent multiplication command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Bits DigitPacking FixedPoint ResidueFourier
open ProductRecovery

noncomputable section
set_option maxHeartbeats 1400000

noncomputable abbrev Program {n : ℕ} (h : Directory n) :=
  letI := BoxFin.modulus_neZero h
  Layers (Axis n) (addressBits n)

variable {n : ℕ} (h : Directory n)

noncomputable def ideal :=
  letI := BoxFin.modulus_neZero h
  paddedIsometry (BoxFin.modulus (box n)) (BoxFin.padding (box n))

noncomputable def ForwardOK (F : Program h) : Prop :=
  letI := BoxFin.modulus_neZero h
  F.Approximates (ideal h).toLinearIsometry

noncomputable def InverseOK (J : Program h) : Prop :=
  letI := BoxFin.modulus_neZero h
  J.Approximates (ideal h).symm.toLinearIsometry

structure Plan {n : ℕ} (h : Directory n) where
  forward : Program h
  inverse : Program h
  fwd_ok : ForwardOK h forward
  inv_ok : InverseOK h inverse

noncomputable def eval (F : Program h) (v : Array n) : Array n :=
  letI := BoxFin.modulus_neZero h
  F.run (v ∘ index h) F.count ∘ (index h).symm

/-- Initial working range within which a complete physical transform operates. -/
noncomputable def Admissible (v : Array n) : Prop :=
  letI := BoxFin.modulus_neZero h
  ‖recordArray (v ∘ index h)‖ ≤ (2:ℝ)^(12*addressBits n)

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateAdmissible
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The admitted working domain of each physical transform call -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Bits DigitPacking FixedPoint ResidueFourier ProductRecovery
noncomputable section

section Prefix

variable {X : Type} [Fintype X] {k : ℕ}

/-- The norm guard needed by the numerical action holds before every physical stage. -/
theorem prefix_workingRange (p : Layers X k) {U} (hp : p.Approximates U) (hk : 1 ≤ k)
    (r : X → Record k) (hr : ‖recordArray r‖ ≤ (2:ℝ)^(12*k)) {j} (hj : j ≤ p.count) :
    ‖recordArray (p.run r j)‖ ≤ (2:ℝ)^(13*k) := by
  let v j := recordArray (p.run r j)
  exact (transformLayerPrecision p.ideal v hk hp.depth hr (fun t ht => hp.localError t ht _) hj).2

end Prefix

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassAxes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact normalized transforms and slot reindexings in stream plans

The direct spectral conversions used in Hermite repair cost exactly one call
per axis and per independent row. The complex interpretation of each rational
kernel is the corresponding tensor of normalized Walsh matrices. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open Finset Matrix SynchronizedPadding
open scoped BigOperators

variable {A : ℕ}

/-- The full conversion is a verified pass template on one row, including
width zero, with A recursive calls. -/
theorem fullConversion_correct (A : ℕ) : Correct (fullConversion (List.finRange A)) := by
  intro h
  ext ⟨row,y⟩ ⟨col,x⟩
  have hr : row = 0 := Subsingleton.elim ..; subst row
  have hc : col = 0 := Subsingleton.elim ..; subst col
  have E := congrFun (congrFun (fullConversion_matrix h (List.finRange A)) y) x
  change oneRow _ y x = _
  rw [E]
  simp [tensorMatrix, stage_word _ _ (List.nodup_finRange A), target, pairM]

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassFrequency
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Frequency coordinates for streamed repair stages

The exact two-bit rational Walsh kernel is an involution. Tensoring first
over physical axes and then over columns gives a single involution on rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Plan

open Matrix Finset SynchronizedPadding

variable {A h n i o m : ℕ}

@[simp] theorem frequency_frequency (x : Bank A h n) : frequency (frequency x) = x := by
  funext i
  simp [frequency, Matrix.mulVec_mulVec, walshMatrix_mul_self]

theorem applyAt_convertBank (x : Bank A h n) : (convertBank A n).applyAt h x = frequency x := by
  funext i y
  rw [convertBank, applyAt_perRow]
  simp [applyAt, fullConversion_correct A h, target, frequency, walshMatrix, columnWalsh, pairWalsh,
    tensorMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

theorem frequency_spectralTable (test : Column A → Fin m → ZMod 2)
    (c : (Fin m → ZMod 2) → Fin o → Fin i → Coefficient)
    (x : Bank A h i) (b : Fin o) (y : Addr A h) :
    frequency ((spectralTable test c).applyAt h x) b y =
      ∑ a, value (c (∑ t, test (y t)) b a) * frequency x a y := by
  rw [spectralTable, applyAt_seq, applyAt_seq, applyAt_convertBank, applyAt_convertBank,
    frequency_frequency, applyAt_matrixTable]

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassFactors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lowering signs and partial transforms of a single binary column

These constructors produce programs for arbitrary sign tables, partial Walsh
transforms in any binary basis, and their compositions. Signs and changes of
basis use zero child calls. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open Matrix Finset SynchronizedPadding SynchronizedPair KernelNormalization

variable {A : ℕ}

theorem implements_partial (s : List (Fin A)) :
    Implements (fullConversion s) (partialLocal s) := by
  induction s with
  | nil => exact implements_identity
  | cons a s ih => exact (implements_child a).seq ih

theorem Realizes.sign (φ : Bits A → ZMod 2) :
    Realizes 0 (diagonal fun x => character (φ x)) :=
  ⟨signPass _, le_rfl, implements_sign _⟩

theorem Realizes.permutation (e : Bits A ≃ₗ[ZMod 2] Bits A) :
    Realizes 0 (pushAddress e) := by
  obtain ⟨p,h,e⟩ := reindex_linear e
  exact ⟨p,h.le,e⟩

theorem Realizes.partial (s : List (Fin A)) : Realizes s.length (partialLocal s) :=
  ⟨fullConversion s, (calls_fullConversion s).le, implements_partial s⟩

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRational
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rational width matrices of a realized column operator -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

noncomputable section

theorem Implements.oneRow_eq {A : ℕ} {p : Plan A 1 1} {M : Local A}
    (hp : Implements p M) (h : ℕ) : oneRow (p.eval h) = rationalLift h M := by
  ext y x
  change _ = rationalPart (lift h M y x)
  rw [← hp h, Matrix.map_apply, rationalPart_cast]

theorem Implements.product_eq {A : ℕ} {p q r : Plan A 1 1} {M N O T : Local A}
    (hp : Implements p M) (hq : Implements q N) (hr : Implements r O) (he : M*N*O = T)
    (h : ℕ) : oneRow (p.eval h) * oneRow (q.eval h) * oneRow (r.eval h) = rationalLift h T := by
  have H := (hp.seq hq).seq hr
  rw [he] at H
  simpa only [Plan.eval, oneRow_mul] using H.oneRow_eq h

end
end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassPartial
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.BinaryQuery.chirp_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.halves_swap _root_.OAI.Computability.NearSquareRoot.BinaryQuery.physicalLinear_toEquiv _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_twice _root_.OAI.Computability.NearSquareRoot.KernelPass.prependCoord_zeroCoord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Partial normalized Walsh transforms in fixed linear coordinates

Both end charts may choose any binary bases of the full address. The active
coordinate block costs one child per axis. The residual block is copied through
the transform. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open Matrix Finset SynchronizedPadding SynchronizedPair KernelNormalization
open scoped BigOperators

noncomputable section

variable {A k : ℕ}

/-- Change both physical address charts by applying binary linear
permutations before and after a realized matrix. -/
theorem Realizes.submatrix {n : ℕ} {M : Local A} (hM : Realizes n M)
    (ey ex : Bits A ≃ₗ[ZMod 2] Bits A) :
    Realizes n (M.submatrix ey ex) := by
  have h := ((Realizes.permutation ey.symm).mul hM).mul (Realizes.permutation ex)
  simp only [zero_add,add_zero] at h
  have e : pushAddress (⇑ey.symm) * M * pushAddress (⇑ex) = M.submatrix ey ex := by
    ext y x
    simp only [Matrix.mul_apply, pushAddress, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul,
      Matrix.submatrix_apply]
    simp [eq_comm, LinearEquiv.eq_symm_apply]
  rwa [e] at h

variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]

theorem split_realizes (k r : ℕ) :
    Realizes k (partialChart (splitBits k r) (splitBits k r)) := by
  let axes := (List.finRange k).map (Fin.castAdd r)
  have nodup : axes.Nodup := (List.nodup_finRange k).map (Fin.castAdd_injective _ _)
  have h := Realizes.partial axes
  have length : axes.length = k := by simp [axes]
  rw [length, partial_tensor axes nodup] at h
  suffices eq : tensorMatrix (fun b => if b ∈ axes then bitWalsh else 1) =
      partialChart (splitBits k r) (splitBits k r) by rwa [eq] at h
  ext y x
  change (∏ b, (if b ∈ axes then bitWalsh else 1) (y b) (x b)) = _
  rw [Fin.prod_univ_add]
  have hl (b : Fin k) : Fin.castAdd r b ∈ axes := by simp [axes]
  have hr (b : Fin r) : Fin.natAdd k b ∉ axes := by
    simp only [axes,List.mem_map,List.mem_finRange,true_and,not_exists]
    intro i he
    have := congrArg Fin.val he
    simp at this
    omega
  simp only [hl, hr, ↓reduceIte]
  let e := splitBits k r
  have ha : (∏ i : Fin k, walsh (y (Fin.castAdd r i)) (x (Fin.castAdd r i))) =
      (w : ℂ)^k * character ((e y).1 ⬝ᵥ (e x).1) := axis_character _ _
  rw [ha]
  unfold partialChart
  by_cases he : (e y).2 = (e x).2
  · have hc (i : Fin r) : y (Fin.natAdd k i) = x (Fin.natAdd k i) := congrFun he i
    simp [e] at he
    simp [he,hc,e, Matrix.one_apply]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    change y (Fin.natAdd k i) ≠ x (Fin.natAdd k i) at hi
    have hz : (∏ j : Fin r, (1 : Matrix (ZMod 2) (ZMod 2) ℂ)
        (y (Fin.natAdd k j)) (x (Fin.natAdd k j))) = 0 :=
      prod_eq_zero (mem_univ i) (Matrix.one_apply_ne hi)
    change ¬(splitBits k r y).2 = (splitBits k r x).2 at he
    simp only [hz, mul_zero, he, ↓reduceIte]

/-- Arbitrary invertible charts on the source and destination preserve the
child budget of a partial normalized Walsh transform. -/
theorem Realizes.partialChart [FiniteDimensional (ZMod 2) R]
    (ey ex : Bits A ≃ₗ[ZMod 2] Bits k × R) :
    Realizes k (KernelPass.partialChart ey ex) := by
  classical
  let r := Module.finrank (ZMod 2) R
  have hdim : A = k+r := by simpa [r, Module.finrank_prod] using ey.finrank_eq
  subst A
  let b := (Module.finBasis (ZMod 2) R).equivFun
  let l := (LinearEquiv.refl (ZMod 2) (Bits k)).prodCongr b
  let cy := (ey.trans l).trans (splitBits k r).symm
  let cx := (ex.trans l).trans (splitBits k r).symm
  have h := (split_realizes k r).submatrix cy cx
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext y x
  have fy : splitBits k r (cy y) = ((ey y).1,b (ey y).2) :=
    (splitBits k r).apply_symm_apply _
  have fx : splitBits k r (cx x) = ((ex x).1,b (ex x).2) :=
    (splitBits k r).apply_symm_apply _
  simp only [KernelPass.partialChart, Matrix.submatrix_apply]
  split_ifs with hy hx hx
  · rw [fy,fx]
  · exact (hx (by rw [fy,fx]; exact congrArg b hy)).elim
  · rw [fy,fx] at hx
    exact (hy (b.injective hx)).elim
  · rfl

end
end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassCharged
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.BinaryQuery.chirp_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.halves_swap _root_.OAI.Computability.NearSquareRoot.BinaryQuery.physicalLinear_toEquiv _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_twice _root_.OAI.Computability.NearSquareRoot.KernelPass.prependCoord_zeroCoord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The binary common kernel on a charged rectangle

A fixed reference chart puts the two active halves and the spectators into
common coordinates. Each incidence changes to or from that chart freely.
In the common chart two quadratic signs enclose a partial Walsh transform
on exactly twice the common dimension.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Charged

open OAI.LinearAlgebra.FiniteFourier Matrix Finset KernelNormalization SynchronizedPair
noncomputable section

variable {V T : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup T] [Module F T] {A D : ℕ}

/-- Common-coordinate transfer, allowing independently charted labels. -/
noncomputable def transfer (B : LinearMap.BilinForm F V) (D : ℕ)
    (ey ex : Bits A ≃ₗ[F] Common V T) : Local A :=
  (primeCommonKernel (C := Fin 1) binaryRoot B 1 D).submatrix ey ex

/-- A charged kernel with different input and output charts uses exactly
two normalized families of child axes and two zero-cost chirps. -/
theorem realizes_transfer [FiniteDimensional F T] (B : LinearMap.BilinForm F V)
    (p q : V ≃ₗ[F] Bits D) (hpq : ∀ x y, B x y = p x ⬝ᵥ q y)
    (ey ex : Bits A ≃ₗ[F] Common V T) : Realizes (2*D) (transfer B D ey ex) := by
  classical
  let out := ey.trans (outputChart p q)
  let inp := ex.trans (inputChart p q)
  let χy (y : Bits A) := chirp B (ey y)
  let χx (x : Bits A) := chirp B (ex x)
  have real := ((Realizes.sign χy).mul (Realizes.partialChart out inp)).mul (Realizes.sign χx)
  simp only [Nat.zero_add, Nat.add_zero] at real
  rw [two_mul]
  convert real using 1
  all_goals try with_reducible_and_instances rfl
  ext y x
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (primeCommonKernel (C := Fin 1) binaryRoot B 1 D) (ey y) (ex x) =
    character (χy y) * partialChart out inp y x * character (χx x)
  rw [primeCommonKernel]
  simp only [Fintype.card_unique, invOf_eq_inv, Nat.cast_ofNat, inv_one,
    Units.val_one, one_mul, Finset.univ_unique, Finset.sum_singleton]
  have dot := dot_charts p q (ey y) (ex x)
  rw [← hpq, ← hpq] at dot
  have normal : (w : ℂ)^(D+D) = (2 : ℂ)⁻¹ ^ D := by
    rw [← two_mul, even_child_normalization]
  change (if (ex x).2 = (ey y).2 then _ else _) = _
  by_cases he : (ex x).2 = (ey y).2
  · rw [ite_eq_left he]
    unfold partialChart
    rw [ite_eq_left (show (out y).2 = (inp x).2 from he.symm), normal]
    change _ = character (χy y) * (_ * character (((outputChart p q) (ey y)).1 ⬝ᵥ
      ((inputChart p q) (ex x)).1)) * character (χx x)
    rw [dot]
    have step : B ((ex x).1.1 0 - (ey y).1.1 0) ((ey y).1.2 0 - (ex x).1.2 0) =
        χy y + (B ((ex x).1.1 0) ((ey y).1.2 0) + B ((ey y).1.1 0) ((ex x).1.2 0)) + χx x := by
      simp only [map_sub, LinearMap.sub_apply, χy, χx, chirp]
      abel
    change _ * digitPhase binaryRoot (B ((ex x).1.1 0 - (ey y).1.1 0) ((ey y).1.2 0 - (ex x).1.2 0)) = _
    rw [step]
    simp only [character, AddChar.map_add_eq_mul]
    ring
  · rw [ite_eq_right he]
    unfold partialChart
    rw [ite_eq_right (show (out y).2 ≠ (inp x).2 from Ne.symm he)]
    simp

theorem realizes_source (ref ex : Bits A ≃ₗ[F] Common V T) : Realizes 0 (source ref ex) :=
  Realizes.permutation _

theorem realizes_target (ref ey : Bits A ≃ₗ[F] Common V T) : Realizes 0 (target ref ey) :=
  Realizes.permutation _

/-- Every rectangle containing the same ordered pair gives the same transfer,
even when the chosen common reference chart varies from rectangle to rectangle. -/
theorem factor (B : LinearMap.BilinForm F V) (D : ℕ) (ref ey ex : Bits A ≃ₗ[F] Common V T) :
    target ref ey * transfer B D ref ref * source ref ex = transfer B D ey ex := by
  classical
  ext y x
  change (∑ u, (∑ v, (if y = (ref.trans ey.symm) v then (1 : ℂ) else 0) *
    transfer B D ref ref v u) * (if u = (ex.trans ref.symm) x then 1 else 0)) = _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ite_mul, one_mul, zero_mul]
  have test (v : Bits A) : y = ey.symm (ref v) ↔ v = ref.symm (ey y) := by
    rw [LinearEquiv.eq_symm_apply, LinearEquiv.eq_symm_apply, eq_comm]
  simp only [transfer, Matrix.submatrix_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, test, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end
end KernelPass.Charged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRectSum
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_convertBank _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelMix _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.frequency_frequency _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.rowMix_calls _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite sums and dyadic scalar multiples of restricted plans -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect

open Matrix Finset
open scoped BigOperators

variable {A i o : ℕ} {I O K : Type} [Fintype I] [Fintype O] [Fintype K]

@[simp] theorem eval_emptyPlan (h : ℕ) : (emptyPlan (A := A) (i := i) (o := o)).eval h = 0 := by
  ext b a
  simp [emptyPlan, Plan.eval, value]

theorem eval_addPlan (p q : Plan A i o) (h : ℕ) : (addPlan p q).eval h = p.eval h + q.eval h := by
  apply Plan.eval_eq_of_applyAt
  intro x
  funext b y
  rw [addPlan, Plan.applyAt_seq, Plan.applyAt_mix, Plan.applyAt_fork, Matrix.add_mulVec]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have pick (b : Prop) [Decidable b] : value (if b then (1,0) else (0,0)) = if b then 1 else 0 := by
    split <;> simp [value]
  simp [pick, ite_mul, Plan.applyAt]

noncomputable def totalList (ps : List (Plan A i o)) : Plan A i o := ps.foldr addPlan emptyPlan

theorem eval_totalList (ps : List (Plan A i o)) (h : ℕ) :
    (totalList ps).eval h = (ps.map (Plan.eval h)).sum := by
  induction ps with
  | nil => simp [totalList]
  | cons p ps ih => exact (eval_addPlan p (totalList ps) h).trans (by simp [ih])

theorem calls_totalList (ps : List (Plan A i o)) :
    (totalList ps).calls = (ps.map Plan.calls).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact (calls_addPlan p (totalList ps)).trans (by simp [ih])

noncomputable def total (p : K → Plan A i o) : Plan A i o :=
  totalList (List.ofFn (p ∘ (Fintype.equivFin K).symm))

theorem eval_total (p : K → Plan A i o) (h : ℕ) : (total p).eval h = ∑ k, (p k).eval h := by
  simp only [total, eval_totalList, List.map_ofFn, List.sum_ofFn]
  exact (Fintype.equivFin K).symm.sum_comp (fun k => (p k).eval h)

theorem calls_total (p : K → Plan A i o) : (total p).calls = ∑ k, (p k).calls := by
  simp only [total, calls_totalList, List.map_ofFn, List.sum_ofFn]
  exact (Fintype.equivFin K).symm.sum_comp (fun k => (p k).calls)

theorem block_total (p : K → On A I O) (h : ℕ) :
    block (O := O) (I := I) (total p) h = ∑ k, block (I := I) (O := O) (p k) h := by
  ext b a y x
  simp only [block, eval_total, Matrix.sum_apply]

theorem matrix_times (c : Coefficient) (p : Plan A 1 1) (h : ℕ) :
    oneRow ((times c p).eval h) = value c • oneRow (p.eval h) := by
  ext y x
  classical
  change (∑ k : Fin 1 × Addr A h, (if k.2 = y then value c else 0) * p.eval h k (0,x)) = _
  simp [Fintype.sum_prod_type, ite_mul, oneRow]

end KernelPass.Rect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRectCharged
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_convertBank _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelMix _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.rowMix_calls _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One charged rectangle in a restricted binary template

Collect source labels into the internal rows, run the common plan once per
internal row, then broadcast each result to its selected target labels.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect

open Matrix Finset
open scoped BigOperators

variable {A : ℕ} {L W : Type} [Fintype L] [Fintype W] [DecidableEq L] [DecidableEq W]

noncomputable def collect (S : Finset L) (B : W → W → Coefficient) (srcIn : L → Plan A 1 1)
    (k : W) (v : L × W) : Plan A 1 1 :=
  if v.1 ∈ S then times (B k v.2) (srcIn v.1) else emptyPlan

noncomputable def fanout (T : Finset L) (weight : Coefficient) (dstOut : L → Plan A 1 1)
    (w : L × W) (k : W) : Plan A 1 1 :=
  if w.1 ∈ T ∧ w.2 = k then times weight (dstOut w.1) else emptyPlan

variable (S T : Finset L) (weight : Coefficient) (B : W → W → Coefficient)
  (srcIn dstOut : L → Plan A 1 1) (common : Plan A 1 1)

/-- The common transform acts on a bank indexed only by the internal rows. -/
noncomputable def charged : On A (L × W) (L × W) :=
  (entries (fanout T weight dstOut)).seq
    ((diagonal (fun _ : W => common)).seq (entries (collect S B srcIn)))

theorem calls_charged (hsrc : ∀ v, (srcIn v).calls = 0)
    (hdst : ∀ w, (dstOut w).calls = 0) :
    (charged S T weight B srcIn dstOut common).calls = Fintype.card W * common.calls := by
  simp [charged, Plan.calls, calls_entries, calls_diagonal, collect, fanout, apply_ite, hsrc, hdst]

theorem oneRow_zero_p0 (h : ℕ) : oneRow (0 : RowMatrix A h 1 1) = 0 := rfl

theorem block_charged (h : ℕ) (w v : L) (k l : W) :
    block (I := L × W) (O := L × W) (charged S T weight B srcIn dstOut common) h (w,k) (v,l) =
    if v ∈ S ∧ w ∈ T then value weight • value (B k l) •
      (oneRow ((dstOut w).eval h) * oneRow (common.eval h) * oneRow ((srcIn v).eval h)) else 0 := by
  unfold charged
  rw [block_seq (J := W), block_seq (J := W), block_entries, block_diagonal, block_entries,
    Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, Matrix.of_apply]
  by_cases hv : v ∈ S <;> by_cases hw : w ∈ T <;>
    simp [collect, fanout, hv, hw, apply_ite, oneRow_zero_p0, matrix_times, ite_mul, Matrix.mul_assoc]
  exact smul_comm _ _ _

end KernelPass.Rect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRectFree
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_convertBank _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelMix _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.rowMix_calls _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sharing the endpoint transforms of a free rectangle

Both endpoint banks are applied once, around a weighted sum over queries
and clock rows. All queries use the same source and destination plans.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect
open Matrix Finset
open scoped BigOperators

variable {A : ℕ} {L W J : Type} [Fintype L] [Fintype W] [Fintype J]
variable [DecidableEq L]

noncomputable abbrev Single (A : ℕ) := Plan A 1 1

/-- Restrict the endpoint bank to the labels incident on the given side. -/
noncomputable def side (active : Finset L) (p : L → Single A) : On A (L × W) (L × W) :=
  diagonal (fun u : L × W => if u.1 ∈ active then p u.1 else emptyPlan)

theorem calls_side (active : Finset L) (p : L → Single A) :
    (side (W := W) active p).calls = Fintype.card W * ∑ v ∈ active, (p v).calls := by
  classical
  simp [side, calls_diagonal, Fintype.sum_prod_type, apply_ite Plan.calls, ← mul_sum]

noncomputable def free (src dst : Finset L) (weight : Coefficient)
    (B : J → W → W → Coefficient) (S T : L → Single A) (M : J → L → L → Single A) :
    On A (L × W) (L × W) :=
  (side dst T).seq ((entries (fun (b a : L × W) =>
    times weight (total fun j => times (B j b.2 a.2) (M j b.1 a.1)))).seq (side src S))

theorem calls_free (src dst : Finset L) (weight : Coefficient)
    (B : J → W → W → Coefficient) (S T : L → Single A) (M : J → L → L → Single A)
    (hm : ∀ j w v, (M j w v).calls = 0) :
    (free src dst weight B S T M).calls =
      Fintype.card W * ((∑ w ∈ dst, (T w).calls) + ∑ v ∈ src, (S v).calls) := by
  simp [free, Plan.calls, calls_entries, calls_total, hm, calls_side, Nat.mul_add]

theorem oneRow_total {K : Type} [Fintype K] (p : K → Single A) (h : ℕ) :
    oneRow ((total p).eval h) = ∑ k, oneRow ((p k).eval h) := by
  ext y x
  simp only [oneRow, eval_total, Matrix.sum_apply]

@[simp] theorem oneRow_zero {h : ℕ} : oneRow (0 : RowMatrix A h 1 1) = 0 := rfl

theorem block_free (src dst : Finset L) (weight : Coefficient)
    (B : J → W → W → Coefficient) (S T : L → Single A) (M : J → L → L → Single A)
    (h : ℕ) (w v : L) (k l : W) :
    block (I := L × W) (O := L × W) (free src dst weight B S T M) h (w,k) (v,l) =
      if v ∈ src ∧ w ∈ dst then value weight •
        ∑ j, value (B j k l) • (oneRow ((T w).eval h) * oneRow ((M j w v).eval h) *
          oneRow ((S v).eval h))
      else 0 := by
  classical
  unfold free side
  rw [block_seq (J := L × W), block_seq (J := L × W), block_diagonal,
    block_entries, block_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  by_cases hv : v ∈ src <;> by_cases hw : w ∈ dst
  · simp [hv, hw, matrix_times, oneRow_total, Matrix.mul_sum, Matrix.sum_mul, mul_assoc]
  all_goals simp [hv, hw]

end KernelPass.Rect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRectPencil
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_convertBank _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelMix _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.rowMix_calls _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single restricted pencil from a signed rectangle decomposition

The label identity cancels every cross-label block. Source and destination
endpoint costs are charged only at the incident labels. A charged rectangle
uses one common bank per query.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect

open Matrix Finset
open scoped BigOperators

variable {A : ℕ} {L W J F C : Type} [Fintype L] [Fintype W] [Fintype J] [Fintype F] [Fintype C]
variable [DecidableEq L] [DecidableEq W]

structure Support (L : Type) where
  sources : Finset L
  destinations : Finset L
  weight : Coefficient

noncomputable def Support.coeff (r : Support L) (w v : L) : ℚ :=
  if v ∈ r.sources ∧ w ∈ r.destinations then value r.weight else 0

structure FreeData (A : ℕ) (L J : Type) extends Support L where
  source : L → Single A
  target : L → Single A
  middle : J → L → L → Single A
  middle_free : ∀ j w v, (middle j w v).calls = 0

structure ChargedData (A : ℕ) (L J : Type) extends Support L where
  input : J → L → Single A
  output : J → L → Single A
  common : J → Single A
  input_free : ∀ j v, (input j v).calls = 0
  output_free : ∀ j w, (output j w).calls = 0

noncomputable def FreeData.Factors (r : FreeData A L J) (H : Kernels A J L) : Prop :=
  ∀ h j w v, v ∈ r.sources → w ∈ r.destinations →
    oneRow ((r.target w).eval h) * oneRow ((r.middle j w v).eval h) * oneRow ((r.source v).eval h) =
      H h j w v

noncomputable def ChargedData.Factors (r : ChargedData A L J) (H : Kernels A J L) : Prop :=
  ∀ h j w v, v ∈ r.sources → w ∈ r.destinations →
    oneRow ((r.output j w).eval h) * oneRow ((r.common j).eval h) * oneRow ((r.input j v).eval h) =
      H h j w v

/-- The pointwise coefficient of the pencil, applied on every label's own bank. -/
noncomputable def constantPart (B : W → W → Coefficient) : On A (L × W) (L × W) :=
  mixing (fun b a : L × W => if b.1 = a.1 then B b.2 a.2 else (0,0))

noncomputable def FreeData.plan (r : FreeData A L J) (B : J → W → W → Coefficient) :
    On A (L × W) (L × W) := free r.sources r.destinations r.weight B r.source r.target r.middle

noncomputable def ChargedData.plan (r : ChargedData A L J) (B : J → W → W → Coefficient) :
    On A (L × W) (L × W) := total fun j =>
      charged r.sources r.destinations r.weight (B j) (r.input j) (r.output j) (r.common j)

/-- The row numbering and the entire finite instruction list are shared by every width. -/
noncomputable def pencil (Frees : F → FreeData A L J) (Charged : C → ChargedData A L J)
    (B₀ : W → W → Coefficient) (B : J → W → W → Coefficient) : On A (L × W) (L × W) :=
  addPlan (constantPart B₀) (addPlan (total (fun r => (Frees r).plan B)) (total (fun r => (Charged r).plan B)))

omit [DecidableEq L] [DecidableEq W] in
theorem block_addPlan (p q : On A L W) (h : ℕ) :
    block (O := W) (I := L) (addPlan p q) h = block (O := W) (I := L) p h + block (O := W) (I := L) q h := by
  ext b a y x
  simp only [block, eval_addPlan, Matrix.add_apply]

omit [DecidableEq W] in
theorem FreeData.block_plan (r : FreeData A L J) (H : Kernels A J L) (hr : r.Factors H)
    (B : J → W → W → Coefficient) (h : ℕ) (w v : L) (k l : W) :
    block (I := L × W) (O := L × W) (r.plan B) h (w,k) (v,l) =
      r.coeff w v • ∑ j, value (B j k l) • H h j w v := by
  rw [FreeData.plan, block_free]
  by_cases hmem : v ∈ r.sources ∧ w ∈ r.destinations
  · simp [Support.coeff, hmem, hr h _ w v hmem.1 hmem.2]
  · simp [Support.coeff, hmem]

theorem ChargedData.block_plan (r : ChargedData A L J) (H : Kernels A J L) (hr : r.Factors H)
    (B : J → W → W → Coefficient) (h : ℕ) (w v : L) (k l : W) :
    block (I := L × W) (O := L × W) (r.plan B) h (w,k) (v,l) =
      r.coeff w v • ∑ j, value (B j k l) • H h j w v := by
  rw [ChargedData.plan, block_total]
  simp only [Matrix.sum_apply, block_charged]
  by_cases hmem : v ∈ r.sources ∧ w ∈ r.destinations
  · simp [Support.coeff, hmem, hr h _ w v hmem.1 hmem.2, Finset.smul_sum]
  · simp [Support.coeff, hmem]

/-- Each diagonal label carries the pencil and all cross-label operators cancel. -/
theorem block_pencil (Frees : F → FreeData A L J) (Charged : C → ChargedData A L J)
    (B₀ : W → W → Coefficient) (B : J → W → W → Coefficient) (H : Kernels A J L)
    (hfree : ∀ r, (Frees r).Factors H) (hpaid : ∀ r, (Charged r).Factors H)
    (hId : ∀ w v, (∑ r, (Frees r).coeff w v) + (∑ r, (Charged r).coeff w v) =
      if w = v then 1 else 0)
    (h : ℕ) (w v : L) (k l : W) :
    block (I := L × W) (O := L × W) (pencil Frees Charged B₀ B) h (w,k) (v,l) =
      if w = v then value (B₀ k l) • (1 : Mat A h) + ∑ j, value (B j k l) • H h j w v else 0 := by
  simp only [pencil, block_addPlan, block_total, constantPart, block_mixing,
    Matrix.add_apply, Matrix.sum_apply, Matrix.of_apply, FreeData.block_plan _ H (hfree _),
    ChargedData.block_plan _ H (hpaid _)]
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul, hId]
  by_cases e : w = v <;> simp [e, value]

/-- Actual child count in each finite instruction list for the whole pencil. -/
theorem calls_pencil (Frees : F → FreeData A L J) (Charged : C → ChargedData A L J)
    (B₀ : W → W → Coefficient) (B : J → W → W → Coefficient) :
    (pencil Frees Charged B₀ B).calls =
      (∑ f, Fintype.card W * ((∑ w ∈ (Frees f).destinations, ((Frees f).target w).calls) +
        ∑ v ∈ (Frees f).sources, ((Frees f).source v).calls)) +
      ∑ c, ∑ j, Fintype.card W * ((Charged c).common j).calls := by
  simp [pencil, constantPart, calls_total, FreeData.plan, ChargedData.plan,
    calls_free _ _ _ _ _ _ _ (FreeData.middle_free _),
    calls_charged _ _ _ _ _ _ _ (ChargedData.input_free _ _) (ChargedData.output_free _ _),
    mixing, Plan.calls]

end KernelPass.Rect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassChargedLabels
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charged source, common, and destination plans for the rectangle system

One middle plan works for every label, query, and rectangle of a fixed
geometry. All label-dependent parts are free. After tensoring the columns,
the charged rectangle has exactly the same transfer as the endpoint
factorization of a free rectangle.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Charged

open OAI.LinearAlgebra.FiniteFourier BinaryQuery KernelNormalization Matrix

noncomputable section
variable {L b m : ℕ} (G : BitRoutingGeometry 2 L b)

noncomputable abbrev Axes := Arity (m+1) (G.D-1)
noncomputable abbrev Spectator := EndpointDigitPairs (Fin 1) (Fin m) F

noncomputable def chart (j : Fin (m+1)) (v : BitLabel L b) :
    Bits (Axes (m := m) G) ≃ₗ[F] Common G.Space (Spectator (m := m)) :=
  physicalLinear j (G.labelCharts v).first (G.labelCharts v).second

/-- The physical chart and the archive's chart differ only by the same
numbering of spectator coordinates at every label. -/
theorem transfer_eq (j : Fin (m+1)) (w v : BitLabel L b) :
    transfer G.form G.D (chart G j w) (chart G j v) =
      (G.transfer binaryRoot 1 1 j w v).submatrix
        (halves (m+1) (G.D-1)) (halves (m+1) (G.D-1)) := by
  let s := primeCommonUniformSpectators (C := Fin 1) (ℓ := 2) j
  let r := (Equiv.refl ((Fin 1 → G.Space) × (Fin 1 → G.Space))).prodCongr s
  have same (v : BitLabel L b) : (chart G j v).toEquiv =
      (halves (m+1) (G.D-1)).trans ((G.queryChart 1 j v).trans r) :=
    congrArg ((halves (m+1) (G.D-1)).trans ·)
      (primeCommonQueryChart_uniform (C := Fin 1) j (G.labelCharts v).first (G.labelCharts v).second).symm
  have invariant := primeCommonKernel_reindex_spectator (C := Fin 1) binaryRoot G.form 1 G.D s
  ext y x
  change (primeCommonKernel (C := Fin 1) binaryRoot G.form 1 G.D)
    ((chart G j w).toEquiv y) ((chart G j v).toEquiv x) = _
  rw [same, same]
  exact congrFun (congrFun invariant (G.queryChart 1 j w (halves _ _ y)))
    (G.queryChart 1 j v (halves _ _ x))

/-- Physical plans for a single charged middle and its zero-call chart changes.
Block semantics use the same single-column transfer at every address width. -/
structure Plans (m : ℕ) (G : BitRoutingGeometry 2 L b) where
  collect : Fin (m+1) → BitLabel L b → Plan (Axes (m := m) G) 1 1
  scatter : Fin (m+1) → BitLabel L b → Plan (Axes (m := m) G) 1 1
  middle : Plan (Axes (m := m) G) 1 1
  collect_calls j v : (collect j v).calls = 0
  scatter_calls j v : (scatter j v).calls = 0
  middle_calls : middle.calls ≤ 2*G.D
  block j w v : Implements (((scatter j w).seq middle).seq (collect j v))
    ((G.transfer binaryRoot 1 1 j w v).submatrix (halves (m+1) (G.D-1)) (halves (m+1) (G.D-1)))

/-- Compile the charged steps using one shared reference frame for every query. -/
noncomputable def plans (m : ℕ) : Plans m G := by
  let base : BitLabel L b := fun _ _ => false
  let ref := chart G (m := m) 0 base
  have mid := realizes_transfer G.form (labelFrame G base false) (labelFrame G base true)
    (labelFrame_pair G base) ref ref
  let hS (j : Fin (m+1)) (v : BitLabel L b) := realizes_source ref (chart G j v)
  let hT (j : Fin (m+1)) (v : BitLabel L b) := realizes_target ref (chart G j v)
  refine ⟨fun j v => (hS j v).choose, fun j v => (hT j v).choose, mid.choose,
    fun j v => Nat.eq_zero_of_le_zero (hS j v).choose_spec.1,
    fun j v => Nat.eq_zero_of_le_zero (hT j v).choose_spec.1,mid.choose_spec.1,?_⟩
  intro j w v
  have compiled := ((hT j w).choose_spec.2.seq mid.choose_spec.2).seq (hS j v).choose_spec.2
  have e := (factor G.form G.D ref (chart G j w) (chart G j v)).trans (transfer_eq G j w v)
  exact (congrArg (Implements (((hT j w).choose.seq mid.choose).seq (hS j v).choose)) e).mp compiled

/-- The archive transfer in numbered binary coordinates, tensorized at width h. -/
noncomputable def routed (m : ℕ) : Rect.Kernels (Axes (m := m) G) (Fin (m+1)) (BitLabel L b) :=
  fun h j w v => rationalLift h ((G.transfer binaryRoot 1 1 j w v).submatrix
    (halves (m+1) (G.D-1)) (halves (m+1) (G.D-1)))

/-- Supply any charged support and its signed dyadic weight to the compiled plans. -/
noncomputable def rectangleData (m : ℕ) (s : Rect.Support (BitLabel L b)) :
    Rect.ChargedData (Axes (m := m) G) (BitLabel L b) (Fin (m+1)) where
  toSupport := s
  input := (plans G m).collect
  output := (plans G m).scatter
  common := fun _ => (plans G m).middle
  input_free := (plans G m).collect_calls
  output_free := (plans G m).scatter_calls

theorem rectangleData_factors (m : ℕ) (s : Rect.Support (BitLabel L b)) :
    (rectangleData G m s).Factors (routed G m) := by
  intro h j w v _ _
  simpa only [rectangleData, Plan.eval, oneRow_mul, routed] using
    ((plans G m).block j w v).oneRow_eq h

theorem rectangleData_calls (m : ℕ) (s : Rect.Support (BitLabel L b)) (j : Fin (m+1)) :
    ((rectangleData G m s).common j).calls ≤ 2*G.D := (plans G m).middle_calls

end
end KernelPass.Charged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassBridge
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.BinaryQuery.chirp_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.halves_swap _root_.OAI.Computability.NearSquareRoot.BinaryQuery.physicalLinear_toEquiv _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_twice _root_.OAI.Computability.NearSquareRoot.KernelPass.prependCoord_zeroCoord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The normalized free-rectangle bridge

After putting one factor of two from each pair of Walsh axes in the source
and destination transforms, the bridge is a binary linear permutation and a
sign. Both are uniform stream programs without child transforms. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass
noncomputable section

open OAI.LinearAlgebra.FiniteFourier KernelEndpointCross KernelNormalization Module Matrix
open scoped Classical

variable {A : ℕ}

theorem realizes_bridge
    {X H P S T U : Type*}
    [AddCommGroup X] [AddCommGroup H] [AddCommGroup P] [AddCommGroup S] [AddCommGroup T]
    [AddCommGroup U] [Module (ZMod 2) X]
    (e : Bits A ≃ₗ[ZMod 2] X) (xv : H × S ≃+ X) (zw : P × T ≃+ X)
    (s : S ≃+ P × U) (t : T ≃+ H × U) (z : P × T → ZMod 2) :
    Realizes 0 ((Matrix.reindex zw.toEquiv xv.toEquiv
      (endpointBridge s.toEquiv t.toEquiv (character ∘ z))).submatrix e e) := by
  let k := e.toAddEquiv.trans (zw.symm.trans
    ((bridgeAdd s t).trans (xv.trans e.symm.toAddEquiv)))
  let g := linear (ℓ := 2) k
  let q (o : Bits A) := z (zw.symm (e o))
  have h := (Realizes.sign q).mul (Realizes.permutation g.symm)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext o i
  change (if endpointBridgeEquiv s.toEquiv t.toEquiv (zw.symm (e o)) = xv.symm (e i)
    then character (q o) else 0) = _
  rw [Matrix.diagonal_mul]
  change _ = character (q o) * (if o = g.symm i then 1 else 0)
  have he : endpointBridgeEquiv s.toEquiv t.toEquiv (zw.symm (e o)) = xv.symm (e i) ↔ o = g.symm i := by
    rw [g.eq_symm_apply]
    change _ ↔ e.symm (xv (endpointBridgeEquiv s.toEquiv t.toEquiv (zw.symm (e o)))) = i
    rw [LinearEquiv.symm_apply_eq, AddEquiv.eq_symm_apply]
  by_cases h : o = g.symm i
  · rw [ite_eq_left (he.mpr h), ite_eq_left h, mul_one]
  · rw [ite_eq_right (fun t => h (he.mp t)), ite_eq_right h, mul_zero]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2048 in
theorem normalizedFree_factor {E U J : Type} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] [Fintype U] [Fintype J]
    (e : Bits A ≃ₗ[ZMod 2] PrimeSpectrumDigits (Fin 1 × (J ⊕ U)) 2)
    (D : ℕ) (B : LinearMap.BilinForm (ZMod 2) E) (hB : B.Nondegenerate) (hsym : B.IsSymm)
    (H : Submodule (ZMod 2) E) (hd : finrank (ZMod 2) (H.orthogonalBilin B) + finrank (ZMod 2) H = D)
    {v₁ v₂ w₁ w₂ : E ≃ₗ[ZMod 2] ZMod 2 × (U → ZMod 2)}
    (X₁ : AuxiliarySlice v₁ H) (X₂ : AuxiliarySlice v₂ H)
    (Z₁ : AuxiliarySlice w₁ (H.orthogonalBilin B)) (Z₂ : AuxiliarySlice w₂ (H.orthogonalBilin B))
    [Fintype X₁.C] [Fintype X₂.C] [Fintype Z₁.C] [Fintype Z₂.C]
    (hv : ∀ x y, B x y = (v₁ x).1 * (v₂ y).1 + ∑ u, (v₁ x).2 u * (v₂ y).2 u)
    (hw : ∀ x y, B x y = (w₁ x).1 * (w₂ y).1 + ∑ u, (w₁ x).2 u * (w₂ y).2 u)
    (j : J) :
    ∃ mid : Local A, Realizes 0 mid ∧
      ((primeCommonKernel (C := Fin 1) binaryRoot B 1 D).submatrix
        (primeCommonQueryChart j (primeCommonLabelMap w₁) (primeCommonLabelMap w₂))
        (primeCommonQueryChart j (primeCommonLabelMap v₁) (primeCommonLabelMap v₂))).submatrix e e =
      (((2:ℂ)⁻¹ ^ finrank (ZMod 2) (H.orthogonalBilin B)) •
        primeTargetEndpoint (f := 1) (J := J) binaryRoot 1 Z₁ Z₂).submatrix e e *
      mid * (((2:ℂ)⁻¹ ^ finrank (ZMod 2) H) •
        primeSourceEndpoint (f := 1) (J := J) binaryRoot 1 X₁ X₂).submatrix e e := by
  let P := H.orthogonalBilin B
  let xv := endpointLabelAddChart (C := Fin 1) (J := J) X₁ X₂
  let zw := endpointLabelAddChart (C := Fin 1) (J := J) Z₁ Z₂
  let cv := primeCommonQueryChart (C := Fin 1) j (primeCommonLabelMap v₁) (primeCommonLabelMap v₂)
  let cw := primeCommonQueryChart (C := Fin 1) j (primeCommonLabelMap w₁) (primeCommonLabelMap w₂)
  let X := cv ∘ xv
  let Z := cw ∘ zw
  let bH := (finBasis (ZMod 2) H).equivFun
  let bP := (finBasis (ZMod 2) P).equivFun
  obtain ⟨s,t,r,hs,ht,hc⟩ := exists_endpointLabelCross_add (f := 1) B hB hsym H X₁ X₂ Z₁ Z₂ j
  let dot {n : ℕ} (x y : PrimeCommonPair 2 1 n) := ∑ c, ∑ k, (x.1 c k*y.1 c k + x.2 c k*y.2 c k)
  have hf := primeCommonKernel_free_factor binaryRoot B 1 D X Z s.toEquiv t.toEquiv
    (fun q h => dot h q) (fun p μ => dot μ p) r
    (endpointLabelCoordinateAux X₁ X₂ bH) (endpointLabelCoordinateAux Z₁ Z₂ bP)
    (fun v => endpointLabelDistExponent j v.1) (fun v => endpointLabelDistExponent j v.1)
    (fun i => (hs i.2).symm) (fun o => (ht o.2).symm)
    (endpointLabelCoordinateChart_self X₁ X₂ bH j B hv)
    (endpointLabelCoordinateChart_self Z₁ Z₂ bP j B hw) hc
  let phase := fun (o : PrimeCommonPair 2 1 (finrank (ZMod 2) P) ×
      EndpointLabelResidualIndex (Fin 1) J (ZMod 2) Z₁.C Z₂.C) =>
    let u := s.symm (o.1, (t o.2).2)
    (↑((1 : (ZMod 2)ˣ)⁻¹) : ZMod 2) * (r u o.2 - endpointLabelDistExponent j u.1 - endpointLabelDistExponent j o.2.1)
  let M := Matrix.reindex zw.toEquiv xv.toEquiv (endpointBridge s.toEquiv t.toEquiv (character ∘ phase))
  refine ⟨M.submatrix e e, realizes_bridge e xv zw s t phase, ?_⟩
  let T := primeTargetEndpoint (f := 1) (J := J) binaryRoot 1 Z₁ Z₂
  let S := primeSourceEndpoint (f := 1) (J := J) binaryRoot 1 X₁ X₂
  let n := (2:ℂ)⁻¹ ^ D
  have he : (primeCommonKernel binaryRoot B 1 D).submatrix cw cv = T * (n • M) * S := by
    let mid := endpointBridge s.toEquiv t.toEquiv (fun o => n * character (phase o))
    have hM : n • M = Matrix.reindex zw.toEquiv xv.toEquiv mid := by
      ext o i
      simp only [M, mid, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply,
        Matrix.submatrix_apply, endpointBridge, Function.comp_apply, mul_ite, mul_zero]
    rw [hM]
    apply endpointFactor_reindex xv.toEquiv zw.toEquiv
    extract_lets b F G w src dst at hf
    convert! hf using 1
    all_goals try with_reducible_and_instances rfl
    congr! 3
    · funext o
      simp only [w, Fintype.card_fin, one_mul, n, character, phase, b, invOf_eq_inv]
      rfl
    · ext o i
      by_cases hi : o = i
      · subst i; simp only [Matrix.diagonal_apply_eq]; rfl
      · simp [hi]
  change ((primeCommonKernel binaryRoot B 1 D).submatrix cw cv).submatrix e.toEquiv e.toEquiv =
    ((2:ℂ)⁻¹^finrank (ZMod 2) P • T).submatrix e.toEquiv e.toEquiv * M.submatrix e.toEquiv e.toEquiv *
    ((2:ℂ)⁻¹^finrank (ZMod 2) H • S).submatrix e.toEquiv e.toEquiv
  rw [Matrix.submatrix_mul_equiv _ _ _ e.toEquiv _, Matrix.submatrix_mul_equiv _ _ _ e.toEquiv _, he]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, n]
  rw [mul_comm ((2 : ℂ)⁻¹ ^ _), ← pow_add, hd]

end
end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassEndpointPair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.BinaryQuery.chirp_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.halves_swap _root_.OAI.Computability.NearSquareRoot.BinaryQuery.physicalLinear_toEquiv _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_twice _root_.OAI.Computability.NearSquareRoot.KernelPass.prependCoord_zeroCoord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Normalized Fourier endpoint on the two active halves of a label -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open Matrix Finset OAI.LinearAlgebra.FiniteFourier KernelNormalization SynchronizedPair
noncomputable section

variable {A h : ℕ} {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]
    [FiniteDimensional (ZMod 2) R]

/-- The same two-half endpoint as in the prime rectangle identity, now using
normalized Walsh children on each axis and the two actual binary charts. -/
theorem Realizes.endpointPair_between
    (ey ex : Bits A ≃ₗ[ZMod 2] PrimeCommonPair 2 1 h × R) :
    Realizes (2*h) (((2 : ℂ)⁻¹ ^ h •
      endpointPartial (endpointPairFourier (f := 1) (h := h) binaryRoot (1 : (ZMod 2)ˣ)) R).submatrix
      ey ex) := by
  classical
  let l := (pairBits h).prodCongr (LinearEquiv.refl (ZMod 2) R)
  let cy := ey.trans l
  let cx := ex.trans l
  rw [two_mul]
  have hr := Realizes.partialChart cy cx
  convert hr using 1
  all_goals try with_reducible_and_instances rfl
  ext y x
  have hy : cy y = (pairBits h (ey y).1, (ey y).2) := rfl
  have hx : cx x = (pairBits h (ex x).1, (ex x).2) := rfl
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, endpointPartial,
    KernelPass.partialChart, hy, hx]
  by_cases e : (ex x).2 = (ey y).2
  · simp only [e, ↓reduceIte]
    rw [show (w : ℂ)^(h+h) = (2 : ℂ)⁻¹^h by rw [← two_mul, even_child_normalization], pair_dot]
    simp [endpointPairFourier, character]
  · simp [e, Ne.symm e]

theorem Realizes.endpointPair
    (e : Bits A ≃ₗ[ZMod 2] PrimeCommonPair 2 1 h × R) :
    Realizes (2*h) (((2 : ℂ)⁻¹ ^ h •
      endpointPartial (endpointPairFourier (f := 1) (h := h) binaryRoot (1 : (ZMod 2)ˣ)) R).submatrix
      e e) := Realizes.endpointPair_between e e

end
end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassEndpoints
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical source and target passes of a binary geometric rectangle

In one column the two halves of the shared subspace give a partial Walsh
transform. The auxiliary character is evaluated at the input of the source
pass and at the output of the target pass. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

noncomputable section
open OAI.LinearAlgebra.FiniteFourier KernelNormalization Matrix Module

variable {A : ℕ} {J U : Type} [Fintype J] [Fintype U]
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {p q : E ≃ₗ[ZMod 2] ZMod 2 × (U → ZMod 2)} {H : Submodule (ZMod 2) E}
    (P : AuxiliarySlice p H) (Q : AuxiliarySlice q H) [Fintype P.C] [Fintype Q.C]

set_option synthInstance.maxSize 512 in
/-- Each normalized physical endpoint uses at most two child calls per
shared basis direction, for every binary linear encoding of the row address. -/
theorem Realizes.geometricEndpoints
    (e : Bits A ≃ₗ[ZMod 2] PrimeSpectrumDigits (Fin 1 × (J ⊕ U)) 2) :
    Realizes (2 * finrank (ZMod 2) H)
      (((2 : ℂ)⁻¹ ^ finrank (ZMod 2) H • primeSourceEndpoint (f := 1) (J := J)
        binaryRoot (1 : (ZMod 2)ˣ) P Q).submatrix e e) ∧
    Realizes (2 * finrank (ZMod 2) H)
      (((2 : ℂ)⁻¹ ^ finrank (ZMod 2) H • primeTargetEndpoint (f := 1) (J := J)
        binaryRoot (1 : (ZMod 2)ˣ) P Q).submatrix e e) := by
  classical
  let c := readChart P Q e
  let F := endpointPartial
    (endpointPairFourier (f := 1) (h := finrank (ZMod 2) H) binaryRoot (1 : (ZMod 2)ˣ))
    (Residual (J := J) P Q)
  let z : ℂ := (2 : ℂ)⁻¹ ^ finrank (ZMod 2) H
  let phase := fun t => -↑((1 : (ZMod 2)ˣ)⁻¹) *
    endpointLabelCoordinateAux P Q (finBasis (ZMod 2) H).equivFun (J := J) (C := Fin 1) t
  let d := diagonal (fun t => character (phase t))
  let l := endpointLabelFinChart (C := Fin 1) (J := J) P Q
  have hs : primeSourceEndpoint (f := 1) (J := J) binaryRoot (1 : (ZMod 2)ˣ) P Q =
      reindex l l (F * d) := rfl
  have ht : primeTargetEndpoint (f := 1) (J := J) binaryRoot (1 : (ZMod 2)ˣ) P Q =
      reindex l l (d * F) := rfl
  have hd := Realizes.sign (fun x => phase (c x))
  have hw := Realizes.endpointPair c
  have hfirst := hw.mul hd
  have hlast := hd.mul hw
  rw [Nat.add_zero] at hfirst
  rw [Nat.zero_add] at hlast
  rw [hs, ht]
  constructor
  · convert hfirst using 1
    all_goals try with_reducible_and_instances rfl
    ext y x
    change z * (F * d) (c y) (c x) = ((z • F).submatrix c c *
      diagonal (fun t => character (phase (c t)))) y x
    simp only [d, mul_diagonal, submatrix_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  · convert hlast using 1
    all_goals try with_reducible_and_instances rfl
    ext y x
    change z * (d * F) (c y) (c x) = (diagonal (fun t => character (phase (c t))) *
      (z • F).submatrix c c) y x
    simp only [d, diagonal_mul, submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    exact mul_left_comm _ _ _

end

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRectBudget
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_convertBank _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelMix _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.rowMix_calls
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding the child calls by incidences of the rectangle family -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect

open Finset
open scoped BigOperators

variable {A : ℕ} {L W J F C : Type} [Fintype L] [Fintype W] [Fintype J] [Fintype F] [Fintype C]
variable [DecidableEq L] [DecidableEq W]

/-- Per-label incidences and the total number of charged rectangles bound the
cost with no factor of the query count on the free-rectangle term. -/
theorem calls_pencil_le (Frees : F → FreeData A L J) (Charged : C → ChargedData A L J)
    (B₀ : W → W → Coefficient) (B : J → W → W → Coefficient) (d n t : ℕ)
    (hsrc : ∀ r v, v ∈ (Frees r).sources → ((Frees r).source v).calls ≤ d)
    (hdst : ∀ r w, w ∈ (Frees r).destinations → ((Frees r).target w).calls ≤ d)
    (hpaid : ∀ r j, ((Charged r).common j).calls ≤ d)
    (nsrc : ∀ v, (univ.filter (fun r => v ∈ (Frees r).sources)).card ≤ n)
    (ndst : ∀ w, (univ.filter (fun r => w ∈ (Frees r).destinations)).card ≤ n)
    (nt : Fintype.card C ≤ t) :
    (pencil Frees Charged B₀ B).calls ≤
      d * Fintype.card W * (2 * Fintype.card L * n + Fintype.card J * t) := by
  rw [calls_pencil]
  have hs := side_cost (fun r => (Frees r).sources) _ d n hsrc nsrc
  have ht := side_cost (fun r => (Frees r).destinations) _ d n hdst ndst
  rw [← mul_sum, sum_add_distrib]
  have hp : (∑ c, ∑ j, Fintype.card W * ((Charged c).common j).calls) ≤
      t * (Fintype.card J * (Fintype.card W * d)) := by
    calc
      _ ≤ ∑ _ : C, ∑ _ : J, Fintype.card W * d := sum_le_sum fun c _ =>
        sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hpaid c j)
      _ = Fintype.card C * (Fintype.card J * (Fintype.card W * d)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ nt
  calc
    _ ≤ Fintype.card W * (d * (Fintype.card L * n) + d * (Fintype.card L * n)) +
        t * (Fintype.card J * (Fintype.card W * d)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add ht hs)) hp
    _ = _ := by ring

end KernelPass.Rect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPencilDyadicMix
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instPrimeSpectrumOrthogonalNumber _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.RepairSearch.tableEnc
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical row numbers and dyadic coefficients for a binary pencil

The mix instruction numbers every basis component of every extension input
and output separately. Its table has a signed integer numerator and a natural
binary fractional width at each entry. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PencilDyadicMix

open CyclotomicCode PencilDescent KernelPass Matrix
open scoped CyclotomicCode

theorem value_encode (c : Dyadic) : value (encode c) = c.toRat := by
  cases c with
  | zero => simp [encode, value]
  | ofOdd n k hn =>
    cases k with
    | ofNat k => simp [encode, value, Dyadic.toRat_ofOdd_eq_mul_two_pow, div_eq_mul_inv]
    | negSucc k =>
      rw [Dyadic.toRat_ofOdd_eq_mul_two_pow, show -(Int.negSucc k) = ((k+1 : ℕ) : ℤ) from rfl,
        zpow_natCast]
      simp [encode, value]

variable {a A i o : ℕ} {I O : Type*}

theorem rowTable_mulVec [Fintype I] (eo : O × Coord a ≃ Fin o) (ei : I × Coord a ≃ Fin i)
    (M : Matrix O I (Number a)) (x : Fin i → ℚ) (u : O × Coord a) :
    (∑ v, value (rowTable eo ei M (eo u) v) * x v) = (flattenRat M *ᵥ (x ∘ ei)) u := by
  rw [← ei.sum_comp]
  simp only [rowTable, value_encode, Equiv.symm_apply_apply]
  rfl

/-- Exact matrix action of the mixed rows on arbitrary rational input data. -/
theorem applyAt_rowMix [Fintype I] {h : ℕ} (eo : O ≃ Fin o) (ei : I ≃ Fin i)
    (M : Matrix O I (Number a)) (x : Bank A h (i * 2^a)) (u : O × Coord a) (y : Addr A h) :
    (rowMix A eo ei M).applyAt h x (rowEquiv a eo u) y =
      (flattenRat M *ᵥ (fun j => x (rowEquiv a ei j) y)) u := by
  rw [rowMix, Plan.applyAt_mix]
  exact rowTable_mulVec _ _ M (fun j => x j y) u

end PencilDyadicMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRectBinary
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.BitRoutingGeometry.vector_self
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Signed binary rectangle weights and the one-pencil call bound -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect.Binary
open OAI.LinearAlgebra.FiniteFourier Matrix Finset
open scoped CyclotomicCode BigOperators Classical

variable {L b A : ℕ} {W J : Type} [Fintype W] [Fintype J] [DecidableEq W]

noncomputable def freeSupport (S : System L b) (r : Free L b) : Support (Label L b) :=
  ⟨(bitSources r.val).toFinset, (bitTargets r.val).toFinset, PencilDyadicMix.encode (S.freeWeight r)⟩

noncomputable def chargedSupport (S : System L b) (r : Paid L b) : Support (Label L b) :=
  ⟨(chargedEndpoint r).toFinset, (chargedEndpoint r).toFinset, PencilDyadicMix.encode (S.chargedWeight r)⟩

theorem weight_identity (S : System L b) (w v : Label L b) :
    (∑ r, (freeSupport S r).coeff w v) + (∑ r, (chargedSupport S r).coeff w v) =
      if w = v then 1 else 0 := by
  classical
  have e := congrArg PencilDescent.toRatHom (S.identity v w)
  simp only [map_add, map_sum, apply_ite PencilDescent.toRatHom, map_zero, map_one] at e
  have hc (d : Dyadic) : PencilDescent.toRatHom d = d.toRat := rfl
  simp only [hc] at e
  rw [add_comm]
  by_cases hvw : v = w <;> simp only [hvw, eq_comm (a := w) (b := v), ite_true, if_true, ite_false, if_false] at e ⊢ <;>
  simpa only [freeSupport, chargedSupport, Support.coeff, PencilDyadicMix.value_encode,
    Set.mem_toFinset] using e

theorem filter_card_le (E : BitRectangle L b → Set (Label L b)) (v : Label L b) :
    (univ.filter (fun r : Free L b => v ∈ E r.val)).card ≤
      Fintype.card {r : BitRectangle L b // v ∈ E r} := by
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective
    (fun r => (⟨r.val.val, (mem_filter.mp (show r.val ∈ univ.filter (fun u : Free L b => v ∈ E u.val) from r.property)).2⟩ : {r : BitRectangle L b // v ∈ E r}))
  intro r s he
  exact Subtype.ext (Subtype.ext (congrArg (fun t : {r : BitRectangle L b // v ∈ E r} => t.val) he))

theorem free_sources_le (S : System L b) (v : Label L b) :
    (univ.filter (fun r => v ∈ (freeSupport S r).sources)).card ≤ (1+b)^L := by
  simpa [freeSupport, card_bitSource_incidence] using filter_card_le bitSources v

theorem free_targets_le (S : System L b) (w : Label L b) :
    (univ.filter (fun r => w ∈ (freeSupport S r).destinations)).card ≤ (1+b)^L := by
  simpa [freeSupport, card_bitTarget_incidence] using filter_card_le bitTargets w

theorem card_label : Fintype.card (Label L b) = (2^b)^L := by
  simp [Label, BitLabel, BitLetter]

/-- A concrete stage bound from the binary weighted rectangles. The supplied
singleton plans implement the geometric endpoint maps. -/
theorem calls_binary_le (S : System L b)
    (Frees : Free L b → FreeData A (Label L b) J) (Charged : Paid L b → ChargedData A (Label L b) J)
    (hf : ∀ r, (Frees r).toSupport = freeSupport S r)
    (B₀ : W → W → Coefficient) (B : J → W → W → Coefficient)
    (hs : ∀ r v, v ∈ (Frees r).sources → ((Frees r).source v).calls ≤ 2*S.D)
    (ht : ∀ r w, w ∈ (Frees r).destinations → ((Frees r).target w).calls ≤ 2*S.D)
    (hc : ∀ r j, ((Charged r).common j).calls ≤ 2*S.D) :
    (pencil Frees Charged B₀ B).calls ≤
      2*S.D*Fintype.card W * (2*(2^b)^L*(1+b)^L + Fintype.card J * (2^L*(2^b)^(L/2))) := by
  simpa only [card_label] using calls_pencil_le Frees Charged B₀ B (2*S.D) _ _ hs ht hc
    (fun v => by simpa only [hf] using free_sources_le S v)
    (fun w => by simpa only [hf] using free_targets_le S w) (card_chargedRectangle_le L b (L/2))

end KernelPass.Rect.Binary

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassFreeGeometry
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical endpoint plans for every free incidence of the binary system -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect.Binary

open OAI.LinearAlgebra.FiniteFourier KernelNormalization Module Matrix
open scoped Classical

noncomputable section

variable {A L b m : ℕ} (G : BitRoutingGeometry 2 L b) (R : Free L b)
  (e : Bits A ≃ₗ[ZMod 2] G.RowAddress m 1)

noncomputable def sourceM {v : Label L b} (hv : v ∈ bitSources R.val) : Local A :=
  (((2:ℂ)⁻¹ ^ finrank (ZMod 2) (H G R)) •
    primeSourceEndpoint (f := 1) (J := Fin m) binaryRoot 1
      (G.sourceSlice R.val R.property hv false) (G.sourceSlice R.val R.property hv true)).submatrix e e

noncomputable def targetM {w : Label L b} (hw : w ∈ bitTargets R.val) : Local A :=
  (((2:ℂ)⁻¹ ^ finrank (ZMod 2) (P G R)) •
    primeTargetEndpoint (f := 1) (J := Fin m) binaryRoot 1
      (G.targetSlice R.val hw false) (G.targetSlice R.val hw true)).submatrix e e

theorem sourceReal {v : Label L b} (hv : v ∈ bitSources R.val) :
    Realizes (2*finrank (ZMod 2) (H G R)) (sourceM G R e hv) :=
  (Realizes.geometricEndpoints (G.sourceSlice R.val R.property hv false)
    (G.sourceSlice R.val R.property hv true) e).1

theorem targetReal {w : Label L b} (hw : w ∈ bitTargets R.val) :
    Realizes (2*finrank (ZMod 2) (P G R)) (targetM G R e hw) :=
  (Realizes.geometricEndpoints (G.targetSlice R.val hw false) (G.targetSlice R.val hw true) e).2

set_option synthInstance.maxSize 2048 in
theorem middleReal (j : Fin m) {w v : Label L b}
    (hw : w ∈ bitTargets R.val) (hv : v ∈ bitSources R.val) :
    ∃ p : Plan A 1 1, p.calls = 0 ∧ ∀ h, oneRow (((targetReal G R e hw).choose).eval h) *
      oneRow (p.eval h) * oneRow (((sourceReal G R e hv).choose).eval h) =
      rationalLift h ((G.transfer binaryRoot 1 1 j w v).submatrix e e) := by
  have eq := normalizedFree_factor e G.D G.form G.nondegenerate G.symm (H G R) (dim_add G R)
    (G.sourceSlice R.val R.property hv false) (G.sourceSlice R.val R.property hv true)
    (G.targetSlice R.val hw false) (G.targetSlice R.val hw true)
    (G.labelCharts v).pair (G.labelCharts w).pair j
  obtain ⟨mid,⟨p,hp,hm⟩,eq⟩ := eq
  refine ⟨p,Nat.le_zero.mp hp,fun h => ?_⟩
  have hT := (targetReal G R e hw).choose_spec.2
  have hS := (sourceReal G R e hv).choose_spec.2
  apply Implements.product_eq hT hm hS _ h
  exact eq.symm

/-- All three plans are selected before the number of address columns. Source
and target choices use just the incidence and are independent of the query. -/
noncomputable def freeGeometry (weight : Coefficient) : FreeData A (Label L b) (Fin m) where
  sources := (bitSources R.val).toFinset
  destinations := (bitTargets R.val).toFinset
  weight := weight
  source v := if hv : v ∈ bitSources R.val then (sourceReal G R e hv).choose else identity
  target w := if hw : w ∈ bitTargets R.val then (targetReal G R e hw).choose else identity
  middle j w v := if h : w ∈ bitTargets R.val ∧ v ∈ bitSources R.val then
    (middleReal G R e j h.1 h.2).choose else identity
  middle_free j w v := by
    split
    · rename_i h
      exact (middleReal G R e j h.1 h.2).choose_spec.1
    · rfl

theorem freeGeometry_factors (weight : Coefficient) :
    (freeGeometry G R e weight).Factors
      (fun h j w v => rationalLift h ((G.transfer binaryRoot 1 1 j w v).submatrix e e)) := by
  intro h j w v hv hw
  have hs : v ∈ bitSources R.val := Set.mem_toFinset.mp hv
  have ht : w ∈ bitTargets R.val := Set.mem_toFinset.mp hw
  simpa only [freeGeometry, dite_eq_left hs, dite_eq_left ht, dite_eq_left (And.intro ht hs)] using
    (middleReal G R e j ht hs).choose_spec.2 h

theorem freeGeometry_source_calls (weight : Coefficient) (v : Label L b) :
    ((freeGeometry G R e weight).source v).calls ≤ 2*G.D := by
  have hd := dim_add G R
  simp only [freeGeometry]
  split
  · rename_i hv
    exact (sourceReal G R e hv).choose_spec.1.trans (by omega)
  · exact Nat.zero_le _

theorem freeGeometry_target_calls (weight : Coefficient) (w : Label L b) :
    ((freeGeometry G R e weight).target w).calls ≤ 2*G.D := by
  have hd := dim_add G R
  simp only [freeGeometry]
  split
  · rename_i hw
    exact (targetReal G R e hw).choose_spec.1.trans (by omega)
  · exact Nat.zero_le _

end
end KernelPass.Rect.Binary

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassGeometry
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The compiled binary rectangle pencil

The free and charged routes use the same archived transfer in physical
coordinates. Their signed weights cancel every cross-label route. On each
label the diagonal transfer is the binary quadratic query.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect.Binary

open OAI.LinearAlgebra.FiniteFourier BinaryQuery KernelNormalization
open scoped CyclotomicCode Classical BigOperators

noncomputable section

variable {L b : ℕ} {W : Type} [Fintype W] [DecidableEq W]
variable (S : System L b) (m : ℕ)

noncomputable def freePlans (r : Free L b) :
    FreeData (Charged.Axes (m := m) S.geometry) (Label L b) (Fin (m+1)) :=
  freeGeometry S.geometry r (physical (m+1) (S.D-1)) (freeSupport S r).weight

noncomputable def chargedPlans (r : Paid L b) :
    ChargedData (Charged.Axes (m := m) S.geometry) (Label L b) (Fin (m+1)) :=
  Charged.rectangleData S.geometry m (chargedSupport S r)

/-- A single finite restricted instruction list for the full row pencil. -/
noncomputable def geometricPencil (B₀ : W → W → Coefficient) (B : Fin (m+1) → W → W → Coefficient) :
    On (Charged.Axes (m := m) S.geometry) (Label L b × W) (Label L b × W) :=
  pencil (freePlans S m) (chargedPlans S m) B₀ B

/-- The endpoint realizations give the binary stage bound for arbitrary
dyadic clock coefficients. -/
theorem calls_geometricPencil (B₀ : W → W → Coefficient) (B : Fin (m+1) → W → W → Coefficient) :
    (geometricPencil S m B₀ B).calls ≤ 2*S.D*Fintype.card W *
      (2*(2^b)^L*(1+b)^L + (m+1)*(2^L*(2^b)^(L/2))) := by
  simpa only [geometricPencil, Fintype.card_fin] using
    calls_binary_le S (freePlans S m) (chargedPlans S m) (fun _ => rfl) B₀ B
      (fun r v _ => freeGeometry_source_calls S.geometry r (physical (m+1) (S.D-1)) _ v)
      (fun r w _ => freeGeometry_target_calls S.geometry r (physical (m+1) (S.D-1)) _ w)
      (fun r j => Charged.rectangleData_calls S.geometry m (chargedSupport S r) j)

end
end KernelPass.Rect.Binary

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelAutomatonAdd
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Elementary rational word series

Relabeling allows transfer matrices to use the natural finite index type of
a construction. Independent evaluations can be combined by a block diagonal
direct sum. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelAutomatonEquiv.Series

open Matrix
open scoped Matrix

variable {γ ι : Type*} {d : ℕ}

theorem add_eval (P Q : Series γ) (w : List γ) :
    (add P Q).eval w = P.eval w + Q.eval w := by
  rw [add, ofEquiv_eval]
  have h (xs : List γ) : (xs.map (fun a =>
      Matrix.fromBlocks (P.letter a) 0 0 (Q.letter a))).prod =
      Matrix.fromBlocks (xs.map P.letter).prod 0 0 (xs.map Q.letter).prod := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih, fromBlocks_multiply]
  rw [h, fromBlocks_mulVec]
  simp [eval, weight, dotProduct, Fintype.sum_sum_type]

end KernelAutomatonEquiv.Series

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelAutomatonCompose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Serial composition of rational column transfer matrices

A transition in the composite sums over the middle address letter. The
Kronecker product retains each component's finite state. At a fixed width
the resulting series sums over entire middle addresses, as required for
ordinary matrix composition on a stream.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelAutomatonEquiv.Series

open Matrix
open scoped Matrix Kronecker

variable {O J I : Type*} [Fintype J]

theorem productOn_succ {S : Type*} [Fintype S] [DecidableEq S]
    (L : O × I → Matrix S S ℚ) {f : ℕ} (x : Fin (f+1) → O) (z : Fin (f+1) → I) :
    productOn L x z = L (x 0,z 0) * productOn L (Fin.tail x) (Fin.tail z) := by
  unfold productOn columns
  rw [List.ofFn_succ, List.map_cons, List.prod_cons]
  rfl

theorem contract_product (A : Series (O × J)) (B : Series (J × I))
    {f : ℕ} (x : Fin f → O) (z : Fin f → I) :
    productOn (contract A B) x z =
      ∑ y : Fin f → J, productOn A.letter x y ⊗ₖ productOn B.letter y z := by
  classical
  induction f with
  | zero => simp [productOn_zero]
  | succ f ih =>
    rw [productOn_succ, ih, contract, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Matrix.mul_kronecker_mul]
    let F (y : Fin (f+1) → J) := productOn A.letter x y ⊗ₖ productOn B.letter y z
    change _ = ∑ y, F y
    rw [← (Fin.consEquiv (fun _ : Fin (f+1) => J)).sum_comp F, Fintype.sum_prod_type]
    congr! 2 with j y
    dsimp [F]
    rw [productOn_succ A.letter, productOn_succ B.letter]
    rfl

/-- This transition construction gives exactly matrix multiplication on
the full width-f address space, with independent intermediate letters in
every column. -/
theorem eval_compose (A : Series (O × J)) (B : Series (J × I)) {f : ℕ}
    (x : Fin f → O) (z : Fin f → I) :
    (A.compose B).eval (columns x z) =
      ∑ y : Fin f → J, A.eval (columns x y) * B.eval (columns y z) := by
  classical
  rw [compose, ofEquiv_eval]
  change _ ⬝ᵥ (productOn (contract A B) x z *ᵥ _) = _
  rw [contract_product, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl (fun y _ => by rw [mulVec_tensor, dot_tensor]; rfl)

end KernelAutomatonEquiv.Series

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassCertificate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Deciding template correctness simultaneously at every even child width

A template entry is a rational transfer-matrix series on pairs of columns.
A child call contributes its exact normalized rational Walsh kernel. Composing
two banks contracts both the finite intermediate row number and the whole
intermediate address. The finite-dimensional word test verifies these series
against every entry of the target.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open KernelAutomatonEquiv Matrix Finset

namespace Plan

theorem eval_sumSeries {γ : Type*} {j : ℕ} (T : Fin j → Series γ) (w : List γ) :
    (sumSeries T).eval w = ∑ k, (T k).eval w := by
  have hs (xs : List (Series γ)) :
      (xs.foldr Series.add (Series.constant 0)).eval w =
        (xs.map (fun t => t.eval w)).sum := by
    induction xs with
    | nil => simp [Series.constant_eval]
    | cons a l ih => simp [Series.add_eval, ih]
  rw [sumSeries, hs, List.map_ofFn, List.sum_ofFn]
  rfl

theorem eval_push {X : Type*} [DecidableEq X] (g : X → X)
    {h : ℕ} (y x : Fin h → X) :
    (push g).eval (Series.columns y x) = if y = g ∘ x then 1 else 0 := by
  rw [push, Series.letterProduct_eval, Series.columns, List.map_ofFn, List.prod_ofFn]
  by_cases he : y = g ∘ x
  · subst y
    simp [Function.comp_def]
  · simp only [he, ↓reduceIte]
    obtain ⟨a,ha⟩ : ∃ a, y a ≠ g (x a) := by
      by_contra! q
      exact he (funext q)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [ha]

/-- The finite-state composition sums one product dimension per internal row.
The extra state is the zero series at the end of the fold. -/
theorem series_seq_dim {A i j o : ℕ} (p : Plan A j o) (q : Plan A i j) (b : Fin o) (a : Fin i) :
    ((p.seq q).series b a).dim = (∑ c, (p.series b c).dim * (q.series c a).dim) + 1 := by
  have dim_fold (l : List (Series (Column A × Column A))) :
      (l.foldr Series.add (Series.constant 0)).dim = (l.map Series.dim).sum + 1 := by
    induction l with
    | nil => rfl
    | cons u l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      change u.dim + _ = _
      rw [ih, Nat.add_assoc]
  rw [series, sumSeries, dim_fold, List.map_ofFn, List.sum_ofFn]
  rfl

theorem eval_series {A i o : ℕ} (p : Plan A i o) (b : Fin o) (a : Fin i)
    {h : ℕ} (y x : Addr A h) :
    (p.series b a).eval (Series.columns y x) = p.eval h (b,y) (a,x) := by
  induction p generalizing x y with
  | mix coeff =>
    simp only [series, eval, Series.scale_eval, eval_push, Function.id_comp]
    by_cases q : x = y <;> simp [q, Ne.symm]
  | xor g => exact eval_push _ _ _
  | scale q test table =>
    simpa [series, eval, Series.columns, Function.comp_def, eq_comm] using
      eval_phaseSeries test (value ∘ table) y x
  | child axis =>
    rw [series, Series.letterProduct_eval, Series.columns, List.map_ofFn, List.prod_ofFn]
    rfl
  | seq p q ihp ihq =>
    simp only [series, eval, eval_sumSeries, Series.eval_compose, ihp, ihq,
      Matrix.mul_apply, Fintype.sum_prod_type]
  | @parallel i j o u p q ihp ihq =>
    refine Fin.addCases (fun l => ?_) (fun r => ?_) b <;>
      refine Fin.addCases (fun k => ?_) (fun k => ?_) a <;>
      simp [series, eval, directSum, ihp, ihq, Series.constant_eval]

end Plan

theorem eval_targetSeries {A W h : ℕ} (b a : Fin W) (y x : Addr A h) :
    (targetSeries A b a).eval (Series.columns y x) = target A W h (b,y) (a,x) := by
  by_cases q : a = b <;>
    simp [targetSeries, target, q, Series.constant_eval, Series.letterProduct_eval,
      Series.columns, List.map_ofFn, List.prod_ofFn, Function.comp_def]

theorem Plan.certified_iff {A W : ℕ} (p : Plan A W W) :
    p.certified = true ↔ Correct p := by
  simp only [certified, decide_eq_true_eq, Series.same_iff]
  constructor
  · intro hc h
    ext ⟨b,y⟩ ⟨a,x⟩
    exact (p.eval_series b a y x).symm.trans
      ((hc b a (Series.columns y x)).trans (eval_targetSeries b a y x))
  · intro hc b a w
    let y : Addr A w.length := fun c => (w.get c).1
    let x : Addr A w.length := fun c => (w.get c).2
    have rebuild : Series.columns y x = w := by
      simp [Series.columns, y, x]
    rw [← rebuild, eval_series, eval_targetSeries, hc]

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassLabelBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local row operations on many independently indexed labels
The row mixes and finite value tables are gathered and scattered by label.
Spectral conversion charges each physical check row exactly once. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Plan

variable {A h i o N K U : ℕ} {L : Type*}

/-- Extract one label's row bank from the physical numbering. -/
noncomputable def groupRows (e : L × Fin i ≃ Fin K) (v : L) (x : Bank A h K) : Bank A h i :=
  fun j => x (e (v,j))

theorem groupRows_localGroups (ei : L × Fin i ≃ Fin K) (eo : L × Fin o ≃ Fin U)
    (p : L → Plan A i o) (v : L) (x : Bank A h K) :
    groupRows eo v ((localGroups ei eo p).applyAt h x) = (p v).applyAt h (groupRows ei v x) := by
  funext j
  simp [groupRows, localGroups, applyAt_collect, applyAt_seq, applyAt_route, Function.comp_def]
  rfl

theorem groupRows_frequency (e : L × Fin i ≃ Fin K) (v : L) (x : Bank A h K) :
    groupRows e v (frequency x) = frequency (groupRows e v x) := rfl

theorem groupRows_append (e : L × Fin i ≃ Fin K) (v : L) (x z : Bank A h K) :
    groupRows (doubleIndex e) v (Fin.append x z) = Fin.append (groupRows e v x) (groupRows e v z) := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j <;>
    simp only [groupRows, doubleIndex_left, doubleIndex_right, Fin.append_left, Fin.append_right]

theorem groupRows_leftPart (e : L × Fin i ≃ Fin K) (v : L) (x : Bank A h (K+K)) :
    groupRows e v (leftPart x) = leftPart (groupRows (doubleIndex e) v x) := by
  funext j
  simp only [groupRows, leftPart, Function.comp_apply, doubleIndex_left]

theorem groupRows_rightPart (e : L × Fin i ≃ Fin K) (v : L) (x : Bank A h (K+K)) :
    groupRows e v (rightPart x) = rightPart (groupRows (doubleIndex e) v x) := by
  funext j
  simp only [groupRows, rightPart, Function.comp_apply, doubleIndex_right]

theorem groupRows_groupTable {m : ℕ} (e : L × Fin i ≃ Fin K)
    (test : L → Column A → Fin m → ZMod 2) (T : (Fin m → ZMod 2) → Fin i → Fin i → Coefficient)
    (v : L) (x : Bank A h K) :
    groupRows e v ((groupTable e test T).applyAt h x) =
      (spectralTable (test v) T).applyAt h (groupRows e v x) := by
  simp only [groupTable, spectralTable, applyAt_seq, applyAt_convertBank,
    groupRows_frequency, groupRows_localGroups]

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPencilSpectralTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instPrimeSpectrumOrthogonalNumber _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.RepairSearch.tableEnc
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelMix _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral action of both compressed check banks in dyadic coordinates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PencilDyadicMix

open CyclotomicCode PencilDescent KernelPass Matrix
open scoped CyclotomicCode

variable {A h m a s : ℕ}

/-- Select a four-block correction matrix and perform the full spectral
conversions on the two check banks. -/
noncomputable def spectralCheckTable (test : Column A → Fin m → ZMod 2)
    (T : (Fin m → ZMod 2) → CheckRows a s) : Plan A (s*2^a+s*2^a) (s*2^a+s*2^a) :=
  Plan.spectralTable test (fun t => rowTable (checkEquiv a s) (checkEquiv a s) (T t))

theorem left_mulVec (t : CheckRows a s) (v w : Fin s × Coord a → ℚ) (p : Fin s × Coord a) :
    (flattenRat t *ᵥ merge v w) (.inl p.1,p.2) =
      (flattenRat t.toBlocks₁₁ *ᵥ v + flattenRat t.toBlocks₁₂ *ᵥ w) p := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, merge, flattenRat, flatten,
    Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]

theorem right_mulVec (t : CheckRows a s) (v w : Fin s × Coord a → ℚ) (p : Fin s × Coord a) :
    (flattenRat t *ᵥ merge v w) (.inr p.1,p.2) =
      (flattenRat t.toBlocks₂₁ *ᵥ v + flattenRat t.toBlocks₂₂ *ᵥ w) p := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, merge, flattenRat, flatten,
    Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

/-- The component vector of one bank at one frequency, in coefficient order. -/
noncomputable def frequencyRows (x : Bank A h (s * 2^a)) (y : Addr A h) : Fin s × Coord a → ℚ :=
  fun j => Plan.frequency x (finProdFinEquiv j) y

/-- Constant extension mixes commute with the Walsh conversion across
addresses. Both row matrices may be rectangular. -/
theorem frequencyRows_rowMix {i o : ℕ} (M : Matrix (Fin o) (Fin i) (Number a))
    (x : Bank A h (i * 2^a)) (y : Addr A h) :
    frequencyRows ((rowMix A (Equiv.refl _) (Equiv.refl _) M).applyAt h x) y =
      flattenRat M *ᵥ frequencyRows x y := by
  funext u
  change (∑ z, Plan.walshMatrix A h y z *
      (rowMix A (Equiv.refl _) (Equiv.refl _) M).applyAt h x (rowEquiv a (Equiv.refl _) u) z) =
    ∑ j, flattenRat M u j * (∑ z, Plan.walshMatrix A h y z * x (rowEquiv a (Equiv.refl _) j) z)
  simp only [applyAt_rowMix, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem frequency_append (x w : Bank A h (s * 2^a)) (y : Addr A h) :
    (fun p => Plan.frequency (Fin.append x w) (checkEquiv a s p) y) =
    merge (frequencyRows x y) (frequencyRows w y) := by
  funext p
  rcases p with ⟨i|j,k⟩
  · simp only [checkEquiv_left, Plan.frequency, Fin.append_left, merge, Sum.elim_inl, frequencyRows]
  · simp only [checkEquiv_right, Plan.frequency, Fin.append_right, merge, Sum.elim_inr, frequencyRows]

theorem selected_action (test : Column A → Fin m → ZMod 2)
    (T : (Fin m → ZMod 2) → CheckRows a s) (x w : Bank A h (s * 2^a))
    (u : (Fin s ⊕ Fin s) × Coord a) (y : Addr A h) :
    Plan.frequency ((spectralCheckTable test T).applyAt h (Fin.append x w)) (checkEquiv a s u) y =
      (flattenRat (T (∑ t, test (y t))) *ᵥ merge (frequencyRows x y) (frequencyRows w y)) u := by
  rw [spectralCheckTable, Plan.frequency_spectralTable, rowTable_mulVec, ← frequency_append]
  rfl

/-- Frequency action on the first check bank in the physical concatenation. -/
theorem frequency_spectralCheck_left (test : Column A → Fin m → ZMod 2)
    (T : (Fin m → ZMod 2) → CheckRows a s) (x w : Bank A h (s * 2^a))
    (p : Fin s × Coord a) (y : Addr A h) :
    frequencyRows (Plan.leftPart ((spectralCheckTable test T).applyAt h (Fin.append x w))) y p =
      let t := T (∑ j, test (y j))
      (flattenRat t.toBlocks₁₁ *ᵥ frequencyRows x y + flattenRat t.toBlocks₁₂ *ᵥ frequencyRows w y) p :=
  (selected_action test T x w (.inl p.1,p.2) y).trans (left_mulVec _ _ _ p)

/-- Frequency action on the second check bank in the physical concatenation. -/
theorem frequency_spectralCheck_right (test : Column A → Fin m → ZMod 2)
    (T : (Fin m → ZMod 2) → CheckRows a s) (x w : Bank A h (s * 2^a))
    (p : Fin s × Coord a) (y : Addr A h) :
    frequencyRows (Plan.rightPart ((spectralCheckTable test T).applyAt h (Fin.append x w))) y p =
      let t := T (∑ j, test (y j))
      (flattenRat t.toBlocks₂₁ *ᵥ frequencyRows x y + flattenRat t.toBlocks₂₂ *ᵥ frequencyRows w y) p :=
  (selected_action test T x w (.inr p.1,p.2) y).trans (right_mulVec _ _ _ p)

end PencilDyadicMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRepairAssembly
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectral action of the finite Hermite pass program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Plan

open Matrix Finset

variable {A h w s : ℕ} {I J : Type*}

/-- Frequency values of the independent data lanes in a chosen enumeration. -/
noncomputable def slice (e : I → Fin w) (y : Addr A h) (x : Bank A h w) : I → ℚ :=
  fun i => frequency x (e i) y

theorem slice_add (e : I → Fin w) (y : Addr A h) (x z : Bank A h w) :
    slice e y (x + z) = slice e y x + slice e y z := by
  funext i
  exact congrFun (Matrix.mulVec_add _ (x (e i)) (z (e i))) y

theorem slice_sub (e : I → Fin w) (y : Addr A h) (x z : Bank A h w) :
    slice e y (x - z) = slice e y x - slice e y z := by
  funext i
  exact congrFun (Matrix.mulVec_sub _ (x (e i)) (z (e i))) y

theorem slice_smul (e : I → Fin w) (y : Addr A h) (q : ℚ) (x : Bank A h w) :
    slice e y (q • x) = q • slice e y x := by
  funext i
  exact congrFun (Matrix.mulVec_smul _ q (x (e i))) y

open CyclotomicCode PencilDyadicMix PencilDescent

/-- At one frequency the compiler executes the rational matrix polynomial on
the flattened rows. The two correction blocks use separate scatter maps from
the original extension table, after expansion to its dyadic basis. -/
theorem slice_hermite [Fintype I] [Fintype J]
    (ei : I → Fin w) (ej : J → Fin s) (y : Addr A h)
    (p : Plan A w w) (g : Plan A w s) (c : Plan A s w) (t : Plan A (s+s) (s+s))
    (B : Matrix I I ℚ) (G : Matrix J I ℚ) (C : Matrix I J ℚ)
    (T₁₁ T₁₂ T₂₁ T₂₂ : Matrix J J ℚ)
    (hp : ∀ x, slice ei y (p.applyAt h x) = B *ᵥ slice ei y x)
    (hg : ∀ x, slice ej y (g.applyAt h x) = G *ᵥ slice ei y x)
    (hc : ∀ x, slice ei y (c.applyAt h x) = C *ᵥ slice ej y x)
    (ht₁ : ∀ u v, slice ej y (leftPart (t.applyAt h (Fin.append u v))) =
      T₁₁ *ᵥ slice ej y u + T₁₂ *ᵥ slice ej y v)
    (ht₂ : ∀ u v, slice ej y (rightPart (t.applyAt h (Fin.append u v))) =
      T₂₁ *ᵥ slice ej y u + T₂₂ *ᵥ slice ej y v)
    (x : Bank A h w) :
    let v := slice ei y x
    let pv := B *ᵥ v
    let u := C *ᵥ (T₁₁ *ᵥ (G *ᵥ pv) + T₁₂ *ᵥ (G *ᵥ v))
    let z := C *ᵥ (T₂₁ *ᵥ (G *ᵥ pv) + T₂₂ *ᵥ (G *ᵥ v))
    slice ei y ((hermite p g c t).applyAt h x) =
      pv - (1/2 : ℚ) • (B *ᵥ (B *ᵥ pv) - pv) - B *ᵥ u + z := by
  dsimp only
  rw [applyAt_hermite]
  let px := p.applyAt h x
  let out := t.applyAt h (Fin.append (g.applyAt h px) (g.applyAt h x))
  let u := c.applyAt h (leftPart out)
  let v := c.applyAt h (rightPart out)
  change slice ei y (px - (1/2 : ℚ) • (p.applyAt h (p.applyAt h px) - px) -
    p.applyAt h u + v) = _
  simp only [slice_add, slice_sub, slice_smul, px, out, u, v, hp, hg, hc, ht₁, ht₂]

theorem slice_iterate [Fintype I] [DecidableEq I] (ei : I → Fin w) (y : Addr A h)
    (p : Plan A w w) (M : Matrix I I ℚ)
    (hp : ∀ x, slice ei y (p.applyAt h x) = M *ᵥ slice ei y x)
    (b : ℕ) (x : Bank A h w) : slice ei y ((p.iterate b).applyAt h x) = M^b *ᵥ slice ei y x := by
  induction b with
  | zero => simp [iterate, applyAt_route]
  | succ b ih => rw [iterate, applyAt_seq, hp, ih, pow_succ', Matrix.mulVec_mulVec]

open PencilSearch PencilCoordinates RepairCoordinates

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassLabelRepair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The full-rate binary repair on a jointly routed pencil

A single call to the pencil stage operates on every label. At the repair
boundary each label has its own independent pair of syndrome banks, while
the sharing inside the four predictors is preserved.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Plan

open Matrix PencilSearch PencilCoordinates RepairCoordinates PencilDescent PencilDyadicMix CyclotomicCode

variable {A h m N : ℕ} {L : Type*}

/-- Spectral data of one labelled copy, including every independent rational
basis lane of its power-of-two extension. -/
noncomputable def labelSlice (e : L ≃ Fin N) (v : L) (y : Addr A h)
    (x : Bank A h (N*basisWidth m)) : Fin (batchWidth m) × Coord (batchExponent m) → ℚ :=
  frequencyRows (groupRows (groupIndex e _) v x) y

theorem frequency_labelMix {i o a : ℕ} (e : L ≃ Fin N) (M : Matrix (Fin o) (Fin i) (Number a))
    (v : L) (x : Bank A h (N*(i*2^a))) (y : Addr A h) :
    frequencyRows (groupRows (groupIndex e _) v ((labelMix e M).applyAt h x)) y =
      flattenRat M *ᵥ frequencyRows (groupRows (groupIndex e _) v x) y := by
  rw [labelMix, groupRows_localGroups, frequencyRows_rowMix]

theorem groupRows_labelTable {s a : ℕ} (e : L ≃ Fin N) (test : L → Column A → Signature m)
    (T : Signature m → CheckRows a s) (v : L) (x z : Bank A h (N*(s*2^a))) :
    groupRows (doubleIndex (groupIndex e _)) v ((labelTable e test T).applyAt h (Fin.append x z)) =
      (spectralCheckTable (test v) T).applyAt h
        (Fin.append (groupRows (groupIndex e _) v x) (groupRows (groupIndex e _) v z)) := by
  rw [labelTable, groupRows_groupTable, groupRows_append]
  rfl

/-- Finite shared pencil and repair template in ordinary instructions. -/
noncomputable def compiledLabelBatch (hm : 2 ≤ m) (e : L ≃ Fin N) (test : L → Column A → Signature m)
    (p : Plan A (N*basisWidth m) (N*basisWidth m)) : Plan A (N*basisWidth m) (N*basisWidth m) :=
  hermite (p.iterate (clockPeriod m)) (labelMix e (generatedChecks m))
    (labelMix e (generatedChecks m)ᵀ) (labelTable e test (batchTable m hm))

theorem calls_compiledLabelBatch (hm : 2 ≤ m) (e : L ≃ Fin N) (test : L → Column A → Signature m)
    (p : Plan A (N*basisWidth m) (N*basisWidth m)) :
    (compiledLabelBatch hm e test p).calls = 4*clockPeriod m*p.calls+4*N*basisChecks m*A := by
  simp only [compiledLabelBatch, calls_hermite, calls_iterate, calls_labelMix, calls_labelTable,
    basisChecks]
  ring

/-- All data rows receive their label's exact product multiplier in frequency
space after the shared predictor, the independent correction tables and the
last shared predictor. -/
theorem frequency_compiledLabelBatch (hm : 2 ≤ m) (e : L ≃ Fin N) (test : L → Column A → Signature m)
    (p : Plan A (N*basisWidth m) (N*basisWidth m))
    (hp : ∀ v (x : Bank A h (N*basisWidth m)) (y : Addr A h),
      labelSlice e v y (p.applyAt h x) = stageMatrix hm (∑ j, test v (y j)) *ᵥ labelSlice e v y x)
    (v : L) (x : Bank A h (N*basisWidth m)) (y : Addr A h) :
    labelSlice e v y ((compiledLabelBatch hm e test p).applyAt h x) =
      (∏ t, (-1 : ℚ)^((∑ j, test v (y j)) t).val) • labelSlice e v y x := by
  let k := ∑ j, test v (y j)
  let idx := rowIndex m (clockDigits m) (clockPeriod m)
  let B := flattenRat (diagonal (generatedPrediction hm k))
  let H := generatedChecks m
  let t := batchTable m hm k
  let ei (j : Fin (batchWidth m) × Coord (batchExponent m)) :=
    groupIndex e _ (v,finProdFinEquiv j)
  let ej (j : Fin (batchChecks m) × Coord (batchExponent m)) :=
    groupIndex e _ (v,finProdFinEquiv j)
  have hb : ∀ z, slice ei y ((p.iterate (clockPeriod m)).applyAt h z) = B *ᵥ slice ei y z := by
    intro z
    rw [slice_iterate ei y p (stageMatrix hm k) (fun w => hp v w y)]
    exact congrArg (· *ᵥ slice ei y z) (rationalStage_pow idx _ (batchPencil_good m hm) k)
  let T := labelTable e test (batchTable m hm)
  have h₁ (u z : Bank A h (N*basisChecks m)) :
      slice ej y (leftPart (T.applyAt h (Fin.append u z))) =
      flattenRat t.toBlocks₁₁ *ᵥ slice ej y u + flattenRat t.toBlocks₁₂ *ᵥ slice ej y z := by
    change frequencyRows (groupRows (groupIndex e _) v (leftPart _)) y = _
    rw [groupRows_leftPart, groupRows_labelTable]
    exact funext fun j => frequency_spectralCheck_left (test v) (batchTable m hm) _ _ j y
  have h₂ (u z : Bank A h (N*basisChecks m)) :
      slice ej y (rightPart (T.applyAt h (Fin.append u z))) =
      flattenRat t.toBlocks₂₁ *ᵥ slice ej y u + flattenRat t.toBlocks₂₂ *ᵥ slice ej y z := by
    change frequencyRows (groupRows (groupIndex e _) v (rightPart _)) y = _
    rw [groupRows_rightPart, groupRows_labelTable]
    exact funext fun j => frequency_spectralCheck_right (test v) (batchTable m hm) _ _ j y
  apply Eq.trans (slice_hermite ei ej y _ _ _ T B
    (flattenRat H) (flattenRat Hᵀ) (flattenRat t.toBlocks₁₁) (flattenRat t.toBlocks₁₂)
    (flattenRat t.toBlocks₂₁) (flattenRat t.toBlocks₂₂) hb
    (fun z => frequency_labelMix e H v z y) (fun z => frequency_labelMix e Hᵀ v z y) h₁ h₂ x)
  have he := action _ _ _ _ (generated_certificate hm k) (slice ei y x)
  dsimp only at he
  rw [baseTarget_rat] at he
  exact he

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRectSpectrum
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelMix _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.rowMix_calls
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Frequency action of a label-diagonal row pencil

A zero-call reindexing puts each label's internal rows in the numbering
of the Hermite stage. At every frequency the pencil acts independently
on these banks with the indicated query eigenvalues.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect
open Matrix Finset
open scoped BigOperators

variable {A h n : ℕ} {L W J I O : Type} [Fintype L] [Fintype W] [Fintype J] [Fintype I] [Fintype O]

/-- Change from the chosen finite numbering to a supplied row layout. -/
noncomputable def renumber (e : I ≃ Fin n) (p : On A I I) : Plan A n n :=
  (Plan.route ((Fintype.equivFin I) ∘ e.symm)).seq
    (p.seq (Plan.route (e ∘ (Fintype.equivFin I).symm)))

@[simp] theorem calls_renumber (e : I ≃ Fin n) (p : On A I I) :
    (renumber e p).calls = p.calls := by simp [renumber, Plan.calls]

theorem row_action (p : On A I O) (x : Bank A h (Fintype.card I)) (b : O) :
    p.applyAt h x (Fintype.equivFin O b) =
      ∑ a : I, block (I := I) (O := O) p h b a *ᵥ x (Fintype.equivFin I a) := by
  funext y
  simp only [Plan.applyAt, Function.curry_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Function.uncurry, Finset.sum_apply, block]
  exact ((Fintype.equivFin I).sum_comp _).symm

theorem renumber_action (e : I ≃ Fin n) (p : On A I I) (x : Bank A h n) (b : I) :
    (renumber e p).applyAt h x (e b) = ∑ a : I, block (I := I) (O := I) p h b a *ᵥ x (e a) := by
  rw [renumber, Plan.applyAt_seq, Plan.applyAt_route, Plan.applyAt_seq, Plan.applyAt_route]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [row_action (I := I) (O := I)]
  simp

variable [DecidableEq L]

/-- A label-diagonal pencil applied to one independent input stream bank. -/
theorem atFrequency (e : L × W ≃ Fin n) (p : On A (L × W) (L × W))
    (B₀ : W → W → ℚ) (B : J → W → W → ℚ) (H : J → L → Mat A h)
    (s : J → L → Addr A h → ℚ)
    (hp : ∀ (w v : L) (k l : W), block (I := L × W) (O := L × W) p h (w,k) (v,l) =
      if w = v then B₀ k l • (1 : Mat A h) + ∑ j, B j k l • H j w else 0)
    (hs : ∀ j w (v : Addr A h → ℚ) y,
      (Plan.walshMatrix A h *ᵥ (H j w *ᵥ v)) y = s j w y * (Plan.walshMatrix A h *ᵥ v) y)
    (x : Bank A h n) (w : L) (k : W) (y : Addr A h) :
    Plan.frequency ((renumber e p).applyAt h x) (e (w,k)) y =
      ∑ l, (B₀ k l + ∑ j, (s j w y) * B j k l) * Plan.frequency x (e (w,l)) y := by
  classical
  change (Plan.walshMatrix A h *ᵥ ((renumber e p).applyAt h x (e (w,k)))) y = _
  rw [renumber_action, Fintype.sum_prod_type]
  have ite_vec (P : Prop) [Decidable P] (M : Mat A h) (v : Addr A h → ℚ) :
      (if P then M else 0) *ᵥ v = if P then M *ᵥ v else 0 := by split <;> simp
  simp only [hp, ite_vec]
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true, if_true, Matrix.mulVec_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, hs, smul_eq_mul, add_mul, Finset.sum_mul, Plan.frequency]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

end KernelPass.Rect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassStageFrequency
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Labelwise frequency action of the routed binary predictor

The rectangle program numbers its entire row bank at once. The repair
program numbers a label, an extension row, and its basis component in order.
Their exact frequency semantics agree through the fixed row permutation. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Rect

open Matrix Finset PencilSearch PencilDescent CyclotomicCode

variable {A h m N : ℕ} {L : Type} [Fintype L] [DecidableEq L]

/-- A simultaneous labelled pencil, specified by its rational blocks, acts
on every labelled bank in the coordinate convention of the Hermite program. -/
theorem labelSlice_stage (hm : 2 ≤ m) (e : L ≃ Fin N)
    (p : On A (L × StageRow m) (L × StageRow m))
    (B₀ : StageRow m → StageRow m → ℚ) (B : Fin m → StageRow m → StageRow m → ℚ)
    (sig : L → Addr A h → Signature m) (H : Fin m → L → Mat A h)
    (hblock : ∀ (w v : L) (k l : StageRow m),
      block (I := L × StageRow m) (O := L × StageRow m) p h (w,k) (v,l) =
        if w = v then B₀ k l • (1 : Mat A h) + ∑ j, B j k l • H j w else 0)
    (hspectral : ∀ j w (v : Addr A h → ℚ) y,
      (Plan.walshMatrix A h *ᵥ (H j w *ᵥ v)) y =
        (-1 : ℚ)^((sig w y) j).val * (Plan.walshMatrix A h *ᵥ v) y)
    (hcoeff : ∀ (t : Signature m) (k l : StageRow m),
      B₀ k l + ∑ j, ((-1 : ℚ)^(t j).val) * B j k l = Plan.stageMatrix hm t k l)
    (w : L) (x : Bank A h (N*Plan.basisWidth m)) (y : Addr A h) :
    Plan.labelSlice e w y ((renumber (stageIndex e m) p).applyAt h x) =
      Plan.stageMatrix hm (sig w y) *ᵥ Plan.labelSlice e w y x := by
  funext k
  change Plan.frequency ((renumber (stageIndex e m) p).applyAt h x) (stageIndex e m (w,k)) y =
    ∑ l, Plan.stageMatrix hm (sig w y) k l * Plan.frequency x (stageIndex e m (w,l)) y
  rw [atFrequency (stageIndex e m) p B₀ B H (fun j v z => (-1 : ℚ)^((sig v z) j).val)
    hblock hspectral]
  simp only [hcoeff]
  exact sum_congr (Finset.ext (fun _ => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩)) (fun _ _ => rfl)

end KernelPass.Rect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelFrequencyStage
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dyadic coefficients of the physical rectangle pencil

A bank has one independent rational row for each basis coordinate of each clock lane.
The same finite coefficient tables work at every address width and at every label.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Plan

open CyclotomicCode PencilDyadicMix PencilSearch PencilCoordinates PencilDescent
open RepairCoordinates Matrix

open Rect (StageRow)

/-- Literal finite coefficient in the constant term or one queried term of the stage. -/
noncomputable def stageCoefficient {m : ℕ} (hm : 2 ≤ m) (q : Option (Fin m)) (u v : StageRow m) :
    Coefficient :=
  encode (flatten (indexedCoefficient (rowIndex m (clockDigits m) (clockPeriod m))
    (batchPencil m hm) q) u v)

theorem stageCoefficient_value {m : ℕ} (hm : 2 ≤ m) (q : Option (Fin m)) (u v : StageRow m) :
    value (stageCoefficient hm q u v) =
      flattenRat (indexedCoefficient (rowIndex m (clockDigits m) (clockPeriod m))
        (batchPencil m hm) q) u v := by
  exact value_encode _

/-- Evaluating the signed row coefficients at a frequency gives exactly the Hermite stage. -/
theorem stageMatrix_entry {m : ℕ} (hm : 2 ≤ m) (k : Signature m) (u v : StageRow m) :
    stageMatrix hm k u v = value (stageCoefficient hm none u v) +
      ∑ j, (-1 : ℚ) ^ (k j).val * value (stageCoefficient hm (some j) u v) := by
  unfold stageMatrix rationalStage
  change _ + (∑ j : Fin m, (-1 : ℚ) ^ (k j).val • flattenRat (indexedCoefficient _ _ (some j))) u v = _
  rw [Matrix.sum_apply]
  simp only [stageCoefficient_value, Matrix.smul_apply, smul_eq_mul]
  congr 1

end KernelPass.Plan

namespace KernelPass.Rect.Binary

open Matrix Plan KernelPassSaving
open scoped CyclotomicCode

variable {L b m N h : ℕ}

/-- Enumerate the complete physical geometric label bank. -/
noncomputable def labelIndex (L b : ℕ) : Label L b ≃ Fin (labels L b) :=
  (Fintype.equivFin _).trans (finCongr card_label)

/-- The one rectangle pencil, including its actual dyadic clock coefficients
and the fixed order of all label and component rows. -/
noncomputable def generatedStage (S : System L b) (hm : 2 ≤ m+1) (e : Label L b ≃ Fin N) :
    Plan (BinaryQuery.Arity (m+1) (S.D-1)) (N * basisWidth (m+1)) (N * basisWidth (m+1)) :=
  renumber (stageIndex e (m+1)) <| geometricPencil S m
    (stageCoefficient hm none) (fun j => stageCoefficient hm (some j))

theorem generatedStage_calls (S : System L b) (hm : 2 ≤ m+1) (e : Label L b ≃ Fin N) :
    (generatedStage S hm e).calls ≤ stageBound L b (m+1) S.D := by
  refine (calls_renumber (stageIndex e (m+1)) (geometricPencil S m
    (stageCoefficient hm none) (fun j => stageCoefficient hm (some j)))).le.trans ?_
  simpa only [StageRow, Fintype.card_prod, Fintype.card_fin, PencilDescent.Coord,
    stageBound, expandedWidth, labels] using
    calls_geometricPencil S m (stageCoefficient hm none) (fun j => stageCoefficient hm (some j))

end KernelPass.Rect.Binary

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassOuterCorrection
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restoring the normalized Walsh transform after the binary query product -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Plan

open Matrix Finset PencilSearch PencilDescent BinaryQuery

variable {A h n m u N : ℕ} {L : Type*}

theorem applyAt_one_perRow (p : Plan A 1 1) (x : Bank A h n) (b : Fin n) :
    (perRow (fun _ => p)).applyAt h x b = oneRow (p.eval h) *ᵥ x b := by
  rw [applyAt_perRow]
  funext y
  simp [applyAt, oneRow, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

theorem correct_of_row_action (p : Plan A n n)
    (hp : ∀ h (x : Bank A h n) (i : Fin n), p.applyAt h x i = walshMatrix A h *ᵥ x i) :
    Correct p := by
  intro h
  apply eval_eq_of_applyAt
  intro x
  funext i y
  rw [hp]
  simp [target, walshMatrix, columnWalsh, pairWalsh, SynchronizedPadding.tensorMatrix,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]
  rw [Finset.sum_comm]
  simp

/-- Correctness under correction passes follows from their product with the
ordinary kernel of the middle program. -/
theorem correct_wrap (front back : Plan A 1 1) (p : Plan A n n)
    (U : (h : ℕ) → Matrix (Addr A h) (Addr A h) ℚ)
    (hp : ∀ h (x : Bank A h n) (i : Fin n), p.applyAt h x i = U h *ᵥ x i)
    (hu : ∀ h, oneRow (back.eval h) * U h * oneRow (front.eval h) = walshMatrix A h) :
    Correct (wrap front back p) := by
  apply correct_of_row_action
  intro h x i
  rw [wrap, applyAt_seq, applyAt_seq, applyAt_one_perRow, hp, applyAt_one_perRow,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hu]

/-- Conjugating a frequency multiplier by the rational Walsh involution is its
ordinary-coordinate action. -/
noncomputable def fromMultiplier {A h : ℕ} (r : Addr A h → ℚ) : Matrix (Addr A h) (Addr A h) ℚ :=
  walshMatrix A h * diagonal r * walshMatrix A h

theorem mulVec_fromMultiplier {W : ℕ} (r : Addr A h → ℚ) (x z : Bank A h W) (b : Fin W)
    (hz : ∀ y, frequency z b y = r y * frequency x b y) :
    z b = fromMultiplier r *ᵥ x b := by
  have he : walshMatrix A h *ᵥ z b = diagonal r *ᵥ (walshMatrix A h *ᵥ x b) := by
    funext y
    rw [Matrix.mulVec_diagonal]
    exact hz y
  calc
    z b = walshMatrix A h *ᵥ (walshMatrix A h *ᵥ z b) := by
      rw [Matrix.mulVec_mulVec, walshMatrix_mul_self, Matrix.one_mulVec]
    _ = fromMultiplier r *ᵥ x b := by rw [he, fromMultiplier, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- The compiled repair product on an arbitrary physically numbered row. -/
theorem compiledLabelBatch_mulVec (hm : 2 ≤ m) (e : L ≃ Fin N) (test : Column A → Signature m)
    (p : Plan A (N*basisWidth m) (N*basisWidth m))
    (hp : ∀ v (x : Bank A h (N*basisWidth m)) (y : Addr A h),
      labelSlice e v y (p.applyAt h x) = stageMatrix hm (∑ j, test (y j)) *ᵥ labelSlice e v y x)
    (x : Bank A h (N*basisWidth m)) (i : Fin (N*basisWidth m)) :
    (compiledLabelBatch hm e (fun _ => test) p).applyAt h x i =
      fromMultiplier (fun y => ∏ j, (-1 : ℚ)^((∑ c, test (y c)) j).val) *ᵥ x i := by
  apply mulVec_fromMultiplier
  obtain ⟨⟨v,b⟩,rfl⟩ := (groupIndex e _).surjective i
  obtain ⟨j,rfl⟩ := (finProdFinEquiv (m := batchWidth m) (n := 2 ^ batchExponent m)).surjective b
  intro y
  exact congrFun (frequency_compiledLabelBatch hm e (fun _ => test) p hp v x y) j

/-- Lift the ordinary-kernel correction identity separately to all paired
columns, using injectivity of rational-to-complex scalar extension. -/
theorem outer_kernel {m u : ℕ} (hm : m ≡ 1 [MOD 2])
    (front back : Plan (Arity m u) 1 1)
    (hf : Implements front (chirp m u))
    (hb : Implements back (pushAddress (swapHalves m u) * chirp m u))
    (M : Matrix (Addr (Arity m u) h) (Addr (Arity m u) h) ℚ)
    (hM : M.map (algebraMap ℚ ℂ) = lift h (List.ofFn (query (m:=m) (u:=u))).prod) :
    oneRow (back.eval h) * M * oneRow (front.eval h) = walshMatrix (Arity m u) h := by
  have he : (oneRow (back.eval h) * M * oneRow (front.eval h)).map (algebraMap ℚ ℂ) =
      (walshMatrix (Arity m u) h).map (algebraMap ℚ ℂ) := by
    rw [Matrix.map_mul, Matrix.map_mul, hb h, hf h, hM, ← lift_mul, ← lift_mul, ← recover hm, lift_walsh]
  ext y x
  exact (algebraMap ℚ ℂ).injective (congrFun (congrFun he y) x)

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassCorrectedBatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correct normalized binary transforms on the entire batch

The two zero-call endpoint passes are selected once, independently of the
address width. Their ordinary column operators restore the signs and the
exchange in the quadratic Fourier product.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Plan

open BinaryQuery PencilSearch

variable {m u N : ℕ} {L : Type*}

noncomputable def frontPass (m u : ℕ) : Plan (Arity m u) 1 1 :=
  (outer_passes m u).choose

noncomputable def backPass (m u : ℕ) : Plan (Arity m u) 1 1 :=
  (outer_passes m u).choose_spec.choose

noncomputable def correctedLabelBatch (hm : 2 ≤ m) (e : L ≃ Fin N)
    (p : Plan (Arity m u) (N*basisWidth m) (N*basisWidth m)) :
    Plan (Arity m u) (N*basisWidth m) (N*basisWidth m) :=
  wrap (frontPass m u) (backPass m u) (compiledLabelBatch hm e (fun _ => test m u) p)

theorem calls_correctedLabelBatch (hm : 2 ≤ m) (e : L ≃ Fin N)
    (p : Plan (Arity m u) (N*basisWidth m) (N*basisWidth m)) :
    (correctedLabelBatch hm e p).calls = 4*clockPeriod m*p.calls+4*N*basisChecks m*Arity m u := by
  obtain ⟨hf, hb, _, _⟩ := (outer_passes m u).choose_spec.choose_spec
  rw [correctedLabelBatch, frontPass, backPass, calls_wrap _ _ _ hf hb, calls_compiledLabelBatch]

/-- A joint routed stage with its authentic spectral action gives a correct
finite pass template for every paired column width and every independent row. -/
theorem correctedLabelBatch_correct (hm : 2 ≤ m) (hodd : m ≡ 1 [MOD 2]) (e : L ≃ Fin N)
    (p : Plan (Arity m u) (N*basisWidth m) (N*basisWidth m))
    (hp : ∀ h v (x : Bank (Arity m u) h (N*basisWidth m)) (y : Addr (Arity m u) h),
      labelSlice e v y (p.applyAt h x) =
        (stageMatrix hm (∑ j, test m u (y j))).mulVec (labelSlice e v y x)) :
    Correct (correctedLabelBatch hm e p) := by
  obtain ⟨_, _, hf, hb⟩ := (outer_passes m u).choose_spec.choose_spec
  apply correct_wrap
  · exact fun h => compiledLabelBatch_mulVec hm e (test m u) p (hp h)
  · exact fun h => outer_kernel hodd _ _ hf hb _ (product_kernel m u h)

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelBinaryTemplate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed normalized binary Walsh templates with strict call savings

The retained program has literal finite dyadic tables and the same instructions
at every even child width. The rational finite-word checker makes the template
choice executable for rational exponents. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open BinaryQuery KernelPassSaving OAI.LinearAlgebra.FiniteFourier Rect.Binary
open scoped CyclotomicCode

theorem corrected_stage {L b m N : ℕ} (S : System L b)
    (hN : N = labels L b) (hm : 2 ≤ m) (hodd : m ≡ 1 [MOD 2]) (e : Label L b ≃ Fin N)
    (p : Plan (Arity m (S.D-1)) (N*Plan.basisWidth m) (N*Plan.basisWidth m))
    (hp : ∀ h v (x : Bank (Arity m (S.D-1)) h (N*Plan.basisWidth m))
      (y : Addr (Arity m (S.D-1)) h),
      Plan.labelSlice e v y (p.applyAt h x) =
        (Plan.stageMatrix hm (∑ j, BinaryQuery.test m (S.D-1) (y j))).mulVec (Plan.labelSlice e v y x))
    (hc : p.calls ≤ stageBound L b m S.D) :
    ∃ t : Plan (axes m S.D) (labels L b * expandedWidth m) (labels L b * expandedWidth m),
      Correct t ∧ ∃ stage, stage ≤ stageBound L b m S.D ∧ t.calls ≤ callBound L b m S.D stage := by
  subst N
  have hd := S.dimension_pos
  have hA : axes m S.D = Arity m (S.D-1) := by unfold Arity axes; omega
  rw [hA]
  refine ⟨Plan.correctedLabelBatch hm e p, Plan.correctedLabelBatch_correct hm hodd e p hp,
    p.calls,hc,?_⟩
  rw [Plan.calls_correctedLabelBatch, callBound, hA]

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassCutoff
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite width bound for direct evaluation of normalized templates

It suffices to check the rational matrices of the program on inputs up to a
width computed from its syntax and row dimensions. This uses no arithmetic
on weighted-automaton transition matrices in the decision procedure. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open KernelAutomatonEquiv Matrix Finset

theorem Plan.series_dim_le {A i o : ℕ} (p : Plan A i o) (b : Fin o) (a : Fin i) :
    (p.series b a).dim ≤ p.stateBound := by
  induction p with
  | mix c => exact le_rfl
  | xor g => exact le_rfl
  | child d => exact le_rfl
  | scale n test table => exact le_rfl
  | @seq i j o p q ihp ihq =>
    rw [series_seq_dim]
    change _ ≤ j*(p.stateBound*q.stateBound)+1
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _ : Fin j, p.stateBound*q.stateBound := sum_le_sum fun c _ =>
        Nat.mul_le_mul (ihp b c) (ihq c a)
      _ = _ := by simp
  | @parallel i j o u p q ihp ihq =>
    refine Fin.addCases (fun l => ?_) (fun r => ?_) b <;>
      refine Fin.addCases (fun k => ?_) (fun k => ?_) a
    · simp only [series, Fin.addCases_left, stateBound]
      exact (ihp _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    · simp only [series, Fin.addCases_left, Fin.addCases_right, stateBound]
      exact le_max_left _ _
    · simp only [series, Fin.addCases_left, Fin.addCases_right, stateBound]
      exact le_max_left _ _
    · simp only [series, Fin.addCases_right, stateBound]
      exact (ihq _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem targetSeries_dim {A W : ℕ} (b a : Fin W) :
    (targetSeries A b a).dim = 1 := by
  unfold targetSeries
  split <;> rfl

theorem correct_iff_bounded {A W : ℕ} (p : Plan A W W) :
    Correct p ↔ ∀ h ≤ p.stateBound, p.eval h = target A W h := by
  refine ⟨fun h j _ => h j, fun hc => p.certified_iff.mp ?_⟩
  simp only [Plan.certified, decide_eq_true_eq]
  intro b a
  change equalBelow ((p.series b a).dim + (targetSeries A b a).dim)
    (p.series b a).eval (targetSeries A b a).eval = true
  rw [equalBelow_iff, targetSeries_dim]
  intro w hw
  let y : Addr A w.length := fun c => (w.get c).1
  let x : Addr A w.length := fun c => (w.get c).2
  have rebuild : Series.columns y x = w := by simp [Series.columns, y, x]
  have bh := p.series_dim_le b a
  rw [← rebuild, Plan.eval_series, eval_targetSeries, hc w.length (by omega)]

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableWidthCheck
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.instDecidableCheck _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive recursive finite-matrix test for a binary program

The uniform validator checks every entry up to the syntactic width cutoff.
Both the ideal target and the candidate use the same row-major and base-four
address order. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax

open KernelComputableAddress KernelComputableMatrix

theorem allWidths_iff {A W : ℕ} (p : Plan A W W) (t : ℕ → Table)
    (ht : ∀ h, Represents (W*volume A h) (bankIndex (pack A h)) (bankIndex (pack A h)) (t h) (p.eval h)) :
    allWidths A W p.stateBound t ↔ Correct p := by
  rw [correct_iff_bounded]
  exact ⟨fun h i hi => (matrixMatches_iff (ht i)).mp (h i (by omega)),
    fun h i hi => (matrixMatches_iff (ht i)).mpr (h i (by omega))⟩

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelComputableTemplateSearch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableMatrix.block_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Certified search for the finite normalized template in a uniform program

Natural numbers enumerate an arity and a finite list of raw instructions.
The finite shape, call-count and bounded width checks are primitive recursive;
an unbounded search therefore gives a computable function of the exponent.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax
open KernelComputableMatrix

theorem check_packed {num den A : ℕ} (hd : 0 < den) (p : Packed A) (u : ℕ → Table)
    (hu : ∀ h, p.Represents h (u h)) :
    check num den A p.shape u ↔ (packedCandidate p).Good num den := by
  obtain ⟨i,o,p⟩ := p
  by_cases eq : o = i
  · subst o
    rw [packedCandidate_square p]
    simp only [check, Packed.shape, Candidate.Good, true_and]
    rw [allWidths_iff p u hu]
    constructor
    · rintro ⟨ha,hw,hc,he⟩
      exact ⟨ha,hw,he,(Candidate.calls_lt_iff hd (by omega)).mp hc⟩
    · rintro ⟨ha,hw,he,hc⟩
      exact ⟨ha,hw,(Candidate.calls_lt_iff hd (by omega)).mpr hc,he⟩
  · simp [check, Packed.shape, packedCandidate,eq,Candidate.Good]

theorem primrec_readRaw : Primrec readRaw :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelSelectorDecode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelScaleStream.split_paired_left _root_.OAI.Computability.NearSquareRoot.KernelScaleStream.split_paired_right
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decoding a flat binary address into the columns of a Fourier template

For `n + 1` slots of width `f`, the address consists of `n + 1` consecutive
runs of `f` bits in slot order. Both round trips preserve every bit, including
leading zeroes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelSelectorAlign

theorem decode_spec : ∀ (n f : ℕ) (bits : List Bool),
    bits.length = (n+1)*f →
    (decode n f bits).length = f ∧ flatBits n (decode n f bits) = bits
  | 0, f, bits, h => by
    have len : bits.length = f := by simpa using h
    simp [decode, ← len, flatBits, bitStreams]
  | n+1, f, bits, h => by
    have total : bits.length = (n+1)*f + f := by simpa only [Nat.succ_mul] using h
    have headLen : (bits.take f).length = f := by simp [List.length_take]; omega
    have tailLen : (bits.drop f).length = (n+1)*f := by rw [List.length_drop]; omega
    obtain ⟨len, eqn⟩ := decode_spec n f (bits.drop f) tailLen
    have same : (bits.take f).length = (decode n f (bits.drop f)).length := headLen.trans len.symm
    constructor
    · simp [decode, headLen, len]
    · let cols := (bits.take f).zip (decode n f (bits.drop f))
      change cols.map Prod.fst ++ flatBits n (cols.map Prod.snd) = bits
      dsimp only [cols]
      rw [List.map_fst_zip same.le, List.map_snd_zip same.ge, eqn, List.take_append_drop]

theorem decode_length (n f : ℕ) (bits : List Bool) (h : bits.length = (n+1)*f) :
    (decode n f bits).length = f :=
  (decode_spec n f bits h).1

theorem flatBits_decode (n f : ℕ) (bits : List Bool) (h : bits.length = (n+1)*f) :
    flatBits n (decode n f bits) = bits :=
  (decode_spec n f bits h).2

end KernelSelectorAlign

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tape execution of the address-dependent coefficient lookup in a scale pass

A normalized template reads two adjacent bits of each slot per mathematical
column. The scanner remembers the first bit of each pair while traversing
the aligned slots. It then adds the column test to a finite vector over ℤ/2.
All physical address words and the coefficient stream are generated in tape
order from their common width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleStream
open IntegerMultiplication IntegerMultiplication.Code
open KernelSelectorAlign (Column slots flatBits get ofFn)

theorem paired_split (a : ℕ) (c : KernelPass.Column (a+1)) :
    paired (split a c 0) (split a c 1) = c := by
  funext i j
  fin_cases j <;> simp [paired, split, bit_value]

end KernelScaleStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleIndex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.empty_len _root_.OAI.Computability.IntegerMultiplication.Packed.empty_rev _root_.OAI.Computability.IntegerMultiplication.Packed.empty_val _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical address order of a normalized scale pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleStream
open IntegerMultiplication Code

theorem rank_digits (xs : List Bool) :
    Adic.code (xs.map digit).reverse = bitValue xs := by
  rw [← List.map_reverse, code_bits, endianness]

/-- The position of an encoded rectangular address in the generated table
is exactly the natural number represented by its MSF bit string. -/
theorem addressColumns_get (a : ℕ) (cs : List (KernelSelectorAlign.Column a)) :
    (KernelSelector.addressColumns a cs.length)[bitValue (KernelSelectorAlign.flatBits a cs)]? =
      some cs := by
  let b := KernelSelectorAlign.flatBits a cs
  let w := b.map digit
  have len : w.length = (tally ((a+1)*cs.length)).length := by simp [w,b]
  have atKey := word_at w (tally ((a+1)*cs.length)) len
  rw [rank_digits] at atKey
  change (KernelSelector.addressColumns a cs.length)[bitValue b]? = _
  rw [KernelSelector.addressColumns, List.getElem?_map, atKey]
  simp only [Option.map_some]
  have joinBits : w.map KernelSelector.digitBit = b := by
    simp only [w, List.map_map]
    have iden : KernelSelector.digitBit ∘ digit = id := by funext t; cases t <;> rfl
    simp [iden]
  simp only [joinBits, b, KernelSelectorAlign.decode_flatBits]

end KernelScaleStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-coefficient mixing on encoded complex records

Each coefficient row has a fixed common binary denominator. Multiply the decoded signed
magnitudes by fixed integers, add with arbitrary-length signed accumulators, truncate once
by a binary shift, and then re-encode the width requested on the ruler. Cost is linear
in the combined lengths of the records, for the whole fixed coefficient matrix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPassMix

open IntegerMultiplication IntegerMultiplication.Code KernelPass

noncomputable def rounded {i w : ℕ} (r : Fin i → Coefficient) (v : Fin i → Dusk.Grain w) : Dusk.Grain w :=
  Grid.wrapMap w (Grid.divA (denom r) (accum r (Grid.aspect ∘ v)))

end KernelPassMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleRecord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One selected dyadic multiplication on a marked complex record -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleRecord
open IntegerMultiplication Code KernelPass KernelPassMix

noncomputable def rounded {w : ℕ} (c : Coefficient) (x : Dusk.Grain w) : Dusk.Grain w :=
  KernelPassMix.rounded (row c) (fun _ => x)

/-- Headroom after exact multiplication and truncating shift, before packing. -/
noncomputable def fits {w : ℕ} (c : Coefficient) (x : Dusk.Grain w) : Prop :=
  Grid.focus w (Grid.divA (denom (row c)) (accum (row c) (fun _ => Grid.aspect x)))

end KernelScaleRecord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleLayout
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.ofFn_wordEquiv _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Natural ordinal layout of a physical scale bank

Every row extends its active address by independent prefix and suffix
spectators. Its natural ordinal numbers the entire flat array, while the
bits of the active ordinal supply the paired columns of the transform.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleLayout

open IntegerMultiplication KernelScaleStream
open KernelSelectorAlign (Column decode decode_length flatBits_decode)
open KernelScaleSpectator (expand)

/-- Recover the paired kernel columns in their physical high-to-low order. -/
noncomputable def joinColumns {a : ℕ} : (h : ℕ) → List (Column a) → KernelPass.Addr (a+1) h
  | 0, _ => Fin.elim0
  | n+1, u::v::xs => Fin.cons (paired u v) (joinColumns n xs)
  | _+1, _ => fun _ _ _ => 0

theorem singleColumns_join {a h : ℕ} (cs : List (Column a)) (hl : cs.length = 2*h) :
    singleColumns (List.ofFn (joinColumns h cs)) = cs := by
  induction h generalizing cs with
  | zero =>
    have e : cs = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst cs
    simp [singleColumns]
  | succ h ih =>
    rcases cs with _ | ⟨u, s⟩
    · simp at hl
    rcases s with _ | ⟨v, xs⟩
    · simp at hl
      omega
    have len : xs.length = 2*h := by simp only [List.length_cons] at hl; omega
    rw [joinColumns, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, singleColumns, List.flatMap_cons, List.cons_append,
      List.nil_append, split_paired_left, split_paired_right]
    exact congrArg (fun s => u::v::s) (ih xs len)

@[simp] theorem joinColumns_single {a h : ℕ} (x : KernelPass.Addr (a+1) h) :
    joinColumns h (singleColumns (List.ofFn x)) = x := by
  induction h with
  | zero => funext i; exact Fin.elim0 i
  | succ h ih =>
    rw [List.ofFn_succ]
    change Fin.cons (n := h) (α := fun _ => KernelPass.Column (a+1)) (paired (split a (x 0) 0) (split a (x 0) 1))
      (joinColumns h (singleColumns (List.ofFn (Fin.tail x)))) = _
    rw [paired_split, ih, Fin.cons_self_tail]

theorem single_length {a h : ℕ} (x : KernelPass.Addr (a+1) h) :
    (singleColumns (List.ofFn x)).length = 2*h := by
  simp [singleColumns, List.length_flatMap, Function.comp_def, Nat.mul_comm]

/-- Decode the fixed-width MSF binary number of the active address. -/
noncomputable def address (a h n : ℕ) : KernelPass.Addr (a+1) h :=
  joinColumns h (decode a (2*h) (Bits.phrase ((a+1)*(2*h)) n).reverse)

/-- The table position of every active ordinal has its physically decoded columns. -/
theorem address_get (a h n : ℕ) (hn : n < 2^((a+1)*(2*h))) :
    (KernelSelector.addressColumns a (2*h))[n]? =
      some (singleColumns (List.ofFn (address a h n))) := by
  let bits := (Bits.phrase ((a+1)*(2*h)) n).reverse
  have len : bits.length = (a+1)*(2*h) := by simp [bits, Bits.phrase_length]
  have cslen := decode_length a (2*h) bits len
  have e := addressColumns_get a (decode a (2*h) bits)
  rw [cslen, flatBits_decode _ _ _ len, endianness, List.reverse_reverse, Bits.value_phrase hn] at e
  change _ = some (singleColumns (List.ofFn (joinColumns h (decode a (2*h) bits))))
  rw [singleColumns_join _ cslen]
  exact e

/-- The inverse of active ordinal decoding, retaining the leading zeroes in each slot. -/
noncomputable def rank {a h : ℕ} (x : KernelPass.Addr (a+1) h) : Fin (2^((a+1)*(2*h))) :=
  let bits := KernelSelectorAlign.flatBits a (singleColumns (List.ofFn x))
  ⟨bitValue bits, by
    rw [endianness]
    simpa [bits, single_length] using Bits.value_lt bits.reverse⟩

@[simp] theorem address_rank {a h : ℕ} (x : KernelPass.Addr (a+1) h) :
    address a h (rank x) = x := by
  have atRank := addressColumns_get a (singleColumns (List.ofFn x))
  rw [single_length] at atRank
  have decoded := address_get a h (rank x) (rank x).isLt
  have eq := congrArg (joinColumns h) (Option.some.inj (decoded.symm.trans atRank))
  simpa only [joinColumns_single] using eq

@[simp] theorem rank_address {a h : ℕ} (n : Fin (2^((a+1)*(2*h)))) :
    rank (address a h n) = n := by
  let bits := (Bits.phrase ((a+1)*(2*h)) n.val).reverse
  have len : bits.length = (a+1)*(2*h) := by simp [bits, Bits.phrase_length]
  apply Fin.ext
  change bitValue (KernelSelectorAlign.flatBits a (singleColumns
    (List.ofFn (joinColumns h (decode a (2*h) bits))))) = n.val
  rw [singleColumns_join _ (decode_length _ _ _ len), flatBits_decode _ _ _ len,
    endianness, List.reverse_reverse, Bits.value_phrase n.isLt]

/-- Given the suffix size, extract the active part of a full array index. -/
noncomputable def coord (a h b n : ℕ) : KernelPass.Addr (a+1) h :=
  address a h ((n / b) % 2^((a+1)*(2*h)))

/-- Mapping the natural array ordinals to paired columns produces exactly
the order emitted by the physical selector and both spectator replications. -/
theorem ordinal_order (a h p b : ℕ) (hb : 0 < b) :
    (List.range (p*(2^((a+1)*(2*h))*b))).map
      (fun n => singleColumns (List.ofFn (coord a h b n))) =
      expand p b (KernelSelector.addressColumns a (2*h)) := by
  let m := 2^((a+1)*(2*h))
  have hm : 0 < m := by dsimp [m] <;> positivity
  have size : (KernelSelector.addressColumns a (2*h)).length = m := by
    simp [KernelSelector.addressColumns, m]
  apply List.ext_getElem?
  intro n
  by_cases hn : n < p*(m*b)
  · rw [List.getElem?_map, List.getElem?_range hn, Option.map_some]
    have hp : n/b/m < p := (Nat.div_lt_iff_lt_mul hm).mpr <|
      (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [Nat.mul_assoc])
    have he := KernelScaleSpectator.expand_get hp
      (address_get a h (n/b%m) (Nat.mod_lt _ hm)) (Nat.mod_lt n hb)
    rw [size, index_decomposition] at he
    exact he.symm
  · rw [List.getElem?_eq_none (by simpa [m] using Nat.le_of_not_gt hn),
      List.getElem?_eq_none (by simpa [size] using Nat.le_of_not_gt hn)]

/-- A canonical bank layout from the three shape parameters. The independent
records receive consecutive natural labels even when their active tags agree. -/
noncomputable def ordinal (a : ℕ) {I : Type} (h p b : I → ℕ)
    (hp : ∀ i, 0 < p i) (hb : ∀ i, 0 < b i) : KernelScaleBank.Layout a I ℕ where
  h := h
  prefixCount := p
  suffixCount := b
  prefix_pos := hp
  suffix_pos := hb
  rows i := List.range (p i*(2^((a+1)*(2*h i))*b i))
  coord i := coord a (h i) (b i)
  address_order i := ordinal_order a (h i) (p i) (b i) (hb i)

end KernelScaleLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A direct two-bit normalized Walsh pass on consecutive records

Each four-record group is one two-bit fiber. The columns and rows are in
ascending binary order, with the low bit first. The four signed accumulators
are shifted once, and every output returns to its slot in the flat stream.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshBase

open IntegerMultiplication Code KernelPass KernelPassMix

/-- One result at the target record width. -/
noncomputable def transform {w : ℕ} (x : Fin 4 → Dusk.Grain w) (b : Fin 4) := rounded (coeff b) x

noncomputable def FitsGroup {w : ℕ} (x : Fin 4 → Dusk.Grain w) : Prop :=
  ∀ b, ‖Grid.toC (accum (coeff b) (Grid.aspect ∘ x)) / (2 : ℂ)^denom (coeff b)‖ < (2 : ℝ)^w

end PhysicalWalshBase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGrid
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounded grid primitives on a shared row-bank header

The packet carries the address-count and record-width rulers for mixing and the
three shape rulers for producing the scale table. A fixed rearrangement places
the required header at the head of the work stack and restores the full header
with the result. Every primitive works on arbitrary admissible intermediate rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshGrid

open IntegerMultiplication Code Space PhysicalWalsh KernelPass

variable {a q i o : ℕ} {U X F : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

noncomputable def mix (c : Fin o → Fin i → Coefficient) (u : U) (x : Rows (layout L w) u i) : Rows (layout L w) u o :=
  fun b z => KernelPassMix.rounded (c b) (fun j => x j z)

noncomputable def mixFits (c : Fin o → Fin i → Coefficient) (u : U) (x : Rows (layout L w) u i) : Prop :=
  ∀ z ∈ L.rows u, ∀ b, Grid.focus (w u) (Grid.divA (KernelPassMix.denom (c b))
    (KernelPassMix.accum (c b) (Grid.aspect ∘ (fun j => x j z))))

noncomputable def scale (test : Column (a+1) → Fin q → ZMod 2) (table : (Fin q → ZMod 2) → Coefficient)
    (u : U) (x : (layout L w).Row u) : (layout L w).Row u := fun z =>
  KernelScaleRecord.rounded (table (KernelScaleBank.signature L test u z)) (x z)

noncomputable def scaleFits (test : Column (a+1) → Fin q → ZMod 2) (table : (Fin q → ZMod 2) → Coefficient)
    (u : U) (x : (layout L w).Row u) : Prop :=
  ∀ z ∈ L.rows u, KernelScaleRecord.fits (table (KernelScaleBank.signature L test u z)) (x z)

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGridLeaves
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four normalized-plan leaves on encoded fixed-point rows

Mix and scale run the concrete guarded arithmetic commands. The two address
operations are supplied by the routing and recursive entry points. Each guard
is checked on the rows reaching that point in the program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshGrid

open IntegerMultiplication Code KernelPass PhysicalWalsh

variable {a : ℕ} {U X F : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

variable (xor : Fin (a+1) × Fin (a+1) → ∀ u, Row L w u → Row L w u)
  (child : Fin (a+1) → ∀ u, Row L w u → Row L w u)

noncomputable def ops : Ops (a+1) (layout L w) where
  mix := mix L w
  xor := xor
  scale := fun _ test table => scale L w test table
  child := child

variable (xorReady : Fin (a+1) × Fin (a+1) → ∀ u, Row L w u → Prop)
  (childReady : Fin (a+1) → ∀ u, Row L w u → Prop)

noncomputable def guards : Guards (a+1) (layout L w)
  | _, _, .mix c, u, x => mixFits L w c u x
  | _, _, .scale _ test table, u, x => scaleFits L w test table u (x 0)
  | _, _, .xor g, u, x => xorReady g u (x 0)
  | _, _, .child axis, u, x => childReady axis u (x 0)
  | _, _, _, _, _ => True

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The rounded selected-piece transform on an ordered flat stream

A node has one contiguous active bit field, surrounded by arbitrary prefix
and suffix spectators. Only the quotient and remainder of the prefix by the
batch width are used when splitting and merging. Moving to a child merely
reclassifies the other slots as spectators of its active field.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code KernelPass PhysicalWalsh PhysicalWalshGrid

/-- Label the physical records in one lane by ascending natural ordinals. -/
noncomputable def coords (a W : ℕ) : KernelScaleBank.Layout a Shape ℕ :=
  KernelScaleLayout.ordinal a (fun s => (a+1)^(s.level-1)) (groups W) Shape.suff
    (fun _ => Nat.zero_lt_one.trans_le (Nat.le_max_left ..)) Shape.suff_pos

/-- Physical input ordinal supplying the permutation's output at `n`. The
active address uses precisely the paired-column order of the scale table. -/
noncomputable def xorIndex (a : ℕ) (g : Fin (a+1) × Fin (a+1)) (s : Shape) (n : ℕ) : ℕ :=
  let h := (a+1)^(s.level-1)
  let m := 2^((a+1)*(2*h))
  let x := KernelScaleLayout.coord a h s.suff n
  (n/s.suff/m*m + (KernelScaleLayout.rank (xorColumn g ∘ x)).val)*s.suff + n%s.suff

noncomputable def xor (a : ℕ) (g : Fin (a+1) × Fin (a+1)) (s : Shape) (x : Data s) : Data s := x ∘ xorIndex a g s

/-- Four-point base transform at the actual suffix stride, including all spectators. -/
noncomputable def base (s : Shape) (x : Data s) (n : ℕ) : Dusk.Grain s.w :=
  PhysicalWalshBase.transform (fun b => x ((n/s.suff/4*4 + b.val)*s.suff + n%s.suff))
    ⟨n/s.suff%4, Nat.mod_lt _ (by decide)⟩

/-- The level counter decreases at every template child. The result is a
function of the original single input row in its original address order. -/
noncomputable def runWith {a W : ℕ} (hW : 0 < W) (p : Plan (a+1) W W) : ℕ → (s : Shape) → Data s → Data s
  | 0, s, x => base s x
  | j+1, s, x =>
    let f := ops (coords a W) Shape.w (xor a) (fun axis u => runWith hW p j (descend (a+1) W axis u))
    unlane (a+1) hW s (f.applyPlan p s (lane (a+1) W s x))

noncomputable def run {a W : ℕ} (hW : 0 < W) (p : Plan (a+1) W W) (s : Shape) : Data s → Data s :=
  runWith hW p s.level s

noncomputable def nodeOps {a W : ℕ} (hW : 0 < W) (p : Plan (a+1) W W) :=
  ops (coords a W) Shape.w (xor a) (fun axis s => run hW p (descend (a+1) W axis s))

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeGuard
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Range guards at the actual recursive Walsh inputs

For a terminal piece, each quadruple in each pair of spectator positions has
to fit the four accumulators. At a recursive node the mix and scale guards
apply only at instructions actually reached by the template; the child guard
recurses on the particular lane resulting from all preceding instructions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code KernelPass PhysicalWalsh PhysicalWalshGrid

variable {a W : ℕ} (hW : 0 < W) (p : Plan (a+1) W W)

noncomputable def baseGuard (s : Shape) (x : Data s) : Prop :=
  ∀ g : Fin s.pref, ∀ b : Fin s.suff, PhysicalWalshBase.FitsGroup
    (fun j => x ((g.val*4 + j.val)*s.suff + b.val))

noncomputable def goodWith : ℕ → (s : Shape) → Data s → Prop
  | 0, s, x => baseGuard s x
  | j+1, s, x =>
    Ready (nodeOps hW p) (guards (coords a W) Shape.w (fun _ _ _ => True)
      (fun axis v => goodWith j (descend (a+1) W axis v))) p s (lane (a+1) W s x)

/-- The numeric feasibility condition for all arrays generated on one run. -/
noncomputable def Good (s : Shape) (x : Data s) : Prop := goodWith hW p s.level s x

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeSpec
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A concrete recursive invocation on a flat stream of grid records

The semantic index carries divisibility and accumulator range proofs. The
machine sees only the compact descriptor and the list of marked complex grid
records. Its output is the recursively evaluated transform in the same order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code Space KernelPass PhysicalWalsh

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

/-- Encoded node packet received and returned by the linked recursive program. -/
noncomputable def buffer (A : ℕ) (s : Shape) (x : Data s) := send (Header.wire A s, flat A s x)

/-- A well-framed, numerically representable single-row input to one piece. -/
structure Invocation where
  shape : Shape
  row : Data shape
  batches : W^shape.level ∣ shape.pref
  representable : Good hw p shape row

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshContext
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the recursion descriptor across the fixed-grid plan

The header on the tape consists of the arithmetic shape rulers and the current
node's descriptor. An arithmetic instruction consumes the same rulers as before
and restores the descriptor. Address instructions receive the entire header so
that a child entry point can construct its new shape from physical data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshContext

open IntegerMultiplication Code KernelPass Space PhysicalWalsh
open PhysicalWalshGrid (Header Row mix scale)

variable {a i o : ℕ} {U F X D : Type} (L : KernelScaleBank.Layout a U F) (w : U → ℕ) (desc : U → D)

variable (xor : Fin (a+1) × Fin (a+1) → ∀ u, Row L w u → Row L w u)
  (child : Fin (a+1) → ∀ u, Row L w u → Row L w u)
  (xorReady : Fin (a+1) × Fin (a+1) → ∀ u, Row L w u → Prop)
  (childReady : Fin (a+1) → ∀ u, Row L w u → Prop)

noncomputable def routeOps : Ops (a+1) (routeLayout L w desc) where
  mix := mix L w
  xor := xor
  scale := fun _ test table => scale L w test table
  child := child

noncomputable def routeGuards : Guards (a+1) (routeLayout L w desc) := PhysicalWalshGrid.guards L w xorReady childReady

end PhysicalWalshContext

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeMachine
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A compiled recursive Walsh piece on the actual ordered records

The only external array operation is an ordinal same-column XOR permutation.
The template's dyadic arithmetic, scan order, batch split and merge, terminal
four-point transform, compact child geometry, and recursive calls are realized
by fixed stack commands. The child-time coefficient is exactly `p.calls`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code Space KernelPass PhysicalWalsh PhysicalWalshContext

/-- One address bank on which a nonterminal template can execute an XOR. -/
structure XorInput (W : ℕ) where
  shape : Shape
  positive : 0 < shape.level
  batches : W^shape.level ∣ shape.pref
  row : Data shape

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Time and visited cells for a recursive selected-bit Walsh piece

A raw compact descriptor and flat, marked record array enter the fixed piece
program. It computes the initial dispatch tag, executes the recursive kernel,
and returns the same compact descriptor with the transformed record array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code Space PhysicalWalsh KernelPass

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

noncomputable abbrev Admitted := {v : Invocation hw p // withinWidth (a+1) v.shape}

noncomputable def rawInput (v : Admitted hw p) : Tree := buffer (a+1) v.val.shape v.val.row

noncomputable def rawOutput (v : Admitted hw p) : Tree := buffer (a+1) v.val.shape (run hw p v.val.shape v.val.row)

/-- Closed time bound for one occupied even piece at any depth. -/
noncomputable def pieceTimeBound (A calls : ℕ) (ρ B : ℝ) (L P : ℕ → ℝ) (s : Shape) : ℕ :=
  ⌊B*L s.w*bitVolume A s*((2:ℝ)*(A:ℝ)^s.level)^ρ + P s.w*(calls+1:ℝ)^s.level⌋₊

/-- Closed peak bound, including all parent frames on the active path. -/
noncomputable def pieceSpaceBound (A : ℕ) (c : ℝ) (P : ℕ → ℝ) (s : Shape) : ℕ :=
  ⌊2*c*bitVolume A s+(s.level+1:ℝ)*P s.w⌋₊

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceExecution
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounded even-piece execution on the padded record stream

The semantic trajectory calls the recursive rounded program at every active
piece of the generated schedule. A representation guard is required at these
actual calls. The geometry supplies every fanout divisibility witness and
keeps the padded record count fixed across the whole sequence.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode KernelPass

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

/-- Transported width occurs only in the semantic family of grid records. -/
noncomputable def castRow {w u : ℕ} (h : w=u) (x : ℕ → Dusk.Grain w) : ℕ → Dusk.Grain u := h ▸ x

/-- Record trajectory in physical address order after `n` complete even pieces. -/
noncomputable def trajectory {w : ℕ} (l : List Shape) (x : ℕ → Dusk.Grain w) : ℕ → ℕ → Dusk.Grain w
  | 0 => x
  | n+1 =>
    let before := trajectory l x n
    if hj : n < l.length then
      let u := l[n]
      if eq : u.w = w then castRow eq (run hw p u (castRow eq.symm before)) else before
    else before

structure Root where
  k : ℕ
  s : ℕ
  w : ℕ
  row : ℕ → Dusk.Grain w

namespace Root

noncomputable abbrev pieces (b : Root) := schedule (a+1) W hw b.k b.s b.w

noncomputable abbrev stage (b : Root) (n : ℕ) := trajectory hw p (b.pieces (a:=a) hw) b.row n

noncomputable def reached (ha : 1<a+1) (b : Root) (j : Fin (b.pieces (a:=a) hw).length) :
    Data ((b.pieces hw).get j) := castRow (get_geometry hw ha b.k b.s b.w j).1.symm (b.stage hw p j)

/-- Numeric condition on the actual rounded input to each scheduled piece. -/
noncomputable def Feasible (ha : 1<a+1) (b : Root) := ∀ j : Fin (b.pieces (a:=a) hw).length,
  Good hw p ((b.pieces hw).get j) (b.reached hw p ha j)

end Root

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGrouped
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # End-to-end ordered selected-Walsh traversal

A compact `(k,s)` control word and the original records enter the program.
It emits the grid width, pads spectator rows, executes the even pieces, removes
padding, and conditionally computes the normalized final one-bit butterfly.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space FixedPoint KernelPass

/-- The root record stream used by the uniform recursive interpreter, with
canonical zeroes throughout the extra rows. -/
noncomputable def root (k s : ℕ) (x : ℕ → Record k) : Root := ⟨k,s,componentBits k,zeroAfter (2^k) x⟩

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveFactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable numerical error budget from the raw template

Each opcode receives an integer bound from its declared bank sizes and its
literal signed numerators. The product of these bounds controls the decoded
template, including malformed syntax and the parser's default zero bank.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open KernelPass KernelPass.ComputableSyntax KernelComputableDyadic PhysicalWalsh PhysicalWalshGrid

noncomputable def mass (l : List Code) : ℕ :=
  l.foldr (fun c b => c.1.1 + c.1.2 + b) 0

noncomputable def budget (op : Op) : ℕ := 32 + arg op 0 + (arg op 1 + 1)*(arg op 0 + 1)*(mass op.2.2 + 1)

noncomputable def wordWeight (w : List Op) := w.foldr (fun op s => budget op * s) 1

/-- Bound computed solely from the emitted raw arity and prefix instructions. -/
noncomputable def rawFactor (r : Raw) : ℕ := (5 * wordWeight r.2 + 2)^2

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveTemplate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Working precision for the actual templates selected by uniform search

The address width threshold is evaluated on the raw opcode list, including
its literal signed coefficients. It thereby supplies one computable function
of the scheduler index for the entire family of selected templates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax

open PhysicalWalshNode PhysicalWalsh.Pieces

noncomputable def rawPrecisionCutoff (r : Raw) : ℕ := precisionCutoff (rawFactor r)

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateBoxCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective space for every pair of Fourier permutation reserve degrees -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open DigitPacking Controlled SynchronizedPermutationBudget

theorem boxPasses_of_cutoff {k lo hi : ℕ} (h : boxCutoff lo hi ≤ k)
    (valid : BoxShape.Valid k (BoxScale.width k) (CoprimeBox.box k)) : BoxPasses k lo hi :=
  ⟨valid,(boxRoom_of_cutoff h).1,(boxRoom_of_cutoff h).2⟩

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerTickets
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Chronological physical stage headers for the synchronized transform

The direction and matrix-list index address the finite schedule. Its rows act
on a column vector in reverse order. Each header also carries the kind of the
selected row, so the dispatcher can enter the appropriate physical subroutine.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayerTickets

open IntegerMultiplication Code ShortFourier.BatchWord
open SynchronizedLayers.ScheduleProgram

theorem header_at (p : Key) (j : Fin (directedPlan p).length) :
    header (p,tally j.val) = ((directedPlan p)[j.val].2.1,p.2,p.1,tally j.val) := by
  simp only [header, Iter.search _ _ _ j.isLt]

end FixedLayerTickets

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical execution of the full chronological transform

The same finite layer command consumes each short ticket on the forest tape.
Only one record bank and the unprocessed part of the ticket list remain live.
The length ruler is present at every boundary.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code Space FixedCandidate ProductRecovery DigitPacking
open FixedPoint FixedLayerTickets ShortFourier.BatchWord

noncomputable section

variable {n : ℕ} (h : Directory n)

/-- Energy range for an individual physical layer. -/
noncomputable def working (v : Array n) : Prop :=
  letI := BoxFin.modulus_neZero h
  ‖recordArray (v ∘ index h)‖ ≤ (2:ℝ)^(13*addressBits n)

variable {I : Type} (n : I → ℕ) (hv : ∀ i, Directory (n i)) (dir : I → Bool)

noncomputable abbrev Admitted := {e : (i : I) × Array (n i) // Admissible (hv e.1) e.2}

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One prepared forest of bounded physical CRT switch calls -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code Space FixedPoint DigitPacking

variable {I : Type} (n : I → ℕ) (hs : ∀ i, Directory (n i)) (inv : Bool)

/-- A stage is among the genuinely generated depth/phase entries. All input records are allowed. -/
noncomputable abbrev Input := (i : I) × {s // s ∈ order (n i) inv} × Array (n i)

end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeRouteIO
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A packed column gate on a compact descriptor and one flat array

The permutation sees a single ordered list of complete records. The Walsh
caller retains its own header and restores the singleton bank on return.
When both column indices coincide the caller simply returns its input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode
open IntegerMultiplication Code Space PhysicalWalsh

/-- One bank lane in increasing physical order. Its leading and trailing
spectator ranges may have any positive size. -/
noncomputable def laneFlat (A W : ℕ) (s : Shape) (x : Data s) :=
  (List.range (groups W s * inner A s)).map (Dusk.mark ∘ x)

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTBudgetNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Admission of concrete CRT target batches to the native sparse mask -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTBudget

open IntegerMultiplication Controlled CRTTable CRTTable.Native
open SynchronizedPermutationBudget (rowFactor)

/-- Concrete layout and clock inputs shared by the reflected directory
generator and the bounded native sparse-mask command. -/
structure NativeAdmission {box : List (ℕ × ℕ)} {b n : ℕ}
    (sel : Fin b → Fin (targetOrder box.length n).length) (k j low D Q : ℕ) (ρ : ℝ) : Prop where
  guard_pos : 0 < Controlled.guardWidth k
  capacity_pos : 0 < blocksPerBatch k 4 (stride k)
  low_pos : 0 < low
  payload : payloadBits D Q ≤ low
  target_fits : b*Controlled.guardWidth k + low ≤ k
  prepare_fits : low + 2*((b+1)*Controlled.guardWidth k) + (controlSlots (axisWidth box) sel j).length ≤ k
  prefix_room : (controlSlots (axisWidth box) sel j).length + payloadBits 2 k ≤ nativePrefix k b low
  total : PermutationLayout.maskWidth (nativePrefix k b low) b (Controlled.guardWidth k) low = k
  sparse : (3*Packed.cap b (Controlled.guardWidth k - 1) 0+1)*(32*b) ≤
    2^(Packed.width (Controlled.guardWidth k-1) 0)
  rate : 2*(((b+1)*Controlled.guardWidth k:ℕ)+1:ℝ)^ρ ≤ rowFactor k ρ
  rows : rowFactor k ρ ≤ 2^(nativePrefix k b low)

theorem native_admission {k b n j low D Q : ℕ} {box : List (ℕ × ℕ)} {ρ : ℝ}
    (hk : 1 ≤ k) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hb : BoxShape.Valid k (BoxScale.width k) box)
    (sel : Fin b → Fin (targetOrder box.length n).length)
    (half : 2*BoxScale.width k ≤ k) (room : 8*4*stride k ≤ k)
    (card : b ≤ blocksPerBatch k 4 (stride k))
    (res : 32*(low + payloadBits 2 k) ≤ 3*k) (posLow : 0 < low) (pay : payloadBits D Q ≤ low) :
    NativeAdmission sel k j low D Q ρ := by
  let e := (externalSlots (axisWidth box) n).length
  have he : 4*e ≤ 3*k := by
    dsimp only [e]; rw [externalSlots_length]
    exact CRTTree.controlFraction hb n half
  have alloc : b*(32*stride k) ≤ k :=
    (Nat.mul_le_mul_right _ card).trans (Nat.div_mul_le_self ..)
  have alloc' : 32*(b*stride k) ≤ k := by
    rwa [show 32*(b*stride k) = b*(32*stride k) by ring]
  have body : e + b*stride k + (b+1)*stride k + (b+1)*stride k + (low+payloadBits 2 k) ≤ k := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have g : 0 < Controlled.guardWidth k := by unfold Controlled.guardWidth; omega
  have gs : Controlled.guardWidth k ≤ stride k := le_max_left ..
  have chunk := Nat.mul_le_mul_left (b+1) gs
  have locals := localSlots_le hb sel j
  have slots : (controlSlots (axisWidth box) sel j).length =
      e + (localSlots (axisWidth box) sel j).length := List.length_append
  have full : low+2*((b+1)*Controlled.guardWidth k) + (controlSlots (axisWidth box) sel j).length +
      payloadBits 2 k ≤ k := by omega
  have chunkFit : (b+1)*Controlled.guardWidth k ≤ k := by omega
  have main : b*Controlled.guardWidth k + low ≤ k := by
    have ht : b*Controlled.guardWidth k ≤ (b+1)*Controlled.guardWidth k :=
      Nat.mul_le_mul_right _ (Nat.le_succ b)
    omega
  have freeSlots : (controlSlots (axisWidth box) sel j).length + payloadBits 2 k ≤ nativePrefix k b low := by
    unfold nativePrefix; omega
  have stridePos := lt_of_lt_of_le g gs
  refine ⟨g,Nat.div_pos room (by positivity),posLow,pay,main,by omega,freeSlots,?_,
    SynchronizedPermutationBudget.sparse_of_fits chunkFit,
    SynchronizedPermutationBudget.row_rate chunkFit h₀,?_⟩
  · simp only [PermutationLayout.maskWidth,Packed.cap,Packed.width,Nat.add_zero,
      show Controlled.guardWidth k - 1 + 1 = Controlled.guardWidth k by omega,nativePrefix]
    omega
  · exact (SynchronizedPermutationBudget.row_factor_high hk h₁).trans
      (Nat.pow_le_pow_right (by decide) (by omega))

end FixedCandidate.CRTBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTBatchKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One physical sparse batch on the original padded CRT array -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTKernel

open IntegerMultiplication Code Adic Strip Loom Dims Staff
open NearSquareRoot.Space Controlled Controlled.PermutationLayout CRTTable

noncomputable section

/-- The mathematical index of a batch. The only part supplied to the register
machine is the unary native seed defined below. -/
structure Batch where
  A : ℕ
  b : ℕ
  G : ℕ
  low : ℕ
  n : ℕ
  L : ℕ
  j : ℕ
  box : List (ℕ × ℕ)
  valid : BoxShape.Valid (maskWidth A b G low) L box
  sel : Fin b → Fin (targetOrder box.length n).length
  injective : Function.Injective sel
  depth : n < Nat.clog 2 box.length
  wide : ∀ q, j < axisWidth box (Native.Chosen sel q)
  which : TargetIndex box.length n → ℕ
  batch : ℕ
  side : Bool
  inv : Bool
  selected : ∀ q, which (targetRank _ _ (sel q)) = batch
  complete : ∀ r, which r = batch → j < axisWidth box (targetAxis _ _ r) →
    ∃ q, targetRank _ _ (sel q) = r
  positive : 0 < G
  fit : low+2*((b+1)*G)+(Native.controlSlots (axisWidth box) sel j).length ≤ maskWidth A b G low
  sparse : (3*Packed.cap b (G-1) 0+1)*(32*b) ≤ 2^Packed.width (G-1) 0

namespace Batch
noncomputable abbrev k (p : Batch) := maskWidth p.A p.b p.G p.low

noncomputable instance instNeZeroNatModulusBox (p : Batch) (g : Fin p.box.length) : NeZero (BoxFin.modulus p.box g) :=
  BoxFin.modulus_neZero p.valid g

noncomputable abbrev Address (p : Batch) := CRTTable.Packed (BoxFin.modulus p.box) (axisWidth p.box) p.n

/-- Make a physical batch from the numeric admission certificate for the
concrete guard and prefix widths. The selector and its coverage proof refer
to the original unpermuted CRT tensor. -/
noncomputable def admitted {k L n b j low D Q : ℕ} {box : List (ℕ × ℕ)} {ρ : ℝ}
    (valid : BoxShape.Valid k L box)
    (sel : Fin b → Fin (targetOrder box.length n).length)
    (admission : CRTBudget.NativeAdmission sel k j low D Q ρ)
    (injective : Function.Injective sel) (depth : n < Nat.clog 2 box.length)
    (wide : ∀ q, j < axisWidth box (Native.Chosen sel q))
    (which : TargetIndex box.length n → ℕ) (batch : ℕ) (side inv : Bool)
    (selected : ∀ q, which (targetRank _ _ (sel q)) = batch)
    (complete : ∀ r, which r = batch → j < axisWidth box (targetAxis _ _ r) →
      ∃ q, targetRank _ _ (sel q) = r) : Batch where
  A := CRTBudget.nativePrefix k b low
  b := b
  G := guardWidth k
  low := low
  n := n
  L := L
  j := j
  box := box
  valid := admission.total.symm ▸ valid
  sel := sel
  injective := injective
  depth := depth
  wide := wide
  which := which
  batch := batch
  side := side
  inv := inv
  selected := selected
  complete := complete
  positive := admission.guard_pos
  fit := admission.prepare_fits.trans_eq admission.total.symm
  sparse := admission.sparse

end Batch

variable {X : Type} (p : X → Batch) {U : X → Type} (u : (x : X) → Series (U x))
    (f : (x : X) → (p x).Address → U x → Bead)

noncomputable def volume (x : X) : ℕ := 2^(p x).k*(u x).count

end
end FixedCandidate.CRTKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conjugating the physical grouped Walsh pass by bit-position routing

The input controller supplies both orientations of the compact routing table.
The return table is parked throughout the forward routing and the grouped
Walsh pass. All three commands share the ordered-list record encoding.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code Space FixedPoint Controlled.Reflections

variable {I : Type}

/-- Natural-address presentation of an input, with zeroes past the last address. -/
noncomputable def lift {k : ℕ} (x : Fin (2^k) → Record k) (n : ℕ) := if h : n < 2^k then x ⟨n,h⟩ else 0

@[simp] theorem lift_fin {k : ℕ} (x : Fin (2^k) → Record k) (i : Fin (2^k)) : lift x i = x i := by
  simp [lift,i.isLt]

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDigitCloth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Passing a fixed-point record list to the physical CRT router

The router treats its payload as an array of bits in P192's `cloth` format.
Each row stores the real and imaginary components in their tape order.
A saved list of input records supplies the component boundary after routing.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace DigitPacking

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Dusk
open IntegerMultiplication.Strip IntegerMultiplication.Loom

noncomputable section

variable {X : Type} {A : X → Type} (s : (x : X) → Series (A x)) (w : X → ℕ)
variable (v : (x : X) → A x → Grain (w x))

/-- The addressed bit rows supplied to every record-preserving permutation. -/
noncomputable abbrev recordCloth :=
  cloth s (fun x => Series.natural (2 * (w x + 1))) (fun x j => Dusk.stock (v x j))

end

end DigitPacking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPositionCloth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered fixed-point records in the native position permuter

Each record travels as one film containing both component words. Their equal
lengths let the receiver retrieve the split point by halving the film's ruler.
The native permutation therefore requires one linear conversion at either end.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.PositionCloth

open IntegerMultiplication Code Adic Packed Strip Loom FixedPoint Space
open Controlled Controlled.PositionProgram Controlled.Reflections
noncomputable section

variable {I : Type} (k : I → ℕ) (x : (i : I) → Fin (2^k i) → Record (k i))

/-- Bit cloth in the exact native row and column enumeration. -/
noncomputable abbrev nativeRows (v : (i : I) → Block 2 (k i) → Record (k i)) :=
  DigitPacking.recordCloth (fun i => line 2 (k i)) (fun i => componentBits (k i)) v

end
end PhysicalWalsh.PositionCloth

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTCloth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charged conversion of arbitrary CRT record arrays to and from physical bit rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code FixedPoint DigitPacking Space Adic Packed Loom Strip Controlled
open PhysicalWalsh.PositionCloth

noncomputable section

variable {I H : Type} [Codec H] (n : I → ℕ)

/-- Each original tape record is a row, enumerated in natural address order. -/
noncomputable def clothRows (x : (i : I) → Array (n i)) :=
  nativeRows (fun i => addressBits (n i)) (fun i a => x i (flatAddress 2 _ a))

end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTHalfStageModel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tape boundaries of the batches within one physical CRT half-stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream.Half
open IntegerMultiplication Code DigitPacking FixedPoint

noncomputable section

variable {I : Type} (n : I → ℕ) (hs : ∀ i, Directory (n i)) (inv : Bool)

noncomputable abbrev KernelIndex :=
  (x : Input n inv) × Fin (CRTBudget.batches (addressBits (n x.1))) × Equiv.Perm (Packed (n x.1) x.2.1.val)

end
end FixedCandidate.CRTStream.Half

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateEffectiveInterface
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interfaces for the four effective large-input multiplication transports -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code DigitPacking FixedPoint Space EffectiveBoundedTask

variable {P : Type} [Primcodable P] (K : P → ℕ)
variable (hv : ∀ p (i : LargeInput (K p)), Directory i.val.width)
variable (plans : ∀ p i, Plan (hv p i)) (c : P → Clocks)

noncomputable abbrev StreamDomain (p : P) := (i : LargeInput (K p)) × Array i.val.width

noncomputable section

noncomputable abbrev NormDomain (p : P) := {r : StreamDomain K p // Admissible (hv p r.1) r.2}

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTKernelCases
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The single family of original coefficient arrays presented to native CRT kernels -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code Adic Strip Loom Space Controlled CRTTable DigitPacking FixedPoint
open CRTDispatch

noncomputable section

/-- Full mathematical context of a physical request. The executable receives the
serialized stage seed and actual record rows, independently of this type. -/
structure Site (ρ : ℝ) (inv : Bool) where
  n : ℕ
  valid : Directory n
  stage : Switch n
  generated : stage ∈ order n inv
  β : Fin (CRTBudget.batches (addressBits n))
  admit : CRTBudget.NativeAdmission
    (selection (FixedCandidate.box n) stage.1.val (addressBits n) stage.2.2 β.val)
    (addressBits n) stage.2.2 (addressBits n/16) 0 (addressBits n) ρ
  values : Packed n stage → Record (addressBits n)

namespace Site

variable {ρ : ℝ} {inv : Bool} (x : Site ρ inv)

noncomputable abbrev k := addressBits x.n

noncomputable def actual : CRTKernel.Batch :=
  CRTKernel.Batch.admitted x.valid _ x.admit (selection ..).injective x.stage.1.isLt (fun q => selection_wide q)
    (which _ _ (Cap x.k)) x.β.val x.stage.2.1 inv (fun q => selection_batch q)
    (fun r a w => selection_covers r a w)

theorem actual_k : x.actual.k = x.k := x.admit.total

noncomputable abbrev filmWidth := 2*(componentBits x.k+1)
noncomputable abbrev u := Series.natural x.filmWidth
noncomputable abbrev f (a : x.actual.Address) := Dusk.stock (x.values a)

theorem volume_eq : CRTKernel.volume actual u x = CRTBudget.volume x.n := by
  simp [CRTKernel.volume,CRTBudget.volume,u,filmWidth,_root_.OAI.Computability.NearSquareRoot.DigitPacking.capacity,x.actual_k]

end Site
end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherAccuracy
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-point accuracy of a Walsh pass on arbitrary selected address bits

The forward address permutation places the selected bits at the low end.
The inverse permutation restores the rounded records in original order;
both reindexings preserve Euclidean norm exactly.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open Matrix Filter IntegerMultiplication KernelPass FixedPoint

noncomputable section

/-- The gathered input at an address is the record at its inverse image. -/
noncomputable def gatherInput {k : ℕ} (p : Equiv.Perm (Fin k)) (x : Fin (2^k) → Record k) : Fin (2^k) → Record k :=
  x ∘ (BoxFin.bitAddress p).symm

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionActualWalshRow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Walsh operator of a row on the emitted directory tape

A block contributes its designated bit precisely when its row cell contains
an opcode. The Walsh operator is self-adjoint, so the stream's direction flag
leaves its selected matrix invariant.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord
open IntegerMultiplication.Code Matrix SynchronizedBlocks SynchronizedLayers SynchronizedLayers.ScheduleProgram
  SynchronizedPadding BoxFin

noncomputable section

/-- Blocks with a live descriptor in this row of the scheduled tape. -/
noncomputable def rowActive {k : ℕ} (r : Bool × Row SlotDescriptor) : Finset (Fin ((CoprimeBox.box k).length/4)) :=
  Finset.univ.filter fun j => (readBlock r.2 j.val).isSome

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An effective two-register lookup over finite tree spelling tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTable
open IntegerMultiplication Code CommonRegisters GeneratorSyntax

noncomputable def symbol : ℕ → Ltr
  | 0 => .bit false
  | 1 => .bit true
  | 2 => .node
  | _ => .sep

@[simp] theorem symbol_ltr (a : Ltr) : symbol (ltr a) = a := by
  rcases a with (⟨⟩|⟨⟩) | _ | _ <;> rfl

end RegisterTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelectRoute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generated scale commands in recursive routed packets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveScale
open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshContext
open CommonRegisters GeneratorSyntax KernelEffectiveFamily Filter KernelPass KernelPass.ComputableSyntax

/-- Uniform specification over all meters, descriptors and reached rows of
the structural plan compiler. -/
noncomputable def RouteRuns (p : Params) (cmd : Cmd) : Prop := ∀ {U F X D : Type} [Codec D]
    (L : KernelScaleBank.Layout p.1 U F) (w : U → ℕ) (desc : U → D)
    (m : Meter U) (_fit : ∀ s, routeArena L w desc s ≤ m.arena s)
    (xor : Fin (p.1+1) × Fin (p.1+1) → ∀ s, PhysicalWalshGrid.Row L w s → PhysicalWalshGrid.Row L w s)
    (child : Fin (p.1+1) → ∀ s, PhysicalWalshGrid.Row L w s → PhysicalWalshGrid.Row L w s)
    (xr : Fin (p.1+1) × Fin (p.1+1) → ∀ s, PhysicalWalshGrid.Row L w s → Prop)
    (cr : Fin (p.1+1) → ∀ s, PhysicalWalshGrid.Row L w s → Prop)
    (u : X → U), p.2.1 = 2 →
    PhysicalWalshCompile.Implements (routeOps L w desc xor child) (routeGuards L w desc xr cr)
      m u (Packed.leaf (p.1+1) p.2) cmd

end EffectiveScale

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileDispatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective dispatch of physical Walsh instructions

The bounded tape program follows the total prefix decoder, including its
zero-row convention for malformed axes and the identity on a diagonal XOR.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Dispatch

open IntegerMultiplication Code Space KernelPass KernelPass.ComputableSyntax
open PhysicalWalsh PhysicalWalshNode PhysicalWalshContext
open CommonRegisters GeneratorSyntax Filter

/-- A literal one-by-one matrix whose unique entry defaults to the zero dyadic. -/
noncomputable def zeroOpcode : Op := (0,[1,1],[])

@[simp] theorem leaf_zeroOpcode (A : ℕ) : Packed.leaf A zeroOpcode = Packed.zeroRow A := by
  simp [zeroOpcode,Packed.leaf,Packed.zeroRow,arg,List.getD,KernelComputableDyadic.zero,
    KernelComputableDyadic.coefficient]
  rfl

end PhysicalWalshCompile.Dispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSelected
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common effective selector for the physical and numerical Walsh kernels -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Dispatch

open IntegerMultiplication Code KernelPass KernelPass.ComputableSyntax PhysicalWalshNode
open PhysicalWalsh PhysicalWalshContext Pieces GeneratorSyntax CommonRegisters

/-- The executable family computes these dimensions directly from the literal
description used to emit the plan and its two recursive frames. -/
noncomputable def dimensions (r : Raw) : ℕ × ℕ := (r.1-1,((ComputableSyntax.Shape.algebra r.1).parse r.2).1.1)

end PhysicalWalshCompile.Dispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerWalshTemplate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lowering a compiled selected template to the effective Walsh branch

The selector supplies one literal plan for each outer index. Its two parsed
dimensions drive the grouped controller, its raw word gives a computable
precision cutoff, and its proved matrix specifies the output of the same
emitted recursive command. Both source subroutines have a common register
bound, independent of the outer index.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1800000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code Space FixedPoint FixedCandidate DigitPacking
open FixedLayerTickets ShortFourier.BatchWord
open PhysicalWalsh PhysicalWalsh.GatherProgram PhysicalWalshNode
open KernelPass KernelPass.ComputableSyntax PhysicalWalshCompile.Dispatch
open EffectiveBoundedTask CommonRegisters GeneratorSyntax

/-- Width threshold tested by a searched kernel with its associated physical
bit router. The mask sparsity constant for real scheduled rows is one. -/
noncomputable def walshTemplateCut (router : ℕ) (r : Raw) :=
  selectedCutoff router 0 (dimensions r).2 (rawFactor r)

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRationalVerifier
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite verification of native P192 address programs

Interpret each signed ratio and each opcode over the rationals. Two lists induce
the same address map at every prime-power width exactly when their rational
actions agree on the finitely many coordinate vectors.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.AddressROM

open IntegerMultiplication.Port

variable {J : Type} [DecidableEq J] {b : ℕ}

/-- Rational value actually encoded in the native scale operand. -/
noncomputable def ratio (s : Span b) : ℚ :=
  (if s.neg then -1 else 1) * s.top.count * (s.down.count : ℚ)⁻¹

noncomputable def scalar (s : Pinpoint b) : ℚ := s.elim 0 ratio

end Interchange.AddressROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOpcodeTypes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite integer syntax of the address operations -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Opcode
open IntegerMultiplication.Port

/-- Widths repeat their target in the unused source, and pivots carry the
unused coefficient zero. A missing gather coefficient is `+0/1`. -/
noncomputable def encode {b n : ℕ} : Lag (Fin n) b → Op
  | .width a s => (0,eraseSpot a,eraseSpot a,s.neg,s.top.count,s.down.count)
  | .gather a k none => (1,eraseSpot a,eraseSpot k,false,0,1)
  | .gather a k (some s) => (1,eraseSpot a,eraseSpot k,s.neg,s.top.count,s.down.count)
  | .pivot h d => (2,(false,h.val),(true,d.val),false,0,1)

end Opcode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOpcodeCodec
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.part_len _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Port.Lag.active_iff _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.update_selected _root_.OAI.Computability.NearSquareRoot.InterchangeStageLift.view_update _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checking and decoding address opcodes

The natural-number syntax uses a unique spelling for every typed instruction.
Validation restricts both indices, checks unit coefficients against the radix,
and distinguishes the missing coefficient from a span with positive numerator.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Opcode

open IntegerMultiplication.Port

variable {b n : ℕ}

theorem valid_encode (t : Lag (Fin n) b) : Valid b n (encode t) := by
  cases t with
  | width a s => exact ⟨a.2.isLt, a.2.isLt, .inl ⟨rfl, rfl, s.top.pos, s.top.side, s.down.pos, s.down.side⟩⟩
  | gather a k q =>
    cases q with
    | none => exact ⟨a.2.isLt, k.2.isLt, .inr (.inl ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩)⟩
    | some s => exact ⟨a.2.isLt, k.2.isLt, .inr (.inl ⟨rfl, .inr
        ⟨s.top.pos, s.top.side, s.down.pos, s.down.side⟩⟩)⟩
  | pivot i j => exact ⟨i.isLt, j.isLt, .inr (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩

theorem ordered_encode (t : Lag (Fin n) b) : Ordered (encode t) ↔ t.legal Fin.val := by
  cases t with
  | width a s => simp [Ordered, encode, Lag.legal]
  | pivot i j => simp [Ordered, encode, Lag.legal]
  | gather a k q => cases q <;> simp [Ordered, encode, eraseSpot, Lag.legal, Lag.early]

theorem admissible_encode_iff (ts : List (Lag (Fin n) b)) :
    admissible b n (ts.map encode) = true ↔ ∀ t ∈ ts, t.legal Fin.val := by
  simp only [admissible, List.all_eq_true, List.forall_mem_map, decide_eq_true_eq, ordered_encode]
  exact ⟨fun h t ht => (h t ht).2, fun h t ht => ⟨valid_encode t, h t ht⟩⟩

theorem price_encode (ts : List (Lag (Fin n) b)) :
    price (ts.map encode) = (ts.map Lag.prices).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (if tag (encode t) = 2 then 1 else 0) + price (ts.map encode) =
      t.prices + (ts.map Lag.prices).sum
    rw [ih]
    congr 1
    cases t with
    | width a s => rfl
    | pivot a k => rfl
    | gather a k q => cases q <;> rfl

end Opcode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOpcode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the numeric two-wing address checker -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Opcode
open IntegerMultiplication.Port Interchange.AddressROM

variable {n b : ℕ}

theorem scalar_span (a : Span b) :
    Scalar.val (Scalar.ofRaw a.neg a.top.count a.down.count) = ratio a :=
  Scalar.val_ofRaw _ _ _ (Nat.pos_of_ne_zero a.down.pos)

end Opcode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateJointParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Joint computed Fourier, interchange and reserve parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters

open IntegerMultiplication Filter DigitPacking KernelPass.ComputableSyntax Controlled

noncomputable def baseWidth := max CoprimeBox.eventually_valid.choose
  (eventually_atTop.mp (CRTBudget.eventually_layout_room 0 0)).choose

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTJoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Concrete CRT batches at the common computable acceptance threshold -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream.Joint

open IntegerMultiplication Code Space DigitPacking FixedPoint Controlled CRTDispatch
open CandidateParameters EffectiveBoundedTask

noncomputable section

variable (degree : ℕ) (pos : 0 < degree) (rho : Guess → ℝ) (h₀ : ∀ p, 0 ≤ rho p) (h₁ : ∀ p, rho p ≤ 1)
variable (inv : Bool) (p : Guess)

noncomputable def clock (tick : Guess → ℕ → ℕ) (p : Guess) (n : ℕ) :=
  count n*(CRTBudget.batches (addressBits n)*tick p n+n+n)+n

end
end FixedCandidate.CRTStream.Joint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingOpen
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interrupting the compiled chunk driver at a digit request

The fixed controller and its return stack run on their usual shared machine.
Entering the digit phase pauses the machine before its first instruction.
After a call, the same finite controller can start its collection phase on
the returned register assignment.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingOpen

open IntegerMultiplication IntegerMultiplication.Code Schoolbook
open ChunkControl (Driver Phase Height)
open ChunkDispatch (area beginPhase endPhase wrap)

variable (d : Driver)

/-- The unused digit instruction reserves register one in the common compiler
table. Digit execution itself is supplied by the external machine. -/
noncomputable abbrev cmd := ChunkControl.program d (.pop 0)

/-- The shared stack register used to exchange digit operands and replies. -/
noncomputable def one : Prog.Ix (area (cmd d)) := some ⟨1, by
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  exact ⟨([], cmd d .digit), ChunkDispatch.good (cmd d) .digit (Prog.sites_self _ _), rfl⟩⟩

@[simp] theorem begin_one (f : Phase) (r : Reg Ltr) :
    (beginPhase (cmd d) f r).stack (one d) = (r 1).map Sum.inl := rfl

@[simp] theorem end_one (f : Phase) (r : Reg Ltr) :
    (endPhase (cmd d) f r).stack (one d) = (r 1).map Sum.inl := rfl

noncomputable def rule :
    SM.Rule (Prog.Sym (area (cmd d))) (ChunkDispatch.Control (cmd d)) (Prog.Ix (area (cmd d))) :=
  fun pc seen => if pc.1 = .digit then none else ChunkControl.machine (cmd d) pc seen

@[simp] theorem pause (pc : Prog.Pc (area (cmd d))) (tops) :
    rule d (.digit,pc) tops = none := rfl

end StagingOpen

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingControl
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical controller with fixed stack-bottom coordinates

A faithful stack at a given bottom determines the entire physical tape.
Consequently every bounded controller segment has a unique physical start
and finish on the same bottom coordinates, even across a parked digit call.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingControl

open IntegerMultiplication

variable {A Q I : Type}

noncomputable def physical (bottom : I → ℤ) (x : SM.Config A Q I) : TM.Config (Option A) (SM.PC A Q I) I :=
  ⟨.inl x.pc,tapes bottom x.stack⟩

section Driver

open IntegerMultiplication.Code ChunkDispatch
open ChunkControl (Driver Phase)

variable (d : Driver)
local notation "cmd" => StagingOpen.cmd d

noncomputable abbrev Axis := Prog.Ix (area cmd)
noncomputable abbrev Letter := Option (Prog.Sym (area cmd))
noncomputable abbrev State := SM.PC (Prog.Sym (area cmd)) (ChunkDispatch.Control cmd) (Axis d)

noncomputable def digit : State d → Bool
  | .inl (.digit,_) => true
  | _ => false

noncomputable def entry (B : Axis d → ℤ) (f : Phase) (r : Reg Ltr) :=
  physical B (beginPhase cmd f r)

noncomputable def returned (B : Axis d → ℤ) (f : Phase) (r : Reg Ltr) :=
  physical B (endPhase cmd f r)

@[simp] theorem digit_entry (B : Axis d → ℤ) (r : Reg Ltr) :
    digit d (entry d B .digit r).pc = true := rfl

@[simp] theorem digit_finished (B : Axis d → ℤ) (r : Reg Ltr) :
    digit d (returned d B .emit r).pc = false := rfl

end Driver

end StagingControl

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingOuter
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The physical loop around a staged digit call

Only the fixed controller runs between successive digit calls. Each call
receives the complete marked bank at the digit request and returns the same
bank with the reply in register one and every private tape restored. Both
stationary phase changes are charged at every digit pair.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits TM
open ChunkTask ChunkLoop ChunkPhases
open ChunkControl (Driver Phase)
open Schoolbook (raw)

variable {I D : Type} (d : Driver)
noncomputable abbrev Letter (d : Driver) := StagingReset.Symbol (StagingControl.Letter d)

end StagingOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingOuterOutput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal output from the complete staged chunk controller -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingOuterOutput

open IntegerMultiplication TM Code Bits ChunkTask ChunkLoop ChunkPhases
open ChunkControl (Driver)
open StagingOuter (Letter)

variable {I D : Type} (d : Driver)

noncomputable def plain (s : StagingControl.Letter d) : Letter d := ((s,false,false),false)

noncomputable def blank : Letter d := plain d none

end StagingOuterOutput

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingProtection
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An unconditional outer space bound for staged candidate attempts

The fixed rule guards all transitions, including digit calls and publication.
The shadow of its designated raw output has no outer fence symbols, even on
the unused cells outside the answer. Both protections operate in parallel with
the attempted transition and add no steps to a successful run.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingProtection

open IntegerMultiplication TM Code Bits
open StagingOuter (Letter)
open ChunkControl (Driver)
open ChunkTask ChunkLoop ChunkPhases

noncomputable section

noncomputable abbrev Cell (d : Driver) := Uniform.Fence.Symbol (Letter d)

variable {I D : Type} (d : Driver)

noncomputable def blank : Cell d := Uniform.FenceInit.plain (StagingOuterOutput.blank d)

end
end StagingProtection

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingSerialize
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Serializing public operands for a fixed staged split

The two tapes contain the literal source and the future serialized register,
respectively. An in-control counter first scans the left operand through the
split threshold. Only a successful check starts emitting the tally header.
Both heads return to zero before the staged controller receives its input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingSerialize

open IntegerMultiplication TM Code Bits CommonAlphabet
open CommonAlphabet.Expand (pair)
open ChunkControl (Driver)
open StagingProtection (Cell blank)
open ChunkTask (Input)

variable (d : Driver)

noncomputable def put (l : Ltr) : Cell d :=
  Uniform.FenceInit.plain (StagingOuterOutput.plain d (some (.inl l)))

noncomputable def read (a : Cell d) : Option Ltr :=
  match a.1.1.1 with
  | some (.inl l) => some l
  | _ => none

@[simp] theorem read_put (l : Ltr) : read d (put d l) = some l := rfl
@[simp] theorem read_blank : read d (blank d) = none := rfl

noncomputable def body : Word → List Ltr
  | [] => [.bit false]
  | b :: t => .node :: .bit b :: body t

@[simp] theorem body_spell (w : Word) : (send w).spell = body w := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    change .node :: .bit b :: (send t).spell = _
    rw [ih]; rfl

end StagingSerialize

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleSchoolStep
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.ofFn_wordEquiv _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The data transformation in the schoolbook fallback

The input words are most-significant-bit first. The iteration keeps the unconsumed
multiplier in that order and holds both the multiplicand and the accumulator in
little-endian order for P192's streaming adder. All three boundary operations
are programs of linear cost in the P192 stack language.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Schoolbook

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

theorem value_bound (x : Word) : bitValue x < 2 ^ x.length := by
  simpa [endianness] using value_lt x.reverse

theorem product_bound (x p : Word) : bitValue x * bitValue p < 2 ^ (x.length+p.length) := by
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (value_bound x) (value_bound p).le (by positivity)

theorem product_bound_width (x p : Word) (w : ℕ) (h : x.length+p.length ≤ w) :
    bitValue x * bitValue p < 2 ^ w :=
  (product_bound x p).trans_le (Nat.pow_le_pow_right (by decide) h)

theorem next_stage (x p s : Word) (w : ℕ) (b : Bool)
    (h : x.length + p.length + 1 ≤ w) :
    next (stage x w p (b :: s)) = stage x w (p ++ [b]) s := by
  have h₁ := product_bound_width x p w (by omega)
  have h₂ := product_bound_width x (p ++ [b]) w (by simpa [← Nat.add_assoc] using h)
  unfold next stage splitWord
  dsimp
  congr 1
  congr 1
  have hr (v : Word) : ruler v = tally v.length := by simp [ruler,tally]
  rw [hr,phrase_length]
  change sized w _ = _
  apply word_inject
  · simp [phrase_length]
  · rw [sized_low, value_phrase h₂, add_val, value_cons, value_phrase h₁]
    have hb : bitValue (p ++ [b]) = 2*bitValue p+b.toNat := by simp [bitValue]
    rw [hb] at h₂ ⊢
    rw [endianness x]
    cases b <;> simp [Nat.mul_add, Nat.mul_left_comm, endianness] at h₂ ⊢ <;>
      exact Nat.mod_eq_of_lt (by simpa [Nat.mul_left_comm] using h₂)

/-- Execute any consecutive block of multiplier bits by the same one-step program. -/
theorem iterate_stage (x p block suffix : Word) (w : ℕ)
    (h : x.length + (p.length + block.length) ≤ w) :
    next^[block.length] (stage x w p (block ++ suffix)) =
      stage x w (p ++ block) suffix := by
  induction block generalizing p with
  | nil => simp
  | cons b l ih =>
    simp only [List.cons_append, List.length_cons, Function.iterate_succ_apply]
    rw [next_stage x p _ w b (by simp only [List.length_cons] at h; omega)]
    rw [ih (p := p ++ [b]) (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h)]
    simp

theorem iterate_start (x y : Word) (k : ℕ) (hk : k ≤ y.length) :
    next^[k] (start (x,y)) = stage x (x.length+y.length) (y.take k) (y.drop k) := by
  have h := iterate_stage x [] (y.take k) (y.drop k) (x.length+y.length)
    (by simp [List.length_take, hk])
  simpa [start_eq_stage, List.length_take, Nat.min_eq_left hk] using h

theorem finished_state (x y : Word) :
    next^[y.length] (start (x,y)) = stage x (x.length+y.length) y [] := by
  rw [start_eq_stage]
  simpa using iterate_stage x [] y [] (x.length+y.length) (by simp)

theorem output_exact (x y : Word) :
    let z := finish (next^[y.length] (start (x,y)))
    z.length = x.length+y.length ∧ bitValue z = bitValue x * bitValue y := by
  simp only [finished_state, finish, stage, List.length_reverse, phrase_length,
    endianness, List.reverse_reverse, true_and]
  exact value_phrase (by simpa [endianness] using product_bound x y)

theorem size_iterate {x y : Word} {n k : ℕ}
    (hx : x.length ≤ n) (hy : y.length ≤ n) (hk : k ≤ y.length) :
    Code.size (next^[k] (start (x,y))) ≤ 8*n+5 := by
  rw [iterate_start x y k hk]
  exact size_stage hx (by simp; omega) (by omega)

end Schoolbook

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleSchoolPrograms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear-cost segments of the polynomial-time schoolbook candidate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Schoolbook

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

theorem active_tag (x y : Word) {i : ℕ} (hi : i < y.length) :
    (encoded (boundary x y i))[1]? = some .node := by
  rw [boundary, iterate_start x y i hi.le]
  cases h : y.drop i with
  | nil =>
    have he := congrArg List.length h
    simp at he
    omega
  | cons => rfl

theorem finish_tag (x y : Word) :
    (encoded (boundary x y y.length))[1]? = some (.bit false) := by
  rw [boundary, finished_state]
  rfl

theorem encoded_bound {x y : Word} {i n : ℕ}
    (hx : x.length ≤ n) (hy : y.length ≤ n) (hi : i ≤ y.length) :
    (encoded (boundary x y i)).length ≤ 8*n+5 := by
  simpa [encoded, Code.size, boundary] using size_iterate hx hy hi

/-- The same three finite programs serve every input length. All their calls,
including the delimited parser and raw-output conversion, have linear cost. -/
theorem schoolbook_programs :
    ∃ (load step emit : Cmd) (B : ℕ), ∀ x y : Word, ∀ n : ℕ,
      x.length = n → y.length = n →
      (∃ t ≤ B*(n+1), Prog.Run [] load (raw (operandStream x y)) t
        (raw (encoded (boundary x y 0)))) ∧
      (∀ i < y.length, ∃ t ≤ B*(n+1), Prog.Run [] step (raw (encoded (boundary x y i))) t
        (raw (encoded (boundary x y (i+1))))) ∧
      (∃ t ≤ B*(n+1), Prog.Run [] emit (raw (encoded (boundary x y y.length))) t
        (raw ((finish (boundary x y y.length)).map Ltr.bit))) := by
  obtain ⟨a,A,ha⟩ := easy_program easy_start
  obtain ⟨b,D,hb⟩ := easy_program easy_next
  obtain ⟨c,E,hc⟩ := easy_program easy_finish
  let B := 100+8*A+8*D+8*E
  refine ⟨loadCmd.join a, b, c.join unloadCmd, B, fun x y n hx hy => ?_⟩
  have hA : 24 + 8*A ≤ B := by dsimp [B]; omega
  have hD : 8*D ≤ B := by dsimp [B]; omega
  have hE : 32 + 8*E ≤ B := by dsimp [B]; omega
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, ht, run⟩ := ha (x,y)
    have hr := Prog.Run.join (load_run x y []) run
    refine ⟨_, ?_, hr⟩
    simp only [size_prod, size_word, hx, hy] at ht
    have h₀ := Nat.mul_le_mul_left A (show 2*n+1+(2*n+1)+1+1 ≤ 8*(n+1) by omega)
    rw [← Nat.mul_assoc, Nat.mul_comm A 8] at h₀
    refine le_trans ?_ (Nat.mul_le_mul_right (n+1) hA)
    rw [Nat.add_mul, hx, hy]
    omega
  · intro i hi
    obtain ⟨t, ht, run⟩ := hb (boundary x y i)
    refine ⟨t, ?_, by simpa only [encoded, boundary_next] using run⟩
    have h₀ := size_iterate hx.le hy.le hi.le
    change size (boundary x y i) ≤ 8*n+5 at h₀
    have h₁ := Nat.mul_le_mul_left D (show size (boundary x y i)+1 ≤ 8*(n+1) by omega)
    rw [← Nat.mul_assoc, Nat.mul_comm D 8] at h₁
    exact (ht.trans h₁).trans (Nat.mul_le_mul_right (n+1) hD)
  · let z := finish (boundary x y y.length)
    obtain ⟨t, ht, run⟩ := hc (boundary x y y.length)
    refine ⟨_, ?_, Prog.Run.join run (unload_run z [])⟩
    have hz : z.length = 2*n := by simpa [z,boundary,hx,hy,two_mul] using (output_exact x y).1
    have h₀ := size_iterate hx.le hy.le (k := y.length) le_rfl
    change size (boundary x y y.length) ≤ 8*n+5 at h₀
    have h₁ := Nat.mul_le_mul_left E (show size (boundary x y y.length)+1 ≤ 8*(n+1) by omega)
    rw [← Nat.mul_assoc, Nat.mul_comm E 8] at h₁
    refine le_trans ?_ (Nat.mul_le_mul_right (n+1) hE)
    rw [Nat.add_mul, hz]
    omega

end Schoolbook

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleSchoolStack
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded stack-machine run of the schoolbook fallback -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Schoolbook

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

/-- One deterministic stack machine performs every digit pass. The stack
height bound holds at every intermediate step, including inside the compiled
adder and the input/output conversions. -/
theorem schoolbook_stack :
    ∃ (p : Dispatch.Programs) (D : ℕ), ∀ (n : ℕ) (x y : Word),
      x.length = n → y.length = n → ∃ t z,
        Segment p.rule (SM.origin p.start p.output ((operandStream x y).map Sum.inl)) t
          (p.done (raw (z.map Ltr.bit))) (D * (n+1)) ∧
        t ≤ D*(n+2)^2 ∧ z.length = 2*n ∧ bitValue z = bitValue x * bitValue y := by
  obtain ⟨a,b,c,B,programs⟩ := schoolbook_programs
  let p : Dispatch.Programs := ⟨a,b,c⟩
  refine ⟨p, 8+(B+2), fun n x y hx hy => ?_⟩
  obtain ⟨⟨u,hu,load⟩,step,⟨v,hv,emit⟩⟩ := programs x y n hx hy
  let H := 8 * (n+1)
  let L := (B+2) * (n+1)
  let cfg (i : ℕ) := p.ready (raw (encoded (boundary x y i)))
  have cb {t : ℕ} (ht : t ≤ B*(n+1)) : 2+t ≤ L := by
    dsimp [L]
    rw [Nat.add_mul]
    omega
  have state_bound {i : ℕ} (hi : i ≤ y.length) :
      ∀ j, ((cfg i).stack j).length ≤ H := by
    intro j
    apply (p.ready_height _ _).trans
    have h := encoded_bound hx.le hy.le hi
    dsimp [H]
    omega
  have initial_bound : ∀ j, ((p.initial (raw (operandStream x y))).stack j).length ≤ H := by
    intro j
    apply (p.initial_height _ _).trans
    simp [operandStream, hx, hy, H]
    omega
  have first : Segment p.rule (p.initial (raw (operandStream x y))) u (cfg 0) (H+L) :=
    Segment.of_cost (p.run_load load) initial_bound ((Nat.le_add_left u 2).trans (cb hu))
  have s (i : ℕ) (hi : i < y.length) : ∃ t ≤ L, Segment p.rule (cfg i) t (cfg (i+1)) (H+L) := by
    obtain ⟨t,ht,run⟩ := step i hi
    exact ⟨2+t, cb ht, Segment.of_cost (p.run_step (encoded_head _) (active_tag x y hi) run)
      (state_bound hi.le) (cb ht)⟩
  obtain ⟨w,hw,middle⟩ := segments_iterate (m := p.rule) y.length
    (fun j => (state_bound (Nat.zero_le _) j).trans (Nat.le_add_right H L)) s
  let z := finish (boundary x y y.length)
  have last : Segment p.rule (cfg y.length) (2+v) (p.done (raw (z.map Ltr.bit))) (H+L) :=
    Segment.of_cost (p.run_emit (encoded_head _) (finish_tag x y) emit)
      (state_bound le_rfl) (cb hv)
  have all := (first.trans middle).trans last
  rw [p.initial_origin, show H+L = (8+(B+2))*(n+1) by simp [H,L,Nat.add_mul]] at all
  have ez := output_exact x y
  refine ⟨_,z,all,?_,by simpa [z,boundary,hx,hy,two_mul] using ez.1,ez.2⟩
  have hu' : u ≤ L := (Nat.le_add_left u 2).trans (cb hu)
  have hv' := cb hv
  rw [hy] at hw
  calc
    u + w + (2+v) ≤ (n+2)*L := by rw [Nat.add_mul]; omega
    _ = (B+2) * ((n+2)*(n+1)) := by dsimp [L] <;> ring
    _ ≤ (8+(B+2)) * (n+2)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))

end Schoolbook

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleSchoolbook
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial-time, linear-space fallback for the common schedule

This candidate bounds the number of rounds even on lengths where the parameter
tests of the faster candidates fail. The count includes the initial parse,
each schoolbook pass, emission, and the final physical copy to the output tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Schoolbook

open IntegerMultiplication

/-- A fixed physical machine for the first attempt in the schedule. -/
theorem schoolbook_machine :
    ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
      (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
      (m : TM.Rule A Q I) (C S : ℕ),
      Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧
      sep ≠ blank ∧ inp ≠ out ∧
      ∀ n : ℕ, 0 < n → ∀ x y : List Bool, x.length = n → y.length = n →
        let init := initialConfig start inp bit sep blank x y
        ∃ t finish z,
          Trace (TM.advance m) init t finish ∧ TM.advance m finish = none ∧
          TM.whole blank (z.map bit) (finish.tape out) ∧
          z.length = 2 * n ∧ bitValue z = bitValue x * bitValue y ∧
          t ≤ C * n ^ 2 ∧ VisitsAtMost m init t (S * n) := by
  classical
  obtain ⟨p, D, stack⟩ := schoolbook_stack
  let I := Prog.Ix p.area
  let A := Prog.Sym p.area
  let : Fintype I := Fintype.ofFinite I
  let bits : Bool → Option A := fun b => some (.inl (.bit b))
  let sep : Option A := some (.inl .sep)
  let m := SM.complete p.output p.rule
  let K := Fintype.card (Option I)
  refine ⟨Option A, Option (SM.PC A p.Control I), Option I, inferInstance, inferInstance,
    inferInstance, bits, sep, none, some p.output, none, some (.inl p.start), m,
    18 * D + 3, K * (8 * D + 5), ?_, ?_, by simp [sep], by simp, ?_⟩
  · intro a b h
    exact Code.Ltr.bit.inj (Sum.inl.inj (Option.some.inj h))
  · intro b
    refine ⟨fun h => ?_, by simp [bits]⟩
    have := Sum.inl.inj (Option.some.inj h)
    contradiction
  intro n hn x y hx hy
  obtain ⟨t, z, seg, cost, width, value⟩ := stack n x y hx hy
  obtain ⟨finish, run, halt, product, visited⟩ :=
    complete_run_space (k := p.output) seg.run (p.halt _) seg.height
  let time := 2*t + 1 + z.length
  let init := initialConfig (some (Sum.inl p.start : SM.PC A p.Control I)) (some p.output) bits sep none x y
  have load : (fun (j : Option I) => if j = some p.output
      then TM.Tape.loaded none (((operandStream x y).map Sum.inl).map some)
      else TM.Tape.loaded none []) = init.tape := by
    funext j
    by_cases hj : j = some p.output <;>
      simp [init, initialConfig, operandStream, bits, sep, hj, List.map_map, Function.comp_def]
  rw [p.done_output, List.length_map, List.length_map] at run visited
  rw [p.done_output] at product
  refine ⟨time, finish, z, ?_, halt, ?_, width, value, ?_, ?_⟩
  · rw [load] at run
    exact run
  · simpa [bits, List.map_map, Function.comp_def] using product
  · have hpow : (n+2)^2 ≤ (3*n)^2 := Nat.pow_le_pow_left (by omega) 2
    have hcost := cost.trans (Nat.mul_le_mul_left D hpow)
    have hlin : n ≤ n^2 := by nlinarith [Nat.mul_le_mul_left n hn]
    dsimp [time]
    rw [width]
    nlinarith
  · rw [load] at visited
    obtain ⟨cells, count, contains⟩ := visited
    refine ⟨cells, count.trans ?_, contains⟩
    change K * (4 * (D * (n+1)) + 5) ≤ K * (8 * D + 5) * n
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith [Nat.mul_le_mul_left D hn]

end Schoolbook

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkFallback
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Index-zero schoolbook trial

The fallback arm takes one actual multitape transition per tick and returns
its halted configuration on the next tick. The other arm runs the supplied
positive trials unchanged. Both are evaluated by the same bounded scheduler.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChunkFallback

open IntegerMultiplication
open ScheduleMachine (Input xbits ybits)

/-- One fixed witness serves every input length and every positive family. -/
noncomputable def schoolbook : Physical := Classical.choice (show Nonempty Physical by
  obtain ⟨A,Q,I,fa,fq,fi,bit,sep,blank,inp,out,q,m,C,S,inj,marked,ne,io,h⟩ := Schoolbook.schoolbook_machine
  exact ⟨⟨A,Q,I,fa,fq,fi,bit,sep,blank,inp,out,q,m,C,S,⟨inj,marked,ne,io⟩,
    fun n u => h n u.property _ _ (ScheduleMachine.xbits_length u) (ScheduleMachine.ybits_length u)⟩⟩)

end ChunkFallback

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTJointBudget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resource profiles of the jointly enumerated CRT procedures -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream.Joint

open Filter DigitPacking CandidateParameters SynchronizedPermutationBudget

/-- The physical kernel's arena and clock on an admitted reserve tuple are
compared with the emitted gather–mask–restore clock of one batch. -/
noncomputable abbrev ProfileAt (tick arena : Guess → ℕ → ℕ) (j : ℕ) (p : Guess) : Prop :=
  ∃ a c : ℕ, ∀ᶠ n in atTop, arena p n ≤ a*(n+1) ∧
    tick p n ≤ c * max n (CRTBudget.batchClock (Generator.midExponent j) (addressBits n) (CRTBudget.volume n))

theorem batch_dominates_input (ρ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    n ≤ CRTBudget.batchClock ρ (addressBits n) (CRTBudget.volume n) :=
  (CRTBudget.input_le_volume hn).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem clock_le {ρ : ℝ} (tick : Guess → ℕ → ℕ) (p : Guess) (c n : ℕ) (hn : 2 ≤ n)
    (ht : tick p n ≤ c * max n (CRTBudget.batchClock ρ (addressBits n) (CRTBudget.volume n))) :
    clock tick p n ≤ (c+2)*CRTBudget.routeClock ρ 0 n := by
  let B := CRTBudget.batchClock ρ (addressBits n) (CRTBudget.volume n)
  let J := CRTBudget.batches (addressBits n)
  let T := CRTBudget.stageClock ρ 0 n
  have big : n ≤ B := batch_dominates_input ρ hn
  change tick p n ≤ c * max n B at ht
  rw [max_eq_right big] at ht
  have stage : J*B+B ≤ T := by
    change J*B+B ≤ (J+1)*(B+(addressBits n+1)^0)
    rw [pow_zero,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  have inside : J*tick p n+n+n ≤ (c+2)*(T+n) := by
    calc
      _ ≤ J*(c*B) + B+B := by gcongr
      _ ≤ (c+2)*(J*B+B) := by
        have h : 0 ≤ c*B+2*(J*B) := Nat.zero_le _
        nlinarith only [h]
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ count n*((c+2)*(T+n)) + (c+2)*n := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ inside) (Nat.le_mul_of_pos_left _ (by omega))
    _ = _ := by unfold CRTBudget.routeClock; dsimp only [T] <;> ring

/-- A comparison only on eventually accepted input sizes gives both of the
profile fields expected by the selector. Constants may depend on the tuple. -/
theorem bounds_of_profile {tick arena : Guess → ℕ → ℕ} (j : ℕ) (p : Guess)
    (good : ProfileAt tick arena j p) :
    LinearArena (peak arena p) ∧ RouteBound (Generator.targetExponent j) (clock tick p) := by
  obtain ⟨a,c,h⟩ := good
  constructor
  · refine ⟨a+2,?_⟩
    filter_upwards [h] with n bound
    unfold peak
    rw [Nat.add_mul]
    omega
  · have hρ : 0 ≤ Generator.midExponent j := by unfold Generator.midExponent; positivity
    have gap : Generator.midExponent j < Generator.targetExponent j := by
      unfold Generator.midExponent Generator.targetExponent
      gcongr
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    obtain ⟨K,hK,rate⟩ := CRTBudget.routeClock_asymptotic hρ gap 0
    refine ⟨(c+2)*K,by positivity,?_⟩
    filter_upwards [h,rate,eventually_ge_atTop (2:ℕ)] with n bound hr hn
    have hc : (clock tick p n : ℝ) ≤ ((c:ℝ)+2)*(CRTBudget.routeClock (Generator.midExponent j) 0 n : ℝ) := by
      exact_mod_cast clock_le tick p c n hn bound.2
    calc
      _ ≤ ((c:ℝ)+2)*(K*n*logScale n^Generator.targetExponent j) :=
        hc.trans (mul_le_mul_of_nonneg_left hr (by positivity))
      _ = _ := by ring

end FixedCandidate.CRTStream.Joint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBeadConvert
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary input rows in the native residue alphabet

A Boolean becomes a tally of zero or one. The same conversion code works for
any modulus admitting the two distinct symbols. A prefix tally in the header
lets both passes retain the length and order of every input row.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeBeadConvert

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Loom InterchangeROMTable InterchangeAddress.Request

variable {I : Type} {A : I → Type} {r : Regime I} {L : I → ℕ}
    (s : (i : I) → Series (A i)) (st : Station r s) (pad : I → ℕ) (hp : r.Has (tally ∘ pad))

include st hp in
theorem maps {B C : Type} [Codec B] [Codec C] (v : (i : I) → A i → List B)
    (active : Alive r (fun i => (s i).count) L (stream s v))
    (f : Tally × List B → List C) (hf : Easy f) :
    Drive r (fun i => (s i).count) L (stream s v) (stream s fun i a => f (tally (pad i), v i a)) := by
  have heads := (Drive.fetch st.1 active).chain (clones st (fun _ => le_refl _) _ hp)
  have copied := Rip.coalesce (fun i _ => send (tally (pad i))) (fun i a => send (v i a))
    heads (Drive.self st.1 active)
  let joined i := (s i).tab (fun a => (tally (pad i), v i a))
  have physical : Rip r (fun i => (s i).count) L (together r.header (stream s v))
      (send ∘ joined) := by
    change Rip _ _ _ _ (fun i => stripe (s i) (fun a => send (tally (pad i),v i a))) at copied
    simpa only [stripe_eq', joined, Function.comp_def] using copied
  change Rip _ _ _ (together r.header (stream s v))
    (fun i => stripe (s i) (fun a => send (f (tally (pad i),v i a))))
  simpa only [stripe_eq',joined,Series.map_tab,Function.comp_def] using
    Fatigue.act physical (List.map f) hf.mapping

include st hp in
/-- The header supplies the prefix length in both directions, including for
empty and ragged rows. -/
theorem charge (bits : (i : I) → A i → List Bool)
    (active : Alive r (fun i => (s i).count) L (stream s bits)) :
    Drive r (fun i => (s i).count) L (stream s bits) (stream s fun i a => padded (pad i) (bits i a)) ∧
    Drive r (fun i => (s i).count) L (stream s fun i a => padded (pad i) (bits i a)) (stream s bits) := by
  have h := maps s st pad hp bits active put easy_put
  have g := maps s st pad hp _ h.idle takeBack easy_takeBack
  simp only [get_put] at g
  have e : (stream s fun i a => put (tally (pad i),bits i a)) =
      (stream s fun i a => padded (pad i) (bits i a)) := by
    unfold stream
    simp_rw [digits]
  exact ⟨e ▸ h,e ▸ g⟩

end InterchangeBeadConvert

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAffineModulus
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed binary modulus program for variable radix and address width -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAffineMask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry IntegerMultiplication.Bits

noncomputable def timesBase (p : Word × Word × Unit) := times0 (p.1,p.2.1)

theorem timesBase_poly : Poly timesBase := by unfold timesBase; fun_prop

theorem carry_power : Poly (trek timesBase) := by
  apply polyTrek timesBase timesBase_poly 2
  intro a b c
  simp only [timesBase,size_word,tm_length]
  omega

noncomputable def digitsPower (x : Tally × Tally) :=
  trek timesBase (x.2,born x.1.length,[true])

theorem digitsPower_poly : Poly digitsPower :=
  (show Poly (fun x : Tally × Tally => (x.2,born x.1.length,([true] : Word))) from
    Easy.snd.poly.pair ((Easy.fst.compose easy_chart).poly.pair ((Easy.const _).poly))).compose carry_power

theorem digitsPower_value (p f : Tally) :
    value (digitsPower (p,f)) = p.length ^ f.length := by
  have go (s : Word) (z : Tally) (b : Word) :
      value (trek timesBase (z,b,s)) = value s * value b ^ z.length := by
    induction z generalizing s with
    | nil => simp [trek]
    | cons u z ih =>
      change value (trek timesBase (z,b,times0 (b,s))) = _
      rw [ih,tm_value,List.length_cons,pow_succ]
      ring
  simp only [digitsPower,go,birthValue]
  simp [value,digit]

theorem cut_born (s : Word) : cut s = born (value s) := by
  induction s with
  | nil => simp [cut]
  | cons b s ih =>
    rw [cuts,ih]
    cases e : value s with
    | zero =>
      have one : born 1 = [true] := by rw [birth (by decide : 0<1)]; simp [parity]
      rw [value_cons,e]; cases b <;> simp [digit,tack,one]
    | succ n =>
      have pos : 0 < value (b::s) := by rw [value_cons,e]; omega
      rw [birth pos]
      have nz : (born (n+1)).isEmpty = false := by simp [birth (Nat.succ_pos n)]
      have bite : parity (digit b+2*(n+1))=b := by cases b <;> simp [digit,parity]
      have half : (digit b+2*(n+1))/2=n+1 := by have := digit_le b; omega
      simp only [tack,nz,Bool.false_and,Bool.cond_false,value_cons,e,bite,half]

/-- The input consists of two unary header fields. Only the binary value
of the radix power is materialized. -/
noncomputable def modulus (x : Tally × Tally) : Word := cut (digitsPower x)

theorem modulus_poly : Poly modulus := digitsPower_poly.compose polyCut

@[simp] theorem modulus_tally (p f : ℕ) : modulus (tally p,tally f) = born (p^f) := by
  simp [modulus,cut_born,digitsPower_value]

end InterchangeAffineMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryWidth
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Choosing the positive native field width from a binary packet header

The same polynomial tree program accepts the unary radix and moving width as
input. Its intermediate powers are maintained in binary.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits IntegerMultiplication.Carry

noncomputable abbrev State := (Tally × Tally) × Tally × Unit

noncomputable def advance (z : State) : Tally :=
  bif _root_.OAI.Computability.IntegerMultiplication.Bits.more (flash z.1.2, InterchangeAffineMask.modulus (z.1.1,z.2.1))
  then () :: z.2.1 else z.2.1

theorem advance_poly : Poly advance := by
  apply Poly.choose
  · exact (((show Poly (fun z : State => z.1.2) by fun_prop).compose easy_flash.poly).pair
      ((show Poly (fun z : State => (z.1.1,z.2.1)) by fun_prop).compose
        InterchangeAffineMask.modulus_poly)).compose (easy_more Easy.identity).poly
  · fun_prop
  · fun_prop

/-- Both components of the argument are unary, so the result is immediately
usable as a field descriptor by the native request compiler. -/
noncomputable def chooseWidth (x : Tally × Tally) : Tally := trek advance (x.2,x,[()])

@[fun_prop] theorem chooseWidth_poly : Poly chooseWidth := by
  have h := polyTrek advance advance_poly 2 (fun p x y => by
    unfold advance
    dsimp only
    cases y
    have unit_size : size () = 1 := rfl
    cases _root_.OAI.Computability.IntegerMultiplication.Bits.more (flash p.2,InterchangeAffineMask.modulus (p.1,x)) <;> simp [size_tally,size_prod,unit_size]; omega)
  exact (show Poly (fun x : Tally × Tally => (x.2,x,[()])) by fun_prop).compose h

theorem advanced (b n : ℕ) (x : Tally) (hb : 2 ≤ b) :
    (advance ((tally b,tally n),x,())).length =
      if x.length < Nat.clog b (2^n) then x.length+1 else x.length := by
  have hx : InterchangeAffineMask.modulus (tally b,x) = born (b^x.length) := by
    simpa only [recover_tally] using InterchangeAffineMask.modulus_tally b x.length
  have h : (_root_.OAI.Computability.IntegerMultiplication.Bits.more (flash (tally n),InterchangeAffineMask.modulus (tally b,x)) = true) ↔
      x.length < Nat.clog b (2^n) := by
    rw [more_lt,hx,birthValue,flash_v,tally_length,Nat.lt_clog_iff_pow_lt hb]
  unfold advance
  cases e : _root_.OAI.Computability.IntegerMultiplication.Bits.more (flash (tally n),InterchangeAffineMask.modulus (tally b,x)) <;> simp_all

@[simp] theorem chooseWidth_tally {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    chooseWidth (tally b,tally n) = tally (width b n) := by
  let c := Nat.clog b (2^n)
  have h (q x : Tally) : (trek advance (q,(tally b,tally n),x)).length =
      max x.length (min (x.length+q.length) c) := by
    induction q generalizing x with
    | nil => simp [trek]
    | cons a q ih =>
      cases a
      change (trek advance (q,(tally b,tally n),advance ((tally b,tally n),x,()))).length = _
      rw [ih,advanced b n x hb,List.length_cons]
      dsimp only [c]
      split <;> omega
  have lower : c ≤ n := Nat.clog_le_of_le_pow (Nat.pow_le_pow_left hb n)
  have he := h (tally n) [()]
  simp only [tally_length,List.length_cons,List.length_nil] at he
  rw [show chooseWidth (tally b,tally n) = tally (chooseWidth (tally b,tally n)).length from
    (recover_tally _).symm]
  congr 1
  change (trek advance (tally n,(tally b,tally n),[()])).length = max 1 c
  omega

theorem width_bounds {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    0 < width b n ∧ width b n ≤ n+1 ∧ 2^n ≤ b^(width b n) ∧ b^(width b n) ≤ b * 2^n := by
  let c := Nat.clog b (2^n)
  have hc : c ≤ n := Nat.clog_le_of_le_pow (Nat.pow_le_pow_left hb n)
  change 0 < max 1 c ∧ max 1 c ≤ n+1 ∧ _ ≤ b^max 1 c ∧ b^max 1 c ≤ _
  refine ⟨by omega,by omega,(Nat.le_pow_clog hb _).trans (Nat.pow_le_pow_right (by omega) (le_max_right 1 c)),?_⟩
  by_cases h : c ≤ 1
  · rw [max_eq_left h,pow_one]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  · rw [max_eq_right (by omega : 1 ≤ c)]
    obtain ⟨k,hk⟩ : ∃ k, c = k+1 := ⟨c-1,by omega⟩
    have hk' : k < Nat.clog b (2^n) := by change k < c; omega
    have hf := Nat.pow_lt_of_lt_clog hk'
    rw [hk,pow_succ']
    exact Nat.mul_le_mul_left b hf.le

end InterchangeROMBinary

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHeader
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.BinaryHalo.instDecidableOccupied _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single descriptor program for binary rectangular interchange

The radix is a runtime input to this program. The five expanded unary counts
are charged to the allocated grid and the remaining work to the compact header.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary

open IntegerMultiplication Code Strip Strip.Dims Adic Loom Staff

structure Ticket extends Packet where
  b : ℕ
  large : Net.Shuttle.base ≤ b

namespace Ticket

noncomputable abbrev e (x : Ticket) := width x.b x.n
noncomputable abbrev radix_ok (x : Ticket) : 2 ≤ x.b := Net.Shuttle.base_large.le.trans x.large

noncomputable def compact (x : Ticket) : Tally × Header := (tally x.b,tally x.n,shape x.P,shape x.G,shape x.B)

noncomputable def regime : Regime Ticket := ⟨fun x => size x.compact, fun x => send x.compact,Dom.base _⟩

noncomputable def grid (x : Ticket) : BinaryHalo.Shape := ⟨room x.P,2^x.n,room x.G,x.b^x.e,room x.B⟩

noncomputable abbrev total (x : Ticket) := x.grid.volume

noncomputable def digitCount (x : Ticket) := x.P.length + x.e + x.G.length + x.e + x.B.length

noncomputable def pad (k : ℕ) (x : Ticket) := (x.b*digitCount x+1)^k

theorem has_compact : regime.Has compact := regime.self

theorem has_b : Realizes regime Ticket.b := has_compact.ez Easy.fst

theorem has_n : Realizes regime (fun x : Ticket => x.n) := has_compact.ez (Easy.snd.compose Easy.fst)

theorem has_e : Realizes regime Ticket.e := by
  change regime.Has (fun x => tally x.e)
  rw [show (fun x : Ticket => tally x.e) = (fun x => chooseWidth (tally x.b,tally x.n)) from
    funext fun x => (chooseWidth_tally x.radix_ok x.n).symm]
  exact (has_b.pair has_n).thenDo chooseWidth_poly

theorem toldP : Told regime (fun x : Ticket => x.P) := ⟨fun x d hd => (x.admissible d (by simp [hd])).1,
  has_compact.ez (Easy.snd.compose (Easy.snd.compose Easy.fst))⟩

theorem toldG : Told regime (fun x : Ticket => x.G) := ⟨fun x d hd => (x.admissible d (by simp [hd])).1,
  has_compact.ez (Easy.snd.compose (Easy.snd.compose (Easy.snd.compose Easy.fst)))⟩

theorem toldB : Told regime (fun x : Ticket => x.B) := ⟨fun x d hd => (x.admissible d (by simp [hd])).1,
  has_compact.ez (Easy.snd.compose (Easy.snd.compose (Easy.snd.compose Easy.snd)))⟩

open _root_.OAI.Computability.NearSquareRoot.InterchangePayload (realized_power)
open _root_.OAI.Computability.NearSquareRoot.InterchangePayload (told_length)
open _root_.OAI.Computability.NearSquareRoot.InterchangePayload (room_bounded)

theorem has_pad (k : ℕ) : Realizes regime (pad k) := by
  have hd : Realizes regime digitCount := ((((told_length toldP).plus has_e).plus
    (told_length toldG)).plus has_e).plus (told_length toldB)
  exact realized_power ((has_b.times hd).plus (Realizes.fix 1)) k

theorem grid_good (x : Ticket) : BinaryHalo.Good x.grid := ⟨wide _ (toldP.solid x),Nat.two_pow_pos _,
  wide _ (toldG.solid x),wide _ (toldB.solid x),(width_bounds x.radix_ok x.n).2.2.1⟩

theorem grid_limits (x : Ticket) :
    max (max (room x.P) (2^x.n)) (max (room x.G) (max (x.b^x.e) (room x.B))) ≤ x.total := by
  obtain ⟨hp,hd,hg,hB,hdE⟩ := grid_good x
  change 0 < room x.P at hp
  change 0 < room x.G at hg
  change 0 < room x.B at hB
  change 0 < 2^x.n at hd
  change 2^x.n ≤ x.b^x.e at hdE
  have hE : 0 < x.b^x.e := hd.trans_le hdE
  have bar : ∀ a b c d f : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ f →
      max a (max b (max c f)) ≤ a*b*c*d*f := by
    intro a b c d f ha hb hc he hf
    have h1 := Nat.le_mul_of_pos_right a hb
    have h2 := Nat.le_mul_of_pos_left b ha
    have h3 := Nat.le_mul_of_pos_right (a*b) hc
    have h4 := Nat.le_mul_of_pos_left c (Nat.mul_pos ha hb)
    have h5 := Nat.le_mul_of_pos_right (a*b*c) he
    have h6 := Nat.le_mul_of_pos_right (a*b*c*d) hf
    have h7 := Nat.le_mul_of_pos_left f (by positivity : 0 < a*b*c*d)
    omega
  have bound := bar _ _ _ _ _ hp hE hg hE hB
  change _ ≤ room x.P*(x.b^x.e)*room x.G*(x.b^x.e)*room x.B
  omega

theorem repeatPoly : Poly (fun z : Tally × Tally => List.replicate z.1.length z.2) := by
  apply Poly.of_bound (Code.generate (X:=Tally))
  refine ⟨2,1,fun z => ?_⟩
  rw [one_mul,size_prod,size_tally z.1,pow_two]
  apply Nat.mul_le_mul <;> omega

theorem fieldShape (b e : ℕ) : shape (field b e) = List.replicate e (tally b) := by
  induction e with
  | zero => rfl
  | succ e ih => simp [field,shape,List.replicate_succ,shape] at ih ⊢; exact ih

theorem toldNative : Told regime (fun x => field x.b x.e) := by
  refine ⟨fun x d hd => ?_,?_⟩
  · exact (ivory x.radix_ok d hd).1
  · simpa only [Realizes,Function.comp_def,box,tally_length,fieldShape] using
      (has_e.pair has_b).thenDo repeatPoly

/-- Produce the actual unary ordinal counts used by the lexicographic mask. -/
theorem halo_header : Rip regime total (fun _ => 0) regime.header (fun x => send x.grid.header) := by
  have lim := grid_limits
  have p := toldP.station.supply (n:=total) (l:=fun _=>0) (fun x => by rw [space]; have := lim x; omega)
  have g := toldG.station.supply (n:=total) (l:=fun _=>0) (fun x => by rw [space]; have := lim x; omega)
  have z := toldB.station.supply (n:=total) (l:=fun _=>0) (fun x => by rw [space]; have := lim x; omega)
  have h2 := terminal (p:=2) (by decide) (fun x : Ticket => x.n) has_n
  have d := h2.supply (n:=total) (l:=fun _=>0) (fun x => by rw [lineSize]; have := lim x; omega)
  have rfield (b e : ℕ) : room (field b e) = b^e := (population _).symm.trans (Adic.count (p:=b) (l:=e))
  have e := toldNative.station.supply (n:=total) (l:=fun _=>0) (fun x => by rw [space,rfield]; have := lim x; omega)
  have all := p.twice (d.twice (g.twice (e.twice z)))
  simp only [space,rfield] at all
  exact all

end Ticket
end InterchangeROMBinary

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryBudget
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charges of the padded native rectangle in the binary geometry

The two moving axes each expand by at most one factor of the selected
radix. The numerical coefficient absorbs those factors and the unary
encoding of that radix, while the polynomial degree stays uniform.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary.Ticket

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom

open _root_.OAI.Computability.NearSquareRoot.InterchangePayload (room_bounded)

theorem dense_count (x : Ticket) : x.rows.count = x.grid.denseVolume := by
  change ((layout x.P).cart ((line 2 x.n).cart ((layout x.G).cart
    ((line 2 x.n).cart (layout x.B))))).count = _
  simp only [Series.count_cart]
  rw [lineSize]
  simp only [space,grid,BinaryHalo.Shape.denseVolume]
  ring

theorem total_bound (x : Ticket) : x.total ≤ x.b^2*x.rows.count := by
  have h := (width_bounds x.radix_ok x.n).2.2.2
  rw [dense_count]
  change room x.P*(x.b^x.e)*room x.G*(x.b^x.e)*room x.B ≤
    x.b^2*(room x.P*(2^x.n)*room x.G*(2^x.n)*room x.B)
  calc
    _ ≤ room x.P*(x.b*2^x.n)*room x.G*(x.b*2^x.n)*room x.B := by gcongr
    _ = _ := by ring

/-- The chosen padding suffices for the thickness condition even when the
original payload is empty. -/
theorem pad_thick (k : ℕ) (x : Ticket) : (Nat.log 2 x.total+1)^k ≤ pad k x := by
  have p := room_bounded x.b x.P (fun d hd => (x.admissible d (by simp [hd])).2.trans x.large)
  have g := room_bounded x.b x.G (fun d hd => (x.admissible d (by simp [hd])).2.trans x.large)
  have z := room_bounded x.b x.B (fun d hd => (x.admissible d (by simp [hd])).2.trans x.large)
  have card : x.total ≤ x.b^(digitCount x) := by
    simp only [grid,total,BinaryHalo.Shape.volume,digitCount,pow_add]
    gcongr
  have exp : x.total ≤ 2^(x.b*digitCount x) := by
    rw [pow_mul]
    exact card.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have lg := Nat.log_mono_right (b:=2) exp
  rw [Nat.log_pow (by decide)] at lg
  exact Nat.pow_le_pow_left (Nat.succ_le_succ lg) _

theorem tape_length (l : Tape) : l.length ≤ size (shape l) := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [List.length_cons,shape_cons,size_cons]; omega

theorem digits_le (x : Ticket) : digitCount x ≤ x.description.count := by
  have p := tape_length x.P
  have g := tape_length x.G
  have z := tape_length x.B
  have e := (width_bounds x.radix_ok x.n).2.1
  change x.P.length + x.e + x.G.length + x.e + x.B.length ≤ size (tally x.n) +
    (size (shape x.P)+(size (shape x.G)+size (shape x.B)+1)+1)+1
  rw [size_tally,tally_length]
  change x.e ≤ x.n+1 at e
  omega

theorem pad_bound (k : ℕ) (x : Ticket) :
    pad k x ≤ (2*x.b+3)^k*(x.description.count+1)^k := by
  rw [← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  have h := Nat.mul_le_mul_left x.b (digits_le x)
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  omega

theorem compact_bound (x : Ticket) :
    size x.compact+1 ≤ (2*x.b+3)*(x.description.count+1) := by
  change size (tally x.b)+x.description.count+1+1 ≤ _
  rw [size_tally,tally_length,Nat.mul_add,Nat.mul_one,Nat.add_mul]
  omega

theorem native_budget (k D : ℕ) (hk : k≤D) (x : Ticket) :
    x.total * (pad k x + x.w + 1) ≤ coefficient x.b D * x.toPacket.mass D := by
  let A := (2*x.b+3)^D
  let H := (x.description.count+1)^D
  have p := (pad_bound k x).trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega : 0<2*x.b+3) hk)
    (Nat.pow_le_pow_right (Nat.succ_pos _) hk))
  rw [Nat.add_comm (pad k x) x.w]
  change x.total*(x.w+pad k x+1) ≤ (x.b^2*(A+1))*(x.rows.count*(x.w+H))
  exact
    absorb x.rows.count x.total x.w H (pad k x) A (x.b^2) (total_bound x) p
      (Nat.pow_pos (Nat.succ_pos _))

theorem adapter_budget (t D : ℕ) (ht : t≤D) (x : Ticket) :
    ⌈mass regime total (fun x => x.w) t x⌉₊ ≤ coefficient x.b D*x.toPacket.mass D := by
  have c : (size x.compact+1)^t ≤ (2*x.b+3)^D*(x.description.count+1)^D := by
    rw [← Nat.mul_pow]
    exact (Nat.pow_le_pow_left (compact_bound x) t).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.succ_pos _)) ht)
  have high := absorb x.rows.count x.total x.w _ ((size x.compact+1)^t) _
    (x.b^2) (total_bound x) c (Nat.pow_pos (Nat.succ_pos _))
  have low : x.total*(x.w+(size x.compact+1)^t) ≤ coefficient x.b D*x.toPacket.mass D :=
    (Nat.mul_le_mul_left x.total (Nat.le_succ _)).trans high
  apply Nat.ceil_le.mpr
  simpa only [mass,regime,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one] using
    (Nat.cast_le.mpr low : ((x.total*(x.w+(size x.compact+1)^t):ℕ):ℝ) ≤ _)

/-- The native recursive clock uses the native field width, which also
covers a zero-width binary packet using one digit. -/
theorem native_time (k D : ℕ) (hk : k≤D) (ρ : ℝ) (hρ : 0≤ρ) (x : Ticket) :
    ⌈((x.total*(pad k x+x.w+1):ℕ):ℝ)*(x.e:ℝ)^ρ⌉₊ ≤
      coefficient x.b D*time ρ (x.toPacket.mass D) x.n := by
  have V := native_budget k D hk x
  have width := (width_bounds x.radix_ok x.n).2.1
  have expon : (x.e:ℝ)^ρ ≤ ((x.n+1:ℕ):ℝ)^ρ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast width) hρ
  have value := mul_le_mul (Nat.cast_le.mpr V : ((x.total*(pad k x+x.w+1):ℕ):ℝ) ≤ _)
    expon (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  apply Nat.ceil_le.mpr
  calc
    _ ≤ ((coefficient x.b D*x.toPacket.mass D:ℕ):ℝ)*((x.n+1:ℕ):ℝ)^ρ := value
    _ = (coefficient x.b D:ℝ)*((x.toPacket.mass D:ℝ)*((x.n+1:ℕ):ℝ)^ρ) := by rw [Nat.cast_mul,mul_assoc]
    _ ≤ (coefficient x.b D:ℝ)*(time ρ (x.toPacket.mass D) x.n:ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
    _ = _ := (Nat.cast_mul ..).symm

theorem mass_le_time (D : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (x : Ticket) :
    x.toPacket.mass D ≤ time ρ (x.toPacket.mass D) x.n := by
  have rate : (1:ℝ) ≤ ((x.n+1:ℕ):ℝ)^ρ :=
    Real.one_le_rpow (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le x.n)) hρ
  have bound := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (x.toPacket.mass D)) rate
  exact_mod_cast bound.trans (Nat.le_ceil _)

end InterchangeROMBinary.Ticket

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHaloRip
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.BinaryHalo.instDecidableOccupied _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging halo adapter tasks to the compact binary header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary.Ticket

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

theorem positive_total (x : Ticket) : 0 < x.total := by
  obtain ⟨hP,hbin,hG,hB,hde⟩ := grid_good x
  have hE : 0 < x.grid.E := hbin.trans_le hde
  change 0 < x.grid.P*x.grid.E*x.grid.G*x.grid.E*x.grid.B
  positivity

theorem halo_budget {k C : ℕ} {w : Ticket → ℕ}
    (hw : ∀ x, w x ≤ C*(x.w+pad k x+1)) :
    ∃ m K : ℕ, ∀ x : Ticket, (((x.total+1)*(w x+1):ℕ):ℝ)+1 ≤
      (K:ℝ)*mass regime total (fun x => x.w) m x := by
  obtain ⟨m,D,hD⟩ := Regime.Small.extent (has_pad k)
  refine ⟨m,2*(C*(D+2)+1)+1,fun x => ?_⟩
  have hp := hD x
  change size (tally (pad k x)) ≤ D*(regime.scale x+1)^m at hp
  rw [size_tally,tally_length] at hp
  let H := (regime.scale x+1)^m
  have hH : 0 < H := Nat.pow_pos (Nat.succ_pos _)
  have hpad : pad k x ≤ D*H := by dsimp [H]; omega
  have u := row_charge (positive_total x) hH hpad (hw x)
  dsimp only [mass]
  exact_mod_cast u

/-- A scan whose records have the padded width fits the original binary Rip budget.
The input volume is supplied by its producer; the task itself bounds the output. -/
theorem halo_task_rip {k C : ℕ} {w : Ticket → ℕ} {p q : Ticket → Tree}
    (hw : ∀ x, w x ≤ C*(x.w+pad k x+1)) (hin : Alive regime total (fun x => x.w) p)
    (task : Task (fun x => (x.total+1)*(w x+1)) p q) : Rip regime total (fun x => x.w) p q := by
  obtain ⟨m,K,h⟩ := halo_budget hw
  obtain ⟨l,hi⟩ := hin
  let M := mass regime total (fun x => x.w) (l+m)
  have old : Carries M p p := hi.larger (mass_le (by omega))
  refine ⟨l+m, ⟨⟨old.budget, _, task, K, fun x => (h x).trans ?_⟩, old.small⟩⟩
  exact mul_le_mul_of_nonneg_left (mass_le (by omega : m ≤ l+m) x) (Nat.cast_nonneg K)

/-- A native reply of bounded total size can be carried into the cropping pass. -/
theorem halo_alive {k C C' : ℕ} (w : Ticket → ℕ) (hw : ∀ x, w x ≤ C*(x.w+pad k x+1))
    {p : Ticket → Tree} (hs : ∀ x, (p x).count ≤ C'*((x.total+1)*(w x+1)+1)) :
    Alive regime total (fun x => x.w) p := by
  obtain ⟨m,K,h⟩ := halo_budget hw
  refine ⟨m,Carries.idles (unit_mass positive_total _) ⟨C'*K, fun x => ?_⟩⟩
  calc
    _ ≤ (C':ℝ)*((((x.total+1)*(w x+1):ℕ):ℝ)+1) := by exact_mod_cast hs x
    _ ≤ (C':ℝ)*((K:ℝ)*mass regime total (fun x => x.w) m x) :=
      mul_le_mul_of_nonneg_left (h x) (Nat.cast_nonneg C')
    _ = _ := by rw [Nat.cast_mul,mul_assoc]

end InterchangeROMBinary.Ticket

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHaloAuto
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Automatic filling from the first binary stock record -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary.Ticket
open IntegerMultiplication Code Strip Strip.Dims Loom Adic
open BinaryHalo CommonRegisters Space BoxMaskedRecords

noncomputable section

noncomputable abbrev DenseKey (x : Ticket) := SpanKey x.P x.G x.B (Block 2 x.n)
noncomputable abbrev HaloKey (x : Ticket) := SpanKey x.P x.G x.B (Block x.b x.e)
noncomputable abbrev haloStock (x : Ticket) := stock x.b x.P x.G x.B x.e

variable (f : (x : Ticket) → DenseKey x → Tree) (w : Ticket → ℕ)
variable (sized : ∀ x i, (f x i).count ≤ w x)

noncomputable def autoCost (x : Ticket) := scanVolume x.total (w x)

end
end InterchangeROMBinary.Ticket

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryRequest
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A canonical native request for each binary interchange packet -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary.Ticket

open IntegerMultiplication Code Strip Strip.Dims Loom Adic
open NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request

noncomputable section

noncomputable def recordTree (k : ℕ) (x : Ticket) (a : DenseKey x) :=
  send (InterchangeBeadConvert.padded (pad k x) (x.bits a))

noncomputable def recordSize (k : ℕ) (x : Ticket) := 4*(pad k x+x.w+1)

theorem recordTree_size (k : ℕ) (x : Ticket) (a : DenseKey x) :
    (recordTree k x a).count ≤ recordSize k x := by
  simpa only [recordTree,recordSize,x.exactWidth] using InterchangeBeadConvert.size_padded (pad k x) (x.bits a)

noncomputable def rawMass (t : ℕ) (x : Ticket) := ⌈mass regime total (fun x => x.w) t x⌉₊

end
end InterchangeROMBinary.Ticket

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryParts
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed programs around the selected native radix command

The outer header is saved while the native command is running. Both adapters
are single programs for all radices, geometries and payloads, at each fixed
thickness exponent of the native stage.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary.Ticket

open IntegerMultiplication Code Strip Strip.Dims Loom Adic
open NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
open NearSquareRoot.PhysicalWalsh

noncomputable section

noncomputable abbrev rateRows := total
noncomputable abbrev rowWidth := fun x : Ticket => x.w

theorem dense_station : Station regime (fun x : Ticket => x.rows) := by
  let s := terminal (p:=2) (by decide) (fun x : Ticket => x.n) has_n
  exact toldP.station.product (s.product (toldG.station.product (s.product toldB.station)))

end
end InterchangeROMBinary.Ticket

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrame
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single finite-control kernel for splitting a recursive request header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFrame

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic IntegerMultiplication.Staff
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMAddress

noncomputable abbrev Input := Spec × Header

/-- Branch on the width in the physical request. -/
noncomputable def internal (x : Input) : Bool := decide (x.1.2.length < x.2.1.length)

@[fun_prop] theorem internal_easy : Easy internal :=
  (show Easy (fun x : Input => (x.1.2,x.2.1)) from by fun_prop).compose Iter.small_easy

noncomputable def remaining (x : Input) := (cutLists (tally 1,x.2.1)).2

@[fun_prop] theorem remaining_poly : Poly remaining :=
  ((easy_cut (show Easy (fun x : Input => (tally 1,x.2.1)) from by fun_prop)).sndCompose).poly

noncomputable def division (x : Input) := quot (remaining x,x.1.2)

@[fun_prop] theorem division_poly : Poly division :=
  (remaining_poly.pair (by fun_prop)).compose stable_q

noncomputable def word (x : Tally × Tally) := x.1.map fun _ => x.2

@[fun_prop] theorem word_poly : Poly word := Packed.chamber

noncomputable def middle (x : Input) := copies (x.1.2,word ((division x).1,x.1.1))

@[fun_prop] theorem middle_poly : Poly middle := by
  unfold middle
  exact ((by fun_prop : Poly (fun x : Input => x.1.2)).pair
    ((division_poly.fstCompose.pair (by fun_prop)).compose word_poly)).compose copies_poly

noncomputable def lastWord (x : Input) := word ((division x).2,x.1.1)

@[fun_prop] theorem last_poly : Poly lastWord :=
  (division_poly.sndCompose.pair (by fun_prop)).compose word_poly

attribute [local fun_prop] Easy.append

/-- Short leading-field swap, short trailing-field swap, and the remaining
long-field stage, in their order of execution. -/
noncomputable def split (x : Input) : Header × Header × Header :=
  let beforeTail := [x.1.1] ++ middle x
  let afterHead := middle x ++ lastWord x
  let P := x.2.2.1
  let G := x.2.2.2.1
  let B := x.2.2.2.2
  ((tally 1,P,afterHead ++ G,afterHead ++ B),
   ((division x).2,P ++ beforeTail,G ++ beforeTail,B),
   ((division x).1,P ++ [x.1.1],lastWord x ++ (G ++ [x.1.1]),lastWord x ++ B))

theorem glue {X A : Type} [Codec X] [Codec A] {f g : X → List A}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => f x ++ g x) :=
  (hf.pair hg).compose Easy.append.poly

attribute [local fun_prop] glue

@[fun_prop] theorem split_poly : Poly split := by
  unfold split
  fun_prop (disch := assumption)

@[simp] theorem internal_header (b n : ℕ) (a : Request b) :
    internal ((tally b,tally n),header a.width a.before a.between a.after_) =
      decide (n < a.width) := by simp [internal,header]

end InterchangeROMFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinarySelectedCore
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native thick requests in a selected family of binary rectangle programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary.Selected

open IntegerMultiplication Code Strip
open InterchangeAddress Request PhysicalWalsh CommonRegisters GeneratorSyntax

/-- Native certificate on every packed request with the common thickness
degree. The alphabet characteristic and the native radix can vary separately. -/
noncomputable def Native (b p k : ℕ) (ρ : ℝ) (c : Cmd) :=
  InterchangeROMRecursion.Certified c
    (fun x : ThickRequest (b:=b) (Packed (fun z : ZMod p => InterchangeROMTable.numeral z.val)) k =>
      ⌈(x.val.recordVolume:ℝ)*(x.val.width:ℝ)^ρ⌉₊)
    (fun x => x.val.recordVolume) (fun x => (job b).issue x.val) (fun x => (job b).reply x.val)

noncomputable abbrev adapterMass (t : ℕ) (x : Ticket) := ⌈mass Ticket.regime Ticket.total (fun y => y.w) t x⌉₊

theorem relax {I : Type} {time space T S : I → ℕ} {u v : I → Tree} {c : Cmd}
    (h : ClosedRuns c time space u v) (K : ℕ)
    (ht : ∀ i, time i ≤ K*T i) (hs : ∀ i, space i ≤ K*S i) : ClosedRuns c T S u v := by
  apply EffectiveBoundedTask.Runs.bound h (K+1) (K+1) <;>
    intro i <;> rw [Nat.succ_mul,Nat.mul_succ] <;> have := ht i <;> have := hs i <;> omega

end InterchangeROMBinary.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeaf
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stable class routing for a variable-radix leaf interchange -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeaf

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic NearSquareRoot.InterchangeAddress
  NearSquareRoot.InterchangeROMAddress

theorem one_lane {P A G B V : Type} (p : Series P) (d : Series A) (g : Series G)
    (b : Series B) (tag : A → A → ℕ) (k : ℕ) (u w : A)
    (hk : ∀ x y, tag x y = k ↔ x = u ∧ y = w)
    (v : P × A × G × A × B → V) :
    Ribbon.read k ((p.cart (d.cart (g.cart (d.cart b)))).tab
      fun x => (tag x.2.1 x.2.2.2.1,v x)) =
      (p.tab fun i => (g.tab fun j => b.tab fun t => v (i,u,j,w,t)).flatten).flatten := by
  classical
  have bottom (i : P) (x : A) (j : G) :
      Ribbon.read k ((d.cart b).tab fun y => (tag x y.1,v (i,x,j,y))) =
        if x=u then b.tab (fun t => v (i,u,j,w,t)) else [] := by
    rw [read_product]
    simp_rw [uniform,hk]
    by_cases hit : x = u
    · subst x
      simp only [true_and,ite_true, if_true]
      exact select d w _
    · simp [hit,Series.tab]
  have mid (i : P) (x : A) :
      Ribbon.read k ((g.cart (d.cart b)).tab
        fun z => (tag x z.2.1,v (i,x,z))) =
          if x=u then (g.tab fun j => b.tab fun t => v (i,u,j,w,t)).flatten else [] := by
    rw [read_product]
    simp_rw [bottom]
    by_cases hit : x=u <;> simp [hit,Series.tab]
  rw [read_product]
  congr 1
  apply congrArg (p.tab)
  funext i
  rw [read_product]
  simp_rw [mid]
  exact select d u _

/-- Source labels use the two field ranks in their original order. After the
swap the labels occur in the opposite order, and every class retains its
complete prefix, gap and suffix sequence. -/
noncomputable def rows {b : ℕ} (a : Request b) : InterchangeROMColors.Rows where
  source := a.rows.tab fun z => (color (line b a.width) z.2.1 z.2.2.2.1,a.contents z)
  target := a.rows.tab fun z => (color (line b a.width) z.2.2.2.1 z.2.1,
    a.contents (swapper _ _ _ z))
  lengths := by simp
  lanes k := by
    let d := line b a.width
    by_cases known : ∃ u v, color d u v = k
    · obtain ⟨u,v,eq⟩ := known
      subst k
      have f := one_lane (layout a.before) d (layout a.between) (layout a.after_)
        (color d) (color d u v) u v (fun x y => color_inj d x y u v) a.contents
      have g := one_lane (layout a.before) d (layout a.between) (layout a.after_)
        (fun x y => color d y x) (color d u v) v u
        (fun x y => (color_inj d y x u v).trans and_comm)
        (a.contents ∘ swapper _ _ _)
      exact f.trans g.symm
    · exact (no_lane a.rows _ a.contents k (fun x h => known ⟨x.2.1,x.2.2.2.1,h⟩)).trans
        (no_lane a.rows _ (a.contents ∘ swapper _ _ _) k
          (fun x h => known ⟨x.2.2.2.1,x.2.1,h⟩)).symm

/-- The complete ordinal class catalog in row-major order. -/
noncomputable def batch {b : ℕ} (a : Request b) : InterchangeROMColors.Batch where
  toRows := rows a
  colors := (ranks (line b a.width).count).tab label
  distinct := (ranks _).nodup.map (label_injective _)
  covers := by
    rintro z hz
    obtain ⟨x,rfl⟩ := (a.rows.elements _ z).mp hz
    exact ((ranks _).elements _ _).mpr
      ⟨((line b a.width).index x.2.2.2.1,(line b a.width).index x.2.1),rfl⟩

@[simp] theorem original {b : ℕ} (a : Request b) :
    send (batch a).values = stripe a.rows a.contents := by
  simp [batch,InterchangeROMColors.Rows.values,rows,Series.tab,Function.comp_def]

@[simp] theorem permuted {b : ℕ} (a : Request b) :
    send (batch a).answer = (Request.job b).reply a := by
  change _ = stripe a.rows (a.contents ∘ swapper _ _ _)
  simp [batch,InterchangeROMColors.Rows.answer,rows,Series.tab,Function.comp_def]

end InterchangeROMLeaf

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrontBound
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A uniform clock for the native interchange prelude_ -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFront

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeROMFrame
  NearSquareRoot.InterchangeROMRecursion

noncomputable abbrev digit {p : ℕ} (x : ZMod p) := InterchangeROMTable.numeral x.val

end InterchangeROMFront

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFamily
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected native interchange codes at every requested exponent -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFamily

open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.Interchange
  InterchangeAddress InterchangeAddress.Request InterchangeROMFrame InterchangeROMRecursion
  CommonRegisters GeneratorSyntax

noncomputable abbrev valid (x : Template.Data) := Packed (b:=x.b) (@InterchangeROMFront.digit x.p)
noncomputable abbrev Cases (x : Template.Data) (degree : ℕ) := ThickRequest (valid x) degree

/-- The physical run of a specified program and a specified numerical
template. The ground-field modulus is the actual selected prime. -/
noncomputable def Executes (j : ℕ) (x : Template.Data) (degree : ℕ) (program : Cmd) : Prop :=
  Certified program
    (fun i : Cases x degree =>
      ⌈(i.val.recordVolume : ℝ)*(i.val.width : ℝ)^Generator.targetExponent j⌉₊)
    (fun i => i.val.recordVolume)
    (fun i => (job x.b).issue i.val) (fun i => (job x.b).reply i.val)

end InterchangeROMFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateNativeFiles
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The midpoint rectangle and address-router files on the common arithmetic tuples -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters

open IntegerMultiplication Code Adic Strip Loom GeneratorSyntax CommonRegisters Controlled
open PositionProgram Filter

/-- The degree of the charged rectangle packet and the register file are common
to all exponents. The rectangle command takes only the exponent index. -/
structure NativeFiles where
  degree : ℕ
  registers : ℕ
  rectangle : ℕ → Cmd
  effective : GeneratorSyntax.Effective ltr rectangle
  within : ∀ j, Within registers (rectangle j)
  physical : ∀ j, InterchangeROMBinary.RectPhysical (rectangle j) (Generator.midExponent j) degree

namespace NativeFiles

noncomputable abbrev rectangleFile (r : NativeFiles) (p : Guess) := r.rectangle (exponent p)

theorem contract (r : NativeFiles) (j : ℕ) : Controlled.Effective.rectContract (r.rectangle j) (Generator.midExponent j) :=
  ⟨r.degree,r.physical j⟩

end NativeFiles
end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end


