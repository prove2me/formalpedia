-- Prove2me | Definitions.hex_f6.hex_bd.Def_OAIQ684N024
-- name    : OAIQ684N024
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:46:23.254643+00:00
-- url     : https://prove2.me/theorems/f6bd6fd3-338e-5641-ba3c-35a8179fa0b0
-- title:
--   Definitions bundle OAIQ684N024 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 347 declarations of OpenAI's Lean: 250 definitions, 5 inductive types or structures, 1 instance and 91 theorems. The definitions and types are `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Half.after`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Half.afterStage`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Half.before`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Half.beforeStage`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Half.forest`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Half.key`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Half.original`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.current`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.packedRows`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.slot`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.step`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.PermutationMeasurements`, `OAI.Computability.NearSquareRoot.FixedLayer.NativeMeasured`, `OAI.Computability.NearSquareRoot.FixedLayer.PermutationBatch.array`, `OAI.Computability.NearSquareRoot.FixedLayer.PlacedBatchFamily`, `OAI.Computability.NearSquareRoot.FixedLayer.batchArray`, `OAI.Computability.NearSquareRoot.FixedLayer.generateTicket`, `OAI.Computability.NearSquareRoot.FixedLayer.passDirectory`, `OAI.Computability.NearSquareRoot.FixedLayer.programOfRows`, `OAI.Computability.NearSquareRoot.FixedLayer.recordStep`, `OAI.Computability.NearSquareRoot.FixedPoint.headerCost`, `OAI.Computability.NearSquareRoot.FixedPoint.phasePassReply`, `OAI.Computability.NearSquareRoot.FixedPoint.phaseStreamRecords`, `OAI.Computability.NearSquareRoot.FixedPoint.phaseTablePacket`, `OAI.Computability.NearSquareRoot.FixedPoint.phaseTableSeed`, `OAI.Computability.NearSquareRoot.FixedPoint.phaseTicketRegime`, `OAI.Computability.NearSquareRoot.FixedPoint.prefixAfter`, `OAI.Computability.NearSquareRoot.FixedPoint.rawPhasePacket`, `OAI.Computability.NearSquareRoot.FixedPoint.scaledLayerRecords`, `OAI.Computability.NearSquareRoot.FixedPoint.tensorPassQuery`, `OAI.Computability.NearSquareRoot.FixedPoint.tensorTableQuery`, `OAI.Computability.NearSquareRoot.Interchange.AddressROM.cap`, `OAI.Computability.NearSquareRoot.Interchange.AddressROM.chartEquiv`, `OAI.Computability.NearSquareRoot.Interchange.AddressROM.instructions`, `OAI.Computability.NearSquareRoot.Interchange.AddressROM.layout`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.catalog`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.chartFactor`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.literalStageCharge`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.moveCmd`, `OAI.Computability.NearSquareRoot.Interchange.Template.Data.moveWeight` and 215 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `NearSquareRoot_FixedCandidateCRTEffectiveSweep`, `NearSquareRoot_FixedCandidateCRTHalfStageModel`, `NearSquareRoot_FixedCandidateCRTKernelCases`, `NearSquareRoot_FixedCandidateCRTNative`, `NearSquareRoot_FixedCandidateCRTRouting`, `NearSquareRoot_FixedCandidatePermutationMeasurements`, `NearSquareRoot_FixedLayerEffectiveSweep`, `NearSquareRoot_FixedLayerPermutationRunDataEffective`, `NearSquareRoot_FixedLayerPlan`, `NearSquareRoot_FixedLayerSetup`, `NearSquareRoot_InterchangeCalls`, `NearSquareRoot_InterchangeROMAddressAffineProgram`, `NearSquareRoot_InterchangeROMBankNative`, `NearSquareRoot_InterchangeROMFamily`, `NearSquareRoot_InterchangeROMFamilyComponents`, `NearSquareRoot_InterchangeROMOuterCompile`, `NearSquareRoot_InterchangeROMOuterGeometry`, `NearSquareRoot_InterchangeROMOuterNative`, `NearSquareRoot_InterchangeROMRepairPhysicalSelected`, `NearSquareRoot_InterchangeROMRepairPhysicalSelectedLeafStep`, `NearSquareRoot_InterchangeROMRepairPhysicalSelectedRelease`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBankConcrete`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBankLedger`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepConcrete`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepNative`, `NearSquareRoot_InterchangeROMStageComplete`, `NearSquareRoot_InterchangeROMStageLedger`, `NearSquareRoot_InterchangeROMStageMoves`, `NearSquareRoot_InterchangeROMStageQuote`, `NearSquareRoot_InterchangeROMStageSelectBank`, `NearSquareRoot_InterchangeROMStageSelectBudget`, `NearSquareRoot_InterchangeROMStageSelectFactor`, `NearSquareRoot_InterchangeROMStageSelectWord`, `NearSquareRoot_InterchangeROMStageSelectWordBound`, `NearSquareRoot_InterchangeROMStageSelectWordState`, `NearSquareRoot_InterchangeROMStageSelectWordUniform`, `NearSquareRoot_InterchangeROMStageStep`, `NearSquareRoot_InterchangeROMStageTape`, `NearSquareRoot_InterchangeROMStageVerifyCost`, `NearSquareRoot_InterchangeROMStageVerifyLayout`, `NearSquareRoot_InterchangeROMStageVerifyPayload`, `NearSquareRoot_InterchangeROMStageVerifyPrice`, `NearSquareRoot_InterchangeROMStageVerifySelected`, `NearSquareRoot_InterchangeROMStageVerifyTemplate`, `NearSquareRoot_InterchangeROMStageVerifyTrajectory`, `NearSquareRoot_InterchangeVerifiedAtlas`, `NearSquareRoot_PhysicalWalshBoundary`, `NearSquareRoot_PhysicalWalshCompileDispatchPlans`, `NearSquareRoot_PhysicalWalshCompileElementaryAgenda`, `NearSquareRoot_PhysicalWalshCompileElementaryCharge`, `NearSquareRoot_PhysicalWalshCompileElementaryGraded`, `NearSquareRoot_PhysicalWalshCompileElementaryRelease`, `NearSquareRoot_PhysicalWalshCompileGrade`, `NearSquareRoot_PhysicalWalshCompileInteriorEnds`, `NearSquareRoot_PhysicalWalshCompileInteriorFrame`, `NearSquareRoot_PhysicalWalshCompileInteriorHeader`, `NearSquareRoot_PhysicalWalshCompileInteriorNative`, `NearSquareRoot_PhysicalWalshCompileInteriorNativeFamily`, `NearSquareRoot_PhysicalWalshCompileInteriorRectangleStage`, `NearSquareRoot_PhysicalWalshCompileNode`, `NearSquareRoot_PhysicalWalshCompileNodeQualitative`, `NearSquareRoot_PhysicalWalshCompileRect`, `NearSquareRoot_PhysicalWalshCompileSwapKeys`, `NearSquareRoot_PhysicalWalshCompileSwapLiteral`, `NearSquareRoot_PhysicalWalshCompileSwapPadded`, `NearSquareRoot_PhysicalWalshCompileSwapRulers`, `NearSquareRoot_PhysicalWalshCompileSwapStage`, `NearSquareRoot_PhysicalWalshCompileSwapUpper`, `NearSquareRoot_PhysicalWalshCompileXorRoute`, `NearSquareRoot_PhysicalWalshCompileXorSwap`, `NearSquareRoot_PhysicalWalshEffectiveHeaders`, `NearSquareRoot_PhysicalWalshEffectiveRoutes`, `NearSquareRoot_PhysicalWalshEffectiveRoutesJoint`, `NearSquareRoot_PhysicalWalshEffectiveRoutesNative`, `NearSquareRoot_PhysicalWalshElementaryPrefix`, `NearSquareRoot_PhysicalWalshElementaryRouter`, `NearSquareRoot_PhysicalWalshElementaryStages`, `NearSquareRoot_PhysicalWalshFrontClock`, `NearSquareRoot_PhysicalWalshFrontNamed`, `NearSquareRoot_PhysicalWalshFrontSquare`, `NearSquareRoot_PhysicalWalshFrontSquareJoint`, `NearSquareRoot_PhysicalWalshFrontSquareSelector`, `NearSquareRoot_PhysicalWalshGatherMask`, `NearSquareRoot_PhysicalWalshGatherProgram`, `NearSquareRoot_PhysicalWalshGrouped`, `NearSquareRoot_PhysicalWalshGroupedCommand`, `NearSquareRoot_PhysicalWalshGroupedFixed`, `NearSquareRoot_PhysicalWalshNodeConjugate`, `NearSquareRoot_PhysicalWalshNodeSwapBits`, `NearSquareRoot_PhysicalWalshNodeSwapRouter`, `NearSquareRoot_PhysicalWalshOdd`, `NearSquareRoot_PhysicalWalshOddCoordinates`, `NearSquareRoot_PhysicalWalshPaddingCommand`, `NearSquareRoot_PhysicalWalshPieceBudget`, `NearSquareRoot_PhysicalWalshPositionCloth`, `NearSquareRoot_PhysicalWalshPositionCommand`, `NearSquareRoot_PhysicalWalshRouterClock`, `NearSquareRoot_PhysicalWalshSequence`, `NearSquareRoot_PhysicalWalshSwapData`, `NearSquareRoot_PhysicalWalshSwapPrefix`, `NearSquareRoot_PhysicalWalshSwapPrefixCommand`, `NearSquareRoot_PhysicalWalshSwapRulers`, `NearSquareRoot_PhysicalWalshSweep`, `NearSquareRoot_PhysicalWalshXorCanonical`, `NearSquareRoot_PhysicalWalshXorCodecCommand`, `NearSquareRoot_PhysicalWalshXorDusk`, `NearSquareRoot_PhysicalWalshXorDuskCommand`, `NearSquareRoot_PhysicalWalshXorDuskTotal`, `NearSquareRoot_PhysicalWalshXorForestCommand`, `NearSquareRoot_PhysicalWalshXorGateCommand`, `NearSquareRoot_PhysicalWalshXorGateTotal`, `NearSquareRoot_PhysicalWalshXorInterior`, `NearSquareRoot_PhysicalWalshXorInteriorHeader`, `NearSquareRoot_PhysicalWalshXorNativeCommand`, `NearSquareRoot_PhysicalWalshXorNativeStage`, `NearSquareRoot_PhysicalWalshXorOpcodeCommand`, `NearSquareRoot_PhysicalWalshXorRowData`, `NearSquareRoot_PhysicalWalshXorRowTotal`, `NearSquareRoot_PhysicalWalshXorStageWorld`, `NearSquareRoot_PrecisionCarry`, `NearSquareRoot_PrecisionEffectiveTemplate`, `NearSquareRoot_PrecisionGridStreamTask`, `NearSquareRoot_PrecisionGridTableInput`, `NearSquareRoot_PrecisionLayerReadout`, `NearSquareRoot_PrecisionMixedPass`, `NearSquareRoot_PrecisionPhaseTicket`, `NearSquareRoot_PrecisionTensorPass`, `NearSquareRoot_ProductRecovery`, `NearSquareRoot_ScheduleStagingLiteral`, `NearSquareRoot_SynchronizedBatchDecode`, `NearSquareRoot_SynchronizedBatchSlotProduct`, `NearSquareRoot_SynchronizedBatchWordSemantics`, `NearSquareRoot_SynchronizedBoxDecode`, `NearSquareRoot_SynchronizedFixedSemantics`, `NearSquareRoot_SynchronizedInternalRouting`, `NearSquareRoot_SynchronizedPermutationSweepBeads`, `NearSquareRoot_SynchronizedPermutationSweepDispatch`, `NearSquareRoot_SynchronizedPermutationSweepEffectivePlaced`, `NearSquareRoot_SynchronizedPermutationSweepEffectiveTicket`, `NearSquareRoot_SynchronizedPermutationSweepEmit`, `NearSquareRoot_SynchronizedPermutationSweepTicket`, `NearSquareRoot_SynchronizedProductWord`.
--
--   **Imports.** It imports the published bundles `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002` and `Def_OAIQ684E003`; the bundles `OAIQ684N018`, `OAIQ684N020` and `OAIQ684N021` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N025`, `OAIQ684N026`, `OAIQ684N033`, `OAIQ684N034` and `OAIQ684N036`; the statements `OAI_Computability_NearSquareRoot_FixedCandidate_eval_output`, `OAI.Computability.NearSquareRoot.FixedCandidate.eval_output_q684`, `OAI_Computability_NearSquareRoot_FixedCandidate_readout`, `OAI.Computability.NearSquareRoot.FixedCandidate.readout_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_effectivePermutationFromBatchesAt`, `OAI.Computability.NearSquareRoot.FixedLayer.effectivePermutationFromBatchesAt_q684`, `OAI_Computability_NearSquareRoot_InterchangeROMFamily_NativeFamily_ofComponents`, `OAI.Computability.NearSquareRoot.InterchangeROMFamily.NativeFamily.ofComponents_q684`, `OAI_Computability_NearSquareRoot_InterchangeROMRepair_Physical_Selected_routed_open`, `OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.routed_open_q684`, `OAI_Computability_NearSquareRoot_InterchangeROMRepair_Physical_Selected_selected_correction_leafStep`, `OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.selected_correction_leafStep_q684`, `OAI_Computability_NearSquareRoot_PhysicalWalshCompile_Dispatch_midpointWithFor` and `OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.midpointWithFor_q684`; the proofs of `OAI_Computability_NearSquareRoot_FixedCandidate_eval_output`, `OAI.Computability.NearSquareRoot.FixedCandidate.eval_output_q684`, `OAI_Computability_NearSquareRoot_FixedCandidate_readout`, `OAI.Computability.NearSquareRoot.FixedCandidate.readout_q684`, `OAI_Computability_NearSquareRoot_FixedCandidate_spectral_admissible`, `OAI.Computability.NearSquareRoot.FixedCandidate.spectral_admissible_q684`, `OAI_Computability_NearSquareRoot_InterchangeROMFamily_NativeFamily_ofComponents`, `OAI.Computability.NearSquareRoot.InterchangeROMFamily.NativeFamily.ofComponents_q684`, `OAI_Computability_NearSquareRoot_InterchangeROMFamily_exists_native_family`, `OAI.Computability.NearSquareRoot.InterchangeROMFamily.exists_native_family_q684`, `OAI_Computability_NearSquareRoot_InterchangeROMRepair_Physical_Selected_routed_open`, `OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.routed_open_q684`, `OAI_Computability_NearSquareRoot_InterchangeROMRepair_Physical_Selected_selected_correction_leafStep`, `OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.Selected.selected_correction_leafStep_q684`, `OAI_Computability_NearSquareRoot_PhysicalWalshCompile_Dispatch_midpointWithFor` and `OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.midpointWithFor_q684`.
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
import Mathlib.Data.Finset.Lattice.Fold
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
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_38.hex_30.Def_OAIQ684N018
import Definitions.hex_75.hex_44.Def_OAIQ684N020
import Definitions.hex_a4.hex_c7.Def_OAIQ684N021

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCarry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From recovered coefficients to the fixed-width binary product

In radix `2^b`, the carry pass needs just three layers of the P192
`harvest` algorithm when each recovered coefficient fits into `3*b`
bits. The same three-layer program handles every operand and radix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication Code Bits Finset

/-- Encode the recovered words, the radix widths and the required output width. -/
noncomputable def carryPacket {m : ℕ} (n b : ℕ) (words : Fin m → Word) : Tally × Lea.Trigger :=
  (Code.tally (2*n), List.ofFn words, Lea.scale0 m b)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedProductWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed-point arithmetic and the binary product

Given the actual fixed-width forward and adjoint transform records to the stated
accuracy, all remaining functions in the product stage are fixed-width arithmetic
functions. Their returned most-significant-first word has the correct length and value,
including for inputs with leading zeroes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ResidueFourier

open IntegerMultiplication SynchronizedPadding DigitPacking FixedPoint

noncomputable section
variable {d : ℕ}

/-- Padded, scaled-residue order for an MSF input word. -/
noncomputable def residueOperand (a b : Fin d → ℕ) [∀ i, NeZero (a i)] [NeZero (∏ i, a i)]
    (cop : Pairwise fun i j => (a i).Coprime (a j)) (n : ℕ) (x : Bits.Word) :
    EuclideanSpace ℂ (PaddedBox a b) :=
  paddedArray a b (cyclicDigit (unpackDigits (width n) (∏ i, a i) x) ∘ (CRT.scaled a cop).symm)

end
end ResidueFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductRecovery
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From input digits through rounded transform layers to output bits

The input and output of each numerical instruction are arrays of finite P192 records.
For a given forward and adjoint layer program, the per-layer Euclidean error bound
implies correctness of the whole multiplication calculation on each accepted box.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open IntegerMultiplication ResidueFourier SynchronizedPadding FixedPoint DigitPacking

noncomputable section
variable {d : ℕ} (a b : Fin d → ℕ) [∀ i, NeZero (a i)] [NeZero (∏ i, a i)]
variable (cop : Pairwise fun i j => (a i).Coprime (a j))

/-- Write the input digits in scaled CRT order and fill all unused slots with zero
records at the actual binary precision. -/
noncomputable def inputRecords (n : ℕ) (x : Bits.Word) : PaddedBox a b → Record (addressBits n) :=
  let e := CRT.scaled a cop
  let f := unpackDigits (width n) (∏ i, a i) x
  fun i => digitRecord (addressBits n) (zeroExtend (fun j => Fin (b j))
    (fun v => f ((ZMod.finEquiv _).symm (e.symm v))) i)

end
end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionLayerReadout
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical output of the scaled adjoint transform

A forward layer program acts on the two encoded input words. The adjoint acts on
their pointwise fixed-point product, and a fixed-point multiplication rescales
its records by the computed dyadic approximation to the square root of the box
volume. On this bank of records the mask, rounding and carry machine writes the
full binary product.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication Code Bits DigitPacking ResidueFourier SynchronizedPadding
noncomputable section
set_option maxHeartbeats 1400000

section Records

variable {n l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid (addressBits n) l box)
  [∀ i, NeZero (BoxFin.modulus box i)] [NeZero (∏ i, BoxFin.modulus box i)]

/-- Scaled adjoint records on the tape, before the inverse CRT permutation. -/
noncomputable def scaledLayerRecords
    (F J : ProductRecovery.Layers (PaddedBox (BoxFin.modulus box) (BoxFin.padding box)) (addressBits n))
    (x y : Word) : Fin (capacity n) → Record (addressBits n) :=
  let k := addressBits n
  let forward z := F.run (ProductRecovery.inputRecords (BoxFin.modulus box) (BoxFin.padding box) (BoxFin.pairwise hb) n z) F.count
  let product := productArray (forward x) (forward y)
  let adj := J.run product J.count
  let scale := sqrtRecord (fractionBits k) (componentBits k) (boxVolume box)
  fun j => multiply k scale (adj ((BoxFin.recordIndex hb).symm j))

end Records

end
end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTRouting
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ordered physical address changes of both CRT stream passes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code DigitPacking FixedPoint

noncomputable section

variable {n : ℕ} (h : Directory n)

/-- Permutation of flat physical indices performed by one controlled switch layer. -/
noncomputable def slot (inv : Bool) (s : Switch n) : Equiv.Perm (Fin (capacity n)) :=
  let := BoxFin.modulus_neZero h
  ((index h).symm.trans (CRTTable.switchPerm _ _ (fits h) inv s)).trans (index h)

/-- The record at a source index travels with that index. -/
noncomputable def step (inv : Bool) (v : Array n) (s : Switch n) : Array n := v ∘ (slot h inv s).symm

theorem fold_slot (inv : Bool) (x : Fin (capacity n)) :
    (order n inv).foldl (fun y s => slot h inv s y) x = destination h inv x := by
  let := BoxFin.modulus_neZero h
  obtain ⟨z,rfl⟩ := (index h).surjective x
  let a := BoxFin.modulus (box n)
  let w := CRTTable.axisWidth (box n)
  let act := CRTTable.switchPerm a w (fits h) inv
  calc
    _ = index h ((order n inv).foldl (fun y s => act s y) z) :=
      fold_conjugate _ (index h) _ z
    _ = index h ((bif inv then (CRT.paddedPermutation a (fun g => Fin (BoxFin.padding (box n) g))).symm
        else CRT.paddedPermutation a (fun g => Fin (BoxFin.padding (box n) g))) z) :=
      congrArg (index h) (CRTTable.boxSwitches_run h inv z)
    _ = _ := by
      let p := CRT.paddedPermutation a (fun g => Fin (BoxFin.padding (box n) g))
      cases inv
      · exact congrArg (fun x => index h (p x)) ((index h).symm_apply_apply z).symm
      · exact congrArg (fun x => index h (p.symm x)) ((index h).symm_apply_apply z).symm

/-- The complete sweep is the balanced CRT in either direction, including every padded slot. -/
theorem fold_step (inv : Bool) (v : Array n) : (order n inv).foldl (step h inv) v = outcome h inv v := by
  funext y
  have e := fold_scatter (slot h inv) (order n inv) v ((destination h inv).symm y)
  rw [fold_slot,Equiv.apply_symm_apply] at e
  cases inv <;> exact e

end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedInternalRouting
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing a radix stage to the fixed physical half-selector bit -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open IntegerMultiplication Net.Walsh Matrix SynchronizedPair

variable {k : ℕ}

theorem withBit_eq_iff (i : Fin k) (r t : Fin (2 ^ k)) (b c : B) :
    withBit i r b = withBit i t c ↔ b = c ∧ (r = t ∨ partnerRank i r = t) := by
  rw [← sameSpectators_iff]
  constructor
  · intro h
    have dig (j : Fin k) := congrArg (fun x ↦ rankBits x j) h
    simp only [rankBits_withBit] at dig
    exact ⟨by simpa using dig i, fun j hj ↦ by simpa [hj] using dig j⟩
  · rintro ⟨rfl, h⟩
    apply ((Function.LeftInverse.injective (fun u ↦ localV_rankBits (k := k) u)) :
      Function.Injective (rankBits (k := k)))
    funext j
    by_cases hj : j = i
    · simp [rankBits_withBit, hj]
    · simp [rankBits_withBit, hj, h j hj]

/-- Conjugation by the actual address permutation implements the internal
Walsh slot on both halves, with the physical transform always on the same bit. -/
theorem bothHalvesWalsh_route (i : Fin k) :
    bothHalvesWalsh i = (internalRoute i).toPEquiv.toMatrix * physicalHalfWalsh *
      (internalRoute i).symm.toPEquiv.toMatrix := by
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext x y
  simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_symm, physicalHalfWalsh,
    internalRoute_address, halfWalsh, bothHalves_entry,
    radixGateMatrix_butterfly_apply]
  change _ = if withBit i (dilationAddress x).2 (dilationAddress x).1 =
      withBit i (dilationAddress y).2 (dilationAddress y).1 then
    walsh (rankBits (dilationAddress x).2 i) (rankBits (dilationAddress y).2 i) else 0
  have he := withBit_eq_iff i (dilationAddress x).2 (dilationAddress y).2
    (dilationAddress x).1 (dilationAddress y).1
  split_ifs <;> tauto

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedFixedSemantics
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.reverseLeft_inv _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.routeAt_inv _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_kinds _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.routingCode_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Execution of routed opcodes on the physical half selector -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open Matrix SynchronizedLayers SynchronizedPair IntegerMultiplication.Code
open scoped Matrix
noncomputable section

variable {k a : ℕ} [NeZero a]

theorem fixedProd_adj (a k : ℕ) [NeZero a] (w : List Inst) :
    fixedProd a k (adj w) = (fixedProd a k w)ᴴ := by
  induction w with
  | nil => simp [fixedProd, adj]
  | cons x w ih =>
    rw [show adj (x::w) = adj w ++ [flip x] by simp [adj]]
    simpa [fixedProd, fixedProd_flip] using congrArg
      (fun m : Matrix (Ambient k) (Ambient k) ℂ => m * ((fixedSlot a k x).matrix dilationAddress)ᴴ) ih

theorem fixedProd_route (i : Fin k) (arg : Tally) (hi : arg.length = i.val) :
    fixedProd a k [inst 18 arg, inst 10, inst 18 arg] = bothHalvesWalsh i := by
  rw [bothHalvesWalsh_route, internalRoute_symm]
  simp [fixedProd, fixedSlot, orient, fixedBase, inst, Slot.matrix, routeAt, hi,
    i.isLt, physicalHalfWalsh, halfWalsh, mul_assoc]

theorem fixedInst_sound (har : a ≤ 2^k) (x : Inst)
    (hx : x.1.length ∈ phaseTags ∨ x.1.length = 0 ∨ x.1.length = 10 ∨ x.1.length = 14) :
    fixedProd a k (fixedInst (tally k) x) = evalSlot har x := by
  by_cases h : x.1.length = 14
  · have hbase : lowerDecode har 14 x.2.1.length = bitLookup x.2.1.length bothHalvesWalsh := rfl
    simp only [fixedInst, h, ite_true, if_true, tally_length, evalSlot, hbase, bitLookup]
    by_cases hi : x.2.1.length < k
    · simp only [hi, dite_true, ite_true, if_true]
      have hr := fixedProd_route (a := a) (⟨x.2.1.length, hi⟩ : Fin k) x.2.1 rfl
      cases x.2.2 <;> simp [fixedProd_adj, hr]
    · simp [hi, fixedProd]
  · have ht : x.1.length ∈ phaseTags ∨ x.1.length = 0 ∨ x.1.length = 10 := by tauto
    simp [fixedInst, h, fixedProd, fixedSlot, orient_matrix, base_sound har _ _ ht, evalSlot]

/-- The physical fixed-bit program generated from unary k restores this
fiber's normalized Fourier transform and returns every borrowed coordinate. -/
theorem fixedWord_correct (hr : 2*a-1 ≤ 2^k) (har : a ≤ 2^k) :
    ((fixedWord (tally k)).map (fun x => (fixedSlot a k x).matrix dilationAddress)).prod =
      extend (activeFiber har) (normalizedFourier a) := by
  rw [← loweredRestored_correct hr har]
  let w := loweredRestored (tally k)
  change fixedProd a k (w.flatMap (fixedInst (tally k))) = slotProd har w
  have aux (u : List Inst) (hu : ∀ x ∈ u, LoweredTag x.1.length) :
      fixedProd a k (u.flatMap (fixedInst (tally k))) = slotProd har u := by
    induction u with
    | nil => simp [fixedProd, slotProd]
    | cons x u ih =>
      have head := fixedInst_sound har x (hu x List.mem_cons_self)
      have tail := ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))
      simpa [fixedProd, slotProd] using congrArg₂ (· * ·) head tail
  exact aux w (fun _ h => loweredRestored_tag _ h)

end
end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchWordSemantics
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier action of the batched physical block word

A descriptor selects an axis, one of its fifteen batches of spectator fibers,
and an instruction from the restored fixed-bit circuit. Each instruction acts
on all its placed fibers at once and fixes every cell outside that placement.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open Matrix SynchronizedPadding SynchronizedBorrowing ResidueFourier IntegerMultiplication.Code AxisWord

noncomputable section

variable {m : ℕ} (a c k : Fin m → ℕ) [∀ i, NeZero (a i)]
  (spectator : ∀ i, Spectators a c i ≃ Fin (Fintype.card (Spectators a c i)))
  (har : ∀ i, a i ≤ 2 ^ k i) (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * a i)

theorem batch_gate_prod (hwrap : ∀ i, 2 * a i - 1 ≤ 2 ^ k i) (i : Fin m) (b : Fin 15) :
    ((fixedWord (tally (k i))).map (fun x => gateMatrix a c k spectator har hborrow (i,b,x))).prod =
      (batchMatrix (b := Fintype.card (Spectators a c i)) (c := c i) (hborrow i) b
        (extend (rowInclusion (a i) (2 * 2 ^ k i - a i)) (normalizedFourier (a i)))).submatrix
          (axisLayout a c spectator i) (axisLayout a c spectator i) := by
  let w := fixedWord (tally (k i))
  let matrix := fun x => (fixedSlot (a i) (k i) x).matrix dilationAddress
  let u := (auxiliaryLayout (har i)).symm
  let e := axisLayout a c spectator i
  let M := fun x => (matrix x).submatrix u u
  let H := batchMatrix (b := Fintype.card (Spectators a c i)) (c := c i) (hborrow i) b
  change (w.map (fun x => (H (M x)).submatrix e e)).prod = _
  rw [map_submatrix_prod]
  have h : (w.map M).prod = extend (rowInclusion (a i) (2 * 2 ^ k i - a i)) (normalizedFourier (a i)) := by
    rw [show (w.map M).prod = (w.map matrix).prod.submatrix u u from map_submatrix_prod u matrix w,
      fixedWord_correct (hwrap i) (har i), auxiliaryLayout_extend]
  rw [← h, batchMatrix_list_prod, List.map_map]
  rfl

theorem axis_gate_prod (hwrap : ∀ i, 2 * a i - 1 ≤ 2 ^ k i)
    (hspec : ∀ i, 8 ≤ Fintype.card (Spectators a c i)) (i : Fin m) :
    (((List.finRange 15).flatMap (fun b => (fixedWord (tally (k i))).map (fun x => (i,b,x)))).map
      (gateMatrix a c k spectator har hborrow)).prod =
      (fiberMatrix (c := c i) (Fintype.card (Spectators a c i)) (normalizedFourier (a i))).submatrix
        (axisLayout a c spectator i) (axisLayout a c spectator i) := by
  rw [map_flatMap_prod]
  simp only [List.map_map, Function.comp_def, batch_gate_prod a c k spectator har hborrow hwrap]
  rw [map_submatrix_prod, ← fiberMatrix_eq_batches (hspec i) (hborrow i)]

/-- The product of the exact axis-tagged and batch-tagged instruction word is
the desired Fourier tensor, extended by the identity on each axis's spare slots. -/
theorem typed_prod (hwrap : ∀ i, 2 * a i - 1 ≤ 2 ^ k i)
    (hspec : ∀ i, 8 ≤ Fintype.card (Spectators a c i)) :
    ((typed k).map (gateMatrix a c k spectator har hborrow)).prod =
      tensorMatrix (fun i => axisPadding (b := Fin (c i)) (axisMatrix (a i))) := by
  rw [typed, map_flatMap_prod]
  simp only [axis_gate_prod a c k spectator har hborrow hwrap hspec]
  exact axisPass_prod a c spectator

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchDecode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.reverseLeft_inv _root_.OAI.Computability.NearSquareRoot.ShortFourier.AxisWord.routeAt_inv _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a lowered instruction from the prepared physical block word

A direct descriptor acts on its placed phase or permutation. The eight
microinstructions of a placed butterfly use the endpoint routing tables
and the three explicit phase tables for active and idle pairs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open Matrix IntegerMultiplication.Code SynchronizedLayers SynchronizedLayers.ScheduleProgram AxisWord

noncomputable section

variable {m : ℕ} (a c k : Fin m → ℕ) [∀ i, NeZero (a i)]
  (spectator : ∀ i, Spectators a c i ≃ Fin (Fintype.card (Spectators a c i)))
  (har : ∀ i, a i ≤ 2 ^ k i) (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * a i)
  (bits : Address a c ≃ Fin 2 × Fin (Fintype.card (Address a c)/2)) (he : Even (Fintype.card (Address a c)))

/-- The opcode kind on every emitted descriptor agrees with its actual gate. -/
theorem decode_lower_kind (g : Fin m × Fin 15 × Inst) (hx : g.2.2 ∈ fixedWord (tally (k g.1)))
    (r : SlotDescriptor) (hr : r ∈ lower (encode g)) :
    (decodeSlot a c k spectator har hborrow bits he r).kind = slotKind r := by
  rcases g with ⟨i,b,x⟩
  by_cases htag : x.1.length = 10
  · have hL : lower (encode (i,b,x)) = microcode.map (fun t => (encode (i,b,x),t)) := by
      simp [lower, encode, htag]
    rw [hL] at hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    rw [decode_encode]
    simp only [microcode, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h|h|h|h|h|h|h|h <;> subst t <;> rfl
  · have hL : lower (encode (i,b,x)) = [(encode (i,b,x),[])] := by simp [lower, encode, htag]
    rw [hL, List.mem_singleton] at hr
    subst r
    rw [decode_encode]
    change (direct _ (fixedSlot (a i) (k i) x)).kind = instructionKind x
    rw [direct_kind]
    exact fixedSlot_kind_of_mem hx

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridStreamTask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform taped construction of global phase coefficients -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication Code

/-- Prefix records for the first `j` local phase tables. -/
noncomputable def prefixAfter {w : ℕ} (f : ℕ) (t : ℕ → List (Dusk.Grain w)) (seed : Dusk.Grain w) :
    ℕ → List (Dusk.Grain w)
  | 0 => [seed]
  | j+1 => extendTable f (prefixAfter f t seed j) (t j)

/-- The encoded output of all passes, indexed by the number of completed
tables. This function uses the same fixed-point multiplier as the tape task. -/
noncomputable def phaseStreamRecords {α : Type*} (k : ℕ) (t : ℕ → List α)
    (store : α → Record (guardedK k)) (d : ℕ) : List (Record (guardedK k)) :=
  prefixAfter (w := componentBits (guardedK k)) (fractionBits (guardedK k)) (fun j => (t j).map store)
    (digitRecord (guardedK k) 1) d

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionMixedPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Time, visited cells and accuracy of a guarded phase application pass

The coefficient stream is supplied in lexicographic order on the wider guard
grid. The data need no conversion to that width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section

namespace FixedPoint

open IntegerMultiplication Code

variable {I : Type} (k : I → ℕ)

variable (x : (i : I) → PhaseAddress k i → Record (k i))
    (c : (i : I) → PhaseAddress k i → Record (guardedK (k i)))

noncomputable def phasePassReply (i : I) : Tree := send (List.ofFn fun j => Dusk.mark (phaseOutput k x c i j))

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionTensorPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A tensor diagonal from its local tables

A single framed program expands all the tensor coefficients and consumes that
stream in a mixed-width product pass. The exact diagonal entries below are
ordered by the same lexicographic address traversal as the tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedPoint

open IntegerMultiplication Code PhaseStream

variable {I α : Type} (k d : I → ℕ) (t : I → ℕ → List α)
    (store : (i : I) → α → Record (guardedK (k i)))
    (x : (i : I) → PhaseAddress k i → Record (k i))

noncomputable def tensorTableQuery (i : I) : Tree := .fork
  (send ((List.range (d i)).map fun j =>
    tableWords (fractionBits (guardedK (k i))) ((t i j).map (store i))))
  (send (prefixWords [digitRecord (guardedK (k i)) 1]))

noncomputable def tensorPassQuery (i : I) : Tree := .fork
  (send (List.ofFn fun j => Dusk.mark (x i j)))
  (tensorTableQuery k d t store i)

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridTableInput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From raw local coefficient tables to the phase-extension input

The packet contains two unary rulers followed by the ordered list of raw
coefficient tables. The program copies the fractional ruler into each local
coefficient and constructs the one-element prefix containing the fixed-point
encoding of one.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication Code

noncomputable def rawPhasePacket {w : ℕ} (f : ℕ) (rows : List (List (Dusk.Grain w))) : RawPhasePacket :=
  ((tally f, tally (w + 1)), rows.map (List.map Dusk.mark))

/-- Amount of work for two broadcasts, first across rows and then within each row. -/
noncomputable def headerCost (p : Tally × List (List Dusk.Pair)) : ℕ :=
  (p.2.length + 1) * size p.1 + size p.2 +
    (size (p.2.map fun r => (p.1, r)) + costSum
      (fun x : Tally × List Dusk.Pair => (x.2.length + 1) * size x.1 + size x.2)
      (p.2.map fun r => (p.1, r)))

/-- Both rulers and the raw words are part of the serialized input. -/
noncomputable def phaseTablePacket (k : ℕ) (rows : List (List (Record k))) : Tree :=
  send (rawPhasePacket (w := componentBits k) (fractionBits k) rows)

/-- The first field is the table forest, the second the seed prefix. -/
noncomputable def phaseTableSeed (k : ℕ) (rows : List (List (Record k))) : Tree :=
  .fork (send (rows.map fun r => r.map fun x => (tally (fractionBits k), Dusk.mark x)))
    (send [Dusk.mark (digitRecord k 1)])

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerSetup
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Constructing a polynomial schedule from an operand-width ruler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code Space FixedCandidate DigitPacking FixedPoint Brief

theorem widthRuler {I : Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i) :
    BoundedTask n n (fun i => send (tally (n i))) (fun i => send (tally (addressBits (n i)))) := by
  have volume : Volume (measure n) (fun i => send (tally (n i))) := by
    refine ⟨3,fun i => ?_⟩
    change (size (tally (n i)) : ℝ) ≤ 3*((n i : ℝ)+1)
    rw [size_tally,tally_length]
    push_cast
    linarith
  have bin : Carries (measure n) (fun i => send (tally (n i))) (journals n).header := by
    have h := Carries.func (y := fun i => tally (n i)) (here n) volume _ Carry.easy_chart
    change Carries _ _ (fun i => send (Carry.born (n i)))
    simpa only [tally_length] using h
  have h := bin.chain (header_addressBits n hn)
  have h' : Carries (fun i => ((n i+1 : ℕ):ℝ)) (fun i => send (tally (n i))) (fun i => send (tally (addressBits (n i)))) := by simpa [Brief.measure] using h
  exact (Controlled.boundedOfCarries h').bound 2 2 (fun _ => by omega) (fun _ => by omega)

/-- The polynomial output occupies linear volume in the original operand
length, including on the smallest widths satisfying the packing bounds. -/
theorem headerVolume {I X : Type} [Codec X] (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
    (E : Tally → X) (poly : Poly E) :
    ∃ K : ℕ, ∀ i, size (E (tally (addressBits (n i)))) ≤ K*(n i+1) := by
  let k i := addressBits (n i)
  have tiny : Dom k (fun i => size (tally (k i))) := ⟨1,3,by intro i; simp [size_tally]; omega⟩
  obtain ⟨B,hB⟩ := setup_le_array ((poly.length.map (fun i => tally (k i))).sub tiny)
  refine ⟨B*192,fun i => ?_⟩
  have v : 2^k i ≤ 192*(n i+1) := by
    have h := array_volume (hn i)
    change (2^k i+1)*(k i+1) ≤ _ at h
    exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans
      (h.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))))
  exact (hB i).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ v)

end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTEffectiveSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the complete ordered CRT sweep from a varying physical stage program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code Space FixedPoint DigitPacking EffectiveBoundedTask

theorem forest_of_list {H : Type} [Codec H] (z : H) (xs : List H) :
    Task.forest (fun j => send (xs.getD j z)) (List.range xs.length) = send xs := by
  rw [← Task.forest_map send (fun j => xs.getD j z),Task.forest_send]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp [List.getD,hi']

variable {P : Type} [Primcodable P] {I : P → Type}

noncomputable section

noncomputable def current {n : ℕ} (h : Directory n) (inv : Bool) (v : Array n) (j : ℕ) :=
  ((order n inv).take j).foldl (step h inv) v

end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeCalls
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

variable {I J : Type} [DecidableEq J] {b n : ℕ} [NeZero b]
    {r : Regime I} {l : I → ℕ} (ord : J ≃ Fin n)
    (P G B : I → Dims.Tape) (f : I → ℕ)

noncomputable abbrev countRows (i : I) := (layoutRows (b:=b) ord P G B f i).count

end InterchangeAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryStages
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Partial aligned XOR on the physical lane during the elementary sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.ElementarySweep

open PhysicalWalsh
open ElementarySchedule (slotWidth)

theorem address_step {a : ℕ} (src dst : Fin (a+1)) (ne : src ≠ dst) (s : Shape)
    (j : Fin (slotWidth (a+1) s)) (n : ℕ) :
    address src dst s (j.val+1) n = address src dst s j
      (ElementaryGate.natAction (ElementarySchedule.gap src dst s j) (ElementarySchedule.suff src dst s j)
        (ElementaryIndex.rewire src dst) n) := by
  let L := slotWidth (a+1) s
  let d := XorBits.offset L dst
  let c := XorBits.offset L src
  let u := XorBits.single c d j (n/s.suff)
  rw [ElementaryIndex.natAction_bits src dst ne]
  change XorBits.window c d (j.val+1) (n/s.suff)*s.suff+n%s.suff =
    XorBits.window c d j ((u*s.suff+n%s.suff)/s.suff)*s.suff+(u*s.suff+n%s.suff)%s.suff
  rw [Nat.mul_comm u s.suff,Nat.mul_add_div s.suff_pos,Nat.div_eq_of_lt (Nat.mod_lt n s.suff_pos),
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_mod]
  exact congrArg (fun z => z*s.suff+n%s.suff)
    (XorBits.window_single (XorBits.offset_apart ne L) j.isLt (n/s.suff)).symm

end PhysicalWalshNode.ElementarySweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSequence
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running consecutive variable-cost pieces on one ordered stream

The command tests the physical agenda for the empty-list constructor. At a
cons it calls the same header-driven piece program, retains the remaining
headers, and tail-calls its own dispatcher. The integral clock sums the
individual piece costs. One arena holds the stream and the outstanding agenda.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Sequence

open IntegerMultiplication Code Space

variable {I H D : Type} [Codec H] [Codec D]

theorem easy_prepare : Easy (prepare (H:=H) (D:=D)) := by unfold prepare; fun_prop
theorem easy_finish : Easy (finish (H:=H) (D:=D)) := by unfold finish; fun_prop

noncomputable def frame (H D : Type) [Codec H] [Codec D] (step : Cmd) : Cmd :=
  (((easy_prepare (H:=H) (D:=D)).choose).join (KernelEffectiveFamily.leftCmd step)).join
    (easy_finish (H:=H) (D:=D)).choose

/-- The loop skeleton parks the unused agenda while the named piece runs. -/
noncomputable def walkCmd (H D : Type) [Codec H] [Codec D] (step : Cmd) : Cmd :=
  (body (frame H D step)).tie

open CommonRegisters GeneratorSyntax

end PhysicalWalsh.Sequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeConjugate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing an arbitrary axis XOR through a fixed three-slot gate

Two whole-slot interchanges place the source and target at the prescribed
positions. Reversing the pair after the gate restores all spectator slots.
Each interchange acts on an entire equal-width window at once.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Route
open IntegerMultiplication Code Space PhysicalWalsh KernelPass KernelScaleLayout

noncomputable abbrev Active (a : ℕ) (s : Shape) := Addr (a+1) ((a+1)^(s.level-1))

noncomputable def key {a : ℕ} (s : Shape) (f : Active a s → Active a s) (n : ℕ) : ℕ :=
  let M := 2^((a+1)*(2*((a+1)^(s.level-1))))
  (n/s.suff/M*M+(rank (f (coord a _ s.suff n))).val)*s.suff+n%s.suff

noncomputable def axisSwap {a : ℕ} (i j : Fin (a+1)) (s : Shape) (x : Data s) : Data s := x ∘ key s (axes (Equiv.swap i j))

end PhysicalWalshNode.Route

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryPrefix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computably truncated aligned XOR

Any physical descriptor program returning a cut at most the slot width can
restrict the sweep to those low positions. Its cut-dependent clock and arena
are common to all source and destination pairs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.ElementarySweep

open IntegerMultiplication Code Space Staff PhysicalWalsh
open ElementarySchedule (slotWidth)

noncomputable def prefixExtra (A : ℕ) (cut : Shape → ℕ) (s : Shape) := (cut s+1)*((count A s+1)*(s.w+1))

end PhysicalWalshNode.ElementarySweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRouterClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Paying for Walsh address routing at a recursive node

The rectangular swap and the guarded XOR share a word-volume factor. The
logarithmic factor from their elementary scans depends on the compact
descriptor, whose size is linear in the precision on an occupied node.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.RouterClock

open PhysicalWalsh ElementarySchedule

noncomputable def rawVolume (A : ℕ) (s : Shape) := (count A s+1)*(s.w+1)

noncomputable def unit (A : ℕ) (ρ : ℝ) (s : Shape) :=
  (rawVolume A s : ℝ)*logWidth (Header.scale A s)*(1+(slotWidth A s:ℝ)^ρ)

end PhysicalWalshNode.RouterClock

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing the generated base-digit agenda

The complete list of recursive piece headers is constructed from the compact
width counters on tape. The integer clock counts the occurrences of every
recursion depth with exactly its base-`A` digit multiplicity.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode

variable {I D : Type} [Codec D]

/-- Emit the ordered agenda in the first field and then process the stored data. -/
noncomputable def agendaCmd (D : Type) [Codec D] (header step : Cmd) :=
  (KernelEffectiveFamily.leftCmd header).join (Sequence.walkCmd Header.Wire D step)

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBoundary
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One physical selected-Walsh pass through both padding boundaries

The original descriptor is retained during zero extension. The saved length
survives the variable-time recursive sweep, and the final prefix extraction
restores the compact two-counter header used by the terminal parity branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space

variable {I : Type}

theorem words_size {w : ℕ} (n : ℕ) (x : ℕ → Dusk.Grain w) :
    size (words n x) = n*(4*(w+1)+4)+1 := by rw [words_ofFn,Padding.marks_size,List.length_ofFn]

theorem easy_begin : Easy beginPass := by unfold beginPass; fun_prop
theorem easy_enter : Easy enter := by unfold enter; fun_prop
theorem easy_leave : Easy leavePass := by unfold leavePass; fun_prop

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOddCoordinates
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinal coordinates of the physical odd Walsh pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Odd

open IntegerMultiplication FixedPoint ButterflyTask FlatWalshNode
variable {k : ℕ}

theorem output_words (hk : 1 ≤ k) (x : Fin (2^k) → Record k) :
    arrayWords (arrayOutput (x ∘ pack hk)) = (List.ofFn (output hk x)).map Dusk.mark := by
  calc
    _ = arrayWords (output hk x ∘ pack hk) := congrArg arrayWords (by
      funext j
      simp only [output, Function.comp_apply, Equiv.symm_apply_apply])
    _ = _ := input_words hk _

end PhysicalWalsh.Odd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOdd
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conditional normalized butterfly on the terminal selected bit

After truncating the padded spectator rows, the last selected bit is the
low bit of the ordered record stream. The controller reads the parity of
the selected width from its unary tally and forwards the precision ruler to
the normalized butterfly precisely on the odd branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Odd

open IntegerMultiplication Code Space FixedPoint Matrix

theorem easy_annotate : Easy annotate := by
  unfold annotate
  fun_prop

theorem transport {k s : ℕ} (sel : s ≤ k) (x : Fin (2^k) → Record k) :
    size ((tally k,tally s),words x) ≤ 430*volume k ∧ size (words x,tally k) ≤ 430*volume k := by
  have hn := Nat.two_pow_pos k
  have hp := Nat.mul_le_mul_right ((2:ℕ)^k) (show 1 ≤ k+1 by omega)
  have hk := Nat.le_mul_of_pos_left (k+1) hn
  have width : size (words x) = 2^k*(4*(componentBits k+1)+4)+1 := by
    simpa only [words,List.length_ofFn] using Padding.marks_size (w := componentBits k) (List.ofFn x)
  simp only [size_prod,size_tally,tally_length,width,componentBits,volume]
  ring_nf at *
  omega

variable {I : Type} (k s : I → ℕ) (sel : ∀ i, s i ≤ k i)
  (x y : (i : I) → Fin (2^k i) → Record (k i))

include sel in
/-- The dispatch takes the two compact rulers and the flat array as its input.
Both branches return a flat array with the same record type. -/
theorem dispatch
    (equal : ∀ i, Carry.parity (s i) = false → y i = x i)
    (butterfly : BoundedTask (fun z : {i // Carry.parity (s i) = true} => time (k z.val))
      (fun z => volume (k z.val)) (fun z => send (words (x z.val),tally (k z.val)))
      (fun z => send (words (y z.val)))) :
    BoundedTask (time ∘ k) (volume ∘ k) (fun i => send ((tally (k i),tally (s i)),words (x i)))
      (fun i => send (words (y i))) := by
  let src i := (words (x i),tally (k i))
  let inp i := ((tally (k i),tally (s i)),words (x i))
  have Vle i : volume (k i) ≤ time (k i) :=
    Nat.mul_le_mul_left _ (GridTask.width_le_recordCost _)
  have bounds i := transport (sel i) (x i)
  have skip : BoundedTask (fun z : {i // Carry.parity (s i) = false} => time (k z.val))
      (fun z => volume (k z.val)) (fun z => send (src z.val)) (fun z => send (words (y z.val))) := by
    let arg (z : {i // Carry.parity (s i) = false}) := src z.val
    have run := BoundedTask.of_time (Easy.fst.on arg)
    have mapped : ∀ z, (arg z).1 = words (y z.val) := fun z => by rw [equal z.val z.property]
    simp only [mapped] at run
    apply run.bound 440 880 <;> intro z
    · change size (src z.val)+1 ≤ _
      have h : size (src z.val) ≤ 430*time (k z.val) := (bounds z.val).2.trans (Nat.mul_le_mul_left 430 (Vle z.val))
      omega
    · change size (src z.val)+size (src z.val)+1 ≤ _
      have h : size (src z.val) ≤ 430*volume (k z.val) := (bounds z.val).2
      omega
  have go := BoundedTask.control (fun i => Carry.parity (s i)) (src := fun i => send (src i))
    (t := fun i => time (k i)) (s := fun i => volume (k i)) (dst := fun i => send (words (y i))) skip butterfly
  have tag := BoundedTask.of_time (easy_annotate.on inp)
  have parsed i : annotate (inp i) = (Carry.parity (s i),src i) := by simp [annotate,inp,src,Carry.half_v]
  simp only [parsed] at tag
  have chain := tag.compose go
  apply chain.bound 900 900 <;> intro i
  · change size (inp i)+time (k i)+1 ≤ 900*(time (k i)+1)
    have h : size (inp i) ≤ 430*time (k i) := (bounds i).1.trans (Nat.mul_le_mul_left 430 (Vle i))
    omega
  · change max (size (inp i)+size (inp i)) (volume (k i)+size (src i))+1 ≤ 900*(volume (k i)+1)
    have hp : size (inp i) ≤ 430*volume (k i) := (bounds i).1
    have hq : size (src i) ≤ 430*volume (k i) := (bounds i).2
    omega


theorem words_range {k : ℕ} (x : ℕ → Record k) :
    words (fun j : Fin (2^k) => x j.val) = (List.range (2^k)).map (Dusk.mark ∘ x) := by
  apply List.ext_getElem
  · simp [words]
  · intro i h₁ h₂
    simp [words]

end PhysicalWalsh.Odd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGrouped
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem width_easy (n : ℕ) : Easy (repeatWidth n) := by
  induction n with
  | zero => exact Easy.const (tally 5)
  | succ n ih => exact (Easy.identity.pair ih).compose Easy.append

theorem prepare_easy : Easy prepareWidth := Easy.identity.pair (Easy.fst.compose (width_easy 96))

/-- Attach the fixed-point grid width to the controller, scanning the short
counters while the data stream stays parked on the same tape. -/
theorem makeWidth {I : Type} (k s : I → ℕ) (hs : ∀ i,s i ≤ k i)
    (x : (i : I) → ℕ → Record (k i)) :
    BoundedTask (Odd.volume ∘ k) (Odd.volume ∘ k)
      (fun i => send ((tally (k i),tally (s i)),words (2^k i) (x i)))
      (fun i => send (((tally (k i),tally (s i)),tally (componentBits (k i)+1)),words (2^k i) (x i))) := by
  let q i := (tally (k i),tally (s i))
  have task := (BoundedTask.of_time (prepare_easy.on q)).left (fun i => send (words (2^k i) (x i)))
  have eq (i : I) : prepareWidth (q i) = (q i,tally (componentBits (k i)+1)) := by
    simp only [prepareWidth,q,width_eq,componentBits,Nat.add_assoc]
  simp only [eq] at task
  apply task.bound 20 900 <;> intro i
  all_goals
    have kv : k i+1 ≤ Odd.volume (k i) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have hq : size (q i) ≤ 4*(k i)+3 := by simp only [q,size_prod,size_tally,tally_length]; have := hs i; omega
    have hx : size (words (2^k i) (x i)) ≤ 400*Odd.volume (k i)+1 := by
      rw [words_size]; unfold Odd.volume componentBits; ring_nf; omega
  · change size (q i)+1 ≤ 20*(Odd.volume (k i)+1); omega
  · change size (q i)+size (q i)+size (words (2^k i) (x i))+1 ≤ 900*(Odd.volume (k i)+1); omega

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- Both lookup tables use least-significant-bit positions, in source-to-target order. -/
noncomputable def control {k : ℕ} (s : ℕ) (p : Equiv.Perm (Fin k)) : Header :=
  ((tally k,tally s),table p,table p.symm)

noncomputable def restore (v : R × Table) := (v.2,v.1)
theorem easy_restore : Easy restore := by unfold restore; fun_prop

noncomputable def restoreCmd : Cmd := easy_restore.choose

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPositionCloth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable abbrev filmRows {k : ℕ} (x : Fin (2^k) → Record k) := (Odd.words x).map Dusk.tie

end
end PhysicalWalsh.PositionCloth

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running complete CRT passes from native record-permutation kernels -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code FixedPoint DigitPacking Space

theorem elem_size_le {A : Type} [Codec A] (l : List A) {a : A} (h : a ∈ l) : size a ≤ size l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [size_cons]
    rcases List.mem_cons.mp h with rfl | tail
    · omega
    · exact (ih tail).trans (by omega)

variable {I : Type} (n : I → ℕ) (inv : Bool)

noncomputable section

variable (hs : ∀ i, Directory (n i))

/-- Keep the depth-dependent packed address space entirely inside the stage interpreter. -/
noncomputable def packedRows {n : ℕ} (h : Directory n) (s : Switch n) (v : Packed n s → Record (addressBits n)) :=
  send ((records (v ∘ packing h s)).map Dusk.tie)

theorem packedRows_pack {n : ℕ} (h : Directory n) (s : Switch n) (r : Array n) :
    packedRows h s (pack h s r) = send ((records r).map Dusk.tie) := by
  unfold packedRows
  congr 3
  funext j
  simp [pack]

theorem packedRows_scatter {n : ℕ} (h : Directory n) (inv : Bool) (s : Switch n) (r : Array n) :
    packedRows h s (Benes.scatter (packedSlot h inv s) (pack h s r)) =
      send ((records (step h inv r s)).map Dusk.tie) := rfl

end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTHalfStageModel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def key {u : ℕ} (inv : Bool) (s : Switch u) (β : ℕ) : Tree :=
  send (CRTDispatch.issue CRTDispatch.low (seed inv s,tally β))

variable {I : Type} (n : I → ℕ) (hs : ∀ i, Directory (n i)) (inv : Bool)

noncomputable def before (z : KernelIndex n inv) : Tree :=
  .fork (key inv z.1.2.1.val z.2.1.val)
    (packedRows (hs z.1.1) z.1.2.1.val (Benes.scatter z.2.2 (pack (hs z.1.1) z.1.2.1.val z.1.2.2)))

noncomputable def after (z : KernelIndex n inv) : Tree :=
  packedRows (hs z.1.1) z.1.2.1.val
    (Benes.scatter (batch (hs z.1.1) inv z.1.2.1.val z.2.1.val)
      (Benes.scatter z.2.2 (pack (hs z.1.1) z.1.2.1.val z.1.2.2)))

noncomputable def original (x : Input n inv) : Tree :=
  packedRows (hs x.1) x.2.1.val (pack (hs x.1) x.2.1.val x.2.2)

noncomputable def beforeStage (x : Input n inv) : Tree := .fork (send (seed inv x.2.1.val)) (original n hs inv x)

noncomputable def afterStage (x : Input n inv) : Tree :=
  packedRows (hs x.1) x.2.1.val (Benes.scatter (packedSlot (hs x.1) inv x.2.1.val)
    (pack (hs x.1) x.2.1.val x.2.2))

noncomputable def forest (x : Input n inv) : Tree :=
  Task.forest (key inv x.2.1.val) (List.range (CRTBudget.batches (addressBits (n x.1))))

end
end FixedCandidate.CRTStream.Half

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTKernelCases
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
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

namespace Site

variable {ρ : ℝ} {inv : Bool} (x : Site ρ inv)

theorem cloth_model {w : ℕ} (p : CRTKernel.Batch) (v : p.Address → Dusk.Grain w) :
    cloth (fun _ : Unit => line 2 p.k) (fun _ => Series.natural (2*(w+1)))
      (fun _ a => Dusk.stock (v (p.view a))) () = send (modelList p v) := by
  unfold cloth stackRun
  simp only [stripe_eq',Dusk.stockera]
  unfold modelList
  have tab := line_tab_addresses 2 p.k (fun t => Dusk.tie (Dusk.mark (v (p.view ((flatAddress 2 p.k).symm t)))))
  simpa only [Equiv.trans_apply,Function.comp_def,Equiv.symm_apply_apply] using congrArg send tab

theorem model_eq (v : x.actual.Address → Record x.k) :
    send (modelList x.actual v) = packedRows x.valid x.stage v := by
  unfold packedRows records modelList
  rw [List.map_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [_root_.OAI.Computability.NearSquareRoot.DigitPacking.capacity,x.actual_k]
  · intro j hi hj
    simp only [List.getElem_ofFn,Equiv.trans_apply,Function.comp_apply]
    rw [unflat]
    rfl

theorem array_eq : CRTKernel.array actual u f x = packedRows x.valid x.stage x.values :=
  (cloth_model x.actual x.values).trans (model_eq x x.values)

theorem result_eq : CRTKernel.result actual u f x = packedRows x.valid x.stage x.scattered :=
  (cloth_model x.actual x.scattered).trans (model_eq x x.scattered)

end Site
end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorRowData
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Actual prefix rows and local data of an elementary Walsh address instruction -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication Code Adic Strip Staff Loom Packed
open Controlled Controlled.PositionProgram NamedPacked

variable {X : Type} (r : Regime X) (P k : X → ℕ) (hP : Realizes r P)
    {U : X → Type} (u : (x:X) → Series (U x))

/-- The data transformation in the flat, unpartitioned window. -/
noncomputable def rewired (op : X → Op) (f : (x:X) → Input (P x) (k x) (U x)) (x : X) : Input (P x) (k x) (U x) :=
  f x ∘ fun z => act (guardWidth (k x)) z (op x)

/-- The exact per-row cost contract requested from the native opcode dispatcher.
Each row sees the same global operation with its high spectator bits attached. -/
noncomputable def NativeRowAt (c : Cmd) (ρ : ℝ) (op : X → Op) (f : (x:X) → Input (P x) (k x) (U x)) : Prop :=
  let rr := fixedRowRegime r P hP
  let bits (z : (x:X) × Block 2 (P x)) := k z.1
  let s z := line 2 (bits z)
  let payload (z : (x:X) × Block 2 (P x)) := u z.1
  let read (z : (x:X) × Block 2 (P x)) (b : Block 2 (bits z)) := f z.1 (prefixBit b) z.2
  BreezeAt c (Spindle.modes bits (τ:=ρ)) rr (fun z => (s z).count) (fun z => (payload z).count)
    (together rr.header (cloth s payload read)) (cloth s payload (fun z b =>
      read z (nativeOp (bits z) (guardWidth (bits z)) (op z.1) b)))

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorRowTotal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2000000

/-! # Unrestricted termination of the native Walsh XOR row command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication Code

namespace PhysicalWalsh.XorWindow

open Adic Strip Staff Loom Packed Controlled Controlled.PositionProgram NamedPacked

variable {X : Type} (r : Regime X) (P k : X → ℕ) (hP : Realizes r P)
    {U : X → Type} (u : (x:X) → Series (U x))

/-- On every high prefix the physical native command reorders the actual
payload cells, allowing its clock to depend on this very row. -/
noncomputable def NativeRowTotal (c : Cmd) (op : X → Op) (f : (x:X) → Input (P x) (k x) (U x)) : Prop :=
  let rr := fixedRowRegime r P hP
  let bits (z : (x:X) × Block 2 (P x)) := k z.1
  let s z := line 2 (bits z)
  let payload (z : (x:X) × Block 2 (P x)) := u z.1
  let read (z : (x:X) × Block 2 (P x)) (b : Block 2 (bits z)) := f z.1 (prefixBit b) z.2
  ∃ t, EffectiveTask.Runs c t (together rr.header (cloth s payload read)) (cloth s payload (fun z b =>
    read z (nativeOp (bits z) (guardWidth (bits z)) (op z.1) b)))

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the rounded sweep at the individual piece rates

All levels operate on the same padded volume. The time sums their costs with
the exact multiplicities emitted by the schedule. The space takes the largest
single-piece area together with the polynomial-size geometry setup.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode KernelPass

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

noncomputable def input (b : Root) : Tree := send (((tally b.k,tally b.s),tally (b.w+1)),words (b.size (a:=a) (W:=W)) b.row)

noncomputable def output (b : Root) : Tree := send (b.stream hw p (b.pieces (a:=a) hw).length)

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveTemplate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- The raw syntax decodes to this very square program. Both its call saving
and its numerical certificate hold for the same program. -/
noncomputable def AccurateTemplate (num den K : ℕ) (r : Raw) : Prop :=
  ∃ (a W : ℕ) (ha : 1 < a+1) (hw : 0 < W) (p : Plan (a+1) W W),
    r.1 = a+1 ∧ Packed.decode (a+1) r.2 = ⟨W,W,p⟩ ∧
    interpreted r = ⟨a+1,W,p⟩ ∧ Correct p ∧
    (p.calls : ℝ)/W < ((a+1 : ℕ) : ℝ)^((num : ℝ)/den) ∧
    ∀ k ≥ K, GroupedAccurateAt ha hw p k

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPhaseTicket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framed execution from the phase ticket used by the layer interpreter -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedPoint

open IntegerMultiplication Code Staff Strip BoxFin PhaseTable ShortFourier.BatchWord

/-- The physical schedule indices have linear unary size in the global
address width, since the number of stages is logarithmic in that width. -/
theorem phaseStageTicket_size (k : ℕ) (inverse : Bool) (stage : ℕ)
    (inside : stage < (directedPlan (inverse,tally k)).length) :
    size (phaseStageTicket k inverse stage inside) ≤ 10000000000*(k+1) := by
  have hs := inside
  rw [directedPlan_length] at hs
  have logBound : Nat.clog 2 k ≤ k := Nat.clog_le_of_le_pow
    (Nat.lt_pow_self (n := k) (by decide : 1 < 2)).le
  unfold boxDepth BoxScale.width at hs
  simp only [phaseStageTicket,size_prod,size_bit,size_tally,tally_length]
  omega

noncomputable def phaseTicketRegime {I : Type} (k stage : I → ℕ) (inverse : I → Bool)
    (inside : ∀ i, stage i < (directedPlan (inverse i,tally (k i))).length) : Regime I where
  scale := k
  header := fun i ↦ send (phaseStageTicket (k i) (inverse i) (stage i) (inside i))
  gauge := by
    refine ⟨1,10000000000, fun i ↦ ?_⟩
    change size (phaseStageTicket (k i) (inverse i) (stage i) _) ≤ _
    simpa only [pow_one] using phaseStageTicket_size (k i) (inverse i) (stage i) (inside i)

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchSlotProduct
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The executable slot stream on a padded block

The setup writes the fixed-bit lowering of every batch in every axis pass.
The product of these literal slots acts by the tensor of the padded Fourier
transforms. Their serialized tags agree with their physical slot kinds.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication.Code AxisWord SynchronizedPadding ResidueFourier

variable {m : ℕ} (a c k : Fin m → ℕ) [∀ i, NeZero (a i)]
  (spectator : ∀ i, Spectators a c i ≃ Fin (Fintype.card (Spectators a c i)))
  (har : ∀ i, a i ≤ 2 ^ k i) (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * a i)

/-- Act on all spectator fibers in the fifteen disjoint batches for each axis,
using the generated microinstructions in their actual order. -/
theorem localSlots_correct
    (bits : Address a c ≃ Fin 2 × Fin (Fintype.card (Address a c) / 2))
    (he : Even (Fintype.card (Address a c))) (hwrap : ∀ i, 2 * a i - 1 ≤ 2 ^ k i)
    (hspec : ∀ i, 8 ≤ Fintype.card (Spectators a c i)) :
    let w := localSlots (block (List.ofFn fun i => tally (k i)))
    (w.map (fun r => (decodeSlot a c k spectator har hborrow bits he r).matrix bits)).prod =
        tensorMatrix (fun i => axisPadding (b := Fin (c i)) (axisMatrix (a i))) ∧
      ∀ r ∈ w, (decodeSlot a c k spectator har hborrow bits he r).kind = slotKind r := by
  dsimp only
  rw [block_eq_typed]
  constructor
  · exact (slot_product _ _ (decode_lower_prod a c k spectator har hborrow bits he) (typed k)).trans
      (typed_prod a c k spectator har hborrow hwrap hspec)
  · intro r hr
    obtain ⟨g, hg, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    exact decode_lower_kind a c k spectator har hborrow bits he x (typed_fixed k hx) r hr

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherMask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating both position tables for a selected-bit mask

The unary header lists one destination position for each source bit.
Its inverse is read directly from a stable partition of the source ordinals.
Both tables use the increasing, least-significant-first order of mask bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherMask

open IntegerMultiplication Code Controlled.Reflections

theorem countWord_eq (b : Bool) (mask : List Bool) : countWord b mask = tally (mask.count b) := by
  rw [← recover_tally (countWord b mask)]
  simp only [countWord,ruler_length,List.count_eq_countP,List.countP_eq_length_filter]

end PhysicalWalsh.GatherMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxDecode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact semantics of the full finite-tape box program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication.Code Matrix SynchronizedBlocks SynchronizedLayers.ScheduleProgram
  SynchronizedPadding ResidueFourier

noncomputable section

variable {k : ℕ} {b : List (ℕ × ℕ)} [∀ i, NeZero (BoxFin.modulus b i)]
  (layout : BoxLayout b)

theorem local_decode {L : ℕ} (h : BoxShape.Valid k L b)
    (j : Fin (b.length/4)) :
    let w := localSlots (block (List.ofFn fun i => tally (expAt b j i)))
    (w.map (fun r => (boxSlot layout j r).matrix (layout.bits j))).prod =
        tensorMatrix (fun i => axisPadding (b := Fin (axisPad b j i)) (axisMatrix (axisMod b j i))) ∧
      ∀ r ∈ w, (boxSlot layout j r).kind = slotKind r :=
  localSlots_correct _ _ _ (layout.spectator j) (fun _ => active_bound _)
    (fun _ => (doubled_pad_lt (NeZero.pos _)).le) (layout.bits j) (even_card (layout.bits j))
    (fun _ => paddedLog_covers _) (adequate_spectators h j)

variable [∀ i, NeZero (BoxFin.modulus (CoprimeBox.box k) i)]

/-- Decoding the forward rows in grouped physical coordinates gives precisely the
normalized padded Fourier tensor. -/
theorem boxPlan_correct (h : BoxShape.Valid k (BoxScale.width k) (CoprimeBox.box k))
    (hd : 4 ≤ (CoprimeBox.box k).length) (layout : BoxLayout (CoprimeBox.box k)) :
    let eval := fun j x => (boxSlot layout j x).matrix (layout.bits j)
    let e := regroup hd (BoxAxis (CoprimeBox.box k))
    let rows := boxPlan (tally k)
    (reindexRingEquiv ℂ e.symm) ((rows.map (rowMatrix eval)).prod) = paddedFourier (CoprimeBox.box k) ∧
      ∀ r ∈ rows, GlobalStage layout.bits (rowMatrix eval r) := by
  let b := CoprimeBox.box k
  let w := fun j : Fin (b.length/4) => localSlots (block (List.ofFn fun i => tally (expAt b j i)))
  let eval := fun (j : Fin (b.length/4)) x => (boxSlot layout j x).matrix (layout.bits j)
  let reg := regroup hd (BoxAxis b)
  let relabel := reindexRingEquiv ℂ reg.symm
  have hw : boxPlan (tally k) = plan slotKind (List.ofFn w,tally (boxDepth k)) :=
    boxPlan_eq k
  obtain ⟨hp,hs,_⟩ := plan_correct slotKind layout.bits eval w (local_length_le h)
    (fun j x hx => ⟨boxSlot layout j x, (local_decode layout h j).2 x hx, rfl⟩)
  rw [← hw] at hp hs
  have matrix : ((boxPlan (tally k)).map (rowMatrix eval)).prod =
      tensorMatrix (fun j : Fin (b.length/4) => tensorMatrix (fun i =>
        axisPadding (b := Fin (axisPad b j i)) (axisMatrix (axisMod b j i)))) := by
    rw [hp]
    exact congrArg tensorMatrix (funext fun j => (local_decode layout h j).1)
  have hf : relabel (((boxPlan (tally k)).map (rowMatrix eval)).prod) = paddedFourier b := by
    rw [matrix]
    exact regroup_tensor hd (fun i : Fin b.length => axisPadding (b := Fin (BoxFin.padding b i))
      (axisMatrix (BoxFin.modulus b i)))
  exact ⟨hf, hs⟩

theorem orient_box_rows {b : List (ℕ × ℕ)} [∀ i, NeZero (BoxFin.modulus b i)]
    (hd : 4 ≤ b.length) (layout : BoxLayout b) (rows : List (Row SlotDescriptor)) (dir : Bool) :
    let eval := fun j x => (boxSlot layout j x).matrix (layout.bits j)
    let reg := regroup hd (BoxAxis b)
    let U := (reindexRingEquiv ℂ reg.symm) ((rows.map (rowMatrix eval)).prod)
    ((orientRows (dir,rows)).map (boxRow layout hd)).prod = (if dir then Uᴴ else U) := by
  let f := rowMatrix (fun j x => (boxSlot layout j x).matrix (layout.bits j))
  let reg := regroup hd (BoxAxis b)
  let relabel := reindexRingEquiv ℂ reg.symm
  cases dir
  · change (((rows.map (fun x => (false,x))).map (boxRow layout hd)).prod) = relabel ((rows.map f).prod)
    rw [map_list_prod, List.map_map, List.map_map]
    rfl
  · change (((rows.reverse.map (fun x => (true,x))).map (boxRow layout hd)).prod) =
        (((rows.map f).prod).submatrix reg reg)ᴴ
    rw [conjTranspose_submatrix, ← reverse_rows]
    change _ = relabel ((rows.reverse.map fun x => (f x)ᴴ).prod)
    rw [map_list_prod, List.map_map, List.map_map]
    rfl

/-- Both directed products from the machine's tape equal the normalized padded
Fourier transform. Every generated row decodes to an allowed global stage. -/
theorem directedPlan_correct (h : BoxShape.Valid k (BoxScale.width k) (CoprimeBox.box k))
    (hd : 4 ≤ (CoprimeBox.box k).length) (layout : BoxLayout (CoprimeBox.box k)) (dir : Bool) :
    let rows := directedPlan (dir,tally k)
    (rows.map (boxRow layout hd)).prod =
        (if dir then (paddedFourier (CoprimeBox.box k))ᴴ else paddedFourier (CoprimeBox.box k)) ∧
      (∀ r ∈ rows, BoxStage hd layout.bits (boxRow layout hd r)) ∧ rows.length = 3 * boxDepth k := by
  obtain ⟨hp,hs⟩ := boxPlan_correct h hd layout
  refine ⟨?_, orient_box_stages hd layout (boxPlan (tally k)) dir hs, directedPlan_length dir k⟩
  rw [directedPlan, orient_box_rows, hp]

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileDispatchPlans
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the normalized Walsh successor kernel on its reached lanes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Dispatch

open IntegerMultiplication Code Space KernelPass KernelPass.ComputableSyntax
open PhysicalWalsh PhysicalWalshNode PhysicalWalshContext GeneratorSyntax CommonRegisters

/-- The named plan body leaves both headers in place, acts on the real parent
lanes, and charges one unit of recursive time for each syntactic child call. -/
noncomputable def Body {a W : ℕ} (hw : 0<W) (p : Plan (a+1) W W) (scan arena : PhysicalWalshNode.Shape → ℕ)
    (cost : ∀ s, arena s ≤ scan s) (cmd : Cmd) : Prop :=
  let vm := spec hw p scan arena cost
  let u := fun t : vm.Step => t.val.shape
  let src := fun t : vm.Step => lane (a+1) W (u t) t.val.row
  let dst := fun t : vm.Step => (nodeOps hw p).applyPlan p (u t) (src t)
  Runs cmd vm.meter p.calls u (fun t => send (packet (work a W) (u t) (src t)))
    (fun t => send (packet (work a W) (u t) (dst t)))

end PhysicalWalshCompile.Dispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshEffectiveHeaders
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective source family for selected-Walsh piece headers

One interpreter reads both template parameters and the compact width rulers.
Its program and polynomial exponent are uniform. Specialization prepends the
parameter pair as a computably emitted program literal.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Carry Staff Strip PhysicalWalshNode CommonRegisters GeneratorSyntax

variable {I : Type} {r : Regime I} {a b k s w j t : I → ℕ}

theorem jointHeader (ha : Realizes r a) (base : ∀ i, 1 < a i)
    (hb : Realizes r b) (branch : ∀ i, 0 < b i) (hk : Realizes r k)
    (hs : Realizes r s) (hw : Realizes r (fun i => w i+1))
    (hj : Realizes r j) (ht : Realizes r t) (fits : ∀ i, (a i)^(j i) ≤ s i / 2) :
    r.Has (fun i => Header.wire (a i) (shape (a i) (b i) (branch i) (k i) (s i) (w i) (j i) (t i))) := by
  have pow : Realizes r (fun i => a i^(j i)) := ((Figure.of_spoken ha).repeated hj).pay
    ((diameter s hs).mono (fun i => (fits i).trans (Nat.div_le_self ..)))
  have bits : Realizes r (fun i => grow (a i) (j i)) := (Realizes.fix 2).times pow
  have off : Realizes r (fun i => offset (a i) (s i) (j i) (t i)) :=
    ((Realizes.fix 2).times ((hs.dividing (Realizes.fix 2)).rem pow)).plus (ht.times bits)
  have pref := (ParamHeader.paddedRows_figure ha base hb hk hs).multiplied
    ((Figure.natural 2).repeated off)
  have suff := (Figure.natural 2).repeated ((hs.minused off).minused bits)
  exact (Regime.Has.pair hj (Regime.Has.pair bits hw)).pair ((Header.toBinary pref).pair (Header.toBinary suff))

/-- Tabulate every header on the actual run-time base and branching factor. -/
theorem jointHeaders (ha : Realizes r a) (base : ∀ i, 1 < a i)
    (hb : Realizes r b) (branch : ∀ i, 0 < b i) (hk : Realizes r k)
    (hs : Realizes r s) (hw : Realizes r (fun i => w i+1)) :
    r.Has (fun i => (schedule (a i) (b i) (branch i) (k i) (s i) (w i)).map (Header.wire (a i))) := by
  let len (i : I) := (walshPieceDigits (a i) (s i)).length
  let n (u : Across len) := digit (a u.1) (s u.1) u.2.val
  have H : Realizes r len := digitLen ha base hs
  have sj := landing len H s hs
  have aj := landing len H a ha
  have jj := floor_ len H
  have D : Realizes (signal len H) n := digitAt aj (fun i => base i.1) sj jj
  have term : (signal n D).Has (fun z : Across n => Header.wire (a z.1.1)
      (shape (a z.1.1) (b z.1.1) (branch z.1.1) (k z.1.1) (s z.1.1) (w z.1.1) z.1.2.val z.2.val)) :=
    jointHeader (w := fun z : Across n => w z.1.1) (landing n D _ aj) (fun z => base z.1.1)
      (landing n D _ (landing len H b hb)) (fun z => branch z.1.1)
      (landing n D _ (landing len H k hk)) (landing n D _ sj)
      (landing n D _ (landing len H _ hw)) (landing n D _ jj) (floor_ n D)
      (fun z => (Nat.lt_digits_length_iff (base z.1.1) (s z.1.1 / 2)).mp z.1.2.isLt)
  let wire (u : Across len) (t : Fin (n u)) := Header.wire (a u.1)
    (shape (a u.1) (b u.1) (branch u.1) (k u.1) (s u.1) (w u.1) u.2.val t.val)
  have both := (harvest len H (fun i j => List.ofFn (wire ⟨i,j⟩)) (harvest n D wire term)).ez Easy.flatten
  simpa only [Function.comp_def,schedule,List.map_flatten,List.map_ofFn,len,n,wire] using both

noncomputable def jointInput : Regime Instance where
  scale x := x.1.val.1+x.1.val.2+x.2.1+x.2.2.1+x.2.2.2
  header x := .fork (ParamLiterals.literal x.1.val.1 x.1.val.2) (scheduleInput.header x.2)
  gauge := by
    refine ⟨1,12,fun x => ?_⟩
    change size ((tally x.1.val.1,tally x.1.val.2),((tally x.2.1,tally x.2.2.1),tally (x.2.2.2+1))) ≤ _
    simp only [size_prod,size_tally,tally_length,pow_one]
    omega

theorem jointTask : ∃ d C : ℕ,
    let t (x : Instance) := C*(jointInput.scale x + 1)^d
    Space.BoundedTask t t jointInput.header (fun x => send (native x.1.val.1 x.1.val.2 x.1.property.2 x.2)) := by
  have given : jointInput.Has (fun x => ((tally x.1.val.1,tally x.1.val.2),
      ((tally x.2.1,tally x.2.2.1),tally (x.2.2.2+1)))) := Regime.self
  have ha : Realizes jointInput (fun x => x.1.val.1) := given.ez (Easy.fst.compose Easy.fst)
  have hb : Realizes jointInput (fun x => x.1.val.2) := given.ez (Easy.fst.compose Easy.snd)
  have tail := given.ez Easy.snd
  have hk : Realizes jointInput (fun x => x.2.1) := tail.ez (Easy.fst.compose Easy.fst)
  have hs : Realizes jointInput (fun x => x.2.2.1) := tail.ez (Easy.fst.compose Easy.snd)
  have hw : Realizes jointInput (fun x => x.2.2.2+1) := tail.ez Easy.snd
  obtain ⟨b',hb',task⟩ := jointHeaders (w := fun x : Instance => x.2.2.2)
    ha (fun x => x.1.property.1) hb (fun x => x.1.property.2) hk hs hw
  obtain ⟨d,C,bound⟩ := jointInput.gauge.add hb'
  refine ⟨d,C,(Space.BoundedTask.of_time task).mono (fun x => ?_) (fun x => bound x)⟩
  exact (Nat.le_add_left (b' x) (jointInput.header x).count).trans (bound x)

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGroupedFixed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed commands on the boundary of the grouped Walsh sweep

The six record operations use one command each across all widths, arities
and input arrays. The proofs instantiate each operation on its full input
type before specializing the resource bound to a caller.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GroupedCommand

open IntegerMultiplication Code Space FixedPoint
open EffectiveBoundedTask (Runs)

noncomputable def easyCmd {α β : Type} [Codec α] [Codec β] {f : α → β} (hf : Easy f) : Cmd :=
  (BoundedTask.of_time hf).choose

noncomputable def beginCmd := easyCmd Pieces.easy_begin
noncomputable def enterCmd := easyCmd Pieces.easy_enter
noncomputable def leaveCmd := easyCmd Pieces.easy_leave

noncomputable def trimCmd := (Padding.truncate TrimInput.w TrimInput.n TrimInput.ys TrimInput.fits).choose

noncomputable def makeWidthCmd := (Pieces.makeWidth GridInput.k GridInput.s GridInput.sel GridInput.row).choose

end PhysicalWalsh.GroupedCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPaddingCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A named effective padding command

The shared interpreter reads the radix and fanout alongside the two
width counters. Specialization emits those two constants before entering
the interpreter. Every template uses the same finite register set.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.PaddingCommand

open IntegerMultiplication Code Space Staff Strip Carry CommonRegisters GeneratorSyntax EffectiveBoundedTask
open PaddingHeader (extra)

noncomputable def regime : Regime Descriptor where
  scale := scale
  header v := send (params v,widths v)
  gauge := by
    refine ⟨1,7,fun v => ?_⟩
    change size (params v,widths v) ≤ 7*(scale v+1)^1
    simp only [params,widths,scale,size_prod,size_tally,tally_length,pow_one]
    omega

theorem count_task : ∃ d C : ℕ, let t v := C*(scale v+1)^d+surplus v+num v
    BoundedTask t t regime.header (fun v => send (tally (surplus v),tally (num v))) := by
  have input : regime.Has (fun v => (params v,widths v)) := Regime.self
  have A : Realizes regime Descriptor.A := input.ez (Easy.fst.compose Easy.fst)
  have W : Realizes regime Descriptor.W := input.ez (Easy.fst.compose Easy.snd)
  have k : Realizes regime Descriptor.k := input.ez (Easy.snd.compose Easy.fst)
  have s : Realizes regime Descriptor.s := input.ez (Easy.snd.compose Easy.snd)
  have m : Mint regime (fun v => (tally (surplus v),tally (num v))) :=
    (Mint.tally (ParamHeader.extra_figure A Descriptor.radix W k s)).pair (Mint.tally (PaddingHeader.total_figure k))
  obtain ⟨d,C,h⟩ := m.bounded
  refine ⟨d,C,h.bound 4 4 ?_ ?_⟩ <;> intro v <;>
    simp only [regime,size_prod,size_tally,tally_length] <;> omega

noncomputable def budget (d C : ℕ) (v : Input) :=
  C*(scale v.toDescriptor+1)^d+size (params v.toDescriptor,start v)+volume v

theorem easy_associate : Easy associate := by unfold associate; fun_prop

theorem core_exists : ∃ c : Cmd, ∃ d C : ℕ, EffectiveBoundedTask.Runs c (budget d C) (budget d C)
    (fun v => send (params v.toDescriptor,start v)) (fun v => send (stop v)) := by
  obtain ⟨d,C,count⟩ := count_task
  have associateTask := BoundedTask.of_time (easy_associate.on (fun v : Input => (params v.toDescriptor,start v)))
  have header := (count.on Input.toDescriptor).left (fun v => send (marks v))
  have append := Padding.appendZeros Input.w (fun v => surplus v.toDescriptor) Input.xs (fun v e => by
    have h := v.len; rw [e,List.length_nil] at h; exact (Nat.two_pow_pos v.k).ne h)
  simp only [Input.len] at append
  have chain := (associateTask.compose header).compose append
  have joint : BoundedTask (budget d C) (budget d C)
      (fun v => send (params v.toDescriptor,start v)) (fun v => send (stop v)) := by
    apply chain.bound 10 10 <;> intro v
    all_goals
      let comp := C*(scale v.toDescriptor+1)^d
      let N := num v.toDescriptor
      let E := surplus v.toDescriptor
      let z := size (params v.toDescriptor,start v)
      have occ : E ≤ N := v.occ
      have pos : 0 < N := Nat.two_pow_pos v.k
      have len : N ≤ volume v := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have res : (N+E+1)*(v.w+1) ≤ 3*volume v :=
        (Nat.mul_le_mul_right (v.w+1) (show N+E+1 ≤ 3*N by omega)).trans_eq (Nat.mul_assoc ..)
      have saved : size (marks v) ≤ z := by dsimp only [z,start]; simp only [size_prod]; omega
    · change z+(comp+E+N)+(N+E+1)*(v.w+1)+1 ≤ 10*(comp+z+volume v+1)
      omega
    · change max (max (z+z) (comp+E+N+size (marks v))) ((N+E+1)*(v.w+1))+1 ≤ 10*(comp+z+volume v+1)
      omega
  obtain ⟨c,H⟩ := joint
  exact ⟨c,d,C,H⟩

noncomputable def core := core_exists.choose

/-- Prefix the fixed interpreter with the two template literals. -/
noncomputable def padCmd (A W : ℕ) := ParamLiterals.command A W core

end PhysicalWalsh.PaddingCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGroupedCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective grouped selected-Walsh command

A single emitter attaches the grid width, pads the spectator rows, runs the supplied
even-piece command, restores the original length, and dispatches the terminal
parity branch. The varying parameters enter the padding interpreter as literals.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GroupedCommand

open IntegerMultiplication Code Space FixedPoint KernelPass CommonRegisters GeneratorSyntax
open EffectiveBoundedTask KernelEffectiveFamily Filter Pieces

noncomputable def boundaryCmd (pad sweep : Cmd) : Cmd :=
  ((((beginCmd.join (rightCmd pad)).join enterCmd).join (rightCmd sweep)).join leaveCmd).join
    (rightCmd trimCmd)

end PhysicalWalsh.GroupedCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeVerifiedAtlas
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Loom.instFiniteStateBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnFinite _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FlatAtlas.chart_pack _root_.OAI.Computability.NearSquareRoot.FlatAtlas.length_pack _root_.OAI.Computability.NearSquareRoot.Interchange.TemplateGeometry.length_maskBits _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native rectangle layouts and routing programs read from a passing certificate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.AddressROM

open IntegerMultiplication.Port StageLedger StageRoute RectangleAtlas Support InterchangeSlots InterchangeStageLift

variable {L B H : Type} [DecidableEq L] [Fintype L] [Fintype B]
  {r : B → Rectangle L} {a m b : ℕ} (w : Catalog r a m b) (hb : 1 < b) (hw : valid w = true)

include hb hw in
theorem legal_at (c : Chart r m) : ∀ op ∈ w c, op.legal Fin.val :=
  ((valid_iff hb w).mp hw).1 c |>.1

noncomputable def chartEquiv (c : Chart r m) (f : ℕ) :
    Equiv.Perm (Duplex (Fin (a+m+a)) (Tower b f)) := by
  letI : NeZero b := ⟨by omega⟩
  let g := run w c f
  have left : Function.LeftInverse
      (fun x => ((w c).reverse.map Lag.rewind).foldl (Lag.fire f) x) g :=
    fun x => Lag.backlist f x (w c) Fin.val (legal_at w hb hw c)
  exact Equiv.ofBijective g (Finite.injective_iff_bijective.mp left.injective)

noncomputable def layout (f : ℕ) : Layout r (Fin m) (Duplex (Fin (a+m+a)) (Tower b f)) where
  S j v := chartEquiv w hb hw (Chart.label false j v) f
  T j v := chartEquiv w hb hw (Chart.label true j v) f
  C j t := chartEquiv w hb hw (Chart.common j t) f
  prepareSrc u := chartEquiv w hb hw (Chart.prepare u) f
  prepareDst u := chartEquiv w hb hw (Chart.prepare u) f
  localSrc j u := chartEquiv w hb hw (Chart.localMap j u) f
  localDst j u := chartEquiv w hb hw (Chart.localMap j u) f
  source_triangle j u := Equiv.ext (((valid_iff hb w).mp hw).2.1 false j u f)
  target_triangle j u := Equiv.ext (((valid_iff hb w).mp hw).2.1 true j u f)

/-- No semantic choice enters the list supplied to the address interpreter. -/
noncomputable def instructions {I J : H → L} : Move r (Fin m) I J → List (Lag (Fin (a+m+a)) b)
  | .idle => []
  | .prepare u => w (Chart.prepare u)
  | .restore u => reverseList (w (Chart.prepare u))
  | .align j u => w (Chart.localMap j u)
  | .unalign j u => reverseList (w (Chart.localMap j u))
  | .gather j ⟨i,none⟩ => w (Chart.label false j (I i))
  | .gather j ⟨_,some t⟩ => w (Chart.common j t.1)
  | .distribute j ⟨i,none⟩ => reverseList (w (Chart.label true j (J i)))
  | .distribute j ⟨_,some t⟩ => reverseList (w (Chart.common j t.1))

include hb hw in
theorem reverse_legal (c : Chart r m) : ∀ v ∈ reverseList (w c), v.legal Fin.val := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact Lag.rewind_legal _ u (legal_at w hb hw c u (List.mem_reverse.mp hu))

include hb hw in
theorem instructions_legal {I J : H → L} (v : Move r (Fin m) I J) :
    ∀ op ∈ instructions w v, op.legal Fin.val := by
  cases v with
  | idle => simp [instructions]
  | prepare | align => exact legal_at w hb hw _
  | restore | unalign => exact reverse_legal w hb hw _
  | gather j t => rcases t with ⟨i,_ | d⟩ <;> exact legal_at w hb hw _
  | distribute j t => rcases t with ⟨i,_ | d⟩ <;> exact reverse_legal w hb hw _

noncomputable def cap {I J : H → L} (a : ℕ) : Move r (Fin m) I J → ℕ
  | .idle | .align .. | .unalign .. => 0
  | _ => 54*(a+2)

open IntegerMultiplication.Loom IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic

end Interchange.AddressROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFamily
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

namespace NativeFamily

/-- Bind the proven joint selector to a concrete backend assembled over
numerical templates. Its center may refer back to the common caller. -/
noncomputable def fromCenter (F : InterchangeROMFront.Core) (center : Template.Data → Cmd)
    (R degree : ℕ) (hc : Effective ltr center) (hw : ∀ x, Within R (center x))
    (runs : ∀ (j t : ℕ) (x : Template.Data), Template.Data.Valid j t x →
      Executes j x degree (controller F.cmd (center x) x.b (positions x.a x.m))) : NativeFamily where
  command u := let x := selected u; controller F.cmd (center x) x.b (positions x.a x.m)
  registers := max F.registers R
  degree := degree
  effective := by
    have num (i : ℕ) : Computable (fun u => (selected u).header i) :=
      (Template.Data.primrec_header i).to_comp.comp computable_selected
    exact effective_controller F.cmd (hc.comp computable_selected) (num 1)
      (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (num 3) (num 2)) (num 3))
  within u := node_within (F.pos.trans_le (le_max_left ..))
    (RegisterSelect.within_mono (le_max_left ..) _ F.cutoff)
    (RegisterSelect.within_mono (le_max_right ..) _ (hw (selected u)))
  run u := runs _ _ _ (Template.Data.selected_valid u.1 u.2)

end NativeFamily
end InterchangeROMFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEmit
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the chronological sequence of batched half-stage descriptors -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord.PermDirectory

open IntegerMultiplication Code Staff Strip Carry SynchronizedPermutationBudget

noncomputable def halves (u : Tally) : List HalfTicket :=
  (Iter.lineup u).map (false,·) ++ (Iter.lineup u).reverse.map (true,·)

noncomputable def expand (q : List HalfTicket × List Tally) : List BatchTicket :=
  q.1.flatMap (fun a => q.2.map (a,·))

noncomputable def passOrder (u : Tally) : List BatchTicket :=
  expand (halves (tally (SynchronizedPermutationBudget.width u.length)),
    Iter.lineup (tally (batches (PermHeader.groups u).length u.length)))

/-- Retain the full row query when generating the header for an individual
half-stage and batch. Each input row uses the same header compiler. -/
noncomputable def emitted {H : Type} (key : Query × BatchTicket → H) (q : Query) : List H :=
  polyPush key (q,passOrder q.2.1)

end ShortFourier.BatchWord.PermDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepTicket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building a permutation-pass directory directly from its indexed Fourier ticket -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking FixedLayerTickets
open ShortFourier.BatchWord SynchronizedPermutationBudget
open PermDirectory (Query BatchTicket batchTicket)

/-- Literal tree accepted by the directory interpreter at this ticket. -/
noncomputable def passDirectory {H : Type} [Codec H] (key : Query × BatchTicket → H) (dir : Bool) (k s : ℕ) : Tree :=
  Task.forest (fun a => send (key ((dir,tally k,tally s),batchTicket a)))
    (order k ((CoprimeBox.box k).length/4))

end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Completing the permutation branch from its native batched switch command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 2200000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking FixedLayerTickets
open ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram BoxFin PermutationSweep
open SynchronizedPermutationBudget (order)
open Benes (PackedAddress)

variable {I : Type} (n : I → ℕ) (h : ∀ i, Directory (n i)) (dir : I → Bool)

namespace PermutationBatch

variable {n h dir} (z : PermutationBatch n h dir)

variable (hd : ∀ i, 4 ≤ (box (n i)).length)

noncomputable def array (a : PackedAddress Unit (physicalWidth (box := box (n z.1.val.instanceIndex))) →
    Record (addressBits (n z.1.val.instanceIndex))) := tapeArray (rank z hd) (fun v => send (Dusk.mark v)) a

end PermutationBatch

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryRouter
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unconditional elementary routing of a Walsh column XOR

One two-bit lookup is applied for each position of the aligned slot pair.
The machine and its cut schedule are uniform in the node depth, both spectator
dimensions and the record width. Every pass reuses the same physical arena.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.ElementarySweep

open IntegerMultiplication Code Space PhysicalWalsh
open ElementarySchedule (slotWidth)

/-- The fallback clock pays one pass per bit of a slot on the actual record volume. -/
noncomputable def extra (A : ℕ) := prefixExtra A (slotWidth A)

end PhysicalWalshNode.ElementarySweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapPrefix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a Walsh lane to a dyadic prefix

Only the trailing prefix groups are padded. A binary computation on the
original compact node descriptor determines how many zero records to append
and the exact truncation length. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SwapPrefix

open IntegerMultiplication Code Strip Carry PhysicalWalsh Space

noncomputable def paddedSize (A W : ℕ) (s : Shape) := 2^(Nat.clog 2 (groups W s)) * inner A s

noncomputable def stream {s : Shape} (N : ℕ) (x : Data s) := (List.range N).map (Dusk.mark ∘ x)

theorem stream_size {s : Shape} (N : ℕ) (x : Data s) :
    size (stream N x) = N*(4*(s.w+1)+4)+1 := by
  unfold stream
  rw [← List.map_map,Padding.marks_size,List.length_map,List.length_range]

end PhysicalWalshNode.SwapPrefix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The clock of the width-dependent front XOR

The elementary pass is selected below the threshold needed for the interior
XOR. Above that threshold the native gate scans the dyadically extended prefix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontClock

open PhysicalWalsh ElementarySchedule

/-- Bit payload of the padded array, including both signed components. -/
noncomputable def volume (A W : ℕ) (s : Shape) := SwapPrefix.paddedSize A W s * (2*(s.w+1))

/-- Extra clock for the actual side of the native-gate threshold. -/
noncomputable def extra (A W : ℕ) (ρ : ℝ) (D : ℕ) (s : Shape) : ℕ :=
  if slotWidth A s < XorThreshold.cutoff D (Header.scale A s) then ElementarySweep.extra A s
  else XorThreshold.gateClock ρ (slotWidth A s) (volume A W s)

end PhysicalWalshNode.FrontClock

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepBeads
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unframed Fourier record arrays and the native binary-address cloth -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer
open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking PermutationSweep
open PhysicalWalsh.PositionCloth
open _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask (bare_count)

noncomputable section
section Bounded
variable {I : Type} {A : I → Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
  (rank : (i : I) → Fin (2^addressBits (n i)) ≃ A i)

/-- The marked coefficient stream at its native tape rank, for any intermediate
array reached by a preceding permutation of the packed field addresses. -/
noncomputable abbrev batchArray (v : (i : I) → A i → Record (addressBits (n i))) (i : I) :=
  tapeArray (rank i) (fun a => send (Dusk.mark a)) (v i)

end Bounded

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectiveTicket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective compilation of the full Beneš directory from a Fourier ticket -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint EffectiveBoundedTask DigitPacking FixedLayerTickets
open ShortFourier.BatchWord Benes.PackedBatchHeader

noncomputable def generateTicket {H : Type} (key : Tally × RowPass → H) (z : Tally × Ticket) :=
  PermDirectory.emitted (fun pass => key (z.1,pass)) (PermDirectory.ticketQuery z.2)

end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectivePlaced
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The generated Fourier opcode from one placed-batch command family -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
noncomputable section

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint DigitPacking EffectiveBoundedTask FixedLayerTickets
open ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram BoxFin PermutationSweep
open Benes.PackedBatchHeader (placedHeader placedHeader_poly)
open SynchronizedPermutationBudget (order)

variable {P : Type} [Primcodable P] {I : P → Type}
  (n : ∀ p, I p → ℕ) (h : ∀ p i, Directory (n p i)) (dir : ∀ p, I p → Bool)

/-- The callback consumes a true placed header, which contains readable geometry, two
relocation tables, and the switch plan. Its stream consists of the actual records
at their current positions after the preceding passes. -/
noncomputable def PlacedBatchFamily (D : P → ℕ) (hd : ∀ p i, 4 ≤ (box (n p i)).length) (arena tick : P → ℕ → ℕ) : Prop :=
  Family (fun p (z : PermutationBatch (n p) (h p) (dir p)) => tick p (n p z.1.val.instanceIndex))
    (fun p z => arena p (n p z.1.val.instanceIndex))
    (fun p z => .fork (send (z.descriptor (D p))) (z.array (hd p) (z.current (hd p))))
    (fun p z => z.array (hd p) (z.after (hd p)))

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerPermutationRunDataEffective
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective raw Fourier batches with measured time and workspace -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking EffectiveBoundedTask
open SynchronizedPermutationBudget Controlled.PositionProgram
open Benes.PackedBatchHeader (PassPoint)

variable {P : Type} [Primcodable P] {I : P → Type}
  (n : (p : P) → I p → ℕ) (h : ∀ p i, Directory (n p i)) (dir : (p : P) → I p → Bool)
  (D : P → ℕ) (hd : ∀ p i, 4 ≤ (box (n p i)).length) (hn : ∀ p i, 2 ≤ n p i)
  (big : ∀ p i, BoxPasses (addressBits (n p i)) (D p) 2)

noncomputable abbrev NativeMeasured (D : P → ℕ) (t s : (p : P) → NativePass (D p) → ℕ) :=
  Family t s (fun _ z => .fork (send z.val.1.descriptor) (PassPoint.beads z.val))
    (fun _ z => PassPoint.beads (PassPoint.move z.val))

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerEffectiveSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The literal chronological Fourier sweep for a supplied row command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code Space FixedCandidate ProductRecovery DigitPacking
open FixedPoint FixedLayerTickets ShortFourier.BatchWord GeneratorSyntax CommonRegisters
open EffectiveBoundedTask

noncomputable section

variable {I : Type} (n : I → ℕ) (hv : ∀ i, Directory (n i)) (dir : I → Bool)

theorem forest_getD_p0 {D : Type} [Codec D] (z : D) (l : List D) :
    Task.forest (fun j => send (l.getD j z)) (List.range l.length) = send l := by
  rw [← Task.forest_map send (fun j => l.getD j z), Task.forest_send]
  congr 1
  apply List.ext_getElem (by simp)
  intro i ha hb
  simp [List.getD, hb]

theorem sweep_run {I D : Type} [Codec D] {cmd : Cmd} (z : D) (rows : I → List D)
    (state : I → ℕ → Tree) (a V work : I → ℕ)
    (step : Runs cmd (fun e : (i : I) × Fin (rows i).length => a e.1) (fun e => work e.1)
      (fun e => .fork (send ((rows e.1)[e.2.val])) (state e.1 e.2.val))
      (fun e => state e.1 (e.2.val+1)))
    (hv : ∀ i, (send (rows i)).count ≤ V i)
    (hs : ∀ i j, j ≤ (rows i).length → (state i j).count ≤ V i) :
    Runs (sweepCmd cmd) (fun i => (rows i).length*a i+V i) (fun i => V i+work i)
      (fun i => .fork (send (rows i)) (state i 0)) (fun i => state i (rows i).length) := by
  have run := Runs.explicit_indexedSweep (cmd := cmd) (fun i => (rows i).length)
    (fun i j => send ((rows i).getD j z)) state a V work
    (Runs.explicit_conform step
      (t' := fun e : (i : I) × Fin (rows i).length => a e.1) (s' := fun e : (i : I) × Fin (rows i).length => work e.1)
      (u' := fun e : (i : I) × Fin (rows i).length => .fork (send ((rows e.1).getD e.2.val z)) (state e.1 e.2.val))
      (v' := fun e : (i : I) × Fin (rows i).length => state e.1 (e.2.val+1))
      (fun _ => rfl) (fun _ => rfl) (fun e => by simp [List.getD, e.2.isLt])
      (fun _ => rfl)) (fun i => by rw [forest_getD_p0]; exact hv i) hs
  simp only [forest_getD_p0] at run
  exact run

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerPlan
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-candidate transform program from physical opcode semantics

The physical branch at a ticket updates the array in packed address order.
The program translates the incoming and outgoing records through the fixed
directory equivalence. Its exact isometry at tick `t` is the matrix of ticket
`length - 1 - t` in the generated directed word.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code DigitPacking FixedPoint FixedCandidate Matrix WithLp
  SynchronizedLayers.ScheduleProgram ShortFourier ShortFourier.BatchWord ProductMatrixLayers
  SynchronizedPadding ResidueFourier ProductRecovery

noncomputable section

variable {n : ℕ} (h : Directory n) (hd : 4 ≤ (FixedCandidate.box n).length)

theorem unitaryTickets (dir : Bool) :
    letI := BoxFin.modulus_neZero h
    UnitaryFactors ((tickets n dir).map (ticketMatrix h hd)) := by
  let _ := BoxFin.modulus_neZero h
  intro M hM
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hM
  exact ((directedPlan_correct h hd (physicalLayout h) dir).2.1 r hr).unitary

set_option maxHeartbeats 2000000 in
noncomputable def recordStep (dir : Bool) (out : Fin (tickets n dir).length → Array n → Array n)
    (t : ℕ) (r : FixedCandidate.Axis n → Record (addressBits n)) : FixedCandidate.Axis n → Record (addressBits n) :=
  if ht : t < (tickets n dir).length then
    (out (ticketIndex t ht) (r ∘ (index h).symm)) ∘ index h else r

set_option maxHeartbeats 2000000 in
/-- The fixed-candidate plan uses the specified physical command on each chronological tick. -/
noncomputable def programOfRows (dir : Bool) (out : Fin (tickets n dir).length → Array n → Array n) : Program h :=
  letI := BoxFin.modulus_neZero h
  Layers.fromMatrices _ (unitaryTickets h hd dir) (recordStep h dir out)

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingLiteral
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying the common fenced controller to the effective literal digit family -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingLiteral

open IntegerMultiplication TM Code Bits Filter
open ChunkControl (Driver)
open ChunkTask ChunkLoop ChunkPhases

noncomputable def Spec (d : Driver) (C : ℕ) : Prop := ∀ p : ChunkTask.Input,
  StagingPhases.Calls d.load d.test d.prepare d.collect d.emit C Lea.answer p
    ((answer Lea.answer p).map Ltr.bit)

end StagingLiteral

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorInteriorHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical rulers of the interior Walsh XOR

A three-slot XOR keeps one leading slot inside the packed prefix and carries
all the slots after the moving window inside its payload. Its two packing
rulers are built from the original compact Walsh descriptor.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Interior

open IntegerMultiplication Code Strip Carry Staff PhysicalWalsh Space

noncomputable def L (A : ℕ) (s : Shape) := grow A (s.level-1)
noncomputable def P (A W : ℕ) (s : Shape) := Nat.clog 2 (groups W s) + L A s
noncomputable def B (a : ℕ) (s : Shape) := (a-3)*L (a+1) s
noncomputable def S (a : ℕ) (s : Shape) := s.suff*2^(B a s)
noncomputable def rows (a W : ℕ) (s : Shape) := 2^(P (a+1) W s + 3*L (a+1) s)

noncomputable def header (a W : ℕ) (s : Shape) :=
  ((tally (rows a W s), tally (S a s * (2*(s.w+1)))),
    Header.wire (a+1) s, tally (rows a W s * S a s), tally (2*(s.w+1)))

end PhysicalWalshNode.Interior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorDusk
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An aligned XOR on the original flat tape of fixed-point records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Strip IntegerMultiplication.Staff IntegerMultiplication.Loom
open IntegerMultiplication.Packed NearSquareRoot.Space NearSquareRoot.Controlled
open NearSquareRoot.Controlled.PositionProgram XorReserve XorSweep PhysicalWalshSwapCodec

noncomputable def duskRow {P L S w : ℕ} (x : ℕ → Dusk.Grain w) :
    Input P (3*L) (Fin (S*(2*(w+1)))) := fun bits pref =>
  payloadBeads S x (wordAddress L 1 (number pref) 0 bits)

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorInterior
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The canonical interior Walsh XOR on one physical lane

The outer prefix is extended to a dyadic interval and the trailing fields
are packed with the full nonbinary suffix. The resulting three-slot XOR
is run on the complete bit tapes before the padded groups are cropped.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Interior

open IntegerMultiplication Code Space PhysicalWalsh SwapPrefix XorThreshold

noncomputable def volume (a W : ℕ) (s : Shape) := paddedSize (a+1) W s * (2*(s.w+1))

noncomputable def extra (a W : ℕ) (ρ : ℝ) (s : Shape) := gateClock ρ (L (a+1) s) (volume a W s)

end PhysicalWalshNode.Interior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeSwapBits
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Whole-slot interchanges on the physical record ordinal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode
open KernelPass KernelScaleLayout

namespace SwapWord
open XorBits

/-- Apply a packed operation to the word above the entire low spectator
range, preserving its residue for every positive (possibly odd) stride. -/
noncomputable def stride (s : Shape) (f : ℕ → ℕ) (n : ℕ) := f (n/s.suff)*s.suff+n%s.suff

end SwapWord

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeSwapRouter
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembling physical interchanges of whole Walsh slots -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.Route
open IntegerMultiplication Code Space PhysicalWalsh KernelScaleLayout XorBits SwapWord Staff

/-- The trailing `cut` bits stay outside the rectangular swap and can be
moved by a logarithmic number of two-bit scans. -/
noncomputable def lowerSwap {a : ℕ} (cut : Shape → ℕ) (i j : Fin (a+1)) (s : Shape) (x : Data s) : Data s :=
  let L := grow (a+1) (s.level-1)
  x ∘ stride s (SwapWord.run (offset L i) (offset L j) (cut s))

noncomputable def upperSwap {a : ℕ} (cut : Shape → ℕ) (i j : Fin (a+1)) (s : Shape) (x : Data s) : Data s :=
  let L := grow (a+1) (s.level-1)
  x ∘ stride s (SwapWord.run (offset L i+cut s) (offset L j+cut s) (L-cut s))

end PhysicalWalshNode.Route

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapData
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Actual source ordinals and record volumes of the upper-slot interchange -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SlotSwap

open IntegerMultiplication Code Strip Strip.Dims Adic Space
open ElementarySchedule (slotWidth)

variable {a : ℕ} (W D : ℕ) (i j : Fin (a+1))

noncomputable def moved (s : Shape) (k : ℕ) :=
  let c := reserve D (a+1) s
  let b := stride i j s c
  wingSource (geometry W i j s c) (k/b)*b+k%b

noncomputable def bank (s : Shape) (x : Data s) : Packet where
  geometry := geometry W i j s (reserve D (a+1) s)
  width := wordWidth i j s (reserve D (a+1) s)
  bits := PhysicalWalshSwapCodec.payload (stride i j s (reserve D (a+1) s)) x
  exactWidth := PhysicalWalshSwapCodec.payload_length _ x

end PhysicalWalshNode.SlotSwap

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapRulers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the three headers of a wide Walsh slot swap

The small descriptor specifies the dimensions in binary and the bit-field
widths in unary. Only the record packing and unpacking commands require
numerically large tally rulers. Their lengths fit in the padded lane volume.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SlotSwap.Rulers

open IntegerMultiplication Code Strip Carry Staff PhysicalWalsh Space

variable {A : ℕ} (D W : ℕ) (i j : Fin A)

noncomputable abbrev layout (s : Shape) := geometry W i j s (reserve D A s)
noncomputable abbrev tail (s : Shape) := stride i j s (reserve D A s)

noncomputable def packHeader (s : Shape) :=
  (tally (layout D W i j s).grid.count,tally (wordWidth i j s (reserve D A s)))

noncomputable def unpackHeader (s : Shape) :=
  (tally ((layout D W i j s).grid.count * tail D i j s),tally (2*(s.w+1)))

end PhysicalWalshNode.SlotSwap.Rulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorOpcodeCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective bounded iteration of a native address opcode on the spectator rows

The actual native command is the sole varying argument of the row interpreter.
The header/gather and collection commands are chosen on the joint input type.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow

open IntegerMultiplication Code Adic Strip Staff Loom Packed
open Controlled Controlled.PositionProgram XorReserve NamedPacked
open CommonRegisters GeneratorSyntax Filter PositionRows

variable {X : Type} (r : Regime X) (P k : X → ℕ) (hP : Realizes r P)
    {U : X → Type} (u : (x:X) → Series (U x)) (op : X → Op) (f : (x:X) → Input (P x) (k x) (U x))


/-- Physical gate instruction on the original high-spectator/active-bit layout. -/
noncomputable def OpcodeAt (ρ : ℝ) (D : ℕ) (cmd : Cmd) := ∀{Y:Type}
    (s : Y→X) (B m Q factor : Y→ℕ), (∀y, (u (s y)).count ≤ pack (B y) (m y)) →
    (∀y, r.scale (s y) ≤ Q y) → (∀y, 0 < m y) → (∀y, payloadBits D (Q y) ≤ B y) →
    (∀y, 2*Spindle.modes k (τ:=ρ) (s y) ≤ factor y) → (∀y, factor y ≤ 2^P (s y)) →
    let V y := volume (P (s y)) (k (s y)) (B y) (m y)
    EffectiveBoundedTask.Runs cmd (fun y => V y*(factor y+1)) V
      (fun y => .fork (r.header (s y)) (store (u (s y)) (f (s y))))
      (fun y => store (u (s y)) (rewired P k op f (s y)))

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorNativeStage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling an opcode on an arbitrary number of high prefix rows

The two boundary programs are fixed once on the entire opcode/input world.
Subsequent choices of native program, subfamily, and resource reserves do
not change either boundary program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow

open IntegerMultiplication Code Adic Strip Staff Loom Packed
open Controlled Controlled.PositionProgram XorReserve NamedPacked
open CommonRegisters GeneratorSyntax Filter

variable {X : Type} (r : Regime X) (P k : X → ℕ) (hP : Realizes r P) (hk : Realizes r k)
    {U : X → Type} (u : (x:X) → Series (U x)) (op : X → Op)
    (f : (x:X) → Input (P x) (k x) (U x))

noncomputable def windowCmd (native : Cmd) :=
  let ends := rowEnds r P k hP hk u f (rewired P k op f)
  opcodeCmd ends.choose ends.choose_spec.choose native

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidatePermutationMeasurements
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The emitted permutation code on every arithmetic candidate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters
open KernelPass.ComputableSyntax
open IntegerMultiplication Code Filter FixedLayer GeneratorSyntax CommonRegisters
open Benes.PackedBatchHeader EffectiveBoundedTask

/-- The tape program is specified on every tuple. Its clocks and arenas depend
only on the tuple and its current array, including when its reserves are small. -/
structure PermutationMeasurements where
  good : Guess → Prop
  frequent : ∀ j, EventuallyReserves j good
  time : (p : Guess) → NativePass (exterior p) → ℕ
  space : (p : Guess) → NativePass (exterior p) → ℕ
  run : NativeMeasured exterior time space
  sharp : ∀ p, good p → ∀ x,
    time p x = nativeWork (Generator.midExponent (exponent p)) x.val.1 ∧ space p x = x.val.1.volumeB

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective affine controls on one native interchange layout -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress.Affine

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry IntegerMultiplication.Bits
  IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic CommonRegisters RegisterWitness GeneratorSyntax
  Space AffineAddress InterchangeROMAddress

variable {J : Type} [DecidableEq J] {n b f : ℕ} [NeZero b] (ord : J ≃ Fin n)
  (P G S : Tape) (hp : solid P) (hg : solid G) (hs : solid S) (hb : 2 ≤ b)

omit [NeZero b] in
theorem describes (x y : Spot J) (A B : InterchangeAffineMask.Row ℕ) :
    send (build InterchangeAffineMask.modulus (spec ord b x y A B,header f P G S)) =
      Task.forest (pairDesc tag)
        ((InterchangeAffineMask.colors A B).map (nativeFaces (f:=f) ord P G S hp hg hs hb x y A B)) := by
  have head (k : InterchangeAffineMask.Class ℕ) :
      send (comparisons ((((born (b^f),InterchangeAffineMask.encoded A,InterchangeAffineMask.encoded B),
        projection (location ord b x,header f P G S),projection (location ord b y,header f P G S)),
        born k.1,born k.2))) =
      pairDesc tag (nativeFaces (f:=f) ord P G S hp hg hs hb x y A B k) := by
    simp only [nativeFaces,pairDesc,tag,AffineAddress.input,comparisons,InterchangeAffineMask.literal,Prod.swap,send_prod]
  unfold build spec InterchangeAffineMask.template
  change send (((InterchangeAffineMask.colors A B).map _).map (fun k => comparisons ((((InterchangeAffineMask.modulus (tally b,tally f),
    InterchangeAffineMask.encoded A,InterchangeAffineMask.encoded B),projection (location ord b x,header f P G S),
    projection (location ord b y,header f P G S)),k)))) = _
  rw [InterchangeAffineMask.modulus_tally,List.map_map]
  induction InterchangeAffineMask.colors A B with
  | nil => rfl
  | cons k l ih =>
    simp only [List.map_cons,send_cons,Task.forest_cons,ih,Function.comp_apply,head]

noncomputable def width (x : Spot J) (a : Span b) (v : Keys P G S J (Block b f) → Tree) :
    Input InterchangeAffineMask.modulus where
  toBankInput := widthBank ord P G S hp hg hs hb x a v
  static := spec ord b x x (InterchangeAffineMask.widthRows a.neg a.top.count a.down.count).1
    (InterchangeAffineMask.widthRows a.neg a.top.count a.down.count).2
  layout := header f P G S
  describes := describes ord P G S hp hg hs hb x x _ _

noncomputable def gather (x y : Spot J) (h : Lag.early (ranking ord) x y) (a : Pinpoint b)
    (v : Keys P G S J (Block b f) → Tree) : Input InterchangeAffineMask.modulus where
  toBankInput := gatherBank ord P G S hp hg hs hb x y h a v
  static := spec ord b x y (InterchangeAffineMask.pinRows a).1 (InterchangeAffineMask.pinRows a).2
  layout := header f P G S
  describes := describes ord P G S hp hg hs hb x y _ _

end InterchangeROMAddress.Affine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native batch-frame calls to the compiled bank and unbank commands

The prefix view identifies a leading digit with the final coordinate of the
native prefix tape. It preserves the order of every record in each wing.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims

variable {I J : Type} {n b W : ℕ}
  (ord : J ≃ Fin n) (P G B : I → Tape) (f : I → ℕ)

noncomputable abbrev rawRecord (k : ℕ) (i : I) (v : BatchFrame.Value (J:=J) (b:=b) P G B f k) :=
  v i ∘ (BatchFrame.view (b:=b) ord P G B f k i).cast

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageMoves
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.Interchange.TemplateGeometry.length_maskBits _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMStage.Frame.Realization.indexEquiv_val _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.gather_rows _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.pivot_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_literal _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.width_rows _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checked source indices and oriented chart slots in each sparse stage route -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization
open Interchange Interchange.RectangleAtlas StageLedger StageRoute IntegerMultiplication.Port

variable {g : Frame} (r : Realization g)

noncomputable abbrev NativeMove := StageRoute.Move r.rect (Fin (queries g)) (r.sel true) (r.sel false)

noncomputable def slot (s : Bool) (c : Chart r.rect (queries g)) : Frame.Move :=
  some (s,FlatAtlas.chartIndex c)

/-- The packed table entry corresponding to a typed address operation. -/
noncomputable def operand : r.NativeMove → Frame.Move
  | .idle => none
  | .prepare e => slot r false (.prepare e)
  | .restore e => slot r true (.prepare e)
  | .align j e => slot r false (.localMap j e)
  | .unalign j e => slot r true (.localMap j e)
  | .gather j ⟨i,none⟩ => slot r false (.label false j (r.sel true i))
  | .gather j ⟨_,some b⟩ => slot r false (.common j b.1)
  | .distribute j ⟨i,none⟩ => slot r true (.label true j (r.sel false i))
  | .distribute j ⟨_,some b⟩ => slot r true (.common j b.1)

/-- Ordinary result of the source-row and chart-slot selector for a typed route. -/
noncomputable def CorrectRoute (n : ℕ) (src : r.Boundary (n+1) → r.Boundary n)
    (op : r.Boundary (n+1) → r.NativeMove) : Prop :=
  ∀ v, leg g n (r.code (n+1) v) = (r.code n (src v),r.operand (op v))

end InterchangeROMStage.Frame.Realization

namespace InterchangeROMStage
open IntegerMultiplication.Port Interchange

theorem rewind_encode {n b : ℕ} (c : Lag (Fin n) b) :
    rewindOp (Opcode.encode c) = Opcode.encode c.rewind := by
  cases c with
  | width => rfl
  | pivot => rfl
  | gather a k q =>
    cases q with
    | none => rfl
    | some s => simp [rewindOp,Opcode.encode,Lag.rewind,Pinpoint.opposite,Span.opposite,
        Opcode.numerator,s.top.pos]

noncomputable def lookup (A : List Opcode.Word) : Frame.Move → Opcode.Word
  | none => []
  | some (inverse,pos) =>
    let w := FlatAtlas.chart A pos
    if inverse then w.reverse.map rewindOp else w

namespace Frame.Realization

variable {g : Frame} (r : Realization g)

/-- Reading an oriented slot of a verified catalog gives exactly its typed P192
Lag instruction list, including the reversal and reciprocal/sign changes. -/
theorem lookup_operand {a b : ℕ} (w : AddressROM.Catalog r.rect a (queries g) b)
    (A : List Opcode.Word)
    (ha : ∀ c, FlatAtlas.chart A (FlatAtlas.chartIndex c) = (w c).map Opcode.encode)
    (m : r.NativeMove) :
    lookup A (r.operand m) = (AddressROM.instructions w m).map Opcode.encode := by
  have fwd (c : RectangleAtlas.Chart r.rect (queries g)) :
      lookup A (slot r false c) = (w c).map Opcode.encode := ha c
  have back (c : RectangleAtlas.Chart r.rect (queries g)) :
      lookup A (slot r true c) = (AddressROM.reverseList (w c)).map Opcode.encode := by
    simp [slot,lookup,ha,AddressROM.reverseList,List.map_reverse,List.map_map,Function.comp_def,rewind_encode]
  cases m with
  | idle => rfl
  | prepare e => exact fwd _
  | restore e => exact back _
  | align j e => exact fwd _
  | unalign j e => exact back _
  | gather j t => rcases t with ⟨i,_ | b⟩ <;> exact fwd _
  | distribute j t => rcases t with ⟨i,_ | b⟩ <;> exact back _

end Frame.Realization
end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyTemplate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.Interchange.TemplateGeometry.length_maskBits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical native rectangle geometry of a verified raw template -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data
open InterchangeROMStage FlatAtlas RectangleAtlas InterchangeROMRepair

variable {j threshold : ℕ} {x : Data}

noncomputable def rect (x : Data) (b : Fin x.rectangles) : Rectangle (Fin x.labels) where
  sources := Finset.univ.filter fun v => FlatAtlas.mask x.mask x.labels x.rectangles false b v
  destinations := Finset.univ.filter fun v => FlatAtlas.mask x.mask x.labels x.rectangles true b v

theorem rect_represents (x : Data) : Represents x.mask x.rect := by
  intro s b v
  cases s <;> simp [rect]

/-- This realization reads the mask and both selections directly from the accepted data. -/
noncomputable def roleRealization (h : Valid j threshold x) : Frame.Realization x.roleFrame where
  rank := x.rank
  rect := x.rect
  sel s := if s then rowSel h else colSel h
  minor_length s := by cases s <;> first | exact (minor_lengths h).1 | exact (minor_lengths h).2
  minor_get s i := by
    have ℓ := minor_lengths h
    cases s
    · change x.col[i.val]? = some (NumericMinor.index x.col i.val)
      have lt : i.val < x.col.length := ℓ.2.symm ▸ i.isLt
      rw [NumericMinor.index,List.getD_eq_getElem _ _ lt,List.getElem?_eq_getElem lt]
    · change x.row[i.val]? = some (NumericMinor.index x.row i.val)
      have lt : i.val < x.row.length := ℓ.1.symm ▸ i.isLt
      rw [NumericMinor.index,List.getD_eq_getElem _ _ lt,List.getElem?_eq_getElem lt]
  incident_iff s v b := by
    change x.mask[(s.toNat*x.rectangles+b.val)*x.labels+v.val]?.getD false = true ↔
      v ∈ if s then (x.rect b).destinations else (x.rect b).sources
    rw [← List.getD_eq_getElem?_getD]
    exact x.rect_represents s b v

/-- Decode every active native chart directly from its verified literal word. -/
noncomputable def catalog (h : Valid j threshold x) : AddressROM.Catalog x.rect x.a x.m x.b :=
  fun c => Opcode.decodeWord (FlatAtlas.chart x.chart (chartIndex c)) (by
    have hc := ((valid_iff_on x.rect_represents x.chart).mp h.2.2.2.1).1 c
    simp only [FlatAtlas.shape,Bool.and_eq_true] at hc
    exact hc.1)

theorem catalog_word (h : Valid j threshold x) (c : Chart x.rect x.m) :
    FlatAtlas.chart x.chart (chartIndex c) = ((catalog h) c).map Opcode.encode :=
  (Opcode.encode_decodeWord _ _).symm

theorem catalog_valid (h : Valid j threshold x) : AddressROM.valid (catalog h) = true :=
  (catalog_iff x.rect_represents (radix_gt_one h) _ _ (catalog_word h)).mp h.2.2.2.1

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyLayout
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native coordinate and word semantics of selected template chart slots -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace Interchange.Template.Data
open InterchangeROMStage InterchangeSpectralRequest InterchangeSlots StageRoute RectangleAtlas Support
  IntegerMultiplication.Loom IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Port

variable {j threshold : ℕ} {x : Data}

theorem lookup_operand (h : Valid j threshold x) (v : (roleRealization h).NativeMove) :
    lookup x.chart ((roleRealization h).operand v) = (AddressROM.instructions (catalog h) v).map Opcode.encode :=
  (roleRealization h).lookup_operand _ _ (catalog_word h) v

noncomputable def nativeLayout (h : Valid j threshold x) [NeZero x.b] (P G S : Tape) (f : ℕ) :
    StageRoute.Layout x.rect (Fin x.m) (Keys P G S (Fin (x.a+x.m+x.a)) (Block x.b f)) :=
  extendLayout P G S (AddressROM.layout (catalog h) (radix_gt_one h) (catalog_valid h) f)

end Interchange.Template.Data

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyPayload
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Verified native repair of an arbitrary-width packet using a selected template -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace Interchange.Template.Data
open InterchangeROMRepair InterchangeSpectralFibre InterchangeROMRepair.Physical
  StageScript IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip.Dims Space
  InterchangeROM

variable {j threshold f : ℕ} {x : Data} {P G S : Tape} {D : Type}

variable [Fact (x.modulusIndex+1).Prime] [NeZero x.b]

/-- The pointwise pencil in the predictor uses the selected ground matrices,
minor inverse and the permuted native atlas with the physical payload attached. -/
noncomputable def stagePayload (h : Valid j threshold x) :
    x.Wide P G S f D → x.Wide P G S f D :=
  eval (withPayload D (nativeLayout h P G S f)).perm
    (stageBank x.rect (rowSel h) (colSel h) x.spec x.middleMatrix)

end Interchange.Template.Data

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepNative
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The compiled one-field spectral operation on packed ground-ring records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)
open InterchangeROMTable (numeral)

variable {I J D : Type} [DecidableEq J] {b n : ℕ}
  (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f l : I → ℕ)
  (payload : I → Series D) (j : J) (p half : ℕ) (inv : Bool)
  (x : (i : I) → domain (J:=J) (b:=b) P G B f i → D → ZMod (p+1)) (i : I)

/-- The allowance records a single recursive prediction cost and the linear shape/lookup passes. -/
noncomputable def packedCost (am ac : Allowance) : Allowance :=
  let rows := layoutRows (b:=b) ord P G B f i
  let h := header (f i) (P i) (G i) (B i)
  let q := request ord P G B f l payload j p x i
  let u := row rows (payload i) (x i)
  let v := row rows (payload i) fun k => x i (InterchangeSpectralRequest.swapAt j k)
  let y := row rows (payload i) fun k d =>
    InterchangeSpectralRequest.advance inv (half : ZMod (p+1)) j (fun k => x i k d) k
  let tm := fun k => SweepTable.mark (direction P G B f j i k)
  let mark := stripe rows tm
  let tags := Physical.Broadcast.output rows (fun _ => payload i) tm
  let a := Physical.Broadcast.factor * ((Task.forest id [mark,u]).count + tags.count + 1)
  let z := SweepTable.factor p half inv * (rows.count * (l i + 1) + 1)
  oneCost (send h) u v mark tags y am (uniformCost a) (pivotCost b n (ord j) h q.header u v ac)
    (uniformCost z)

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterGeometry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometry of the physical small-row bank and the full reserve ledger -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
  NearSquareRoot.InterchangeFrame NearSquareRoot.InterchangeROMExpose

noncomputable abbrev rowsAt (i : Input) (count : ℕ) :=
  BatchFrame.rows (b:=i.b) (ord i) (axisP i) (axisG i) (axisB i) (axisF i) count ()
noncomputable abbrev groupedRows (i : Input) (W : ℕ) := rowsAt i (BatchRows.groups i.b W)

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native command for banking, the cubic main swap, and the outer reserve swaps
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Port IntegerMultiplication.Loom
  NearSquareRoot.InterchangeROMRecursion NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
  NearSquareRoot.InterchangeROMExpose NearSquareRoot.InterchangeROMRepair NearSquareRoot.InterchangeROMRepair.Physical
  NearSquareRoot.InterchangeROMTable NearSquareRoot.InterchangeSpectralFibre

noncomputable abbrev stream (i : Input) (W : ℕ) (σ : key i W → key i W) :=
  stripe (Series.natural W) (fun u => stripe (groupedRows i W) (paddedRow i u ∘ σ))

noncomputable abbrev cubic (i : Input) {p l n : ℕ} (x : tensor i p l n) :=
  InterchangeROM.packet (send (groupedHeader i (l*n))) (LocalTable.Lift.bank (groupedRows i (l*n))
    (fun _ => Series.natural i.req.recordWidth) (fun k j => (k,j)) x)

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterCompile
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closing the actual selected controller on the entire native request type -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom NearSquareRoot.Space
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request NearSquareRoot.InterchangeROMExpose
  NearSquareRoot.InterchangeROMRecursion NearSquareRoot.InterchangeSpectralFibre

/-- The three local interfaces of the native center. Their wire types are
fixed before the complete controller is tied. The outside reserves, the
leaf case and both resource recurrences are discharged by `compile_native`. -/
noncomputable def Components {b p a m l n : ℕ} (q : Request b) (hb : 2 ≤ b) (hn : 0 < a+m+a) (hw : a+m+a < q.width)
    (ok : Packed (@value (p+1)) q) (parent enter main leave : Cmd)
    (limit B C U kb kc ku : ℕ) : Prop :=
  let i := InterchangeROMStars.frame a m q hb hn hw ok.1
  let tag := send (centerHeader i)
  let head := send (groupedHeader i (l*n))
  let op : key i (l*n) → key i (l*n) := swapMain (OuterReserves.main a m)
  At parent enter (job b) [] [] (.fork tag (centerPayload i)) (.fork tag (.fork head (stream i (l*n) id)))
    (B*(localMass q kb+1)) 0 0 ∧
  (∀ x : tensor i p l n, ∃ sm : List (Request b), sm.length ≤ limit ∧
    (∀ y ∈ sm, Packed (@value (p+1)) y ∧ y.width=f i ∧ y.recordWidth=q.recordWidth ∧
      y.rows.count=(groupedRows i (l*n)).count) ∧
    At parent main (job b) sm [] (cubic i x) (cubic i (permute x op)) (C*(localMass q kc+1)) 0 0) ∧
  At parent leave (job b) [] [] (.fork tag (.fork head (stream i (l*n) op)))
    (.fork tag (InterchangeROMStars.afterMain a m q hb hn hw ok.1)) (U*(localMass q ku+1)) 0 0

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepConcrete
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fully assembled numeric spectral leaf -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROMAddress InterchangeAddress GeneratorSyntax
open InterchangeROMRepair.Physical (Allowance)
open InterchangeROMTable (numeral)

variable {I J D : Type} [DecidableEq J] {b n : ℕ}
  (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f l : I → ℕ) (payload : I → Series D)
  (j : J) (p half : ℕ) (inv : Bool)
  (x : (i : I) → domain (J:=J) (b:=b) P G B f i → D → ZMod (p+1)) (i : I)

noncomputable def nativeCost (ac : Allowance) : Allowance :=
  let t := maskTime b n (ord j) (header (f i) (P i) (G i) (B i)) (countRows (b:=b) ord P G B f i)
  packedCost ord P G B f l payload j p half inv x i (uniformCost t) ac

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankConcrete
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiled packed bank sweeps from the recursive interchange callback -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM InterchangeROMAddress InterchangeAddress
  GeneratorSyntax InterchangeSpectralFibre
open Physical (Positions directions Allowance Bank sweep)

variable {P G S : Dims.Tape} {p a m l s b f w : ℕ} {D : Type}
local notation "X" => Positions P G S a m b f
local notation "R" => ZMod (p+1)
local notation "J" => Fin (a+m+a)
local notation "ord" => Equiv.refl J

noncomputable abbrev layout (P G S : Dims.Tape) (a m b f : ℕ) :=
  layoutRows (b:=b) (Equiv.refl (Fin (a+m+a))) (fun _ : Unit => P) (fun _ => G) (fun _ => S)
    (fun _ => f) ()

noncomputable def rowCost (w half : ℕ) (inv : Bool) (pay : Series D) (child : Request b → Allowance) (j : J)
    (g : X → D → R) : Allowance :=
  Sweep.nativeCost ord (fun _ : Unit => P) (fun _ => G) (fun _ => S) (fun _ => f) (fun _ => w)
    (fun _ => pay) j p half inv (fun _ => g) () (child (request w pay j g))

end InterchangeROMRepair.SweepBank

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageQuote
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quotation of the complete Hamming stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage
open Opcode InterchangeROM GeneratorSyntax IntegerMultiplication IntegerMultiplication.Code
  InterchangeROMTable LoomRegisters CommonRegisters

/-- Compile every stage operator directly over raw arithmetic and literal chart words.
Ground rows occur in register-major, component-minor order. -/
noncomputable def rawStage (g : Frame) (p lanes : ℕ) (matrix : Frame.Table → List (List ℕ))
    (charts : List Word) (wordCmd : Word → Cmd) : Cmd :=
  program (fun t : Frame.Table => romPayload 0 (t.2.2.length*lanes)
    (spelledTable (matrixTable p (t.2.1.length*lanes) (matrix t))))
    (fun m => wordCmd (lookup charts m)) (g.script lanes)

end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelected
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The repair command generated from a numeric interchange template

Every instruction is built from the stored characteristic, chart, check
matrix and shape. The same register count works for every finite template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code GeneratorSyntax CommonRegisters
  Interchange.Template

noncomputable def stage (x : Data) : Cmd :=
  InterchangeROMStage.rawStage x.roleFrame (x.modulusIndex+1) (rows x)
    (InterchangeROMStageTable.gateMatrix x.stageParameters) x.chart (OpcodeProgram.word x.b (slots x))

noncomputable def commands (x : Data) : Leaf → Cmd
  | .duplicate => matrixLeaf x .duplicate
  | .stage => stage x
  | .extract => matrixLeaf x .extract
  | .forward => sweepLeaf x false
  | .correct => correct x
  | .backward => sweepLeaf x true
  | .restore => matrixLeaf x .restore
  | .copyCube => matrixLeaf x .copyCube
  | .finish => matrixLeaf x .finish

/-- Closed native syntax of the complete predictor, correction and restore schedule. -/
noncomputable def program (x : Data) : Cmd :=
  Physical.command (commands x) (steps (x.labels * rows x) (Sizes.pencilOrder x.m))

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFamilyComponents
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binding the three physical center operations to the selected template -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFamily

open IntegerMultiplication IntegerMultiplication.Code CommonRegisters GeneratorSyntax
  NearSquareRoot.Interchange NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
  NearSquareRoot.InterchangeROMOuter NearSquareRoot.InterchangeROMRepair
  NearSquareRoot.InterchangeROMRepair.Physical

/-- Generated center script, including both row-layout conversions and every
full-width reserve interchange. -/
noncomputable def center (enter leave : Template.Data → Cmd) (x : Template.Data) :=
  stage x.b x.a x.m (enter x) (Selected.program x) (leave x)

/-- The three actual operations at the boundary between their individual
machine proofs and the selected recursive family. The main command is the
canonical emitted Hermite program. -/
noncomputable def ComponentRuns (F : InterchangeROMFront.Core) (enter leave : Template.Data → Cmd)
    (kb kc ku : ℕ) : Prop :=
  ∀ (j t : ℕ) (x : Template.Data) (h : Template.Data.Valid j t x), ∃ B C U : ℕ,
    let parent := InterchangeROMFrame.node F.cmd (center enter leave x) x.b (positions x.a x.m)
    ∀ (q : Request x.b) (ok : Packed (@value (x.modulusIndex+1)) q)
      (hw : positions x.a x.m < q.width),
      Components (p:=x.modulusIndex) (a:=x.a) (m:=x.m) (l:=x.labels) (n:=Raw.rowCount x.m)
        q h.1.2.2.1.two_le (by have := h.1.2.2.2.2.2.1; omega)
        hw ok parent (enter x) (Selected.program x) (leave x) x.calls B C U kb kc ku

end InterchangeROMFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyCost
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recursive charges of the selected, decoded rectangle stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data
open InterchangeROMStage InterchangeROMRepair StageScript

variable {j threshold : ℕ} {x : Data}

/-- Price of the actual sequence loaded from an oriented chart-table operand. -/
noncomputable def wordPrice (h : Valid j threshold x) (op : (roleRealization h).NativeMove) :=
  Opcode.price (lookup x.chart ((roleRealization h).operand op))

noncomputable def predictorStage (h : Valid j threshold x) [Fact (x.modulusIndex+1).Prime] :
    Program (roleRealization h).NativeMove (x.WideIndex → x.Ground) (Fin x.labels) (Fin x.labels) :=
  stageBank x.rect (rowSel h) (colSel h) x.spec x.middleMatrix

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedRelease
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Peak space and child-call charges of the complete selected repair program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims Space InterchangeROM InterchangeAddress
  NearSquareRoot.Interchange.Template InterchangeROMStageVolume Interchange.StageScript InterchangeSpectralFibre

variable {j threshold f : ℕ} {x : Data} {P G S : Tape} {D : Type}
variable [Fact (x.modulusIndex+1).Prime] [NeZero x.b]

noncomputable abbrev wideBank (x : Data) (P G S : Tape) (f : ℕ) (pay : Series D) (u : x.Wide P G S f D) :=
  SweepBank.packed (SweepBank.layout P G S x.a x.m x.b f) pay u

noncomputable abbrev shortBank (x : Data) (P G S : Tape) (f : ℕ) (pay : Series D) (u : x.Short P G S f D) :=
  SweepBank.packed (SweepBank.layout P G S x.a x.m x.b f) pay u

noncomputable abbrev transfer (h : Data.Valid j threshold x) (P G S : Tape) (f : ℕ) (pay : Series D) :=
  Transition x.spec x.half (flags ∘ Prod.fst) (lift (directions false x.half))
    (lift (directions true x.half)) (Data.stagePayload h) (wideBank x P G S f pay) (shortBank x P G S f pay)

noncomputable def phaseCalls (h : Data.Valid j threshold x) (a : Leaf) :=
  price (Raw.rowCount x.m * cost (Data.wordPrice h) (Data.predictorStage h))
    (x.labels * Raw.checkCount x.m) x.m (0,a)

end InterchangeROMRepair.Physical.Selected

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing the exact address word selected by a stage operand

The same raw chart lookup supplies both the emitted code and its recursive
price. The interpretation theorem uses the catalog verified by the selected
template. Its exact word ledger is valid for every address and every
choice of payload predicate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Port
  IntegerMultiplication.Loom IntegerMultiplication.Adic IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeROMStage InterchangeAddress
  InterchangeROMRepair.Physical GeneratorSyntax InterchangeSpace

noncomputable def wordCmd (x : Data) : Opcode.Word → Cmd := OpcodeProgram.word x.b (x.a+x.m+x.a)

noncomputable def moveCmd (x : Data) (μ : Frame.Move) : Cmd := x.wordCmd (lookup x.chart μ)

theorem operand_admissible {j threshold : ℕ} {x : Data} (h : Valid j threshold x)
    (μ : (roleRealization h).NativeMove) :
    Opcode.admissible x.b (x.a+x.m+x.a) (lookup x.chart ((roleRealization h).operand μ)) = true := by
  rw [lookup_operand h μ,Opcode.admissible_encode_iff]
  exact AddressROM.instructions_legal (catalog h) (radix_gt_one h) (catalog_valid h) μ

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectWordBound
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computed local costs of selected native movement words -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom
  InterchangeROMStage InterchangeAddress GeneratorSyntax

/-- Geometry-independent factor of the supplied literal chart operation. -/
noncomputable def moveWeight (M C K e : ℕ) (x : Data) (μ : Frame.Move) : ℕ :=
  OpcodeProgram.wordWeight M C K e x.b (x.a+x.m+x.a) (lookup x.chart μ)

/-- Positive uniform bound on every operand, including reverse chart words
and the default empty word. -/
noncomputable def moveWeightMax (M C K e : ℕ) (x : Data) : ℕ :=
  let cost := OpcodeProgram.wordWeight M C K e x.b (x.a+x.m+x.a)
  (1 + cost []) + x.chart.foldr (fun w n => cost w + cost (w.reverse.map rewindOp) + n) 0

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyTrajectory
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Intermediate semantic banks of the eleven-stage rectangle script -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMStage.Frame.Realization
open Interchange StageRoute StageScript InterchangeROMStageTable InterchangeROMRepair

variable {g : Frame} (r : Realization g) {X : Type}

noncomputable def srcAt : (k : Fin 6) → r.Boundary (routePos k+1) → r.Boundary (routePos k)
  | 0 => Sum.elim id Sigma.fst
  | 1 => Sum.map id Prod.snd
  | 2 => Sum.elim id (fun (j,t) => gatherFrom r.rect (r.sel true) j t)
  | 3 => Sum.map id (fun (j,t) => (j,t.1))
  | 4 => Sum.map id (fun (j,e) => (j,e.2.1))
  | 5 => id

noncomputable def moveAt : (k : Fin 6) → r.Boundary (routePos k+1) → r.NativeMove
  | 0 => Sum.elim (fun _ => .idle) .prepare
  | 1 => Sum.elim (fun _ => .idle) (fun (j,e) => .align j e)
  | 2 => Sum.elim (fun _ => .idle) (fun (j,t) => .gather j t)
  | 3 => Sum.elim (fun _ => .idle) (fun (j,t) => .distribute j t)
  | 4 => Sum.elim (fun _ => .idle) (fun (j,e) => .unalign j e)
  | 5 => Sum.elim (fun _ => .idle) .restore

variable (p lanes : ℕ) [Fact p.Prime]
  (minor base : ℕ → ℕ → ℕ) (query : ℕ → ℕ → ℕ → ℕ)

noncomputable def pull (π : r.NativeMove → Equiv.Perm X) (k : Fin 6)
    (v : r.Boundary (routePos k) → X → Fin lanes → ZMod p)
    (u : r.Boundary (routePos k+1)) (a : X) :=
  v (r.srcAt k u) ((π (r.moveAt k u)).symm a)

variable (π : r.NativeMove → Equiv.Perm X) (data : Fin g.labels → X → Fin lanes → ZMod p)

noncomputable def transition : (n : ℕ) → (r.Boundary n → X → Fin lanes → ZMod p) →
      r.Boundary (n+1) → X → Fin lanes → ZMod p
  | 0 => r.pull p lanes π 0
  | 1 => r.pull p lanes π 1
  | 2 => r.point p lanes minor base query 0
  | 3 => r.pull p lanes π 2
  | 4 => r.point p lanes minor base query 1
  | 5 => r.pull p lanes π 3
  | 6 => r.point p lanes minor base query 2
  | 7 => r.pull p lanes π 4
  | 8 => r.point p lanes minor base query 3
  | 9 => r.pull p lanes π 5
  | 10 => r.point p lanes minor base query 4
  | _+11 => id

/-- Native values in the twelve boundary banks. -/
noncomputable def states : (n : ℕ) → r.Boundary n → X → Fin lanes → ZMod p :=
  Nat.rec (motive:=fun n => r.Boundary n → X → Fin lanes → ZMod p) data
    (r.transition p lanes minor base query π)

@[simp] theorem states_initial : r.states p lanes minor base query π data 0 = data := rfl

end InterchangeROMStage.Frame.Realization

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifySelected
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Interchange.Template.Data.enumerate_encode _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Twelve boundary states of the selected native pencil -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace Interchange.Template.Data

open InterchangeROMStage InterchangeROMStageTable InterchangeROMRepair InterchangeSpectralFibre
  StageScript IntegerMultiplication.Strip.Dims

variable {j threshold f : ℕ} {x : Data} {P G S : Tape} {D : Type}
  [Fact (x.modulusIndex+1).Prime] [NeZero x.b]

noncomputable def stageStates (h : Valid j threshold x) (v : x.Wide P G S f D) (n : ℕ) :
    (roleRealization h).Boundary n → x.Address P G S f × D → x.WideIndex → x.Ground :=
  let coeff := decode x.stageParameters
  (roleRealization h).states _ (Raw.rowCount x.m) coeff.minor coeff.base coeff.query
    (withPayload D (nativeLayout h P G S f)).perm v n

@[simp] theorem stageStates_initial (h : Valid j threshold x) (v : x.Wide P G S f D) : stageStates h v 0 = v :=
  rfl

end Interchange.Template.Data

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectWordState
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Actual child ledgers between successive typed sparse movement states

Each move permutes complete payload records. Its output is the register
occurrence in the verified eleven-operation trajectory. The record-width,
inherited shape, and finite ground-symbol assertions hold on the contents of
every recursive child appearing in the returned ledger.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom InterchangeROMStage
  InterchangeAddress InterchangeSpectralFibre InterchangeROMTable Space

variable {j threshold f : ℕ} {x : Data} {P G S : Tape} {D : Type}
  [Fact (x.modulusIndex+1).Prime] [NeZero x.b]

/-- The complete payload record at one address of the selected stage state. -/
noncomputable def stateRecord (h : Valid j threshold x) (pay : Series D) (v : x.Wide P G S f D)
    (n : ℕ) (row : (roleRealization h).Boundary n) (d : x.WideIndex) (a : x.Address P G S f) : Tree :=
  stripe pay fun k => numeral (stageStates h v n row (a,k) d).val

noncomputable abbrev recordGood (x : Data) {D : Type} (pay : Series D) : Tree → Prop :=
  InterchangePayloadBank.Good (I:=Unit) (D:=fun _ => D) (fun _ => pay)
    (fun a : x.Ground => numeral a.val) ()

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectWordUniform
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One computable movement coefficient for every scalar row of a chosen stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom
  InterchangeAddress InterchangeROMStage InterchangeROMTable Space

noncomputable def rowFactor (M C K e : ℕ) (x : Data) :=
  moveWeightMax M C K e x * (2*(2*(x.modulusIndex+1)+2)+1)

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTape
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native packed tapes at movement boundaries -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM InterchangeROMStageTable Space

variable {g : Frame} (r : Realization g)

noncomputable def fill (n d : ℕ) (x : r.Boundary n → Fin d → Tree) (v : Role) (j : ℕ) : Tree :=
  Function.extend (_root_.OAI.Computability.NearSquareRoot.InterchangeROMStageTable.slot r n d) (fun z => x z.1 z.2) (fun _ => .atom false) (v,j)

end InterchangeROMStage.Frame.Realization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageLedger
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The recursive request list of a literal Hamming stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage.Frame.Realization
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  IntegerMultiplication.Strip Space InterchangeSpace InterchangeROMSequence

variable {g : Frame} (r : Realization g) (d : ℕ) {Q : Type}

/-- Every scalar output of every route has its own expanded word and request list. -/
noncomputable abbrev Field (k : Fin 6) := r.Boundary (routePos k+1) × Fin d

noncomputable def ledger (qs : (k : Fin 6) → r.Field d k → List Q) : List Q :=
  (List.finRange 6).flatMap fun k => (r.cells (routePos k+1) d).flatMap (qs k)

end InterchangeROMStage.Frame.Realization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageComplete
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # End-to-end execution of the grouped interchange stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMStage

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM InterchangeROMStageTable InterchangeROMTable Frame.Realization Space

variable {A Y : Type} (c : Parameters) (r : Frame.Realization c.1) [Fact c.2.1.Prime]
  (addr : Series A) (payload : Series Y) (π : r.NativeMove → Equiv.Perm (A × Y))
  (data : Fin (Frame.labels c.1) → A × Y → Fin c.2.2.1 → ZMod c.2.1)

noncomputable abbrev stages (n : ℕ) :=
  r.states c.2.1 c.2.2.1 (decode c).minor (decode c).base (decode c).query π data n

/-- A scalar ground-field row with all payload entries aligned at each address. -/
noncomputable def runRow (n : ℕ) (z : r.Boundary n) (d : Fin c.2.2.1) : Tree :=
  stripe addr fun a => stripe payload fun i => numeral (stages c r π data n z (a,i) d).val

/-- The exact invariant on register zero, including the parent header. -/
noncomputable def runState (header : Tree) (n : ℕ) : Tree :=
  .fork header (r.Tape n c.2.2.1 (runRow c r addr payload π data n))

noncomputable def gateClock (c : Parameters) (H N w : ℕ) (k : Fin 5) :=
  84*H+_root_.OAI.Computability.NearSquareRoot.InterchangeROMStageTable.charge c (c.1.gate k (inputBoundary k)) N w+11

noncomputable def routeClock (c : Parameters) (V : ℕ) (k : Fin 6) :=
  ((c.1.bank (routePos k+1)).length*c.2.2.1+2)*(160*(V+1))

end InterchangeROMStage

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageStep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The exact open-recursion contract of the generated rectangle stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeROMStage
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Loom
  Space InterchangeSpace Frame.Realization InterchangeROMStageVolume InterchangeROMStageTable
  InterchangeROMSequence

variable {Q A Y : Type} (c : Parameters) (r : Frame.Realization c.1) [Fact c.2.1.Prime]
  (addr : Series A) (payload : Series Y) (π : r.NativeMove → Equiv.Perm (A × Y))
  (data : Fin (Frame.labels c.1) → A × Y → Fin c.2.2.1 → ZMod c.2.1)

/-- Total number of scalar field words, including identity words. Identity
words contribute no entries to the separate recursive request list. -/
noncomputable def fieldCount (g : Frame) (d : ℕ) := ∑ k : Fin 6, ((g.bank (routePos k+1)).length*d)

end InterchangeROMStage

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectFactor
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable stage costs at ordinary and enlarged record widths -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROMStage InterchangeROMStageVolume InterchangeROMRepair

noncomputable def chartFactor (M C K e : ℕ) (x : Data) :=
  stageFactor x.stageParameters + localFactor x.stageParameters +
    (fieldCount x.roleFrame (Raw.rowCount x.m)+1)*(4*rowFactor M C K e x)+1

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selected grouped-stage packets in the repair leaf ABI -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeROMTable InterchangeROMRepair
  InterchangeROMRepair.Physical InterchangeROMStage Space InterchangeROM

variable {j threshold f : ℕ} {x : Template.Data} {P G S : Dims.Tape} {D : Type}
  [Fact (x.modulusIndex+1).Prime] [NeZero x.b]

/-- The actual bank of ragged scalar-lane streams at one point in the selected trajectory. -/
noncomputable def stateTape (h : Valid j threshold x) (rows : Series (x.Address P G S f))
    (pay : Series D) (v : x.Wide P G S f D) (n : ℕ) : Tree :=
  (roleRealization h).Tape n (Raw.rowCount x.m) (fun w i =>
    stripe rows fun a => stripe pay fun d => numeral (stageStates h v n w (a,d) i).val)

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Price of the actual six sparse movement banks in the generated script -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data
open InterchangeROMStage InterchangeROMRepair

variable {j threshold : ℕ} {x : Data}

/-- Price the words in each generated row using the template's stored word array. -/
noncomputable def literalStageCharge (x : Data) := scriptCharge (fun op => Opcode.price (lookup x.chart op))
  (Frame.script x.roleFrame (Raw.rowCount x.m))

end Interchange.Template.Data

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageSelectBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected chart on a complete native repair bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Loom
  InterchangeAddress InterchangeROMStageVolume InterchangeROMSequence
  Interchange.Template Space InterchangeROM

/-- The literal stage calls its recorded children, whose record width is the
inherited user width. The local budget may charge a larger width. -/
noncomputable abbrev ChartStep {j threshold f : ℕ} {x : Data} [NeZero x.b] [Fact (x.modulusIndex+1).Prime]
    (h : Data.Valid j threshold x) (P G S : Tape) {D : Type} (pay : Series D)
    (childWidth localBound : ℕ) (z : x.Wide P G S f D) :=
  let hdr := send (InterchangeROMAddress.header f P G S)
  let N := (x.stageRows P G S f).count
  ∃ qs : List (Request x.b), qs.length = x.literalStageCharge ∧
    (∀ q∈qs, OpcodeProgram.Valid (b:=x.b) f N childWidth P G S (x.recordGood pay) q) ∧
    InterchangeROMSequence.Step (Request.job x.b) (stage x) hdr
      (Task.forest id (wideBank x P G S f pay z))
      (packet hdr (wideBank x P G S f pay (Data.stagePayload h z))) qs localBound localBound localBound

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedLeafStep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Leaf-wise open execution on a selected native repair bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims InterchangeAddress Interchange.Template InterchangeROM

/-- A leaf supplies a concrete list of valid recursive requests together with
its execution for arbitrary individual allowances on those requests. -/
noncomputable abbrev LeafStep {j threshold : ℕ} {x : Data} [NeZero x.b] [Fact (x.modulusIndex+1).Prime]
    (h : Data.Valid j threshold x) (P G S : Tape) (f : ℕ) {D : Type} (pay : Series D)
    (width bound : ℕ) (a : Leaf) (u v : List Tree) :=
  let hdr := send (InterchangeROMAddress.header f P G S)
  ∃ qs : List (Request x.b), qs.length ≤ phaseCalls h a ∧
    (∀ q∈qs, OpcodeProgram.Valid f (x.stageRows P G S f).count width P G S (x.recordGood pay) q) ∧
    InterchangeROMSequence.Step (Request.job x.b) (commands x a) hdr (Task.forest id u) (packet hdr v)
      qs bound bound bound

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankLedger
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The recursive-call ledger of the compiled auxiliary sweeps -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom
  CommonRegisters Space InterchangeROM InterchangeROMAddress InterchangeAddress InterchangeBatch LoomRegisters
open Physical (Positions Allowance Bank)

variable {J A : Type} {D : A → Type}

variable {P G S : Dims.Tape} {p a m l s b f w : ℕ} {E : Type}
local notation "X" => Positions P G S a m b f
local notation "R" => ZMod (p+1)

noncomputable def charge (w half : ℕ) (inv : Bool) (pay : Series E) (child : Request b → Allowance)
    (x y : Bank R (Fin l) (X × E) (Fin s)) : Allowance :=
  fieldCost (banks l s) (send (header f P G S)) (fun _ => Sweep.row (layout P G S a m b f) pay)
    (fun j _ => update inv (half:R) j) (fun j _ => rowCost w half inv pay child j) (order a m inv) (streams x y)

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapRulers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One Walsh ruler generator over explicit routing parameters

Arity, batch width, both slot ordinals and reserve degree arrive on the tape
beside the node descriptor. Binary magnitudes use short words. Tally expansion
is charged separately at the size of its output.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapRulers

open IntegerMultiplication Code Strip Staff Carry PhysicalWalsh PhysicalWalshNode Space

structure World where
  a : ℕ
  W : ℕ
  src : Fin (a+1)
  dst : Fin (a+1)
  depth : ℕ
  shape : Shape

noncomputable def control (t : World) : Control := (t.a+1,t.W,t.src.val,t.dst.val,t.depth)
noncomputable def descriptor (t : World) := Header.wire (t.a+1) t.shape
noncomputable def input (t : World) := (params (t.a+1) t.W t.src.val t.dst.val t.depth,descriptor t)
noncomputable def regime : Regime World := ⟨size ∘ input,send ∘ input, Dom.base _⟩

noncomputable def geometry (t : World) := SlotSwap.geometry t.W t.src t.dst t.shape (SlotSwap.reserve t.depth (t.a+1) t.shape)

noncomputable def packHeader (t : World) := SlotSwap.Rulers.packHeader t.depth t.W t.src t.dst t.shape
noncomputable def rectHeader (t : World) := (geometry t).header
noncomputable def unpackHeader (t : World) := SlotSwap.Rulers.unpackHeader t.depth t.W t.src t.dst t.shape

end PhysicalWalshCompileSwapRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapLiteral
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal specialization of a joint Walsh ruler program

The source prelude_ writes five tally constants and preserves the input node
descriptor. A single body reads this pair, so its register cutoff and the
degree of its compact setup time are independent of all five constants.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapRulers

open IntegerMultiplication Code Strip PhysicalWalsh PhysicalWalshNode CommonRegisters GeneratorSyntax
open KernelEffectiveFamily Filter

variable {Z : Type} [Codec Z]

noncomputable def Configured (f : World → Z) (extra : World → ℕ) (d : ℕ) (c : Control → Cmd) : Prop :=
  ∀ (a W : ℕ) (i j : Fin (a+1)) (D : ℕ), ∃ C : ℕ, ∀ (s : Shape) env r,
    let t : World := ⟨a,W,i,j,D,s⟩
    Fits env (c (control t)) (pile 0 (send (descriptor t)) r) (pile 0 (send (f t)) r)
      (C*((Header.scale (a+1) s+1)^d+extra t))

end PhysicalWalshCompileSwapRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryAgenda
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the actual elementary Walsh agenda from runtime parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryAgenda
open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileSwapRulers GeneratorSyntax CommonRegisters

/-- Each entry is the binary encoding of the three mixed-radix spectator
ranges. The tape machine only expands the entry it currently executes. -/
noncomputable def agenda (n : World → ℕ) (u : World) : List ElementarySchedule.Words :=
  List.ofFn fun j : Fin (n u) => ElementarySchedule.compact u.W u.src u.dst u.shape j.val

noncomputable def steps (trim : Bool) (u : World) := if trim then SlotSwap.reserve u.depth (u.a+1) u.shape else
  ElementarySchedule.slotWidth (u.a+1) u.shape

end PhysicalWalshCompileElementaryAgenda

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorRoute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named commands for composable flat Walsh routing passes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorRoute

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode PhysicalWalshCompile
open CommonRegisters GeneratorSyntax Filter

/-- A single named pass consumes the compact node header and one ordered row. -/
noncomputable def Flat {a W : ℕ} (scan arena : Shape → ℕ) (F : (s : Shape) → Data s → Data s) (c : Cmd) : Prop :=
  ClosedRuns c (fun t : XorInput W => scan t.shape) (fun t => arena t.shape)
    (fun t => send (Header.wire (a+1) t.shape, laneFlat (a+1) W t.shape t.row))
    (fun t => send (laneFlat (a+1) W t.shape (F t.shape t.row)))

variable {K : Kit} {R M : ℕ}

variable {a W : ℕ} {scan arena : Shape → ℕ}
noncomputable def meter (cost : ∀ s, arena s ≤ scan s) : Meter Shape := ⟨scan,arena,cost,fun _ _ _ _ => True⟩

end PhysicalWalshCompileXorRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorSwap
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a whole-slot swap from its low and high fields -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorSwap

open IntegerMultiplication Code PhysicalWalshNode PhysicalWalshCompileXorRoute
open KernelPass.ComputableSyntax (Raw)
open CommonRegisters GeneratorSyntax

/-- This is the row action of an elementary XOR on the specified low slots. -/
noncomputable def slice {a : ℕ} (cut : Shape → ℕ) (src dst : Fin (a+1)) (s : Shape) (x : Data s) : Data s :=
  x ∘ ElementarySweep.address src dst s (cut s)

end PhysicalWalshCompileXorSwap

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryCharge
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging a named compact-agenda prelude_ and its elementary bit passes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryRelease
open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode

/-- The volume of all records against which the per-bit scan is charged. -/
noncomputable def area (A : ℕ) (s : Shape) := (count A s+1)*(s.w+1)

end PhysicalWalshCompileElementaryRelease

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryRelease
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective physical prefix-XOR commands for varying Walsh templates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryRelease
open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode
open CommonRegisters GeneratorSyntax Filter
open PhysicalWalshCompileSwapRulers (Control World regime)
open PhysicalWalshCompileElementaryAgenda (steps agenda)
open ElementaryGate (Bits2)

noncomputable def world {a : ℕ} (W : ℕ) (i j : Fin (a+1)) (D : ℕ) (s : Shape) : PhysicalWalshCompileSwapRulers.World :=
  ⟨a,W,i,j,D,s⟩

noncomputable def cut (trim : Bool) (D A : ℕ) (s : Shape) :=
  if trim then SlotSwap.reserve D A s else ElementarySchedule.slotWidth A s

noncomputable def instanceOf {a W : ℕ} (stepsOf : World → ℕ)
    (bound : ∀ u, stepsOf u ≤ ElementarySchedule.slotWidth (u.a+1) u.shape) (i j : Fin (a+1)) (ne : i ≠ j) (D : ℕ) (t : XorInput W) :
    PhysicalWalshCompileLowWalk.World (direction (decide (i.val<j.val))) where
  w := t.shape.w
  count := groups W t.shape*PhysicalWalshNode.inner (a+1) t.shape
  steps := stepsOf (world W i j D t.shape)
  P n := ElementarySchedule.pref W i j t.shape n
  G n := ElementarySchedule.gap i j t.shape n
  B n := ElementarySchedule.suff i j t.shape n
  pPos _ := Nat.mul_pos (Nat.zero_lt_one.trans_le (Nat.le_max_left ..)) (Nat.two_pow_pos _)
  gPos _ := Nat.two_pow_pos _
  bPos _ := Nat.mul_pos (Nat.two_pow_pos _) t.shape.suff_pos
  dims n := ElementarySchedule.gate_count W ne t.shape t.positive
    (n.castLE (bound (world W i j D t.shape)))
  row n := t.row ∘ ElementarySweep.address i j t.shape n
  next n k := by
    rw [direction_eq]
    exact congrArg t.row (ElementarySweep.address_step i j ne t.shape
      (n.castLE (bound (world W i j D t.shape))) k)

noncomputable def Walks (b : Bool) (d C : ℕ) (cmd : Cmd) : Prop :=
  let S (t : PhysicalWalshCompileLowWalk.World (direction b)) :=
    C*(size (PhysicalWalshCompileLowWalk.tickets t)+1)^d+PhysicalWalshCompileLowWalk.volume t
  EffectiveBoundedTask.Runs cmd (fun t => (t.steps+1)*(S t+1)) S
    (fun t => send (PhysicalWalshCompileLowWalk.tickets t,PhysicalWalshCompileLowWalk.rows t 0))
    (fun t => send (PhysicalWalshCompileLowWalk.rows t t.steps))

end PhysicalWalshCompileElementaryRelease

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileGrade
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing a Walsh reserve degree from the runtime descriptor

A logarithmic degree gives a squared-logarithm reserve. Its value can be
supplied to the same universal header code as any literal degree, while the
physical caller retains one program for all shapes of its kernel template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileGrade
open IntegerMultiplication Code Strip Staff Carry PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileSwapRulers CommonRegisters GeneratorSyntax

noncomputable def live (u : World) := Nat.clog 2 (Header.scale (u.a+1) u.shape + 1)

noncomputable def regrade (u : World) : World := {u with depth := live u}

end PhysicalWalshCompileGrade

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryGraded
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective prefix XOR at a descriptor-dependent squared-logarithm reserve -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryRelease
open IntegerMultiplication Code Staff PhysicalWalshNode KernelPass.ComputableSyntax
open CommonRegisters GeneratorSyntax
open PhysicalWalshCompileSwapRulers (World regime)

noncomputable def gradedCut (A : ℕ) (s : PhysicalWalshNode.Shape) := SlotSwap.reserve (Nat.clog 2 (Header.scale A s+1)) A s

end PhysicalWalshCompileElementaryRelease

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform descriptor for a physical three-slot XOR

The native program receives just its two address widths. Both tallies fit
inside the original compact Walsh descriptor at every active interior node.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInteriorHeader

open IntegerMultiplication Code Space Strip Staff Carry PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileSwapRulers CommonRegisters GeneratorSyntax

/-- The native three-slot program's two address widths. -/
noncomputable def native (t : World) :=
  (tally (Interior.P (t.a+1) t.W t.shape),tally (Interior.L (t.a+1) t.shape))

noncomputable def nativeRegime : Regime World := ⟨size ∘ native,send ∘ native,Dom.base _⟩

theorem nativeP : Realizes nativeRegime (fun t : World => Interior.P (t.a+1) t.W t.shape) :=
  (show nativeRegime.Has native from nativeRegime.self).ez Easy.fst

theorem nativeL : Realizes nativeRegime (fun t : World => Interior.L (t.a+1) t.shape) :=
  (show nativeRegime.Has native from nativeRegime.self).ez Easy.snd

noncomputable def keys (t : World) :=
  ((tally (Interior.rows t.a t.W t.shape),tally (Interior.S t.a t.shape*(2*(t.shape.w+1)))),
    native t,tally (Interior.rows t.a t.W t.shape*Interior.S t.a t.shape),tally (2*(t.shape.w+1)))

end PhysicalWalshCompileInteriorHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One three-slot native command for all arities at a fixed exponent -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode Interior SwapPrefix
open PhysicalWalshCompileSwapRulers (World)
open PhysicalWalshCompileInteriorHeader (nativeRegime nativeP nativeL )
open PhysicalWalsh.XorThreshold

/-- The two compact address widths are the only geometry in the native
instruction controller. The unary rulers frame its input and output. -/
noncomputable def rawHeader (a W : ℕ) (s : Shape) :=
  XorWindow.duskHeader (send (tally (P (a+1) W s),tally (L (a+1) s))) (rows a W s) (S a s) s.w

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reusing a compact descriptor when the interior pass changes row length -/

namespace OAI
namespace Computability
namespace NearSquareRoot

open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileXorRoute (meter)

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode Interior SwapPrefix
open PhysicalWalshCompileXorRoute CommonRegisters GeneratorSyntax KernelPass.ComputableSyntax

/-- The real lane before padding and the cropped XOR result after the
canonical gate, at separate bounds for native time and all live rows. -/
noncomputable def LargeOn (ρ : ℝ) (pred : PhysicalWalshNode.Shape → Prop) (d a W : ℕ) (ha : 4 ≤ a) (c : Cmd) : Prop :=
  let s (u : {t : XorInput W // pred t.shape}) := u.val.shape
  let V := allowance (a+1) d
  ClosedRuns c (fun u => V (s u)+extra a W ρ (s u)) (V ∘ s)
    (fun u => send (Header.wire (a+1) (s u),laneFlat (a+1) W (s u) u.val.row))
    (fun u => send (laneFlat (a+1) W (s u) (PhysicalWalshNode.xor a (axes a ha) (s u) u.val.row)))

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorEnds
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Termination of the compiled interior pass for arbitrary native clocks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode Interior SwapPrefix
open PhysicalWalshCompileXorRoute PhysicalWalshCompile

/-- Unrestricted correctness at the original real-lane boundary. -/
noncomputable def TotalOn (a W : ℕ) (ha : 4 ≤ a) (pred : PhysicalWalshNode.Shape → Prop) (c : Cmd) : Prop :=
  Ends c (fun i : {t : XorInput W // pred t.shape} =>
    send (Header.wire (a+1) i.val.shape,laneFlat (a+1) W i.val.shape i.val.row))
    (fun i => send (laneFlat (a+1) W i.val.shape (PhysicalWalshNode.xor a (axes a ha) i.val.shape i.val.row)))

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorCodecCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed physical packing and unpacking commands shared by every Walsh plan -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication Code Space EffectiveBoundedTask PhysicalWalshSwapCodec

theorem packTask :
    let V (p:Packet) := (p.n*p.s+1)*(p.w+1)
    BoundedTask V V (fun p => send ((tally p.n,tally (p.s*(2*(p.w+1)))),
      (List.range (p.n*p.s)).map (Dusk.mark ∘ p.data)))
      (fun p => send ((List.range p.n).map (payload p.s p.data))) :=
  packOrdinal Packet.w Packet.s Packet.n Packet.data Packet.n_pos Packet.s_pos

theorem unpackTask :
    let V (p:Packet) := (p.n*p.s+1)*(p.w+1)
    BoundedTask V V (fun p => send ((tally (p.n*p.s),tally (2*(p.w+1))),
      (List.range p.n).map (payload p.s p.data)))
      (fun p => send ((List.range (p.n*p.s)).map (Dusk.mark ∘ p.data))) :=
  unpackOrdinal Packet.w Packet.s Packet.n Packet.data Packet.n_pos Packet.s_pos

/-- The physical codec does not depend on arity, exponent, or component width. -/
noncomputable def packCmd : Cmd := packTask.choose
noncomputable def unpackCmd : Cmd := unpackTask.choose

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorDuskCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a named packed XOR into the physical Dusk record command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication Code Strip Space EffectiveBoundedTask CommonRegisters GeneratorSyntax Filter
open Controlled.PositionProgram XorSweep
noncomputable section

/-- Both codecs and all physical packet rearrangements have fixed source
files. Only the native XOR core varies with the generated candidate. -/
noncomputable def duskCmd (gate : Cmd) := threeCmd packCmd gate unpackCmd

end
end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorForestCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named commands for the aligned XOR opcode schedule

A single header program prepares the annotated forest on the initial parameter
family. Every restricted call uses this same program and a three-register
tail loop around the supplied native opcode interpreter.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code Strip Space EffectiveBoundedTask CommonRegisters GeneratorSyntax
open Controlled Controlled.PositionPreparation Controlled.PositionProgram

namespace XorForest

variable {X : Type} {r : Regime X}

variable {ops : X → List Op}

/-- The forest constructor is chosen once for the parameter regime before
any of its later restrictions, opcode routines, or clock bounds are supplied. -/
theorem namedPrep (h : r.Has ops) : ∃ c : Cmd, ∃ D H : ℕ,
    let b x := H*(r.scale x+1)^D
    let key x (q : Op) := Tree.fork (r.header x) (send q)
    let forest x := Task.forest (key x) (ops x)
    _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask.Runs c b b r.header forest ∧ (∀ x, (forest x).count ≤ b x) ∧
      ∀ x q, q ∈ ops x → (key x q).count ≤ b x := by
  obtain ⟨D,H,⟨cmd,run⟩,forest,keys⟩ := bounded (default : Op) h
  exact ⟨cmd,D,H,run,forest,keys⟩

noncomputable def prepCmd (h : r.Has ops) : Cmd := (namedPrep h).choose

theorem prepCmd_spec (h : r.Has ops) : ∃ D H : ℕ,
    let b x := H*(r.scale x+1)^D
    let key x (q : Op) := Tree.fork (r.header x) (send q)
    let forest x := Task.forest (key x) (ops x)
    _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask.Runs (prepCmd h) b b r.header forest ∧ (∀ x, (forest x).count ≤ b x) ∧
      ∀ x q, q ∈ ops x → (key x q).count ≤ b x := (namedPrep h).choose_spec

theorem boundedProgramWithSetup_run {prepCmd cmd : Cmd} (k G : X → ℕ)
    (D H : ℕ)
    (prep : _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask.Runs prepCmd (fun x => H*(r.scale x+1)^D) (fun x => H*(r.scale x+1)^D) r.header
      (fun x => Task.forest (fun q : Op => .fork (r.header x) (send q)) (XorSweep.program (k x/3) (G x))))
    (forestCap : ∀ x, (Task.forest (fun q : Op => .fork (r.header x) (send q))
      (XorSweep.program (k x/3) (G x))).count ≤ H*(r.scale x+1)^D)
    (keyCap : ∀ x q, q ∈ XorSweep.program (k x/3) (G x) →
      (Tree.fork (r.header x) (send q)).count ≤ H*(r.scale x+1)^D) :
    ∀ {J : Type} (select : J → X) {Y : J → Type}
      (box : (j : J) → ((Fin (k (select j)) → Bool) → Y j) → Tree)
      (V factor : J → ℕ) (C : ℕ),
      (∀ j, 0 < G (select j)) → (∀ j, (r.scale (select j)+1)^D ≤ V j) →
      (∀ j f, (box j f).count ≤ C*V j) →
      let key j (q : Op) := Tree.fork (r.header (select j)) (send q)
      let stages j := XorSweep.program (k (select j)/3) (G (select j))
      let cost j := V j*(factor j+1)
      _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask.Runs cmd (fun i : (j : J) × {q // q ∈ stages j} × ((Fin (k (select j)) → Bool) → Y j) => cost i.1)
        (fun i => V i.1) (fun i => .fork (key i.1 i.2.1) (box i.1 i.2.2))
        (fun i => box i.1 (i.2.2 ∘ fun w => act (G (select i.1)) w i.2.1)) →
      _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask.Runs (programCmd prepCmd cmd) (fun i : (j : J) × ((Fin (k (select j)) → Bool) → Y j) =>
        (4+3*G (select i.1))*cost i.1+1) (fun i => V i.1)
        (fun i => .fork (r.header (select i.1)) (box i.1 i.2))
        (fun i => box i.1 (i.2 ∘ directed (XorSweep.gate (k (select i.1)/3)))) := by
  intro J select Y box V factor C pos reserve cell key stages cost stage
  let I := (j : J) × ((Fin (k (select j)) → Bool) → Y j)
  let room j := (H+C+1)*V j
  have space (j) : V j ≤ room j := Nat.le_mul_of_pos_left _ (by omega)
  have setup (j) := Nat.mul_le_mul_left H (reserve j)
  have tables (j) : (Task.forest (key j) (stages j)).count ≤ room j :=
    ((forestCap (select j)).trans (setup j)).trans (Nat.mul_le_mul_right _ (by omega))
  have live (j f) : (box j f).count ≤ room j :=
    (cell j f).trans (Nat.mul_le_mul_right _ (by omega))
  have enough (j) : V j ≤ cost j := Nat.le_mul_of_pos_right _ (by omega)
  have keys (j q) (hq : q ∈ stages j) : cost j + (key j q).count + 1 ≤ (H+2)*cost j := by
    have keySize := ((keyCap (select j) q hq).trans (setup j)).trans (Nat.mul_le_mul_left H (enough j))
    change (key j q).count ≤ H*cost j at keySize
    have positive : 0 < cost j := ((pow_pos (Nat.succ_pos _) D).trans_le (reserve j)).trans_le (enough j)
    rw [Nat.add_mul]
    omega
  have sweep := XorSweep.boundedProgram_run (k ∘ select) (G ∘ select) pos key box
    (fun j => (H+2)*cost j) room (fun j _ => cost j)
    (Runs.explicit_mono stage (fun _ => le_rfl) (fun i => space i.1)) tables live keys
  let calls j := 4+3*G (select j)
  let total j := calls j*cost j+1
  have batch := Runs.explicit_bound sweep (time' := fun i => total i.1) (space' := fun i => V i.1) (H+2) (H+C+1)
    (by
      intro i
      change calls i.1*((H+2)*cost i.1)+1+1 ≤ (H+2)*(calls i.1*cost i.1+1+1)
      rw [Nat.mul_left_comm]
      simp only [Nat.mul_succ]
      omega)
    (by
      intro i
      change (H+C+1)*V i.1+1 ≤ (H+C+1)*(V i.1+1)
      rw [Nat.mul_succ]; omega)
  have boot := Runs.explicit_left (Runs.explicit_on prep (fun i : I => select i.1)) (fun i => box i.1 i.2)
  have start := Runs.explicit_bound boot (time' := fun i => total i.1) (space' := fun i => V i.1) (H+1) (H+C+1)
    (by
      intro i
      have v := (enough i.1).trans (Nat.le_mul_of_pos_left (cost i.1) (by dsimp [calls]; omega : 0 < calls i.1))
      have cap := (setup i.1).trans (Nat.mul_le_mul_left H (Nat.le_succ_of_le v))
      change _ ≤ H*total i.1 at cap
      simp only [Nat.succ_mul, Nat.mul_succ]; omega)
    (by
      intro i
      have head := setup i.1
      have data := cell i.1 i.2
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_succ]
      omega)
  unfold programCmd
  exact Runs.explicit_bound (Runs.explicit_compose start batch) 2 1 (fun _ => by dsimp only [total, calls]; omega) (fun _ => by simp)

theorem boundedProgramWith {prepCmd : Cmd} (k G : X → ℕ)
    (D H : ℕ)
    (prep : _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask.Runs prepCmd (fun x => H*(r.scale x+1)^D) (fun x => H*(r.scale x+1)^D) r.header
      (fun x => Task.forest (fun q : Op => .fork (r.header x) (send q)) (XorSweep.program (k x/3) (G x))))
    (forestCap : ∀ x, (Task.forest (fun q : Op => .fork (r.header x) (send q))
      (XorSweep.program (k x/3) (G x))).count ≤ H*(r.scale x+1)^D)
    (keyCap : ∀ x q, q ∈ XorSweep.program (k x/3) (G x) →
      (Tree.fork (r.header x) (send q)).count ≤ H*(r.scale x+1)^D) :
    ∀ {J : Type} (select : J → X) {Y : J → Type}
      (box : (j : J) → ((Fin (k (select j)) → Bool) → Y j) → Tree)
      (V factor : J → ℕ) (C : ℕ),
      (∀ j, 0 < G (select j)) → (∀ j, (r.scale (select j)+1)^D ≤ V j) →
      (∀ j f, (box j f).count ≤ C*V j) →
      let key j (q : Op) := Tree.fork (r.header (select j)) (send q)
      let stages j := XorSweep.program (k (select j)/3) (G (select j))
      let cost j := V j*(factor j+1)
      ∀ {stage : Cmd}, _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask.Runs stage (fun i : (j : J) × {q // q ∈ stages j} × ((Fin (k (select j)) → Bool) → Y j) => cost i.1)
        (fun i => V i.1) (fun i => .fork (key i.1 i.2.1) (box i.1 i.2.2))
        (fun i => box i.1 (i.2.2 ∘ fun w => act (G (select i.1)) w i.2.1)) →
      _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask.Runs (programCmd prepCmd stage) (fun i : (j : J) × ((Fin (k (select j)) → Bool) → Y j) =>
        (4+3*G (select i.1))*cost i.1+1) (fun i => V i.1)
        (fun i => .fork (r.header (select i.1)) (box i.1 i.2))
        (fun i => box i.1 (i.2 ∘ directed (XorSweep.gate (k (select i.1)/3)))) := by
  intro J select Y box V factor C pos reserve cell key stages cost stage run
  exact boundedProgramWithSetup_run k G D H prep forestCap keyCap select box V factor C pos reserve cell run

theorem boundedProgramOnNamed (k G : X → ℕ)
    (h : r.Has (fun x => XorSweep.program (k x/3) (G x))) :
    ∃ D : ℕ, ∀ {J : Type} (select : J → X) {Y : J → Type}
      (box : (j : J) → ((Fin (k (select j)) → Bool) → Y j) → Tree)
      (V factor : J → ℕ) (C : ℕ),
      (∀ j, 0 < G (select j)) → (∀ j, (r.scale (select j)+1)^D ≤ V j) →
      (∀ j f, (box j f).count ≤ C*V j) →
      let key j (q : Op) := Tree.fork (r.header (select j)) (send q)
      let stages j := XorSweep.program (k (select j)/3) (G (select j))
      let cost j := V j*(factor j+1)
      ∀ {stage : Cmd}, _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask.Runs stage (fun i : (j : J) × {q // q ∈ stages j} × ((Fin (k (select j)) → Bool) → Y j) => cost i.1)
        (fun i => V i.1) (fun i => .fork (key i.1 i.2.1) (box i.1 i.2.2))
        (fun i => box i.1 (i.2.2 ∘ fun w => act (G (select i.1)) w i.2.1)) →
      _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask.Runs (programCmd (prepCmd h) stage) (fun i : (j : J) × ((Fin (k (select j)) → Bool) → Y j) =>
        (4+3*G (select i.1))*cost i.1+1) (fun i => V i.1)
        (fun i => .fork (r.header (select i.1)) (box i.1 i.2))
        (fun i => box i.1 (i.2 ∘ directed (XorSweep.gate (k (select i.1)/3)))) := by
  obtain ⟨D,H,prep,forestCap,keyCap⟩ := prepCmd_spec h
  exact ⟨D,boundedProgramWith k G D H prep forestCap keyCap⟩

end XorForest
end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorStageWorld
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The runtime instruction and data seen by the native XOR opcode

Every input in the joint domain has an actual opcode from the computed XOR
forest and an arbitrary intermediate array. The type is fixed independently
of the code selected by the emitter and of its row-cost exponent.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication Code Adic Strip Staff Loom Packed
open Space Controlled Controlled.PositionProgram XorReserve

noncomputable abbrev OpWorld {X : Type} (P k : X → ℕ) (U : X → Type) :=
  (x : X) × {q // q ∈ instructions (k x)} × Input (P x) (k x) (U x)

section Descriptor
variable {X : Type} (r : Regime X) (P k : X → ℕ) (hk : Realizes r k) (U : X → Type)

noncomputable def opLabel (x:X) (z : {q // q ∈ instructions (k x)} × Input (P x) (k x) (U x)) :=
  send z.1.val

include hk in
theorem opSize :
    Dom (fun s : OpWorld P k U => r.scale s.1) (fun s => (opLabel P k U s.1 s.2).count) := by
  have table := XorSweep.program_has (third_realizes hk) (guardWidth_realizes hk)
  exact (table.extent.map (Sigma.fst : OpWorld P k U → X)).mono fun s => (size_bel s.2.1.prop).le

/-- The physical instruction carries the joint global descriptor on its left. -/
noncomputable def opRegime : Regime (OpWorld P k U) := onboard r (opLabel P k U) (opSize r P k hk U)

theorem opPrefix (hp : Realizes r P) : Realizes (opRegime r P k hk U) (fun j => P j.1) :=
  onboard_small _ (opSize r P k hk U) _ hp

theorem opWidth : Realizes (opRegime r P k hk U) (fun j => k j.1) :=
  onboard_small _ (opSize r P k hk U) _ hk

theorem opInstruction : (opRegime r P k hk U).Has (fun j => j.2.1.val) :=
  onboard_hat _ (opSize r P k hk U)

theorem opValid (v : OpWorld P k U) : WellFormed (k v.1) (guardWidth (k v.1)) v.2.1.val :=
  XorSweep.program_valid _ v.2.1.prop

end Descriptor

/-- A single named opcode command on every instruction of the forest. -/
noncomputable def StagesAt {X : Type} (r : Regime X) (P k : X → ℕ) {U : X → Type}
    (u : (x:X) → Series (U x)) (ρ : ℝ) (D : ℕ) (stage : Cmd) : Prop :=
  ∀ {Y : Type} (select : Y → X) (B m Q factor : Y → ℕ),
      (∀ y, (u (select y)).count ≤ pack (B y) (m y)) → (∀ y, r.scale (select y) ≤ Q y) →
      (∀ y, 0 < m y) → (∀ y, payloadBits D (Q y) ≤ B y) →
      (∀ y, 2*Spindle.modes k (τ:=ρ) (select y) ≤ factor y) → (∀ y, factor y ≤ 2^P (select y)) →
      let V y := volume (P (select y)) (k (select y)) (B y) (m y)
      let T := (y:Y) × {q // q ∈ instructions (k (select y))} × Input (P (select y)) (k (select y)) (U (select y))
      EffectiveBoundedTask.Runs stage (fun t:T => V t.1*(factor t.1+1)) (fun t => V t.1)
        (fun t => .fork (.fork (r.header (select t.1)) (send t.2.1.val)) (store (u (select t.1)) t.2.2))
        (fun t => store (u (select t.1)) (t.2.2 ∘ fun b =>
          act (guardWidth (k (select t.1))) b t.2.1.val))

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorGateCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The named gate interpreter for a native Walsh XOR

The emitted program reads a forest of actual native instructions. Each
instruction enters the supplied stage with the original global header and
the current record array. The forest program and its degree are fixed once
for the entire joint parameter domain.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication Code Adic Strip Staff Loom Packed
open Space Controlled Controlled.PositionProgram XorReserve CommonRegisters GeneratorSyntax Filter

section Geometry
variable {X : Type} (r : Regime X) (k : X → ℕ) (hk : Realizes r k)

include hk in
theorem instructionTable : r.Has (fun x => instructions (k x)) :=
  XorSweep.program_has (third_realizes hk) (guardWidth_realizes hk)

/-- The polynomial degree of the fixed forest setup, before specifying the opcode. -/
noncomputable def forestDegree : ℕ :=
  (XorForest.boundedProgramOnNamed k (fun x => guardWidth (k x)) (instructionTable r k hk)).choose

noncomputable def gateCmd (stage : Cmd) : Cmd :=
  XorForest.programCmd (XorForest.prepCmd (instructionTable r k hk)) stage

end Geometry

/-- The complete XOR forest, operating on rows with arbitrary actual spectator data. -/
noncomputable def GateAt {X : Type} (r : Regime X) (P k : X → ℕ) {U : X → Type} (u : (x:X) → Series (U x))
    (ρ : ℝ) (D : ℕ) (cmd : Cmd) : Prop :=
  ∀ {Y : Type} (select : Y → X) (B m Q factor : Y → ℕ),
      (∀ y, (u (select y)).count ≤ pack (B y) (m y)) → (∀ y, r.scale (select y) ≤ Q y) →
      (∀ y, 0 < m y) → (∀ y, payloadBits D (Q y) ≤ B y) →
      (∀ y, 2*Spindle.modes k (τ:=ρ) (select y) ≤ factor y) → (∀ y, factor y ≤ 2^P (select y)) →
      let V y := volume (P (select y)) (k (select y)) (B y) (m y)
      let T := (y:Y) × Input (P (select y)) (k (select y)) (U (select y))
      EffectiveBoundedTask.Runs cmd (fun t:T => (4+3*guardWidth (k (select t.1)))*(V t.1*(factor t.1+1))+1)
        (fun t => V t.1) (fun t => .fork (r.header (select t.1)) (store (u (select t.1)) t.2))
        (fun t => store (u (select t.1)) (t.2 ∘ directed (XorSweep.gate (k (select t.1)/3))))

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorNativeFamily
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a family of named native gates for the large Walsh interior -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code Space Strip PhysicalWalsh PhysicalWalshNode Interior SwapPrefix
open PhysicalWalshCompileSwapRulers (World)
open PhysicalWalshCompileInteriorHeader (nativeRegime )
open Controlled.PositionProgram PhysicalWalsh.XorThreshold CommonRegisters GeneratorSyntax

noncomputable def worldPrefix (t : World) := P (t.a+1) t.W t.shape
noncomputable def worldSlot (t : World) := L (t.a+1) t.shape
noncomputable def worldBits (t : World) := 3*worldSlot t
noncomputable def worldCells (t : World) := S t.a t.shape*(2*(t.shape.w+1))
noncomputable def worldRow (t : World) := Series.natural (worldCells t)

/-- Execution contract at the native interpreter boundary, jointly in all
template arities, layout parameters, and record widths. -/
noncomputable abbrev WorldGate (ρ : ℝ) (D : ℕ) (cmd : Cmd) :=
  XorWindow.GateAt nativeRegime worldPrefix worldBits worldRow ρ D cmd

theorem nativeWidth : Staff.Realizes nativeRegime worldBits :=
  (Staff.Realizes.fix 3).times PhysicalWalshCompileInteriorHeader.nativeL

/-- The forest builder has a fixed degree for the two-width universal
descriptor, so effective opcode reserve degrees remain effective. -/
noncomputable def forestReserve := XorWindow.forestDegree nativeRegime worldBits nativeWidth

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorGateTotal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Totality of the emitted XOR instruction forest

At a fixed descriptor the instruction list and the possible finite arrays
are finite. Their maximum resource consumption therefore gives a common
arena for the named forest interpreter even without a rate certificate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication Code Adic Strip Staff Loom Packed Controlled Controlled.PositionProgram

/-- The opcode command returns the correctly permuted array for every
well-formed instruction emitted at this descriptor and every input array. -/
noncomputable def StagesTotal {X : Type} (r : Regime X) (P k : X → ℕ) {U : X → Type}
    (u : (x:X) → Series (U x)) (cmd : Cmd) : Prop :=
  ∃ t s : OpWorld P k U → ℕ, EffectiveBoundedTask.Runs cmd t s
    (fun i => .fork (.fork (r.header i.1) (send i.2.1.val)) (store (u i.1) i.2.2))
    (fun i => store (u i.1) (i.2.2 ∘ fun b => act (guardWidth (k i.1)) b i.2.1.val))

/-- Unrestricted correctness of the complete named gate on its physical array. -/
noncomputable def GateTotal {X : Type} (r : Regime X) (P k : X → ℕ) {U : X → Type}
    (u : (x:X) → Series (U x)) (cmd : Cmd) : Prop :=
  ∃ t s : ((x:X) × Input (P x) (k x) (U x)) → ℕ, EffectiveBoundedTask.Runs cmd t s
    (fun i => .fork (r.header i.1) (store (u i.1) i.2))
    (fun i => store (u i.1) (i.2 ∘ directed (XorSweep.gate (k i.1/3))))

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorCanonical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical opcode commands on the actual XOR payload series

The fixed prefix computes a unary width and an opcode from the caller's
descriptor. The canonical command then sees the same serialized record
bits in the order of the actual payload series.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication Code Adic Strip Staff Loom Packed Controlled Controlled.PositionProgram NamedPacked

/-- A single header preparation works for all eligible canonical opcode
programs and all their exponents on the specified joint input domain. -/
theorem opcodeFromCanonical {I : Type} {r : Regime I} (k : I → ℕ) (op : I → Op)
    (hk : Realizes r k) (hop : r.Has op) (legal : ∀ i, WellFormed (k i) (guardWidth (k i)) (op i))
    {U : I → Type} (u : (i : I) → Series (U i)) (f : (i : I) → Block 2 (k i) → U i → Bead) :
    ∃ prep : Cmd, (∀ c ρ, OpAt c ρ id →
      BreezeAt (prep.join c) (Spindle.modes k (τ:=ρ)) r (fun i => (line 2 (k i)).count) (fun i => (u i).count)
        (fun i => Tree.fork (r.header i) (stripe (line 2 (k i)) (fun a => strip (u i) (f i a))))
        (fun i => stripe (line 2 (k i)) (fun a => strip (u i) (f i (nativeOp (k i) (guardWidth (k i)) (op i) a))))) ∧
    ∀ c (time : Call id → ℕ), EffectiveTask.Runs c time Call.input Call.output →
      ∃ t, EffectiveTask.Runs (prep.join c) t
        (fun i => Tree.fork (r.header i) (stripe (line 2 (k i)) (fun a => strip (u i) (f i a))))
        (fun i => stripe (line 2 (k i)) (fun a => strip (u i) (f i (nativeOp (k i) (guardWidth (k i)) (op i) a)))) := by
  let n (i : I) := (line 2 (k i)).count
  let w (i : I) := (u i).count
  let data (i : I) := stripe (line 2 (k i)) (fun a => strip (u i) (f i a))
  let key (i : I) := send (tally (k i),op i)
  have hn (i : I) : 1 ≤ n i := by simp only [n,lineSize]; exact Nat.two_pow_pos _
  have alive : Alive r n w data := by
    refine ⟨0,Carries.idles (unit_mass hn 0) ⟨3,?_⟩⟩
    intro i
    have size := position_row_count (k i) (u i) (f i)
    simp only [mass,n,w,lineSize,pow_zero]
    change ((data i).count:ℝ) ≤ _
    dsimp only [data]
    exact_mod_cast (show (cloth (fun i => line 2 (k i)) u f i).count ≤ 3*(2^(k i)*((u i).count+1)) by
      rw [←Nat.mul_assoc]; exact size)
  have head : Rip r n w r.header key := Rip.header hn (Regime.Has.pair hk hop)
  obtain ⟨d,launch⟩ := head.left alive
  obtain ⟨prep,start⟩ := CarriesAt.exists_of_carries launch
  let pick (i : I) : Call id := ⟨k i,op i,legal i,w i,fun a j => f i a ((u i).follow j)⟩
  have cell (i : I) (a : Block 2 (k i)) :
      strip (Series.natural (w i)) ((pick i).data a) = strip (u i) (f i a) :=
    stripe_natural_follow (u i) (fun j => send (f i a j))
  have entry : Call.input ∘ pick = together key data := by
    funext i
    exact congrArg (Tree.fork _) (congrArg (stripe _) (funext (cell i)))
  have exit : Call.output ∘ pick = fun i => stripe (line 2 (k i))
      (fun a => strip (u i) (f i (nativeOp (k i) (guardWidth (k i)) (op i) a))) := by
    funext i
    exact congrArg (stripe _) (funext (fun a => cell i (nativeOp (k i) (guardWidth (k i)) (op i) a)))
  refine ⟨prep,?_,?_⟩
  · intro c ρ canonical
    let rate := Spindle.modes k (τ:=ρ)
    have hrate i : 1 ≤ rate i := canonical.1 (pick i)
    have pre : BreezeAt prep rate r n w (together r.header data) (together key data) :=
      ⟨hrate,d,start.larger (fun i => le_mul_of_one_le_right (zero_le_one.trans (unit_mass hn d i)) (hrate i))⟩
    obtain ⟨_,b,body⟩ := canonical
    have call := body.on pick
    have small : Dom r.scale k := (Regime.Small.extent hk).mono (fun x => by
      change k x ≤ size (tally (k x)); simp only [size_tally,tally_length]; omega)
    obtain ⟨e,C,space⟩ := PrefixCommand.rebase (n:=n) (w:=w) k small b
    have carry := timesAt call (fun i => one_le_mul_of_one_le_of_one_le (unit_mass (r:=r) (l:=w) hn e i) (hrate i))
      C (fun i => by
        change mass (Call.regime id) _ _ b (pick i) * rate i ≤ (C:ℝ)*(mass r n w e i*rate i)
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (space i) (zero_le_one.trans (hrate i)))
    rw [entry,exit] at carry
    exact pre.next ⟨hrate,e,carry⟩
  · intro c time h
    obtain ⟨t,beginRun,_,_⟩ := start.work
    have core := h.on pick
    rw [entry,exit] at core
    exact ⟨_,beginRun.comp core⟩

/-- Fixed preparation of the canonical opcode packet on each high-spectator row. -/
theorem nativeRowsFromCanonical {X : Type} (r : Regime X) (P k : X → ℕ) (hP : Realizes r P)
    (hk : Realizes r k) (op : X → Op) (hop : r.Has op)
    (ok : ∀ x, WellFormed (k x) (guardWidth (k x)) (op x))
    {U : X → Type} (u : (x:X) → Series (U x)) (f : (x:X) → Input (P x) (k x) (U x)) :
    ∃ prep : Cmd, (∀ c ρ, OpAt c ρ id → NativeRowAt r P k hP u (prep.join c) ρ op f) ∧
      ∀ c (time : Call id → ℕ), EffectiveTask.Runs c time Call.input Call.output →
      let rr := fixedRowRegime r P hP
      let layout (z : (x:X) × Block 2 (P x)) := line 2 (k z.1)
      let payload (z : (x:X) × Block 2 (P x)) := u z.1
      let read (z : (x:X) × Block 2 (P x)) (b : Block 2 (k z.1)) := f z.1 (prefixBit b) z.2
      ∃ t, EffectiveTask.Runs (prep.join c) t (together rr.header (cloth layout payload read))
        (cloth layout payload (fun z b => read z (nativeOp (k z.1) (guardWidth (k z.1)) (op z.1) b))) :=
  opcodeFromCanonical (fun j : (x:X) × Block 2 (P x) => k j.1) (fun j => op j.1)
    (fixedRowGlobal P hP hk) (fixedRowGlobal P hP hop) (fun j => ok j.1) (fun j => u j.1)
    (fun j a => f j.1 (prefixBit a) j.2)

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorNativeCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical opcode dispatch through the complete native XOR forest

For fixed joint input geometry, replacing the canonical opcode program
changes a single source parameter. Its opcode, forest and row descriptors
are computed from the actual runtime header.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow

open IntegerMultiplication Code Adic Strip Staff Loom Packed
open Controlled Controlled.PositionProgram NamedPacked CommonRegisters GeneratorSyntax Filter

variable {X : Type} (r : Regime X) (P k : X → ℕ) (hP : Realizes r P) (hk : Realizes r k)
    {U : X → Type} (u : (x:X) → Series (U x))

noncomputable abbrev opCode (j : OpWorld P k U) := j.2.1.val
noncomputable abbrev opData (j : OpWorld P k U) := j.2.2

/-- Prefix reading the canonical (width,opcode) packet on each prefix row. -/
noncomputable def canonicalPrep : Cmd :=
  (nativeRowsFromCanonical (opRegime r P k hk U) _ _ (opPrefix r P k hk U hP) (opWidth r P k hk U)
    (opCode P k (U:=U)) (opInstruction r P k hk U) (opValid P k U)
    (fun j => u j.1) (opData P k)).choose

/-- The single stage that the native XOR calls for each emitted instruction. -/
noncomputable def stageCmd (native : Cmd) : Cmd :=
  windowCmd (opRegime r P k hk U) _ _ (opPrefix r P k hk U hP) (opWidth r P k hk U)
    (fun j => u j.1) (opCode P k (U:=U)) (opData P k) ((canonicalPrep r P k hP hk u).join native)

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorDuskTotal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Total execution of a specified Dusk XOR record command

The mathematical clock for a particular reached input can be enlarged to
cover both codecs, the gate call, and its return frame. None of these clocks
are values consumed by the generated physical source.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow

open IntegerMultiplication Code Strip Space EffectiveBoundedTask
open Controlled.PositionProgram XorSweep

noncomputable section

/-- All reached raw records terminate with the shifted read ordering.
The running-time and space bounds can vary over these actual inputs. -/
noncomputable def DuskTotal {I : Type} (P L S w : I → ℕ) (header : I → Tree)
    (x : (i : I) → ℕ → Dusk.Grain (w i)) (cmd : Cmd) : Prop :=
  ∃ time space : I → ℕ, EffectiveBoundedTask.Runs cmd time space
    (fun i => .fork (duskHeader (header i) (2^(P i+3*L i)) (S i) (w i))
      (send ((List.range (2^(P i+3*L i)*S i)).map (Dusk.mark ∘ x i))))
    (fun i => send ((List.range (2^(P i+3*L i)*S i)).map
      (Dusk.mark ∘ x i ∘ directedRead (L i) (S i))))

end
end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorRectangleStage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the native Walsh address stage to a rectangular interchange -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code PhysicalWalsh Controlled.PositionProgram
open PhysicalWalshCompileInteriorHeader (nativeRegime nativeP)
open CommonRegisters GeneratorSyntax

/-- The same rectangle program appears in every opcode of the native
three-slot stage. Its input and return wrappers depend only on the fixed
two-width header convention. -/
noncomputable def rectangleStage (rect : Cmd) : Cmd :=
  XorWindow.stageCmd nativeRegime worldPrefix worldBits nativeP nativeWidth worldRow (opcodeCmd rect)

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileNode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating and closing the recursive command for each selected plan -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Node

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode KernelPass
open GeneratorSyntax CommonRegisters Filter

/-- The tied program on arbitrary well-formed, representable invocations, for
every solution of its recurrence. -/
noncomputable def AllTrace {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)
    (scan arena : Shape → ℕ) (cost : ∀ s, arena s ≤ scan s) (cmd : Cmd) : Prop :=
  let vm := spec hw p scan arena cost
  ∃ C : ℕ, ∀ T S, vm.Recurrence p.calls C T S → ∀ x env park b, DeckCap b park →
    BoundedFits env cmd (pile 0 (vm.query x) park) (pile 0 (vm.reply x) park)
      (T (vm.world x)) (b+S (vm.world x)) (S (vm.world x))

end PhysicalWalshCompile.Node

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileNodeQualitative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite execution budgets for every admitted recursive Walsh piece -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile.Node

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode KernelPass

/-- At a fixed depth only finitely many descended shapes can be requested.
The largest of their budgets covers every call made by the template. -/
noncomputable def treeBudget (A W calls C : ℕ) (scan : Shape → ℕ) : ℕ → Shape → ℕ
  | 0, s => C*(scan s+1)
  | n+1, s => C*(scan s+1)+(calls+1)*Finset.univ.sup (fun i : Fin A =>
      treeBudget A W calls C scan n (descend A W i s))

end PhysicalWalshCompile.Node

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileRect
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the named native rectangle to a Walsh packet

The header converts each spectator width to a list of binary radix rulers.
The underlying series is the physical ordinal stream, so the record data
passes directly to the native command. Empty wings use the identity branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileRect
open IntegerMultiplication Code Strip Strip.Dims Loom Adic PhysicalWalsh
open PhysicalWalshNode PhysicalWalshNode.SlotSwap
open GeneratorSyntax CommonRegisters Filter Space
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.SlotSwap (value)

theorem prepEasy : Easy prep := by
  have digits : Easy (List.map (fun _ : Unit => tally 2)) := (Easy.const _).mapping
  have e : Easy nativeHeader := (Easy.snd.compose Easy.snd).pair
    ((Easy.fst.compose digits).pair (((Easy.snd.compose Easy.fst).compose digits).pair (Easy.const _)))
  exact (Easy.fst.compose e).pair Easy.snd

theorem flagEasy : Easy flag :=
  ((Easy.fst.compose (Easy.snd.compose Easy.snd)).compose (Carry.vacant Unit)).pair Easy.identity

noncomputable def command (c : Cmd) : Cmd :=
  flagEasy.choose.join (decodeBit (prepEasy.choose.join c) (Easy.snd (X:=GeometryWire) (Y:=List (List Bool))).choose)

end PhysicalWalshCompileRect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapKeys
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named ruler emitters for the three high-field interchange stages -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapKeys
open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode PhysicalWalshCompileSwapRulers
open CommonRegisters GeneratorSyntax

noncomputable def KeyRuns {Z : Type} [Codec Z] (f : World → Z) (d : ℕ) (c : Control → Cmd) : Prop :=
  ∀ (a W : ℕ) (i j : Fin (a+1)), i ≠ j → ∀ D, let S := fun t : XorInput W => allowance (a+1) d t.shape
    ClosedRuns (c (a+1,W,i.val,j.val,D)) S S
      (fun t => send (Header.wire (a+1) t.shape)) (fun t => send (f ⟨a,W,i,j,D,t.shape⟩))

noncomputable def setGrade (g : World → ℕ) (t : World) : World := {t with depth := g t}

end PhysicalWalshCompileSwapKeys

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapStage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Supplying a generated local header to an ordered Walsh pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapStage

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshCompile
open KernelEffectiveFamily (leftCmd)
open CommonRegisters GeneratorSyntax Filter

structure Legal (F : Frame) (R : ℕ) : Prop where
  positive : 0 < R
  keepReg : Within R F.keep
  swapReg : Within R F.swap
  save : Scans F.keep retain
  exchange : Scans F.swap (Prod.swap : Tree × Tree → Tree × Tree)

end PhysicalWalshCompileSwapStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapPadded
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The generated high-field interchange on a padded Walsh row -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapPadded

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode
open PhysicalWalshNode.SlotSwap (Packet wideExtra)
open PhysicalWalshCompileSwapRulers (Control World)
open PhysicalWalshCompileSwapKeys (setGrade)
open CommonRegisters GeneratorSyntax Filter

noncomputable def atShape (g : World → ℕ) {a : ℕ} (W D : ℕ) (i j : Fin (a+1)) (s : Shape) := g ⟨a,W,i,j,D,s⟩

/-- The rectangle sees the actual high-field geometry chosen for each shape. -/
noncomputable def RectOn (g : World → ℕ) {a : ℕ} (W D : ℕ) (ρ : ℝ) (i j : Fin (a+1)) (rect : Cmd) : Prop :=
  ∀ (x : (t : XorInput W) → Data t.shape),
    let bank (t : XorInput W) := SlotSwap.bank W (atShape g W D i j t.shape) i j t.shape (x t)
    ClosedRuns rect (fun t => ⌈((bank t).volume : ℝ)*(((bank t).geometry.wing+1:ℕ):ℝ)^ρ⌉₊)
      (Packet.volume ∘ bank) (Packet.input ∘ bank) (Packet.output ∘ bank)

noncomputable def Padded (g : World → ℕ) {a : ℕ} (W D d : ℕ) (ρ : ℝ) (i j : Fin (a+1)) (cmd : Cmd) : Prop :=
  ∀ (x : (t : XorInput W) → Data t.shape),
    let S (t : XorInput W) := allowance (a+1) d t.shape
    let row (t : XorInput W) := SwapPrefix.stream (SwapPrefix.paddedSize (a+1) W t.shape)
    ClosedRuns cmd (fun t => S t + wideExtra ρ (a+1) t.shape) S
      (fun t => send (Header.wire (a+1) t.shape, row t (x t)))
      (fun t => send (Header.wire (a+1) t.shape, row t (x t ∘ SlotSwap.moved W (atShape g W D i j t.shape) i j t.shape)))

end PhysicalWalshCompileSwapPadded

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapPrefixCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective prefix extension and truncation for a Walsh lane

A shared program reads the radix and fanout beside the node descriptor,
computes the exact two row counts in binary, and materializes the required
tallies. Specialization to a candidate writes just its two literals.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SwapPrefixCmd

open IntegerMultiplication Code Space Strip Carry Staff PhysicalWalsh
open CommonRegisters GeneratorSyntax SwapPrefix

structure World where
  A : ℕ
  W : ℕ
  s : Shape

noncomputable def params (z : World) := (tally z.A,tally z.W)
noncomputable def desc (z : World) := Header.wire z.A z.s
noncomputable def compactHeader (z : World) := (params z,desc z)
noncomputable def regime : Regime World := ⟨size ∘ compactHeader,send ∘ compactHeader,Dom.base _⟩

structure Frame extends World where
  x : Data s

noncomputable def M (f : Frame) := paddedSize f.A f.W f.s
noncomputable def row (n : Frame → ℕ) (f : Frame) := stream (n f) f.x
noncomputable def start (n : Frame → ℕ) (f : Frame) := (desc f.toWorld,row n f)
noncomputable def budget (d : ℕ) (f : Frame) :=
  (regime.scale f.toWorld+1)^d + regime.scale f.toWorld + allowance f.A 1 f.s

theorem baseline (d : ℕ) (f : Frame) : allowance f.A 1 f.s ≤ budget d f := Nat.le_add_left ..
theorem metadata (d : ℕ) (f : Frame) : size (compactHeader f.toWorld) ≤ budget d f :=
  (Nat.le_add_left ..).trans (Nat.le_add_right ..)
theorem wireSize (d : ℕ) (f : Frame) : size (desc f.toWorld) ≤ budget d f := by
  have h := metadata d f
  change size (params f.toWorld)+size (desc f.toWorld)+1 ≤ _ at h
  omega

end PhysicalWalshNode.SwapPrefixCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapUpper
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An effective upper-field rectangle on a compact Walsh lane

The runtime header sets the reserved suffix to the smaller of the slot width
and the squared logarithm of the compact input size. Every native rectangle
degree can use this single program, including on the finite small-width range.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapUpper

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileXorRoute (Flat)
open PhysicalWalshCompileXorSwap (Params)
open PhysicalWalshCompileSwapPadded (Padded RectOn)
open PhysicalWalshCompileSwapRulers (Control)
open CommonRegisters GeneratorSyntax Filter
open KernelPass.ComputableSyntax (Op Packed)

noncomputable def cut (A : ℕ) (s : Shape) := SlotSwap.reserve (Nat.clog 2 (Header.scale A s+1)) A s

end PhysicalWalshCompileSwapUpper

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontNamed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the live threshold branch around named front gates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontDispatch

open IntegerMultiplication Code Space PhysicalWalsh CommonRegisters GeneratorSyntax

/-- The threshold uses the actual encoded compact shape. -/
noncomputable def fitsReserve (a D : ℕ) (s : Shape) : Prop :=
  XorThreshold.cutoff D (Header.scale (a+1) s) ≤ Interior.L (a+1) s

noncomputable instance instDecidableFitsReserve (a D : ℕ) (s : Shape) : Decidable (fitsReserve a D s) := inferInstanceAs (Decidable (_ ≤ _))

/-- A branch command is required to operate only on its reached shapes. The
tag, carried on the value stack by the selector, has been consumed. -/
noncomputable def branchRuns {a W : ℕ} (g : Fin (a+1) × Fin (a+1)) (P : Shape → Prop)
    (T S : Shape → ℕ) (c : Cmd) : Prop :=
  ClosedRuns c (fun t : {t : XorInput W // P t.shape} => T t.val.shape)
    (fun t => S t.val.shape) (fun t => send (Header.wire (a+1) t.val.shape,laneFlat (a+1) W t.val.shape t.val.row))
    (fun t => send (laneFlat (a+1) W t.val.shape (xor a g t.val.shape t.val.row)))

/-- The test may compute its reserve from the current descriptor. -/
noncomputable def SelectorRuns (a : ℕ) (D : Shape → ℕ) (e : ℕ) (tag : Cmd) : Prop :=
  ∀ W d, e ≤ d →
    let v := fun t : XorInput W => allowance (a+1) d t.shape
    let packet := fun t : XorInput W => send (Header.wire (a+1) t.shape, laneFlat (a+1) W t.shape t.row)
    ClosedRuns tag v v packet (fun t => .fork (.atom (decide (fitsReserve a (D t.shape) t.shape))) (packet t))

/-- The clock switches between the two exact branch costs at the live reserve. -/
noncomputable def branchClock (a W : ℕ) (ρ : ℝ) (D : Shape → ℕ) (s : Shape) :=
  FrontClock.extra (a+1) W ρ (D s) s


end PhysicalWalshNode.FrontDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontSquareSelector
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A Walsh front selector with a reserve computed from the current header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontDispatch

open IntegerMultiplication Code Staff Strip Carry PhysicalWalsh Space PhysicalWalshCompile
open PhysicalWalshCompileChild CommonRegisters GeneratorSyntax

/-- Reserve degree computed during the run from the serialized descriptor size. -/
noncomputable def squareDegree (A : ℕ) (s : Shape) := Nat.clog 2 (Header.scale A s+1)

end PhysicalWalshNode.FrontDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontSquare
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform square-log dispatch for the native Walsh gate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontDispatch

open IntegerMultiplication Code PhysicalWalsh Space CommonRegisters GeneratorSyntax

/-- The branch reads the logarithm of the live descriptor size and compares
its square to the moving slot. -/
noncomputable abbrev squareFits (a : ℕ) (s : Shape) := fitsReserve a (squareDegree (a+1) s) s

/-- Total extra scan charge at the runtime-computed reserve degree. -/
noncomputable def squareExtra (a W : ℕ) (ρ : ℝ) : Shape → ℕ :=
  branchClock a W ρ (squareDegree (a+1))

end PhysicalWalshNode.FrontDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshEffectiveRoutes
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named XOR routes at the square-logarithmic cutoff -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshEffectiveRoutes
open IntegerMultiplication Code PhysicalWalsh PhysicalWalshNode PhysicalWalshNode.FrontDispatch
open CommonRegisters GeneratorSyntax KernelPass.ComputableSyntax
open PhysicalWalshCompileXorRoute (Flat SwapArgs)
open PhysicalWalshCompileElementaryRelease (gradedCut)
open PhysicalWalshCompile (Dispatch.XorRuns)

noncomputable def extra (a W : ℕ) (ρ : ℝ) (s : PhysicalWalshNode.Shape) :=
  ElementarySweep.prefixExtra (a+1) (gradedCut (a+1)) s + SlotSwap.wideExtra ρ (a+1) s + squareExtra a W ρ s

variable {Z : Type} [Primcodable Z]

noncomputable def UpperAt (high : Z × SwapArgs → Cmd) (z : Z) (a W : ℕ) (ops : List Op)
    (scan arena : PhysicalWalshNode.Shape → ℕ) :=
  ∀ i j : Fin (a+1), j < i → _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompileXorRoute.Flat (a:=a) (W:=W) scan arena (Route.upperSwap (gradedCut (a+1)) i j)
    (high (z,(a+1,ops),i.val,j.val))

noncomputable def FrontAt (front : Z × Raw → Cmd) (z : Z) (a W : ℕ) (ops : List Op)
    (scan arena : PhysicalWalshNode.Shape → ℕ) (arity : 4 ≤ a) :=
  PhysicalWalshCompileXorPacket.FlatRuns (W:=W) scan arena (Interior.axes a arity) (front (z,a+1,ops))

end PhysicalWalshEffectiveRoutes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontSquareJoint
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Total and rate-sensitive executions of the same selected Walsh gate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontDispatch

open IntegerMultiplication Code Space PhysicalWalsh GeneratorSyntax CommonRegisters

/-- Correct output with arbitrary costs on the inputs taking one branch. -/
noncomputable def branchTotal {a W : ℕ} (g : Fin (a+1) × Fin (a+1)) (P : Shape → Prop) (c : Cmd) : Prop :=
  PhysicalWalshCompileInterior.Ends c (fun t : {t : XorInput W // P t.shape} =>
    send (Header.wire (a+1) t.val.shape,laneFlat (a+1) W t.val.shape t.val.row))
    (fun t => send (laneFlat (a+1) W t.val.shape (xor a g t.val.shape t.val.row)))

/-- Correct output on every shape, also for slower parameter choices. -/
noncomputable def flatTotal {a W : ℕ} (g : Fin (a+1) × Fin (a+1)) (c : Cmd) : Prop :=
  PhysicalWalshCompileInterior.Ends c (fun t : XorInput W =>
    send (Header.wire (a+1) t.shape,laneFlat (a+1) W t.shape t.row))
    (fun t => send (laneFlat (a+1) W t.shape (xor a g t.shape t.row)))

end PhysicalWalshNode.FrontDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshEffectiveRoutesNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the midpoint Walsh pieces from named native stages -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshEffectiveRoutes
open IntegerMultiplication Code PhysicalWalsh PhysicalWalshNode
open CommonRegisters GeneratorSyntax KernelPass KernelPass.ComputableSyntax
open PhysicalWalshCompile.Dispatch (Selected dimensions)
open PhysicalWalshCompileInterior (worldPrefix worldBits worldRow)

/-- The two statements required of the native rectangle and XOR-stage files at
a chosen exponent. Their descriptor polynomial degrees need not agree. -/
noncomputable def Native (rect stage : Cmd) (ρ : ℝ) : Prop :=
  (∃ D, InterchangeROMBinary.RectPhysical rect ρ D) ∧
  ∃ D, XorWindow.StagesAt PhysicalWalshCompileInteriorHeader.nativeRegime worldPrefix worldBits worldRow ρ D stage

end PhysicalWalshEffectiveRoutes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshEffectiveRoutesJoint
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coarse and sharp guarantees for the same generated Walsh router -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshEffectiveRoutes
open IntegerMultiplication Code PhysicalWalsh PhysicalWalshNode
open CommonRegisters GeneratorSyntax KernelPass.ComputableSyntax
open PhysicalWalshCompileInterior (worldPrefix worldBits worldRow)

/-- A working rectangular swap and a terminating front stage suffice, even
if the stage fails the selected exponent's cost certificate. -/
noncomputable def Operational (rect stage : Cmd) :=
  (∃ (ρ : ℝ) (D : ℕ), 0 ≤ ρ ∧ InterchangeROMBinary.RectPhysical rect ρ D) ∧
  XorWindow.StagesTotal PhysicalWalshCompileInteriorHeader.nativeRegime worldPrefix worldBits worldRow stage

end PhysicalWalshEffectiveRoutes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPositionCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The named native position router on physical Walsh records

The forward native read at an output address agrees with the inverse numeric
bit-address permutation. The selected Walsh program therefore supplies its
position table directly to the native command. Each film conversion scans the
record array once, regardless of the supplied command's time bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code Space FixedPoint Controlled Controlled.Reflections
open Adic Strip PositionCloth CommonRegisters KernelEffectiveFamily GeneratorSyntax Filter

noncomputable section

noncomputable abbrev NativeInput (K : ℕ) := {v : PositionInput // K ≤ v.k}

noncomputable def packWords (v : Table × List Dusk.Pair) := (v.1,v.2.map Dusk.tie)

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end


