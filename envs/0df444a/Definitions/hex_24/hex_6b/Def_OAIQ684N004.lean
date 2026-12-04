-- Prove2me | Definitions.hex_24.hex_6b.Def_OAIQ684N004
-- name    : OAIQ684N004
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:19:28.18632+00:00
-- url     : https://prove2.me/theorems/246b6bdc-00eb-5532-b7f9-a8390f00104c
-- title:
--   Definitions bundle OAIQ684N004 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 485 declarations of OpenAI's Lean: 382 definitions, 27 inductive types or structures, 12 instances and 64 theorems. The definitions and types are `OAI.Computability.NearSquareRoot.CarrySource`, `OAI.Computability.NearSquareRoot.FixedLayer.logTerm`, `OAI.Computability.NearSquareRoot.FixedPoint.labels`, `OAI.Computability.NearSquareRoot.FixedPoint.lookupDefault`, `OAI.Computability.NearSquareRoot.FixedPoint.rowUnits`, `OAI.Computability.NearSquareRoot.FixedPoint.tolerance`, `OAI.Computability.NearSquareRoot.FlatWalshNode.joinBits`, `OAI.Computability.NearSquareRoot.FlatWalshNode.regroup`, `OAI.Computability.NearSquareRoot.Generator.CompleteRows.Frame`, `OAI.Computability.NearSquareRoot.Generator.Input.atOffset`, `OAI.Computability.NearSquareRoot.Generator.Input.partialWord`, `OAI.Computability.NearSquareRoot.Generator.PublicProgram.bitRank`, `OAI.Computability.NearSquareRoot.Generator.countStep`, `OAI.Computability.NearSquareRoot.Generator.listStep`, `OAI.Computability.NearSquareRoot.Generator.swapEntry`, `OAI.Computability.NearSquareRoot.InterchangeAddress.Request.lanes`, `OAI.Computability.NearSquareRoot.InterchangeAddress.Request.positions`, `OAI.Computability.NearSquareRoot.InterchangeAddress.Request.tail`, `OAI.Computability.NearSquareRoot.InterchangeBatch.Chain`, `OAI.Computability.NearSquareRoot.InterchangeBatch.batch`, `OAI.Computability.NearSquareRoot.InterchangeBatch.dataSpace`, `OAI.Computability.NearSquareRoot.InterchangeBatch.headers`, `OAI.Computability.NearSquareRoot.InterchangeBatch.loop`, `OAI.Computability.NearSquareRoot.InterchangeBatch.openBatch`, `OAI.Computability.NearSquareRoot.InterchangeBatch.prepare`, `OAI.Computability.NearSquareRoot.InterchangeBatch.returnSpace`, `OAI.Computability.NearSquareRoot.InterchangeFrame.width`, `OAI.Computability.NearSquareRoot.InterchangeROM.Instruction`, `OAI.Computability.NearSquareRoot.InterchangeROM.Parking.below`, `OAI.Computability.NearSquareRoot.InterchangeROM.Parking.parkPrefix`, `OAI.Computability.NearSquareRoot.InterchangeROM.Parking.restore`, `OAI.Computability.NearSquareRoot.InterchangeROM.Parking.save`, `OAI.Computability.NearSquareRoot.InterchangeROM.instruction`, `OAI.Computability.NearSquareRoot.InterchangeROM.program`, `OAI.Computability.NearSquareRoot.InterchangeROM.routeCommand`, `OAI.Computability.NearSquareRoot.InterchangeROM.routePart`, `OAI.Computability.NearSquareRoot.InterchangeROM.underHeader`, `OAI.Computability.NearSquareRoot.InterchangeROMBank.chainCoeff`, `OAI.Computability.NearSquareRoot.InterchangeROMFront.Scale`, `OAI.Computability.NearSquareRoot.InterchangeROMFront.Scale.Cost` and 369 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `IntegerMultiplication_Code_Task`, `MinUncut_Search_RawRationalArithmetic`, `NearSquareRoot_Asymptotic`, `NearSquareRoot_CommonAlphabetROMCellsTrace`, `NearSquareRoot_FixedLayerClock`, `NearSquareRoot_FixedLayerEffectiveSweep`, `NearSquareRoot_InterchangeBQuestResolve`, `NearSquareRoot_InterchangeFrame`, `NearSquareRoot_InterchangeNode`, `NearSquareRoot_InterchangeOuterReserves`, `NearSquareRoot_InterchangeROMAddressStep`, `NearSquareRoot_InterchangeROMAddressStepClock`, `NearSquareRoot_InterchangeROMBankCarve`, `NearSquareRoot_InterchangeROMBankCompose`, `NearSquareRoot_InterchangeROMFrontBranch`, `NearSquareRoot_InterchangeROMFrontCost`, `NearSquareRoot_InterchangeROMLeafMasksShape`, `NearSquareRoot_InterchangeROMOuterCost`, `NearSquareRoot_InterchangeROMOuterHeader`, `NearSquareRoot_InterchangeROMOuterHeaderGrowth`, `NearSquareRoot_InterchangeROMOuterMass`, `NearSquareRoot_InterchangeROMOuterRulersBuffers`, `NearSquareRoot_InterchangeROMProgram`, `NearSquareRoot_InterchangeROMRepairPhysicalBounded`, `NearSquareRoot_InterchangeROMRepairPhysicalBudget`, `NearSquareRoot_InterchangeROMRepairPhysicalEffective`, `NearSquareRoot_InterchangeROMRepairPhysicalLocal`, `NearSquareRoot_InterchangeROMRepairPhysicalLocalBank`, `NearSquareRoot_InterchangeROMRepairPhysicalLocalLift`, `NearSquareRoot_InterchangeROMRepairPhysicalMaskPrice`, `NearSquareRoot_InterchangeROMRepairPhysicalOpenSchedule`, `NearSquareRoot_InterchangeROMRepairPhysicalPark`, `NearSquareRoot_InterchangeROMRepairPhysicalScript`, `NearSquareRoot_InterchangeROMRepairPhysicalSelectedIndices`, `NearSquareRoot_InterchangeROMRepairPhysicalSelectedRelease`, `NearSquareRoot_InterchangeROMRepairPhysicalSweep`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBank`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBankEstimate`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBankFields`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBankLedger`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepBankNative`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepNative`, `NearSquareRoot_InterchangeROMRepairPhysicalSweepTable`, `NearSquareRoot_InterchangeROMRepairPhysicalTables`, `NearSquareRoot_InterchangeROMRepairStage`, `NearSquareRoot_InterchangeROMRoute`, `NearSquareRoot_InterchangeROMSequence`, `NearSquareRoot_InterchangeROMStageExecute`, `NearSquareRoot_InterchangeROMStageJoin`, `NearSquareRoot_InterchangeROMStageRoles`, `NearSquareRoot_InterchangeROMStageTable`, `NearSquareRoot_InterchangeROMStageTableCorrect`, `NearSquareRoot_InterchangeROMStageTableCoverage`, `NearSquareRoot_InterchangeROMStageTableMatrix`, `NearSquareRoot_InterchangeROMStageVerifyPrice`, `NearSquareRoot_InterchangeROMStageVerifyTrajectory`, `NearSquareRoot_InterchangeROMStars`, `NearSquareRoot_InterchangeROMStarsStage`, `NearSquareRoot_InterchangeROMTable`, `NearSquareRoot_InterchangeROMTableArithmetic`, `NearSquareRoot_InterchangeROMTableCorrection`, `NearSquareRoot_InterchangeROMTableMask`, `NearSquareRoot_InterchangeROMTableSpelling`, `NearSquareRoot_InterchangeROMTableTagged`, `NearSquareRoot_InterchangeRequestHeader`, `NearSquareRoot_InterchangeSignRuns`, `NearSquareRoot_InterchangeSpacePotential`, `NearSquareRoot_InterchangeSpectralFibre`, `NearSquareRoot_InterchangeSpectralStep`, `NearSquareRoot_InterchangeTailBatch`, `NearSquareRoot_KernelEffectiveTranspose`, `NearSquareRoot_KernelPassMixBankLayout`, `NearSquareRoot_KernelScaleBank`, `NearSquareRoot_PhysicalWalshBank`, `NearSquareRoot_PhysicalWalshBaseField`, `NearSquareRoot_PhysicalWalshCharges`, `NearSquareRoot_PhysicalWalshChargesOn`, `NearSquareRoot_PhysicalWalshChildLanes`, `NearSquareRoot_PhysicalWalshCompile`, `NearSquareRoot_PhysicalWalshCompileBank`, `NearSquareRoot_PhysicalWalshCompileChildLiteral`, `NearSquareRoot_PhysicalWalshCompileElementaryRelease`, `NearSquareRoot_PhysicalWalshCompileLowWalk`, `NearSquareRoot_PhysicalWalshCompileSwapRulers`, `NearSquareRoot_PhysicalWalshCompileSwapUpper`, `NearSquareRoot_PhysicalWalshCompileXorConjugate`, `NearSquareRoot_PhysicalWalshCompileXorSelect`, `NearSquareRoot_PhysicalWalshElementaryGate`, `NearSquareRoot_PhysicalWalshElementaryIndex`, `NearSquareRoot_PhysicalWalshElementaryOrdinal`, `NearSquareRoot_PhysicalWalshLaneIndex`, `NearSquareRoot_PhysicalWalshNodeSwap`, `NearSquareRoot_PhysicalWalshNodeSwapWord`, `NearSquareRoot_PhysicalWalshNodeXorBits`, `NearSquareRoot_PhysicalWalshPadProjection`, `NearSquareRoot_PhysicalWalshPositionCommandRate`, `NearSquareRoot_PhysicalWalshRectangleFamily`, `NearSquareRoot_PhysicalWalshRecursion`, `NearSquareRoot_PhysicalWalshRowFusion`, `NearSquareRoot_PhysicalWalshSwapCodec`, `NearSquareRoot_PhysicalWalshSwapOrdinal`, `NearSquareRoot_PhysicalWalshTotalFibres`, `NearSquareRoot_PhysicalWalshXorInterior`, `NearSquareRoot_PhysicalWalshXorSquare`, `NearSquareRoot_PhysicalWalshXorThreshold`, `NearSquareRoot_Precision`, `NearSquareRoot_PrecisionCarryConvolution`, `NearSquareRoot_PrecisionCarryMachine`, `NearSquareRoot_PrecisionCarrySetup`, `NearSquareRoot_PrecisionDiagonal`, `NearSquareRoot_PrecisionFlatWalshLaneNorm`, `NearSquareRoot_PrecisionGridAddressLookup`, `NearSquareRoot_PrecisionGridPreparedPass`, `NearSquareRoot_PrecisionGridStream`, `NearSquareRoot_PrecisionGridTableInput`, `NearSquareRoot_PrecisionPairTables`, `NearSquareRoot_PrecisionPhaseAddress`, `NearSquareRoot_PrecisionPhaseNormalization`, `NearSquareRoot_PrecisionPlanNode`, `NearSquareRoot_PrecisionProductPass`, `NearSquareRoot_PrecisionRotatedPair`, `NearSquareRoot_PrecisionScaledChirp`, `NearSquareRoot_ProductReindex`, `NearSquareRoot_Schedule`, `NearSquareRoot_ScheduleAsymptotic`, `NearSquareRoot_ScheduleChunkWidth`, `NearSquareRoot_ScheduleClock`, `NearSquareRoot_ScheduleGeneratorCandidate`, `NearSquareRoot_ScheduleGeneratorCode`, `NearSquareRoot_ScheduleGeneratorExecution`, `NearSquareRoot_ScheduleGeneratorInput`, `NearSquareRoot_ScheduleGeneratorInputRun`, `NearSquareRoot_ScheduleGeneratorNumberedTable`, `NearSquareRoot_ScheduleGeneratorPublicProgram`, `NearSquareRoot_ScheduleGeneratorROMExecute`, `NearSquareRoot_ScheduleGeneratorRace`, `NearSquareRoot_ScheduleGeneratorSyntaxCompleteEffective`, `NearSquareRoot_ScheduleInterpreter`, `NearSquareRoot_ScheduleInterpreterAttempt`, `NearSquareRoot_ScheduleInterpreterClockPulse`, `NearSquareRoot_ScheduleInterpreterCopy`, `NearSquareRoot_ScheduleInterpreterInit`, `NearSquareRoot_ScheduleInterpreterOutput`, `NearSquareRoot_ScheduleInterpreterParallel`, `NearSquareRoot_ScheduleInterpreterRelease`, `NearSquareRoot_ScheduleInterpreterSlotCommonBlank`, `NearSquareRoot_ScheduleInterpreterSlotCost`, `NearSquareRoot_ScheduleInterpreterSlotDispatch`, `NearSquareRoot_ScheduleInterpreterSlotErase`, `NearSquareRoot_ScheduleInterpreterSlotInstall`, `NearSquareRoot_ScheduleInterpreterSlotInstallPhase`, `NearSquareRoot_ScheduleInterpreterSlotPreparation`, `NearSquareRoot_ScheduleInterpreterSlotScaledBroadcast`, `NearSquareRoot_ScheduleInterpreterSlotScaledDriver`, `NearSquareRoot_ScheduleInterpreterSlotScaledInstall`, `NearSquareRoot_ScheduleInterpreterSlotScaledRuler`, `NearSquareRoot_ScheduleInterpreterSlotTracks`, `NearSquareRoot_ScheduleInterpreterTimed`, `NearSquareRoot_ScheduleMachine`, `NearSquareRoot_ScheduleMultiplication`, `NearSquareRoot_ScheduleRegisterLoom`, `NearSquareRoot_ScheduleRegisterLoomAligned`, `NearSquareRoot_ScheduleRegisterLoomAlignedCost`, `NearSquareRoot_ScheduleRegisterLoomBlend`, `NearSquareRoot_ScheduleRegisterLoomColumn`, `NearSquareRoot_ScheduleRegisterLoomCostSyntax`, `NearSquareRoot_ScheduleRegisterLoomPayload`, `NearSquareRoot_ScheduleRegisterLoomSeries`, `NearSquareRoot_ScheduleRegisterLoomZip`, `NearSquareRoot_ScheduleRegisterTable`, `NearSquareRoot_ScheduleRegisterTagCoded`, `NearSquareRoot_ScheduleRegisterTagCodedSpell`, `NearSquareRoot_ScheduleRoundControl`, `NearSquareRoot_ScheduleRoundExpose`, `NearSquareRoot_ScheduleRoundExposeBoth`, `NearSquareRoot_ScheduleStagingCycle`, `NearSquareRoot_ScheduleStagingStartupRun`, `NearSquareRoot_SelectedWalsh`, `NearSquareRoot_Specification`, `NearSquareRoot_SynchronizedConvolution`, `NearSquareRoot_SynchronizedIdleWalsh`, `NearSquareRoot_SynchronizedPermutationBudgetDispatch`, `NearSquareRoot_SynchronizedSelected`, `NearSquareRoot_VisitedCells`.
--
--   **Imports.** It imports the published bundles `Def_OAIIntMulTapeModel`, `Def_OAIIntMulTapes`, `Def_OAIQ684E000`, `Def_OAIQ684E001` and `Def_OAIQ684E002`.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ684N010`; the statements `OAI_Computability_NearSquareRoot_FixedPoint_preparedSynchronizedPhasePass`, `OAI.Computability.NearSquareRoot.FixedPoint.preparedSynchronizedPhasePass_q684`, `OAI_Computability_NearSquareRoot_GeneratorSyntax_effective_foldr_join_q684` and `OAI_Computability_NearSquareRoot_Generator_ExpandRows_oneHot_family_q684`; the proof of `OAI_Computability_NearSquareRoot_GeneratorSyntax_effective_foldr_join_q684`.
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
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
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
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Task
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Algorithms on prefix tree encodings

A Task quantifies over a ghost parameter; e.g. at all x in a mathematical specification
domain the program must run taking the tree query(x) to reply(x) with budget ∝ budget(x)+1.
Thus it specifies the procedure directly on encoded inputs; no computable promise
recognition is required. It must work on top of parked data on *all* stacks, and clean
up all auxiliary work. Different algorithms can compose without assumptions about the
number of stacks they privately use. The compile theorem automatically takes care of
finiteness.

A common example (`Easy` below) is when the parameter is the input itself and time is
allowed linear in its encoded size. We use the typeclass `Codec` for most examples;
for example, a pair always costs one more constructor than the concatenation of the
two top-level encodings. We don't need to require that a Codec is injective; we reason
directly about particular encodings and the final theorem will ask for exactly the
output letters. No decoding step is implicit between composing procedures.
-/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
variable {X Y Z : Type*}

namespace Task
variable {b b' : X → ℕ} {p q r : X → Tree}

theorem bc_r1 (a b x y : ℕ) :
    a*(x+1)+b*(y+1)+2 ≤ (a+b+2)*(x+y+1) := by
  rw [Nat.add_mul, Nat.add_mul a b]
  have hx : a*(x+1) ≤ a*(x+y+1) := Nat.mul_le_mul_left _ (by omega)
  have hy : b*(y+1) ≤ b*(x+y+1) := Nat.mul_le_mul_left _ (by omega)
  omega

end Task

export Codec (send)

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.MinUncut_Search_RawRationalArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
attribute [fun_prop] Computable ComputablePred

namespace MinUncut.Preprocess
variable {α : Type} [Primcodable α]

@[fun_prop] lemma ca_id : Computable (fun a : α=>a) := Computable.id
@[fun_prop] lemma ca_const {β : Type} [Primcodable β] (b : β) : Computable (fun _ : α=>b) := Computable.const b
@[fun_prop] lemma ca_fst {β : Type} [Primcodable β] : Computable (Prod.fst : α × β → α) := Computable.fst
@[fun_prop] lemma ca_snd {β : Type} [Primcodable β] : Computable (Prod.snd : α × β → β) := Computable.snd
@[fun_prop] lemma ca_comp {β γ : Type} [Primcodable β] [Primcodable γ] {g : β → γ} {f : α → β}
    (hg : Computable g) (hf : Computable f) : Computable (fun x=>g (f x)) := hg.comp hf
@[fun_prop] lemma ca_pair {β γ : Type} [Primcodable β] [Primcodable γ] {f : α → β} {g : α → γ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x=>(f x,g x)) := hf.pair hg
@[fun_prop] lemma ca_add {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable (fun x=>f x+g x) :=
  Primrec.nat_add.to_comp.comp hf hg
@[fun_prop] lemma ca_sub {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable (fun x=>f x-g x) :=
  Primrec.nat_sub.to_comp.comp hf hg
@[fun_prop] lemma ca_mul {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable (fun x=>f x*g x) :=
  Primrec.nat_mul.to_comp.comp hf hg
@[fun_prop] lemma ca_div {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable (fun x=>f x/g x) :=
  Primrec.nat_div.to_comp.comp hf hg
@[fun_prop] lemma ca_mod {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable (fun x=>f x%g x) :=
  Primrec.nat_mod.to_comp.comp hf hg

@[fun_prop] lemma ca_and {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun x=>p x ∧ q x) := by
  rcases hp with ⟨dp,hp⟩
  rcases hq with ⟨dq,hq⟩
  apply Computable.computablePred
  exact (Primrec.and.to_comp.comp hp hq).of_eq (by intro x; simp)
@[fun_prop] lemma ca_natLe {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred (fun x=>f x≤g x) :=
  (Primrec.nat_le.computablePred.decide.comp (hf.pair hg)).computablePred
@[fun_prop] lemma ca_natLt {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred (fun x=>f x<g x) :=
  (Primrec.nat_lt.computablePred.decide.comp (hf.pair hg)).computablePred
end MinUncut.Preprocess

end
namespace MinUncut.Preprocess
variable {α β : Type} [Primcodable α] [Primcodable β]

@[fun_prop] lemma ca_range {f : α → ℕ} (hf : Computable f) :
    Computable (fun a=>List.range (f a)) := Primrec.list_range.to_comp.comp hf
@[fun_prop] lemma ca_sum {f : α → List ℕ} (hf : Computable f) :
    Computable (fun a=>(f a).sum) := by
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).to_comp.comp hf

end MinUncut.Preprocess

end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_Asymptotic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The exponent in the uniform multiplication bound

Here `T n` is a single worst-case step count. Constants and length thresholds
may depend on the accuracy requested for the exponent.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open Filter
open scoped Topology

/-- The upper bound with one excess exponent tending to zero. -/
noncomputable def VanishingExponentBound (T : ℕ → ℕ) : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, (T n : ℝ) ≤ n * logScale n ^ ((1 : ℝ) / 2 + δ n)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_Specification
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform integer multiplication on fixed tapes

An independent specification of `thm:uniform-main` of *Near-square-root logarithmic
overhead for integer multiplication and exact transforms*. The step rule and
most-significant-first bit value are those of the earlier P192 formalization.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication

/-- One machine, uniform over input lengths and exponents. On two arbitrary positive-length
`n`-bit strings, its real tape execution halts with the full `2*n`-bit product. A single
time majorant covers all inputs and a single linear space bound covers every tape. -/
noncomputable def UniformMultiplicationSpec : Prop :=
  ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
    (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I) (T : ℕ → ℕ) (S : ℕ),
    Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧ sep ≠ blank ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (T n : ℝ) ≤ C * (n : ℝ) * (1 + Real.log n) ^ ((1 : ℝ) / 2 + ε)) ∧
    ∀ n : ℕ, 0 < n → ∀ x y : List Bool, x.length = n → y.length = n →
      let init := initialConfig start inp bit sep blank x y
      ∃ (t : ℕ) (finish : TM.Config A Q I) (z : List Bool),
        Trace (TM.advance m) init t finish ∧ TM.advance m finish = none ∧
        TM.whole blank (z.map bit) (finish.tape out) ∧
        z.length = 2 * n ∧ bitValue z = bitValue x * bitValue y ∧
        t ≤ T n ∧ VisitsAtMost m init t (S * n)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_VisitedCells
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Distinct physical cells visited by a deterministic multitape execution -/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication

variable {A Q I : Type}

/-- The set of physical cells reached by any head in the first `steps` transitions,
including the positions before the first transition and after the last. -/
noncomputable def visitedCells (m : TM.Rule A Q I) (init : TM.Config A Q I) (steps : ℕ) : Set (I × ℤ) :=
  {p | ∃ u ≤ steps, ∃ c, Trace (TM.advance m) init u c ∧ (c.tape p.1).pos = p.2}

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonAlphabetROMCellsTrace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Data-head invariants of physical ROM scans -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Universal

open IntegerMultiplication

/-- A trace whose every prefix satisfies the stated physical invariant. -/
structure During {X : Type} (step : X → Option X) (P : X → Prop) (x : X) (n : ℕ)
    (y : X) : Prop where
  trace : Trace step x n y
  throughout : ∀ k ≤ n, ∀ z, Trace step x k z → P z

end Universal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDiagonal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euclidean error in a streamed phase diagonal

The input is the represented vector at the beginning of the layer. Coefficient
errors scale with its Euclidean norm, whereas scalar rounding errors accrue in
quadrature over the array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

variable {ι : Type*} [Fintype ι]

/-- Exact streamed multiplication by unit-modulus entries as a linear
isometry of the padded array. -/
noncomputable def phaseLayerIsometry (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 (fun i => c i * x i)
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' r x := by ext i; exact mul_left_comm _ _ _
  norm_map' x := by
    change ‖(WithLp.toLp 2 (fun i => c i * x i) : EuclideanSpace ℂ ι)‖ = ‖x‖
    simp only [EuclideanSpace.norm_eq, norm_mul, hc, one_mul]

/-- Evaluation on a single address does not change its stored index. -/
@[simp] theorem phaseLayerIsometry_apply (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1)
    (x : EuclideanSpace ℂ ι) (i : ι) : phaseLayerIsometry c hc x i = c i * x i := rfl

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSignRuns
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Streaming the three comparisons in one interchange fibre

For a fixed value `h` of the early field, the later field runs from zero to
`d-1` with `s` suffix symbols per value. Starting from binary `h,d,s`, this
P192 stack program produces the comparison tags in time linear in the fibre
volume. It uses unary rulers internally. In particular it incurs no binary
arithmetic cost per output position.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSignRuns

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open IntegerMultiplication.Carry

/-- Every inhabitant describes a genuine nonempty fibre. -/
structure Fibre where
  d : ℕ
  s : ℕ
  h : Fin d
  pos : 0 < s

noncomputable def budget (f : Fibre) : ℝ := ((f.d + 1) * (f.s + 1) : ℕ)

theorem enough (f : Fibre) :
    f.d ≤ (f.d + 1)*(f.s + 1) ∧ f.s ≤ (f.d + 1)*(f.s + 1) := by
  constructor <;> nlinarith

theorem budget_one (f : Fibre) : (1:ℝ) ≤ budget f := by
  unfold budget; exact_mod_cast Nat.succ_le_of_lt (by positivity)

/-- Tags in rank order of the later field and its untouched suffix. -/
noncomputable def tags {A : Type} (before equal after : A) (f : Fibre) : List A :=
  List.replicate (f.h.val * f.s) before ++ List.replicate f.s equal ++
    List.replicate ((f.d - f.h.val - 1) * f.s) after

/-- The run at a lexicographic address gives the comparison of its two fields,
independently of the position within the suffix. -/
theorem tags_at {A : Type} (before equal after : A) (f : Fibre) (later : Fin f.d)
    (suffix : Fin f.s) :
    (tags before equal after f)[later.val * f.s + suffix.val]? =
      some (if later < f.h then before else if later = f.h then equal else after) := by
  have endpoint : ∀ n : ℕ, n * f.s + suffix.val < (n + 1) * f.s := by
    intro n
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have fill : (f.h.val * f.s + f.s) + (f.d - f.h.val - 1) * f.s = f.d * f.s := by
    rw [← Nat.succ_mul, ← Nat.add_mul]
    congr 1
    have := f.h.isLt
    omega
  have hi : later.val * f.s + suffix.val < f.d * f.s :=
    (endpoint _).trans_le (Nat.mul_le_mul_right _ later.isLt)
  unfold tags
  simp only [List.getElem?_append, List.length_append, List.length_replicate, List.getElem?_replicate]
  rcases lt_trichotomy later f.h with hl | he | hg
  · have ltend := (endpoint _).trans_le (Nat.mul_le_mul_right f.s (show later.val + 1 ≤ f.h.val from hl))
    simp [hl, ltend, show later.val * f.s + suffix.val < f.h.val * f.s + f.s by omega]
  · subst later
    simp [suffix.isLt, show f.h.val * f.s + suffix.val < f.h.val * f.s + f.s by omega]
  · have hstart := Nat.mul_le_mul_right f.s (show f.h.val + 1 ≤ later.val from hg)
    rw [Nat.succ_mul] at hstart
    simp [not_lt_of_gt hg, ne_of_gt hg,
      show ¬ later.val * f.s + suffix.val < f.h.val * f.s + f.s by omega,
      show later.val * f.s + suffix.val - (f.h.val * f.s + f.s) < (f.d - f.h.val - 1) * f.s by omega]

end InterchangeSignRuns

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_Precision
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-point convolution and exact recovery

We use the Euclidean norm on an entire array, including its padded coordinates.
The scale `q` in the manuscript is `2^k`. The individual complex products and
the final rescaling may each introduce an error of up to `q ^ (-70 : ℤ)`
per coordinate. Both forward transforms and the adjoint are rounded as well.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

variable {ι : Type*} [Fintype ι]

/-- Coordinatewise complex multiplication of two padded transform arrays. -/
noncomputable def pointwiseProduct (x y : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => x i * y i)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCarryConvolution
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering ordinary radix coefficients from cyclic convolution

The transform on the occupied addresses computes a cyclic sum. When each
operand occupies its first `h` positions and the cycle has at least `2*h`
positions, each contributing pair has its ordinary sum as residue. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

open Finset

/-- Ordinary convolution of unsigned digits, indexed by their natural positions. -/
noncomputable def ordinaryCoefficient {S : ℕ} (x y : Fin S → ℕ) (t : Fin S) : ℕ :=
  ∑ i, ∑ j, if i.val + j.val = t.val then x i * y j else 0

/-- Express an array indexed by ranks as complex entries in cyclic coordinates. -/
noncomputable def cyclicDigit {S : ℕ} [NeZero S] (x : Fin S → ℕ) (i : ZMod S) : ℂ :=
  x ((ZMod.finEquiv S).symm i)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedConvolution
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact normalized transform of the occupied residue box

The frequency kernel is a product of the positive-sign standard characters of its cyclic
axes. Two normalized forward transforms, a pointwise product, the adjoint, and the final
square-root factor recover cyclic convolution in the product group.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ResidueFourier

noncomputable section
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [∀ i, NeZero (a i)]

/-- The group of valid addresses, before extending each cyclic axis by an identity block. -/
noncomputable abbrev Box (a : ι → ℕ) := (i : ι) → ZMod (a i)

/-- The unscaled positive-sign Fourier kernel. -/
noncomputable def phase (x y : Box a) : ℂ := ∏ i, ZMod.stdAddChar (x i * y i)

/-- Square root of the number of valid addresses. -/
noncomputable def scale (a : ι → ℕ) [∀ i, NeZero (a i)] : ℂ := (Real.sqrt (Fintype.card (Box a)) : ℝ)

/-- Unscaled positive-sign Fourier transform on all valid axes at once. -/
noncomputable def transform (f : Box a → ℂ) (k : Box a) : ℂ := ∑ x, phase x k * f x

/-- Normalized Fourier transform. -/
noncomputable def forward (f : Box a → ℂ) (k : Box a) : ℂ := (scale a)⁻¹ * transform f k

/-- The adjoint transform has the negative sign and the same normalization. -/
noncomputable def adjoint (f : Box a → ℂ) (x : Box a) : ℂ := (scale a)⁻¹ * ∑ k, phase (-x) k * f k

/-- Cyclic convolution in residue coordinates. -/
noncomputable def convolution {G : Type*} [Fintype G] [AddGroup G] (f g : G → ℂ) (x : G) : ℂ :=
  ∑ y, f y * g (x - y)

end
end ResidueFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionProductPass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical pointwise multiplication of two encoded complex arrays

The inputs have separate address-ordered operand lists and one precision
ruler. Pairing, ruler replication, all signed arithmetic, both fractional
shifts, and the final output copy are charged. The bounded-space execution
reuses the work tapes for every record at a single dispatcher.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductPass

open IntegerMultiplication Code FixedPoint

section Adjustment
variable {I : Type}
  (N k : I → ℕ)
  (r : I → Tally)

noncomputable def volume (C N k : ℕ) := (4*C+6)*((N+1)*(k+1))

end Adjustment

end ProductPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCarryMachine
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Release an encoded arithmetic packet with plain bit output

P192's stack-program compiler supplies the physical machine. The final
recursive scan strips the list constructors and leaves only bit letters before
the output tape is written. Its continuation stack is part of the compiled run.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication IntegerMultiplication.Code

/-- The input is the serialized query tree. The separate output tape holds
exactly the reply bits. The constants cover the full machine trace and the
union of tape cells visited along it. -/
noncomputable def TreeToPlainBits {Y : Type*} (query : Y → Tree) (reply : Y → List Bool)
    (budget : Y → ℕ) : Prop :=
  ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
    (sym : Ltr → A) (blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I) (C S : ℕ),
    inp ≠ out ∧ Function.Injective sym ∧ (∀ a, sym a ≠ blank) ∧
    ∀ y, ∃ (initTape : I → TM.Tape A) (finish : TM.Config A Q I) (t : ℕ),
      initTape inp = TM.Tape.loaded blank ((query y).spell.map sym) ∧
      (∀ i, i ≠ inp → initTape i = TM.Tape.loaded blank []) ∧
      Trace (TM.advance m) ⟨start, initTape⟩ t finish ∧ TM.advance m finish = none ∧
      TM.whole blank ((reply y).map (sym ∘ Ltr.bit)) (finish.tape out) ∧
      t ≤ C*(budget y+1) ∧ VisitsAtMost m ⟨start, initTape⟩ t (S*(budget y+1))

noncomputable def bitPile : List Bool → Deck → Deck
  | [], r => r
  | b::bs, r => pile 0 (.atom b) (bitPile bs r)

noncomputable def stripBody : Cmd :=
  splitRoot 0 (fun _ => .pass)
    (splitRoot 0 (fun b => .join (.again 0) (give 0 b)) .pass)

noncomputable def raw (s : List Ltr) : Reg Ltr := fun i => if i=0 then s else []

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCarrySetup
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the carry packet on the stacks

Starting with one radix ruler and one length ruler, the stream pass obtains the
number of coefficient words from the stream, duplicates the radix ruler once
per word, and doubles the length ruler for the output. All traversals are
charged in the P192 command language.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication Code Bits

noncomputable abbrev CarrySource := Tally × Tally × List Word

noncomputable def rulers (p : CarrySource) : (Tally × Tally) × CarrySource :=
  ((ruler p.2.2, p.2.1), p)

noncomputable def orderCarry (p : List Tally × CarrySource) : Tally × List Word × List Tally × Tally :=
  (p.2.1 ++ p.2.1, p.2.2.2, p.1, p.2.2.1)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedSelected
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Walsh slot of a synchronized transform

Each participating block exposes its designated bit at the first coordinate.
The tensor of the local Walsh rounds is the normalized Walsh matrix on these
bits on every fiber of the spectator addresses.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedSelected

open Finset Matrix

noncomputable section

variable {ι : Type*} {A S : ι → Type*} [DecidableEq ι] [∀ i, DecidableEq (A i)]
    [∀ i, DecidableEq (S i)] (active : Finset ι) (split : ∀ i, A i ≃ Fin 2 × S i)

/-- All unselected bits agree. -/
noncomputable def sameFiber (x y : ∀ i, A i) : Prop :=
  ∀ i, if i ∈ active then (split i (x i)).2 = (split i (y i)).2 else x i = y i

/-- Number of simultaneous ones among the designated bits. Its parity gives
the Walsh sign. -/
noncomputable def overlap (x y : ∀ i, A i) : ℕ :=
  (active.filter fun i ↦ (split i (x i)).1 = 1 ∧ (split i (y i)).1 = 1).card

variable [Fintype ι]

noncomputable instance instDecidableSameFiber (x y : ∀ i, A i) : Decidable (sameFiber active split x y) := by
  unfold sameFiber
  infer_instance

end
end SynchronizedSelected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductReindex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Moving a rounded matrix pass between address layouts -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open Matrix WithLp FixedPoint
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]
variable {k : ℕ}

/-- Pull an array indexed by a structured coordinate back to its tape address. -/
noncomputable def pull (e : α ≃ β) : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm

end
end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridStream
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

noncomputable abbrev tolerance (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (70 * k)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPhaseNormalization
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rational square roots and normalization of local table entries

The local two-coordinate decomposition divides each entry of a Walsh-rotated
pair by its modulus. Table preparation can do this with integer square root
and rational division, with a constant loss in precision on the modulus
range furnished by the decomposition.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

/-- Binary approximation to the square root, by flooring the scaled radicand
and taking the integer square root. -/
noncomputable def sqrtRat (p : ℕ) (q : ℚ) : ℚ :=
  (Nat.sqrt ⌊q * ((2 : ℚ) ^ p) ^ 2⌋₊ : ℚ) / 2 ^ p

/-- The computed real and imaginary parts of a local coefficient. -/
noncomputable def toComplex (q : ℚ × ℚ) : ℂ := ⟨q.1, q.2⟩

/-- Square of the complex modulus, obtained by rational operations. -/
noncomputable def normSqRat (q : ℚ × ℚ) : ℚ := q.1 ^ 2 + q.2 ^ 2

/-- Approximation to the modulus of a rational complex number. -/
noncomputable def modulus (p : ℕ) (q : ℚ × ℚ) : ℚ := sqrtRat p (normSqRat q)

/-- Approximation to the phase, using the computed modulus as denominator. -/
noncomputable def unitPhase (p : ℕ) (q : ℚ × ℚ) : ℚ × ℚ :=
  (q.1 / modulus p q, q.2 / modulus p q)

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionRotatedPair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the Walsh-rotated dilation pair

For the chirp multiplier `z`, the top row of the product of the normalized
Walsh matrix and its two-coordinate dilation supplies the phases for all three
Walsh rounds. The following rational computation uses two integer square roots
and has absolute error at most four times the combined input and grid errors.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

/-- Rounded Walsh coefficient, obtained by halving the dyadic square root of two. -/
noncomputable def walshRat (p : ℕ) : ℚ := sqrtRat p 2 / 2

/-- Rounded off-diagonal entry of the two-coordinate unitary dilation. -/
noncomputable def dilationTailRat (p : ℕ) (q : ℚ × ℚ) : ℚ := sqrtRat p (1 - normSqRat q)

/-- Approximation to the first column entry of the rotated pair's top row. -/
noncomputable def rotatedA (p : ℕ) (q : ℚ × ℚ) : ℚ × ℚ :=
  (walshRat p * (q.1 + dilationTailRat p q), walshRat p * q.2)

/-- Approximation to the second column entry of the rotated pair's top row. -/
noncomputable def rotatedB (p : ℕ) (q : ℚ × ℚ) : ℚ × ℚ :=
  (walshRat p * (dilationTailRat p q - q.1), walshRat p * q.2)

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPairTables
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local phase tables of the synchronized two-coordinate factors -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open ComplexConjugate

/-- Exact coefficients of the three local phase diagonals evaluated on rational
approximations to the matrix entries. Square roots in the normalization are
rounded at `p` fractional bits. -/
noncomputable def rationalTable (p : ℕ) (a b : ℚ × ℚ) : Fin 6 → ℚ × ℚ :=
  let u := unitPhase p a
  let v := unitPhase p b
  let r := modulus p a
  let s := modulus p b
  ![u, (v.2, v.1), (r,s), (r,-s), (1,0),
    (u.1 * v.2 - u.2 * v.1, -(u.1 * v.1 + u.2 * v.2))]

/-- Compute all six local diagonal factors for a complex rational approximation
to the scaled chirp multiplier. The guard is independent of the axis length. -/
noncomputable def chirpPairTable (bits : ℕ) (q : ℚ × ℚ) : Fin 6 → ℚ × ℚ :=
  let p := bits + 10
  rationalTable p (rotatedA p q) (rotatedB p q)

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionScaledChirp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the scaled chirp multiplier as a rational pair

The scalar compression factor is the imaginary part of the primitive root of
order 516. The normalized Bluestein sum and this one fixed-angle root can
both be passed as finite dyadic records.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Grid Strip Carry

/-- Exact rational scaling using the represented sine and the two components
of the represented normalized sum. -/
noncomputable def scaleByImaginary (root coeff : ℚ × ℚ) : ℚ × ℚ :=
  (root.2 * coeff.1, root.2 * coeff.2)

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedIdleWalsh
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit phase table for an idle Walsh pair -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Complex

noncomputable section

/-- Numerators of the six idle-pair phases in eighths of one turn. -/
noncomputable def identityExponent : Fin 6 → ℤ := ![0, -2, 1, -1, 0, -2]

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPhaseAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addressing the coefficient records of a tensor phase
The list traversed by the physical prefix generator is put in the same
finite-index order used by the Euclidean-space diagonal action. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseStream

/-- Read the array stored in a lexicographic list, with its proved length. -/
noncomputable def indexed {α : Type*} {n : ℕ} (xs : List α) (h : xs.length = n) (j : Fin n) : α :=
  xs[j.val]'(h ▸ j.isLt)

@[simp] theorem ofFn_indexed {α : Type*} {n : ℕ} (xs : List α) (h : xs.length = n) :
    List.ofFn (indexed xs h) = xs := by
  apply List.ext_getElem
  · simpa using h.symm
  · simp [indexed]

end PhaseStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridAddressLookup
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Address order of the generated phase table

The first supplied local table is the most significant (outermost) coordinate
of the generated coefficient stream. Reversing the natural list of axis
tables puts the least significant axis first in the physical address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseStream
variable {α : Type*}

/-- The online prefix program consumes rows from the highest to the lowest
place value. Each individual row lists its own entries in increasing order. -/
noncomputable def radixRows {d : ℕ} {r : Fin d → ℕ} (v : ∀ j, Fin (r j) → α) : List (List α) :=
  (List.ofFn fun j => List.ofFn (v j)).reverse

/-- Row lookup for the varying-count table forest read by the tape program. -/
noncomputable def radixTable {d : ℕ} {r : Fin d → ℕ} (v : ∀ j, Fin (r j) → α) (j : ℕ) : List α :=
  ((radixRows v)[j]?).getD []

end PhaseStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridTableInput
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

noncomputable def rowUnits {α : Type*} (rows : List (List α)) : ℕ :=
  (rows.map (fun r => r.length + 1)).sum + 1

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridPreparedPass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The synchronized phase layer from an ordinary setup header

The preparation program enumerates and rounds each small local block table.
The array pass reads the resulting raw nested records and applies their tensor
in physical order. A single additional polynomial in the descriptor scale
covers preparing the local entries, including all required copies.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedPoint

open IntegerMultiplication Code Strip PhaseStream PhaseTable ShortFourier

noncomputable def lookupDefault {β : Type*} {d : ℕ} {r : Fin d → ℕ} (v : (j : Fin d) → Fin (r j) → β)
    (z : β) (p : ℕ × ℕ) : β :=
  if h : p.1 < d then
    if g : p.2 < r ⟨p.1,h⟩ then v ⟨p.1,h⟩ ⟨p.2,g⟩ else z
  else z

@[simp] theorem lookupDefault_on {β : Type*} {d : ℕ} {r : Fin d → ℕ}
    (v : (j : Fin d) → Fin (r j) → β) (z : β) (j : Fin d) (t : Fin (r j)) :
    lookupDefault v z (j.val,t.val) = v j t := by
  simp [lookupDefault,j.isLt,t.isLt]

noncomputable def labels {d : ℕ} (r : Fin d → ℕ) (j : Fin d) (t : Fin (r j)) : ℕ × ℕ := (j.val,t.val)

end FixedPoint

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRecursion
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closing a finite Walsh program under a recursive call

Each recursive request consists of one tag followed by its serialized bank. The
fixed program reads the tag, executes the base or template command, and returns
to the caller. The environment supplied to the template certifies actual jumps
to this same program on strictly smaller widths. The template may issue any
fixed number of calls on data computed by earlier calls.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code

/-- An invocation `x` includes its row contents. Its world determines the
resource bounds, recursion level and permissible child layouts. -/
structure RecSpec (X U : Type*) where
  world : X → U
  level : U → ℕ
  payload : X → Tree
  reply : X → Tree
  child : U → U → Prop
  decreases : ∀ {u v}, child u v → level v < level u
  scan : U → ℕ
  arena : U → ℕ
  arena_le : ∀ u, arena u ≤ scan u

namespace RecSpec
variable {X U : Type*} (d : RecSpec X U)

/-- Input bank of a terminal two-bit transform. -/
noncomputable abbrev Base := {x : X // d.level (d.world x) = 0}

/-- Input bank of a recursive template. -/
noncomputable abbrev Step := {x : X // 0 < d.level (d.world x)}

/-- The tag lies at the top of the stack, outside the bank payload. -/
noncomputable def query (x : X) : Tree := .fork (.atom (decide (0 < d.level (d.world x)))) (d.payload x)

/-- Time counts all children while peak space counts the largest allowed
child. Both budgets can depend on the full layout of the invocation. -/
structure Recurrence (calls C : ℕ) (T S : U → ℕ) where
  childTime : U → ℕ
  childSpace : U → ℕ
  boundsTime : ∀ {u v}, d.child u v → T v ≤ childTime u
  boundsSpace : ∀ {u v}, d.child u v → S v ≤ childSpace u
  baseTime : ∀ u, d.level u = 0 → C * (d.scan u + 1) ≤ T u
  baseSpace : ∀ u, d.level u = 0 → C * (d.arena u + 1) ≤ S u
  stepTime : ∀ u, 0 < d.level u → C * (d.scan u + 1) + calls * childTime u ≤ T u
  stepSpace : ∀ u, 0 < d.level u → C * (d.arena u + 1) + childSpace u ≤ S u

end RecSpec
end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SelectedWalsh
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resource recurrences for a selected-bit Walsh piece

At level `j` the transform acts on `2 * A^j` bits. A recursive node makes
`σ` calls, each on one stream of volume `V/W`. Setup is charged at every
node. The time bound uses all the children, while the space bound accounts
for a single active path with parked parent streams.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open Filter Finset

/-- Cost inequalities for one recursive Walsh piece on bit volume `V`.
`L` is the scan overhead and `P` the additive setup cost per node. -/
structure WalshPieceRecurrence (A W σ : ℕ) (ρ C L P : ℝ) (T : ℕ → ℝ → ℝ) : Prop where
  base : ∀ V, 0 ≤ V → T 0 V ≤ C * L * V * (1 + (2 : ℝ)^ρ) + P
  step : ∀ j V, 0 ≤ V →
    T (j+1) V ≤ C * L * V * (1 + ((2 : ℝ) * (A : ℝ)^(j+1))^ρ)
      + P + σ * T j (V/W)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCharges
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integer clocks and arena sizes for the recursive Walsh program

A body calls each child with an integral clock and stack allowance. Rounding the
local real upper bound down preserves every integral instruction count, so the
analytic recurrence applies without a new rounding charge at each child.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

/-- Total integral allowance for a tree of ratio-`W` calls. Using one call
per level with the local arena size gives the peak along a live stack path. -/
noncomputable def charge (W calls : ℕ) (localCost : ℕ → ℝ → ℝ) : ℕ → ℝ → ℕ
  | 0, V => ⌊localCost 0 V⌋₊
  | j+1, V => ⌊localCost (j+1) V⌋₊ + calls * charge W calls localCost j (V/W)

theorem charge_mono (W calls : ℕ) (c : ℕ → ℝ → ℝ)
    (mono : ∀ j, Monotone (c j)) (j : ℕ) : Monotone (charge W calls c j) := by
  induction j with
  | zero => exact fun _ _ h => Nat.floor_mono (mono 0 h)
  | succ j ih =>
    exact fun _ _ h => Nat.add_le_add (Nat.floor_mono (mono (j+1) h))
      (Nat.mul_le_mul_left _ (ih (div_le_div_of_nonneg_right h (Nat.cast_nonneg _))))

/-- Resident slots and fixed setup at a single level. -/
noncomputable def localSpace (c P : ℝ) (_ : ℕ) (V : ℝ) : ℝ := c * V + P

variable {X U K : Type*} {d : RecSpec X U} {W calls C : ℕ}

/-- The outer width and setup parameters are constant during a recursive
piece. Each child has one fewer level and at most a `1/W` share of the volume. -/
structure ChargeLayout (d : RecSpec X U) (W : ℕ) (K : Type*) where
  key : U → K
  volume : U → ℝ
  nonnegative : ∀ u, 0 ≤ volume u
  childKey : ∀ {u v}, d.child u v → key v = key u
  childLevel : ∀ {u v}, d.child u v → d.level v + 1 = d.level u
  childVolume : ∀ {u v}, d.child u v → volume v ≤ volume u / W

/-- A parent's charge indexed by its actual fixed-point word width and layout. -/
noncomputable def ChargeLayout.budget (l : ChargeLayout d W K) (b : ℕ)
    (c : K → ℕ → ℝ → ℝ) (u : U) : ℕ := charge W b (c (l.key u)) (d.level u) (l.volume u)

/-- Discharge the natural recurrences required by the command's
`RecSpec.tie` using integral budgets at every physical child entry. -/
noncomputable def ChargeLayout.recurrence (l : ChargeLayout d W K)
    (t s : K → ℕ → ℝ → ℝ)
    (tmono : ∀ k j, Monotone (t k j)) (smono : ∀ k j, Monotone (s k j))
    (ht : ∀ u, ((C * (d.scan u + 1) : ℕ) : ℝ) ≤ t (l.key u) (d.level u) (l.volume u))
    (hs : ∀ u, ((C * (d.arena u + 1) : ℕ) : ℝ) ≤ s (l.key u) (d.level u) (l.volume u)) :
    d.Recurrence calls C (l.budget calls t) (l.budget 1 s) where
  childTime u := charge W calls (t (l.key u)) (d.level u - 1) (l.volume u/W)
  childSpace u := charge W 1 (s (l.key u)) (d.level u - 1) (l.volume u/W)
  boundsTime {u v} h := by
    have hlev := l.childLevel h
    simp only [ChargeLayout.budget, l.childKey h, ← hlev, Nat.add_sub_cancel]
    exact charge_mono _ _ _ (tmono _) _ (l.childVolume h)
  boundsSpace {u v} h := by
    have hlev := l.childLevel h
    simp only [ChargeLayout.budget, l.childKey h, ← hlev, Nat.add_sub_cancel]
    exact charge_mono _ _ _ (smono _) _ (l.childVolume h)
  baseTime u h := by simpa only [ChargeLayout.budget, h, charge] using Nat.le_floor (ht u)
  baseSpace u h := by simpa only [ChargeLayout.budget, h, charge] using Nat.le_floor (hs u)
  stepTime u h := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    simpa only [ChargeLayout.budget, hj, charge, Nat.succ_sub_one] using
      Nat.add_le_add_right (Nat.le_floor (ht u)) (calls *
        charge W calls (t (l.key u)) (d.level u-1) (l.volume u/W))
  stepSpace u h := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    simpa only [ChargeLayout.budget, hj, charge, Nat.succ_sub_one, one_mul] using
      Nat.add_le_add_right (Nat.le_floor (hs u)) (charge W 1 (s (l.key u)) (d.level u-1) (l.volume u/W))

/-- The compiler constant multiplies the full resource certificate once,
without changing the branching factor in the time recurrence. -/
noncomputable def RecSpec.Recurrence.scale {T S : U → ℕ} (h : d.Recurrence calls C T S) (D : ℕ) :
    d.Recurrence calls (D*C) (fun u => D*T u) (fun u => D*S u) where
  childTime u := D*h.childTime u
  childSpace u := D*h.childSpace u
  boundsTime {u v} hv := Nat.mul_le_mul_left _ (h.boundsTime hv)
  boundsSpace {u v} hv := Nat.mul_le_mul_left _ (h.boundsSpace hv)
  baseTime u hu := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left D (h.baseTime u hu)
  baseSpace u hu := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left D (h.baseSpace u hu)
  stepTime u hu := by
    simpa [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_left D (h.stepTime u hu)
  stepSpace u hu := by simpa [Nat.mul_add, Nat.mul_assoc] using Nat.mul_le_mul_left D (h.stepSpace u hu)

open IntegerMultiplication Code

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bank layout for parallel Walsh programs

Each packet starts with a shared header. The parallel instruction divides its
rows into two consecutive groups and gives a copy of the header to each
subprogram. The two outputs are reassembled in program order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshBank

open IntegerMultiplication.Code

variable {H R : Type*}

/-- Split after the first `i` complete rows in a single bank. -/
noncomputable def split (i : ℕ) (a : H × List R) : (H × List R) × (H × List R) :=
  ((a.1, a.2.take i), (a.1, a.2.drop i))

/-- Reassemble the two output banks of a parallel program. -/
noncomputable def combine (p : (H × List R) × (H × List R)) : H × List R :=
  (p.1.1, p.1.2 ++ p.2.2)

/-- Bounds the full row bank, including each list constructor and the final delimiter. -/
theorem size_rows_le [Codec R] {i : ℕ} (rows : Fin i → R) (b : ℕ)
    (h : ∀ j, size (rows j) ≤ b) :
    size (List.ofFn rows) ≤ i * (b + 1) + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h₀ := h 0
    have hs := ih (fun j => rows j.succ) (fun j => h j.succ)
    rw [List.ofFn_succ, size_cons, Nat.succ_mul]
    omega

/-- A bank of `i` rows of `n` records each, with `b` symbols per record. -/
theorem size_cells_le [Codec R] {i n : ℕ} (cells : Fin i → Fin n → R) (b : ℕ)
    (h : ∀ j c, size (cells j c) ≤ b) :
    size (List.ofFn (fun j => List.ofFn (cells j))) ≤ i * (n * (b + 1) + 2) + 1 :=
  size_rows_le _ (n * (b + 1) + 1) (fun j => size_rows_le (cells j) b (h j))

end PhysicalWalshBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMixBankLayout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transposing a fixed bank of streams

The row count is compiled into the program. Each step of the gather zips
one more row onto the address records. In the other direction each step
splits off the first component. The address ruler also determines the
number of empty input tuples when the bank has zero rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace MixBankLayout

open IntegerMultiplication.Code

variable {X α : Type}

/-- The input bank consists of complete rows in address order. -/
noncomputable def bank {i : ℕ} (l : List α) (x : α → Fin i → X) : List (List X) :=
  List.ofFn fun j => l.map fun c => x c j

noncomputable def scatter : (i : ℕ) → X → List (List X) → List (List X)
  | 0, _, _ => []
  | i+1, d, l => (l.map fun t => t.headD d) :: scatter i d (l.map List.tail)

theorem scatter_columns {i : ℕ} (d : X) (l : List α) (x : α → Fin i → X) :
    scatter i d (l.map fun c => List.ofFn (x c)) = bank l x := by
  induction i with
  | zero => simp [scatter, bank]
  | succ i ih =>
    let tail (c : α) (j : Fin i) := x c j.succ
    have eq : bank l x = (l.map fun c => x c 0) :: bank l tail := List.ofFn_succ
    rw [scatter, eq]
    simp only [List.map_map]
    have t (c : α) : (List.ofFn (x c)).tail = List.ofFn (tail c) := by
      rw [List.ofFn_succ]
      rfl
    have h (c : α) : (List.ofFn (x c)).headD d = x c 0 := by rw [List.ofFn_succ]; rfl
    simpa only [Function.comp_def, t, h] using congrArg (List.cons (l.map fun c => x c 0)) (ih tail)

end MixBankLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleBank
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying the normalized scale pass to one physical row bank

Leading spectator positions repeat the whole table, and trailing positions
repeat each table entry. The records for different spectator positions are
independent. At each address a finite tag selects a fixed dyadic operation on
one complex record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleBank
open IntegerMultiplication Code

variable {a q : ℕ}
  {I F : Type}

noncomputable def tagUnit (q : ℕ) := 2*2^q+2

end KernelScaleBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshChildLanes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing complete spectator blocks into recursive Walsh lanes

For a fixed number `W` of lanes the parent stream visits group `g`, then lane
`j`, then the consecutive records of its block. The child bank stores one
entire row per `j`. The two programs convert these layouts with bounded
linear scans, using a shared unary block-length header.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.ChildLanes

open IntegerMultiplication Code MixBankLayout

variable {A G I : Type} {W : ℕ}

/-- Consecutive blocks with the lane index varying fastest among spectators. -/
noncomputable def stream (l : List G) (block : G → Fin W → List A) : List A :=
  ((l.map (fun g => List.ofFn (block g))).flatten).flatten

/-- One complete physical row per child lane, in the same group order. -/
noncomputable def rows (l : List G) (block : G → Fin W → List A) : List (List A) :=
  (bank l block).map List.flatten

end PhysicalWalsh.ChildLanes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshLaneIndex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addresses and encoded volume of recursive Walsh lanes

The parent stream has physical axes `(group, lane, record)`. Splitting keeps
`(group, record)` contiguous in each lane. Both layouts use the usual
quotient and remainder of the least significant rectangular coordinate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.ChildLanes

open IntegerMultiplication Code

variable {A : Type} {n W R : ℕ}

/-- Group-major concatenation reads the outer and inner indices from quotient and remainder. -/
theorem flatten_rect {Z : Type} {m k : ℕ} (x : Fin m → Fin k → Z) :
    (List.ofFn (fun i => List.ofFn (x i))).flatten =
      List.ofFn (fun t : Fin (m*k) => x t.divNat t.modNat) := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext g
  apply congrArg List.ofFn
  funext j
  have h : (⟨g.val*k+j.val, by
      have ht := (finProdFinEquiv (g,j)).isLt
      change j.val + k*g.val < m*k at ht
      simpa only [Nat.mul_comm k g.val, Nat.add_comm j.val] using ht⟩ : Fin (m*k)) =
        finProdFinEquiv (g,j) := Fin.ext (by change g.val*k+j.val = j.val+k*g.val; ac_rfl)
  rw [h]
  have e := finProdFinEquiv.symm_apply_apply (g,j)
  exact (congrArg (fun p : Fin m × Fin k => x p.1 p.2) e).symm

/-- The data layout before splitting, indexed by its physical ordinal. -/
theorem stream_rect (x : Fin n → Fin W → Fin R → A) :
    stream (List.finRange n) (fun g j => List.ofFn (x g j)) =
      List.ofFn (fun t : Fin (n*W*R) => x t.divNat.divNat t.divNat.modNat t.modNat) := by
  simp only [stream, ← List.ofFn_eq_map, flatten_rect]

/-- The data layout after splitting, indexed by its lane and within-lane ordinal. -/
theorem rows_rect (x : Fin n → Fin W → Fin R → A) :
    rows (List.finRange n) (fun g j => List.ofFn (x g j)) =
      List.ofFn (fun j => List.ofFn (fun t : Fin (n*R) => x t.divNat j t.modNat)) := by
  simp only [rows, MixBankLayout.bank, List.map_ofFn, ← List.ofFn_eq_map, Function.comp_def, flatten_rect]

theorem pair_div {m k : ℕ} (i : Fin m) (j : Fin k) :
    (finProdFinEquiv (i,j)).divNat = i := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,j))

theorem pair_mod {m k : ℕ} (i : Fin m) (j : Fin k) :
    (finProdFinEquiv (i,j)).modNat = j := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i,j))

/-- Splitting sends a parent ordinal to the remainder of its spectator number
and to its group-major ordinal in that lane. -/
noncomputable def laneEquiv (n W R : ℕ) : Fin (n*W*R) ≃ Fin W × Fin (n*R) where
  toFun t := (t.divNat.modNat,finProdFinEquiv (t.divNat.divNat,t.modNat))
  invFun p := finProdFinEquiv (finProdFinEquiv (p.2.divNat,p.1),p.2.modNat)
  left_inv t := by
    simp only [pair_div,pair_mod]
    change finProdFinEquiv (finProdFinEquiv (finProdFinEquiv.symm t.divNat),t.modNat) = t
    rw [Equiv.apply_symm_apply]
    exact finProdFinEquiv.apply_symm_apply t
  right_inv p := by
    simp only [pair_div,pair_mod]
    change (p.1,finProdFinEquiv (finProdFinEquiv.symm p.2)) = p
    rw [Equiv.apply_symm_apply]

end PhysicalWalsh.ChildLanes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBaseField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two active bits between arbitrary spectator fields

The physical ordinal is `(prefix*4 + digit)*suffixCount + suffix`. Split
its four digit classes, mix the four aligned streams using the exact ±1/2
table, and merge them into the original order. Both spectator rulers and
the precision ruler are preserved for the surrounding driver.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshBase

open IntegerMultiplication Code PhysicalWalsh PhysicalWalsh.ChildLanes

variable {I : Type}
  (P B w : I → ℕ)

noncomputable def fieldVolume (t : I) := (P t+1)*(B t+1)*(w t+1)

end PhysicalWalshBase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshChargesOn
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging a Walsh machine on a closed set of recursive layouts

The same template command applies at every shape. Its numerical time and
space certificates need only cover admitted roots and their descendants.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open IntegerMultiplication Code

variable {X U K : Type*} {d : RecSpec X U} {W calls : ℕ}

/-- Restrict the proof indices of a recursive machine to permitted layouts. -/
noncomputable def RecSpec.restrict (d : RecSpec X U) (P : U → Prop) :
    RecSpec {x : X // P (d.world x)} {u : U // P u} where
  world x := ⟨d.world x.val,x.property⟩
  level u := d.level u.val
  payload x := d.payload x.val
  reply x := d.reply x.val
  child u v := d.child u.val v.val
  decreases := d.decreases
  scan u := d.scan u.val
  arena u := d.arena u.val
  arena_le u := d.arena_le u.val

noncomputable def ChargeLayout.restrict (l : ChargeLayout d W K) (P : U → Prop) : ChargeLayout (d.restrict P) W K where
  key u := l.key u.val
  volume u := l.volume u.val
  nonnegative u := l.nonnegative u.val
  childKey := l.childKey
  childLevel := l.childLevel
  childVolume := l.childVolume

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging the full directed word to the original operand length

The per-row bound includes padded record volume, the fixed selected exponent,
and any fixed power of the logarithm of the address width. The actual number
of rows consumes one more logarithm. The ceiling in the primitive sweep clocks
and the final copy of the operand frame are included.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open Filter

noncomputable section

noncomputable def logTerm (k : ℕ) := 1 + Real.log (2+(k:ℝ))

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerEffectiveSweep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The literal chronological Fourier sweep for a supplied row command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code ProductRecovery
open FixedPoint

noncomputable section

variable {I : Type}
  (n : I → ℕ)
  (dir : I → Bool)

theorem sweep_time_bound_p0 (C b a : ℕ) : a + C*(b+1)+1 ≤ (C+2)*(a+b+1) := by
  have h := Nat.mul_le_mul_left C (show b+1 ≤ a+b+1 by omega)
  rw [Nat.add_mul]
  omega

theorem sweep_space_bound_p0 (C b : ℕ) : C*(b+1)+b+1 ≤ (C+2)*(b+1) := by
  rw [Nat.add_mul]
  omega

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeTailBatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Batching successive full-stream recursive interchanges

A single control loop consumes a forest of physical headers, one per call.
It keeps the remaining headers on register one and hands the only copy of the
current payload to the child. Each header crosses between registers twice
over the entire batch. The right-hand jump reuses the loop's continuation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeBatch

open IntegerMultiplication IntegerMultiplication.Code

/-- Each reply is the physical payload of the following call, including the
first and last stream in the statement. -/
inductive Chain {X : Type*} (payload reply : X → Tree) : Tree → List X → Tree → Prop
  | nil (x : Tree) : Chain payload reply x [] x
  | cons (q : X) {tail : List X} {y : Tree} (rest : Chain payload reply (reply q) tail y) :
      Chain payload reply (payload q) (q :: tail) y

/-- No element of the schedule contains a payload tree. -/
noncomputable abbrev headers {X : Type*} (header : X → Tree) (qs : List X) := Task.forest header qs

noncomputable def openBatch : Cmd :=
  splitRoot 0 (fun _ => .pass) (move 0 1 2)

noncomputable def prepare : Cmd := (move 1 0 2).join (pack 0)

/-- The pending schedule stays in register one even when the child uses that
register for temporary trees. A child's certificate is polymorphic in its deck. -/
noncomputable def loop (invoke : Cmd) : Cmd :=
  splitRoot 1 (fun _ => .pass) (prepare.join (invoke.join (.again 0)))

noncomputable def batch (invoke : Cmd) : Cmd := openBatch.join (.tie (loop invoke))

/-- Local preparation and recursive work share the same live-space allowance.
The child is charged only for the still-parked headers and its own work. -/
noncomputable def dataSpace (volume headerSize childSpace : ℕ) :=
  max (volume + 100*(headerSize+1)) (headerSize + childSpace)

/-- Only the call which returns to the next iteration saves a continuation. -/
noncomputable def returnSpace (headerSize childDepth : ℕ) :=
  max (100*(headerSize+1)) (childDepth+1)

end InterchangeBatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBQuestResolve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing recursive calls on the bounded P192 stack machine

One fixed command serves all requests of a recursive family. The step proof
may call its body on lower-height requests with arbitrary parked decks.
The outer tie adds one transition and reuses the body's stack bounds.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpace

open IntegerMultiplication IntegerMultiplication.Code

variable {X : Type*}

/-- The largest live child frame, or zero when a request is a leaf. -/
noncomputable def childPeak (budget : X → ℕ) (children : List X) : ℕ :=
  children.foldr (fun y peak => max (budget y) peak) 0

open InterchangeBatch

open IntegerMultiplication.Strip

end InterchangeSpace

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cutting a variable-width interchange address into equal recursive fields

A leading group and trailing remainder fit around the ordered recursive
fields on each wing. All views tabulate the same bytes. In particular the
spectators in the gap may have arbitrary dimensions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeFrame

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Spindle

variable {J : Type} {n : ℕ} (ord : J ≃ Fin n) (b h f t : ℕ)

noncomputable abbrev width := h + (n * f + t)

end InterchangeFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRequestHeader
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
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic

variable {I : Type} {b : ℕ}

noncomputable def lanes (n w : ℕ) := (w - 1) / n
noncomputable def tail (n w : ℕ) := (w - 1) % n

theorem width_eq {w : ℕ} (hw : 0 < w) (n : ℕ) :
    w = InterchangeFrame.width (n:=n) 1 (lanes n w) (tail n w) := by
  have h := Nat.div_add_mod (w-1) n
  unfold InterchangeFrame.width lanes tail
  omega

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralStep
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One spectral conversion on the P192 stack machine

The machine parks the original data and comparison mask, calls the child interchange on
one copy, and zips its returned row with the parked streams. A fixed finite lookup at each
record computes the forward or inverse two-point coordinate change. Equal fields select the
identity operation. The recursive call ledger contains one entry.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpectralStep

open IntegerMultiplication.Code IntegerMultiplication.Strip

/-- Comparison of the earlier field with the later field at an address. -/
noncomputable def direction {C : Type*} [LinearOrder C] (a b : C) : Ordering :=
  if a = b then .eq else if a < b then .lt else .gt

/-- The three entries of the mask select a fixed linear combination of the ordinary
and interchanged symbols. The negative sign belongs to the larger address. -/
noncomputable def value {R : Type*} [CommRing R] (inverse : Bool) (half : R) (tag : Ordering) (x y : R) : R :=
  match tag with
  | .eq => x
  | .lt => if inverse then half * x + half * y else x + y
  | .gt => if inverse then -half * x + half * y else -x + y

end InterchangeSpectralStep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralFibre
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restricting physical spectral sweeps to the main fields

The selected main pairs are embedded in the complete P192 address, with the
reserve pairs and outer tape positions fixed. A forward sweep, or a reversed
inverse sweep, agrees on each such fibre with the spectral map of the main cube.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace InterchangeSpectralFibre

open IntegerMultiplication IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic InterchangeAddress

section Payload

variable {X A D L Q U H : Type}
  {I J : H → L}

/-- A fibre over one physical record address map and one fixed payload position. -/
noncomputable def withPayloadKey (k : A → X) (d : D) (a : A) : X × D := (k a,d)

/-- An entire payload moves per conversion, and the arithmetic uses the
symbol at the same payload position in the two records. -/
noncomputable def lift {R : Type} (F : (X → R) → X → R) (x : X × D → R) (z : X × D) : R :=
  F (fun y => x (y,z.2)) z.1

end Payload

end InterchangeSpectralFibre

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeOuterReserves
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two full-volume reserve strips surrounding the main spectral swap

For each of the first and last `a` ranks, exchange that rank between the two
wings. All `m` middle ranks stay fixed. Combined with the batched spectral
swap on precisely those middle ranks, this exchanges both complete wings.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OuterReserves

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic
  InterchangeAddress

noncomputable abbrev Slots (a m : ℕ) := Fin (a + m + a)

noncomputable def first (a m : ℕ) : Fin a ↪ Slots a m :=
  ⟨fun j => ⟨j.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (fun k : Slots a m => k.val) h)⟩

noncomputable def last (a m : ℕ) : Fin a ↪ Slots a m :=
  ⟨fun j => ⟨a+m+j.val,by omega⟩,fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

noncomputable def ranks (a m : ℕ) : List (Slots a m) :=
  (List.finRange a).map (first a m) ++ (List.finRange a).map (last a m)

noncomputable def pairs (a m : ℕ) := (ranks a m).map fun j => (j,j)

@[simp] theorem pairs_length (a m : ℕ) : (pairs a m).length = 2*a := by simp [pairs,ranks]; omega

end OuterReserves

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeNode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A recursive node with both padded bank calls and full-volume reserve calls -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAddress.Request

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic NearSquareRoot.InterchangeFrame
  NearSquareRoot.InterchangeSpectralFibre

variable {I F : Type}
  {b : ℕ}
  [NeZero b]
  (a m : ℕ)

noncomputable abbrev positions := a + m + a

end InterchangeAddress.Request

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoom
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-register selection in a P192 finite series

The selected rank changes the control sequence. Each step consumes and discards
one preceding tree, and the final step copies the selected tree across the
remaining suffix. The three registers and the linear clock are independent
of the rank, number of fields, and field shapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

/-- At rank zero, park the selected head on register one while freeing the tail.
For positive ranks, drop one head and continue directly on the tail. -/
noncomputable def cellCommand : ℕ → Cmd
  | 0 => splitRoot 0 (fun _ => .pass)
      ((move 0 1 2).join ((discard 0).join (move 1 0 2)))
  | n + 1 => splitRoot 0 (fun _ => .pass) ((discard 0).join (cellCommand n))

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomColumn
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed-register column of a serialized matrix of P192 trees -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

noncomputable def rowBody (op : Cmd) : Cmd :=
  splitRoot 0 (give 0) (op.join ((move 0 1 2).join
    ((Prog.again 0).join ((move 1 0 2).join (pack 0)))))

/-- Map the field projection over a variable-length series of records. -/
noncomputable def columnCommand (n : ℕ) : Cmd := .tie (rowBody (cellCommand n))

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomSeries
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed-register builder for varying finite P192 series

Register one holds a single reusable copy of the source. The program visits
the selected fields in reverse order and accumulates their forest on register
zero. Scratch storage is reused after each field; only the final result,
source and largest single-field allowance enter its space bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

variable {K : Type}

noncomputable def build (op : K → Cmd) : List K → Cmd
  | [] => .pass
  | a :: l => ((clone 1 0 2).join ((op a).join (pack 0))).join (build op l)

/-- A finite product of field computations, compiled from the enumeration. -/
noncomputable def seriesCommand (op : K → Cmd) (l : List K) : Cmd :=
  (move 0 1 2).join ((give 0 false).join ((build op l.reverse).join (discard 1)))

/-- The field clock includes a fresh copy of the source and loop control. -/
noncomputable def seriesClock (V : ℕ) (t : K → ℕ) (l : List K) : ℕ :=
  costSum (fun a => 45 * V + t a + 7) l + 60 * V + 10

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRoute
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the numbered source rows of an interchange route -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  LoomRegisters

variable {M : Type}

/-- Work on a bank beneath its common shape header. -/
noncomputable def underHeader (op : Cmd) : Cmd :=
  splitRoot 0 (fun _ => .pass)
    ((move 0 1 2).join (op.join ((move 1 0 2).join (pack 0))))

noncomputable def routePart (moveRow : M → Cmd) : Option (ℕ × M) → Cmd
  | none => cellCommand 0
  | some (n, m) => (underHeader (cellCommand n)).join (moveRow m)

/-- One compiled field of the output is emitted for each literal source and move.
The persistent copy of the bank is shared by all field selections. -/
noncomputable def routeCommand (moveRow : M → Cmd) (steps : List (ℕ × M)) : Cmd :=
  seriesCommand (routePart moveRow) (none :: steps.map some)

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (build)

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMSequence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A generated affine and recursive instruction sequence on one row

The shape header stays on register one. Each instruction receives a fresh
copy beside the current payload and must return the next payload on register
zero. The payload crosses no register during dispatch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMSequence

open IntegerMultiplication IntegerMultiplication.Code LoomRegisters NearSquareRoot.InterchangeBatch

noncomputable def start : Cmd := splitRoot 0 (fun _ => .pass) (move 0 1 2)
noncomputable def frame : Cmd := (clone 1 0 2).join (pack 0)

/-- A literal instruction list uses right-associated joins, so its previous
instructions do not occupy the return stack during a later subcall. -/
noncomputable def body {M : Type} (cmd : M → Cmd) : List M → Cmd
  | [] => discard 1
  | m::ms => frame.join ((cmd m).join (body cmd ms))

noncomputable def command {M : Type} (cmd : M → Cmd) (ms : List M) := start.join (body cmd ms)

/-- The proof index of each instruction remembers its input row. -/
noncomputable def trace {M A : Type} (act : M → A → A) (s : A) : List M → List (M × A)
  | [] => []
  | m::ms => (m,s) :: trace act (act m s) ms

@[simp] theorem trace_code {M A : Type} (act : M → A → A) (s : A) (ms : List M) :
    (trace act s ms).map Prod.fst = ms := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih => simp [trace,ih]

end InterchangeROMSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressStep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Open recursive semantics of every generated address opcode -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic
  InterchangeAddress InterchangeROMSequence

structure Factors where
  coefficient : ℕ
  scale : ℕ
  degree : ℕ

structure Clocks where
  width : Factors
  gather : Factors
  pivotSize : ℕ
  pivotDegree : ℕ

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressStepClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common, frozen local price for mixed address programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace OpcodeProgram

open IntegerMultiplication.Code

noncomputable def Clocks.maxCoefficient (c : Clocks) := max c.width.coefficient c.gather.coefficient
noncomputable def Clocks.maxScale (c : Clocks) := max c.width.scale c.gather.scale
noncomputable def Clocks.maxDegree (c : Clocks) := max (max c.width.degree c.gather.degree) c.pivotDegree

end OpcodeProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankCarve
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed three-ruler carve and its header-free flattening machine

Both scans treat each record as an arbitrary tree. The input and output
represent the same sequence of records with different list boundaries.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBankCarve

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeSpace

theorem rectangle (a b w : ℕ) (ha : 1≤a) (hb : 1≤b) (hv : a*b≤w) :
    ((a:ℝ)+1)*((b:ℝ)+1) ≤ 4*(w:ℝ) := by
  exact_mod_cast (show (a+1)*(b+1) ≤ 4*w from calc
    _ ≤ (2*a)*(2*b) := Nat.mul_le_mul (by omega) (by omega)
    _ = 4*(a*b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hv)

end InterchangeROMBankCarve

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomZip
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resource bounds for the P192 two-forest zipper

This is the command that P192 uses to pair records in tape order. The heads
of the two streams, a reusable transit register and a register holding
completed pairs suffice for every input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Code.Task

open _root_.OAI.Computability.IntegerMultiplication.Code.Task (zipBody)

/-- The concrete P192 zipper with the first forest transferred to register one. -/
noncomputable def zipCommand : Cmd :=
  splitRoot 0 (fun _ => .pass) ((move 0 1 2).join (.tie zipBody))

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomBlend
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse narrow transpose with four P192 data registers

The input is a forest of columns and a same-height column of empty rows.
The interpreter parks the first column, recursively transposes the remaining
columns, and zips the first column onto the resulting rows. The parked
columns are disjoint parts of the initial input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

noncomputable def blendBody : Cmd := splitRoot 0 (fun _ => .pass)
  (splitRoot 0 (fun _ => .pass)
    ((move 0 1 2).join ((pack 0).join ((Prog.again 0).join
      ((move 1 0 2).join ((pack 0).join zipCommand))))))

/-- Both dimensions are interpreted from their serialized forests. -/
noncomputable def blendCommand : Cmd := .tie blendBody

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomAligned
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiled table calls on aligned column banks

A scaffold provides one empty leaf for each record. A nonempty input bank
supplies the same scaffold by erasing one of its columns. A record operation
then acts on the ordered tuple of input fields and produces its output tuple.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

/-- The full operation clock when the scaffold is supplied. Its middle term sums
the actual leaf budgets across the stream. -/
noncomputable def alignClock (fields outFields vin vout leafWork : ℕ) : ℕ :=
  401 * (fields + 1) * (vin + 1) + leafWork + 100 * vout + 10 +
    250 * (outFields + 1) * (vout + 1) + 4


/-- The working space of the aligned operation comprises one active record call
and constant multiples of its input and output matrices. -/
noncomputable def alignSpace (leafSpace fields vin vout : ℕ) : ℕ :=
  leafSpace + 320 * vin + 320 * vout + 2 * fields + 20

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBankCompose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Composing bounded bank transformations on actual tree buffers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMBankCarve

noncomputable def chainCoeff (t u B : ℕ) := (t+u+2)*(B+1)

end InterchangeROMBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLeafMasksShape
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the unary loop bounds of a leaf interchange from its shape -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMLeafMasksShape

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic NearSquareRoot.InterchangeAddress
  NearSquareRoot.InterchangeSpace

theorem counts (p d g b : ℕ) (hp : 0 < p) (hd : 0 < d)
    (hg : 0 < g) (hb : 0 < b) :
    let N := p*(d*(g*(d*b)))
    p ≤ N ∧ d ≤ N ∧ g ≤ N ∧ b ≤ N ∧ g*(d*b) ≤ N := by
  let tail := g*(d*b)
  have hi : 0 < tail := Nat.mul_pos hg (Nat.mul_pos hd hb)
  have h1 := Nat.le_mul_of_pos_left (d*tail) hp
  have h2 := Nat.le_mul_of_pos_left tail hd
  have h3 := Nat.le_mul_of_pos_left (d*b) hg
  have h4 := Nat.le_mul_of_pos_left b hd
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.mul_pos hd hi), (Nat.le_mul_of_pos_right d hi).trans h1,
    (Nat.le_mul_of_pos_right g (Nat.mul_pos hd hb)).trans (h2.trans h1),
    h4.trans (h3.trans (h2.trans h1)),h2.trans h1⟩

end InterchangeROMLeafMasksShape

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrontCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local time for the shared interchange front end -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFront

open IntegerMultiplication IntegerMultiplication.Code

/-- A template bounds the size of either endpoint field. The runtime
descriptor can change at every recursive call. -/
structure Scale (I : Type) where
  endpoint : I → ℕ
  header : I → ℕ
  payload : I → ℕ

namespace Scale
variable {I : Type} (s : Scale I)

/-- A polynomial in the endpoint cardinality may multiply the data scan.
Polynomial descriptor work is additive. -/
noncomputable def Cost (t : I → ℕ) : Prop :=
  ∃ a h : I → ℕ, Dom s.endpoint a ∧ Dom s.header h ∧ ∀ i, t i ≤ a i*(s.payload i+1)+h i

end Scale
end InterchangeROMFront

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMFrontBranch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A physical Boolean branch shared by all recursive front-end instances -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMFront

open IntegerMultiplication IntegerMultiplication.Code

namespace Scale
variable {I J : Type} (s : Scale I)

noncomputable def on (map : J → I) : Scale J := ⟨s.endpoint ∘ map,s.header ∘ map,s.payload ∘ map⟩
noncomputable def work (d : ℕ) (i : I) := (s.endpoint i+1)^d*(s.payload i+1)+(s.header i+1)^d

end Scale
end InterchangeROMFront

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective generation of a finite ROM word

A computable family of finite words has one index-to-word program in the
list instruction language compiled by Mathlib's Turing-machine construction.
The emitted list contains the symbols of the word in order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

open Turing.ToPartrec

noncomputable def listStep (element : Code) : Code :=
  let second : Code := .comp .head .tail
  let firstTwo : Code := .cons .head second
  let suffix : Code := .comp .tail .tail
  let prepend : Code := .cons (.comp element firstTwo) suffix
  let next : Code := .cons .head (.cons second prepend)
  .case (.comp .zero' .tail) (.cons (.comp .succ .zero) next)

noncomputable def countStep : Code :=
  let continueCount : Code := .cons (.comp .succ .zero) (.cons .succ (.comp .tail .tail))
  let finishCount : Code := .comp (.cons .zero .head) .tail
  .comp (.case continueCount finishCount) (.cons .tail .id)

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorExecution
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Actual four-tape generation from a recursive template search

For fixed code and fixed input index, a halting recursive computation has a
finite generation time and visits a finite number of physical cells. Both
bounds can be charged to the attempted simulation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator
open IntegerMultiplication Turing Turing.ToPartrec Turing.PartrecToTM2

noncomputable instance instFintypeK'_solutions : Fintype K' :=
  ⟨{.main,.rev,.aux,.stack},by intro k; cases k <;> simp⟩

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit structured commands generated from the verified template encoding

A serial node places the right subprogram first. A parallel node cuts its
input after the left subprogram's input width, parks each bank in turn, and
restores output order. Invalid serial widths use the same empty program as
the typed decoder.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code PhysicalWalsh

structure BankCode where
  split : ℕ → Cmd
  swap : Cmd
  finish : Cmd

/-- A subprogram acts on the left field of a packet and leaves its sibling parked. -/
noncomputable def left (p : Cmd) := splitRoot 0 (fun _ => .pass) (p.join (pack 0))

noncomputable def BankCode.parallel (b : BankCode) (i : ℕ) (p q : Cmd) : Cmd :=
  (((b.split i).join (left p)).join b.swap).join ((left q).join b.finish)


end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effectively generated bank operations

The parallel cut is one fixed scan receiving a unary cut position. The
compiler emits a literal for the cut and places it before the runtime bank.
Thus a single finite set of commands suffices for every template width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompile

open IntegerMultiplication Code PhysicalWalsh

variable {S T D : Type} [Codec S] [Codec T] [Codec D]

noncomputable def dynamicCut {H R : Type} (x : Tally × (H × List R)) :=
  PhysicalWalshBank.split x.1.length x.2

end PhysicalWalshCompile

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpacePotential
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A local space allowance for recursive interchange

One unit of width descent pays for the parked descriptor, including on
full-volume calls. Parking an additional array is allowed on a descent
whose physical child volume shrinks by one third.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable def interchangeSpacePotential (A B width volume : ℕ) :=
  3 * A * volume + B * (width + 1) * (Nat.log 2 volume + 1)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal truth tables for an interchange bank instruction

The bank order, alphabet and table operation are inputs to the compiler. An
entry is a pair of raw P192 forests in the specified input and output orders.
The code reads the same literal table that is generated by enumerating all
input tuples. This includes nullary tables and empty output banks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

/-- Lists spelling every word of the given length, in lexicographic order. -/
noncomputable def words {A : Type*} (alphabet : List A) : ℕ → List (List A)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun a => (words alphabet n).map (a :: ·)

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating linear bank tables over a variable finite residue ring

The generator takes a modulus, an input arity and a matrix of natural numbers.
The resulting list of pairs is primitive recursive in all three arguments.
Physical letters are P192 tally trees; their entire truth table is generated from
the numerical matrix. Rectangular matrices and arity zero are included.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code

variable {X : Type*} [Primcodable X]

/-- Sum of the first `n` coefficient products, padding short rows with zero. -/
noncomputable def dot (c w : List ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => dot c w n + c.getD n 0 * w.getD n 0

/-- Both sides of a table row are ordinary lists of numeral residues. -/
noncomputable def matrixRows (p n : ℕ) (matrix : List (List ℕ)) : List (List ℕ × List ℕ) :=
  (words (List.range p) n).map fun w => (w,matrix.map fun c => dot c w n % p)

/-- Natural entries of a row vector in increasing coordinate order. -/
noncomputable def residues {p n : ℕ} (v : Fin n → ZMod p) : List ℕ := List.ofFn fun i => (v i).val

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Size of the header for the center field interchange -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic InterchangeAddress InterchangeFrame

/-- A uniform bound on the center header per occupied row. -/
noncomputable def header_coefficient (_b _n : ℕ) : ℕ := 18

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStars
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal full-row reserve program

Both reserve strips use one generated pivot-header forest. At recursive
entry the parent keeps only the remaining headers and one pending return.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStars

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic InterchangeAddress InterchangeBatch InterchangeSpace

noncomputable abbrev S (a m : ℕ) := OuterReserves.Slots a m

noncomputable def ranks (a m : ℕ) : List (ℕ × ℕ) :=
  (List.range a).map (fun t => (t,t)) ++ (List.range a).map (fun t => (a+m+t,a+m+t))

end InterchangeROMStars

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStarsStage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Priced reserve stage for the recursive native request controller -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStars

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeAddress InterchangeBatch

noncomputable abbrev coefficient (C degree b a m cell : ℕ) := cell + C*(a+m+b+(a+m+a)+1)^degree + 3
noncomputable abbrev reserve (b a : ℕ) := (2*a)*(2*b+9)+1

end InterchangeROMStars

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local work of the native outer interchange stage

The bank, the main cubic swap, the inverse bank and the reserve calls may use
different polynomial degrees. Choosing their maximum does not multiply the
coefficient of any recursive call. The enclosing header moves and the three
command joins are charged as local work.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.InterchangeAddress

/-- Common degree for the bank, cubic, inverse bank and stars, in order. -/
noncomputable def stageDegree (kb kc ku ks : ℕ) := max (max kb kc) (max ku ks)

/-- Local coefficients add. The parked header costs 100 steps per tree node
including one unit of overhead, and each of three joins costs two steps. -/
noncomputable def stageRate (bank core unbank stars header : ℕ) :=
  bank + core + unbank + stars + 100*(header+1) + 6

/-- Coefficient for the native body at an epoch. The reserve-stage coefficient
uses the size of a physical record of digits modulo `p+1`. -/
noncomputable def bodyRate (A k b a m p B C U : ℕ) := stageRate B C U
  (InterchangeROMStars.coefficient A k b a m (2*(p+1)+3)) (header_coefficient b (a+m+a))

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalPark
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parking ground repair rows on the P192 deck

One fixed command peels a row off the bank under its common header. A
compiled sequence saves a prefix on register one, runs the active operation
on the suffix and reinstates the prefix in its original order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM.Parking

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  LoomRegisters

noncomputable def below (c : Cmd) : Cmd := splitRoot 0 (fun _ => .pass)
  ((move 0 2 3).join (c.join ((move 2 0 3).join (pack 0))))

noncomputable def save : Cmd := below (splitRoot 0 (fun _ => .pass) (move 0 1 3))
noncomputable def restore : Cmd := below ((move 1 0 3).join (pack 0))

noncomputable def parkPrefix : ℕ → Cmd → Cmd
  | 0, c => c
  | n+1, c => save.join ((parkPrefix n c).join restore)

end InterchangeROM.Parking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A literal interchange stage program on packed physical rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROM
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

variable {T M : Type}

/-- A table descriptor or a list of movement instructions indexed by output row. -/
noncomputable abbrev Instruction (T M : Type) := T ⊕ List (ℕ × M)

noncomputable def instruction (table : T → Cmd) (moveRow : M → Cmd) : Instruction T M → Cmd
  | .inl t => underHeader (table t)
  | .inr legs => routeCommand moveRow legs

/-- A template is compiled directly into P192 control. -/
noncomputable def program (table : T → Cmd) (moveRow : M → Cmd) (ops : List (Instruction T M)) : Cmd :=
  ops.foldr (fun op rest => (instruction table moveRow op).join rest) .pass

end InterchangeROM

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairStage
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouped rectangle routing for a serialized repair table -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair

open Matrix

variable {R V U L B H Addr C : Type} [Field R] [Fintype V]
  [DecidableEq L] [Fintype L] [Fintype B] [Fintype H] {m : ℕ}
variable (I J : H → L)

/-- The pointwise row operator emitted for a ground-field matrix. -/
noncomputable def mixerMap (A : Matrix V V R) : (V → R) →+ (V → R) where
  toFun := A.mulVec
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _

end InterchangeROMRepair

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalScript
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The shared finite bank script for selected ground-field repair

An instruction parks its first `k` rows and applies a leaf to the remaining bank.
A parked predictor or check row is read again at its original address. Only the
active suffix participates in a rectangle move or a spectral sweep.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical

open Matrix

inductive Leaf
  | duplicate | stage | extract | forward | correct | backward | restore | copyCube | finish
  deriving DecidableEq, Repr

noncomputable abbrev Step := ℕ × Leaf

/-- The nonzero prefix counts refer to saved data rows. Label is the outer
index and the ground coefficient lane is the inner index within each bank. -/
noncomputable def steps (n d : ℕ) : List Step :=
  [(0,.duplicate)] ++ List.replicate d (n,.stage) ++
  [(0,.extract),(n,.forward),(n,.correct),(n,.backward),(0,.restore)] ++
  List.replicate d (2*n,.stage) ++ [(0,.copyCube)] ++
  List.replicate (2*d) (3*n,.stage) ++ [(0,.finish)]

noncomputable def applyStep {E : Type} (leaf : Leaf → List E → List E) (bank : List E) (s : Step) : List E :=
  bank.take s.1 ++ leaf s.2 (bank.drop s.1)

noncomputable def runSteps {E : Type} (leaf : Leaf → List E → List E) (s : List Step) (bank : List E) : List E :=
  s.foldl (applyStep leaf) bank

variable {E R V U L X : Type}
  [Field R]
  [Fintype V]
  [Fintype U]
  {m : ℕ}
  {leaf : Leaf → List E → List E}
  {half : R}
  {tag : X → Fin m → Bool}
  {fw bw : (X → R) → X → R}

/-- Local tables have zero recursive charge. Each conversion traverses the
two check banks, with one selected-field call per lane and field. -/
noncomputable def price (stage checks m : ℕ) (s : Step) : ℕ :=
  match s.2 with
  | .stage => stage
  | .forward | .backward => 2 * checks * m
  | _ => 0

end InterchangeROMRepair.Physical

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalBounded
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded execution of the ground repair script on P192 packets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM InterchangeROM.Parking

/-- Literal P192 compilation, retaining the prefix specified by each step. -/
noncomputable def command (leaf : Leaf → Cmd) (ss : List Step) : Cmd :=
  ss.foldr (fun s c => (parkPrefix s.1 (leaf s.2)).join c) .pass

structure Allowance where
  time : ℕ
  cap : ℕ
  depth : ℕ

/-- Which inputs are covered by the individual compiled leaf implementations. -/
noncomputable def Ready {E : Type} (leaf : Leaf → List E → List E) (dom : Leaf → List E → Prop) :
    List Step → List E → Prop
  | [], _ => True
  | s::ss, xs => s.1 ≤ xs.length ∧ dom s.2 (xs.drop s.1) ∧ Ready leaf dom ss (applyStep leaf xs s)

/-- The leaf compiler needs to handle only the concrete arities and data
representations on which the Hermite schedule calls it. -/
structure LeafDomains {E W S : Type} (dom : Leaf → List E → Prop) (wide : W → List E)
    (short : S → List E) : Prop where
  duplicate x : dom .duplicate (wide x)
  stage x : dom .stage (wide x)
  extract x y : dom .extract (wide x ++ wide y)
  forward a b : dom .forward (short a ++ short b)
  correct a b : dom .correct (short a ++ short b)
  backward a b : dom .backward (short a ++ short b)
  restore x a b : dom .restore (wide x ++ (short a ++ short b))
  copyCube x y z : dom .copyCube ((wide x ++ wide y) ++ wide z)
  finish x y z w : dom .finish (((wide x ++ wide y) ++ wide z) ++ wide w)

structure Segment {E : Type} (leaf : Leaf → List E → List E) (dom : Leaf → List E → Prop)
    (ss : List Step) (x y : List E) : Prop where
  ready : Ready leaf dom ss x
  out : runSteps leaf ss x = y

end InterchangeROMRepair.Physical

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalTables
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primitive recursive block matrices for the ordinary leaves of the repair script -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable

open Matrix

variable {P : Type*} [Primcodable P]

noncomputable def cat {R : Type} {a b : ℕ} (x : Fin a → R) (y : Fin b → R) : Fin (a+b) → R := Fin.addCases x y

noncomputable def flat {R : Type} {l n : ℕ} (x : Fin l → Fin n → R) (j : Fin (l*n)) : R :=
  x j.divNat j.modNat

end InterchangeROMRepair.Physical.LocalTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric source matrices for the five ordinary repair leaves

One label bank has `n = labels * w` wide lanes and `c = labels * s` check
lanes. The block boundaries below match the parent script's saved banks. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable

open Matrix

inductive Kind
  | duplicate | extract | restore | copyCube | finish
  deriving DecidableEq, Repr

noncomputable def input (k : Kind) (n c : ℕ) : ℕ :=
  match k with
  | .duplicate => n
  | .extract => n+n
  | .restore => n+(c+c)
  | .copyCube => (n+n)+n
  | .finish => ((n+n)+n)+n

noncomputable def output (k : Kind) (n c : ℕ) : ℕ :=
  match k with
  | .duplicate => n+n
  | .extract => n+(c+c)
  | .restore => (n+n)+n
  | .copyCube => ((n+n)+n)+n
  | .finish => n

end InterchangeROMRepair.Physical.LocalTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableSpelling
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective spellings of literal bank tables

Control generation uses the P192 four-letter alphabet. These formulas give the
actual spelling of each generated tree, including the terminator of every nested
forest. The emitted ROM can therefore consume numerical lists directly.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code

noncomputable abbrev SpellingTable := List (List ℕ × List ℕ)

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomAlignedCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform linear costs of aligned record calls -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

noncomputable def volumeFactor (f o C : ℕ) := f * (C + 3) + o * (C + 2) + C + 12

/-- Layout-dependent coefficient for an aligned call on a bank of bounded fields. -/
noncomputable def alignedFactor (f o C : ℕ) : ℕ :=
  (3000 + 401 * (f + 1) + 250 * (o + 1) + 2 * o) * (volumeFactor f o C + 1)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomPayload
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Literal P192 table programs for aligned records and their contiguous payloads

Both applications read the same serialized column bank as the interchange.
The inner application assembles the tuple at a payload address. The outer
one groups and restores corresponding record streams. The emitted program
and its integer resource factors are determined by its finite table, field
orders and the selected scaffold column.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

noncomputable def packedFactor (f o C : ℕ) : ℕ :=
  alignedFactor f o (alignedFactor f o C + C + 2)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An effective two-register lookup over finite tree spelling tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTable
open IntegerMultiplication Code

noncomputable abbrev Word := List ℕ
noncomputable abbrev Table := List (Word × Word)

end RegisterTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoomCostSyntax
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective resource coefficients for the packed literal-table instructions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code InterchangeROMTable

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (volumeFactor)

/-- A bound for all comparisons and writes while looking up one tuple. -/
noncomputable def wordClock (bytes : SpellingTable) : ℕ :=
  bytes.foldr (fun uv c => 50 * (uv.1.length + uv.2.length + 1) + c) 1

noncomputable def romPayloadFactor (n m : ℕ) (bytes : SpellingTable) : ℕ :=
  packedFactor n m (2 * wordClock bytes)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocalLift
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed execution of the five local Hermite matrices

Each input lane carries a full address stream. Every address may have a
different number of payload positions. The numeric matrix is applied to the
residue vector at every such position in one P192 program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable.Lift

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROM InterchangeROMTable LoomRegisters

noncomputable abbrev Vector {A : Type} (P : A → Type) (p n : ℕ) := (a : A) → P a → Fin n → ZMod (p+1)

noncomputable abbrev inputs (k : Kind) (l w s : ℕ) := input k (l*w) (l*s)
noncomputable abbrev outputs (k : Kind) (l w s : ℕ) := output k (l*w) (l*s)

variable {A : Type}
  {P : A → Type}

noncomputable def catVec {p n q : ℕ} (x : Vector P p n) (y : Vector P p q) : Vector P p (n+q) :=
  fun a j => cat (x a j) (y a j)

end InterchangeROMRepair.Physical.LocalTable.Lift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalLocalBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary bank semantics for the local commands

Each output slot has its physical label followed by its component lane. Both
orders are the ones used by the ground matrix and the cubic script.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.LocalTable.Lift

open IntegerMultiplication.Code IntegerMultiplication.Strip
variable {A X : Type}
  {P : A → Type}
  (key : (a : A) → P a → X)
  {p l w s m half n : ℕ}

variable [Fact (p+1).Prime]

/-- Dispatch to a local arithmetic matrix or to one of the four operations
which move rows or read the address mask. -/
noncomputable def choose {Y : Type} (localOp : Kind → Y) (routed : Leaf → Y) : Leaf → Y
  | .duplicate => localOp .duplicate
  | .extract => localOp .extract
  | .restore => localOp .restore
  | .copyCube => localOp .copyCube
  | .finish => localOp .finish
  | .stage => routed .stage
  | .forward => routed .forward
  | .backward => routed .backward
  | .correct => routed .correct

/-- Assemble the ordinary leaf executions with the commands supplied for
the four routed operations. The predicate specifies precisely those four. -/
noncomputable def Routed : Leaf → Prop
  | .stage | .forward | .correct | .backward => True
  | _ => False

end InterchangeROMRepair.Physical.LocalTable.Lift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalEffective
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An effective P192 command file for the full repair schedule -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical

open IntegerMultiplication IntegerMultiplication.Code

noncomputable def leafIndex : Leaf ≃ Fin 9 where
  toFun
    | .duplicate => 0 | .stage => 1 | .extract => 2 | .forward => 3 | .correct => 4
    | .backward => 5 | .restore => 6 | .copyCube => 7 | .finish => 8
  invFun i := match i.val with
    | 0 => .duplicate | 1 => .stage | 2 => .extract | 3 => .forward | 4 => .correct
    | 5 => .backward | 6 => .restore | 7 => .copyCube | _ => .finish
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

noncomputable instance instPrimcodableLeaf : Primcodable Leaf := Primcodable.ofEquiv (Fin 9) leafIndex

end InterchangeROMRepair.Physical

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBank
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the action of a spectral pass on every check lane

The numeric source positions are traversed once in the bank's physical order.
The row operation reads the shared header, and the compiler restores the
header and every lane position even when the bank is empty.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  LoomRegisters InterchangeROM
open InterchangeROMRepair.Physical (Allowance)

noncomputable def selection (n : ℕ) : List (ℕ × Unit) := (List.range n).map fun j => (j,())

noncomputable def bank (n : ℕ) (oneRow : Cmd) : Cmd := routeCommand (fun _ : Unit => oneRow) (selection n)

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankFields
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Concatenating the field passes of a packed transform -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  LoomRegisters InterchangeROM
open InterchangeROMRepair.Physical (Allowance)

noncomputable def fields {J : Type} (n : ℕ) (child : J → Cmd) (js : List J) : Cmd :=
  js.foldr (fun j c => (bank n (child j)).join c) .pass

variable {J A : Type} {D : A → Type}

noncomputable def eval (op : J → (a : A) → D a → D a) (js : List J) (x : (a : A) → D a) : (a : A) → D a :=
  js.foldl (fun y j a => op j a (y a)) x

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed-register datapath for one selected-field spectral pass

The single recursive field mover receives one copy of the data row. A second
copy supplies the ordinary coefficients, and a third supplies payload lengths
for broadcasting the separately generated comparison marks. Each component
runs on the same shape header and leaves the background deck intact.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Sweep

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  LoomRegisters InterchangeROM
open InterchangeROMRepair.Physical (Allowance)

noncomputable def joinCost (a b : Allowance) : Allowance :=
  ⟨a.time+b.time+2,max a.cap b.cap,max (a.depth+1) b.depth⟩

noncomputable def tail : Cmd := splitRoot 0 (fun _ => .pass) (discard 0)

noncomputable def two {A : Type} (a b : A) (i : Bool) := if i then b else a
noncomputable def three {A : Type} (a b c : A) : Option Bool → A := Option.elim' c (two a b)

noncomputable def collect2 (a b : Cmd) := seriesCommand (two a b) [false,true]
noncomputable def collect3 (a b c : Cmd) := seriesCommand (three a b c) [some false,some true,none]

/-- The pointwise update consumes ordinary and swapped data on the last two
input lanes. The only occurrence of the recursive pivot is in the third lane. -/
noncomputable def one (mask broadcast pivot lookup : Cmd) : Cmd :=
  let tags := (collect2 ((cellCommand 0).join mask) tail).join broadcast
  (collect3 tags tail pivot).join (lookup.join (cellCommand 0))

open _root_.OAI.Computability.NearSquareRoot.LoomRegisters (build)

end InterchangeROMRepair.Sweep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From three-way comparison marks to the repair ROM mask

A field order can be any permutation of the main comparisons. The committed
bit number for each physical position is an explicit entry in the instruction.
Only a greater-than comparison sets its bit in the little-endian sign mask.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMRepair

noncomputable def comparisonCode : Ordering → Fin 3
  | .lt => 0
  | .eq => 1
  | .gt => 2

noncomputable def maskValue (positions : List ℕ) (word : List (Fin 3)) : ℕ :=
  ∑ k ∈ Finset.range positions.length,
    (if word.getD k 0 = 2 then 1 else 0) * 2^(positions.getD k 0)

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableTagged
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A sign-indexed matrix lookup in one effective two-register command

A tagged bank word is a pair of its sign code and its complete input stripe.
The command contains a table for each possible sign pattern. It accepts each
physical word in the corresponding correction row, independent of all other
payload positions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMRepair

variable {X A : Type} [Primcodable X] [Primcodable A]

noncomputable def correctSlot (m mask : ℕ) (out inp : Bool) : ℕ := 3+m+4*mask+2*out.toNat+inp.toNat

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three-way finite table for a spectral sweep

The head of a table key is the address comparison. The remaining two
entries are the ordinary residue and its value at the interchanged address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepTable

open IntegerMultiplication IntegerMultiplication.Code InterchangeROMTable

/-- The un-reduced natural numerator for the selected output. -/
noncomputable def numerator (p half : ℕ) (inverse : Bool) (c : Fin 3) (x y : ℕ) : ℕ :=
  if c = 1 then x else
    (if inverse then half else 1) * ((if c = 2 then p+1 - x%(p+1) else x) + y)

end InterchangeROMRepair.SweepTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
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
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic InterchangeAddress
open InterchangeROMRepair.Physical (Allowance)

noncomputable def uniformCost (k : ℕ) : Allowance := ⟨k,k,k⟩

end InterchangeROMRepair.Sweep

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankNative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed forward and reverse sweeps on both auxiliary check banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic InterchangeROM InterchangeSpectralFibre

open Physical (Allowance )

noncomputable def slots (a m : ℕ) (inv : Bool) : List ℕ :=
  let js := (List.range m).map (a + ·)
  if inv then js.reverse else js

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterHeaderGrowth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Additive growth of the grouped center header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic
  InterchangeAddress InterchangeFrame

/-- Each extra radix entry is a unary list of at most `b` cells in the
descriptor, costing `2*(b+1)` encoded nodes including the list constructor.
The grouping contributes at most `2*n` entries. -/
noncomputable def overhead (b n : ℕ) : ℕ := 4 * (b + 1) * n

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageRoles
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numbered register banks of a shared rectangle stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage

namespace Frame

/-- An oriented chart slot. An empty slot denotes the identity move. -/
noncomputable abbrev Move := Option (Bool × ℕ)

end Frame
end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Natural-number matrices for the five grouped interchange gates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable

noncomputable abbrev Role := ℕ × ℕ × ℕ × ℕ
noncomputable abbrev Ground := Role × ℕ
noncomputable abbrev Term := Ground × ℕ

noncomputable def plain (v : ℕ) : Role := (0,0,v,0)
noncomputable def reserve (v b : ℕ) : Role := (1,0,v,b)
noncomputable def active (j v b : ℕ) : Role := (2,j,v,b)
noncomputable def rect (j b : ℕ) : Role := (3,j,0,b)
noncomputable def rankTerm (j i k : ℕ) : Role := (4,j,i,k)
noncomputable def mixed (j i : ℕ) : Role := (5,j,i,0)
noncomputable def label (j v : ℕ) : Role := (6,j,v,0)

/-- Numerical fields of the rectangle and row-mixer certificate. The mask
arguments are the rectangle followed by the label. -/
structure Data where
  p : ℕ
  labels : ℕ
  rectangles : ℕ
  queries : ℕ
  ranks : ℕ
  lanes : ℕ
  src : ℕ → ℕ → Bool
  dst : ℕ → ℕ → Bool
  row : ℕ → ℕ
  col : ℕ → ℕ
  minor : ℕ → ℕ → ℕ
  base : ℕ → ℕ → ℕ
  query : ℕ → ℕ → ℕ → ℕ

noncomputable def term (u : Role) (k c : ℕ) : Term := ((u,k),c)

/-- Enumerate and concatenate the contributions in a fixed finite axis. -/
noncomputable def across (n : ℕ) (f : ℕ → List Term) : List Term := (List.range n).flatMap f

/-- The first table shares a partial sum across all destinations of one rectangle. -/
noncomputable def partials (g : Data) (o : Role) (d : ℕ) : List Term :=
  if o.1 = 0 then [term o d 1] else
    across g.labels fun v => if g.src o.2.2.2 v then [term (active o.2.1 v o.2.2.2) d 1] else []

/-- Singleton and incident rows use the same column of the selected minor. -/
noncomputable def mix (g : Data) (o : Role) (d : ℕ) : List Term :=
  if o.1 = 5 then across g.ranks fun i =>
    term (rankTerm o.2.1 i 0) d (g.minor o.2.2.1 i) ::
      across g.rectangles fun b => if g.dst b (g.row i) then
        [term (rankTerm o.2.1 i (b+1)) d (g.minor o.2.2.1 i)] else []
  else [term o d 1]

/-- Distribution includes the negative, retained rectangle term. -/
noncomputable def scatter (g : Data) (o : Role) (d : ℕ) : List Term :=
  if o.1 = 0 then [term o d 1] else
  if o.1 = 6 then across g.ranks fun i => if o.2.2.1 = g.col i then
    [term (rankTerm o.2.1 i 0) d 1] else []
  else term (rect o.2.1 o.2.2.2) d (g.p-1) ::
    across g.ranks fun i => if g.src o.2.2.2 (g.col i) then
      [term (rankTerm o.2.1 i (o.2.2.2+1)) d 1] else []

/-- The query operators are independently supplied matrices on the ground lanes. -/
noncomputable def collect (g : Data) (o : Role) (d : ℕ) : List Term :=
  let queries := across g.queries fun j => across g.lanes fun k =>
    [term (if o.1 = 0 then label j o.2.2.1 else active j o.2.2.1 o.2.2.2) k (g.query j d k)]
  if o.1 = 0 then (across g.lanes fun k => [term (plain o.2.2.1) k (g.base d k)]) ++ queries
  else queries

/-- The final gate adds all the destination contributions to the retained row. -/
noncomputable def finish (g : Data) (o : Role) (d : ℕ) : List Term :=
  term o d 1 :: across g.rectangles fun b => if g.dst b o.2.2.1 then
    [term (reserve o.2.2.1 b) d 1] else []

noncomputable def terms (g : Data) (gate : ℕ) (o : Ground) : List Term :=
  match gate with
  | 0 => partials g o.1 o.2
  | 1 => mix g o.1 o.2
  | 2 => scatter g o.1 o.2
  | 3 => collect g o.1 o.2
  | _ => finish g o.1 o.2

noncomputable def coefficient (terms : List Term) (i : Ground) : ℕ :=
  (terms.map fun a => if a.1 = i then a.2 else 0).sum

noncomputable def matrix (g : Data) (gate : ℕ) (inputs outputs : List Ground) : List (List ℕ) :=
  outputs.map fun o => inputs.map (coefficient (terms g gate o))

noncomputable def value {p : ℕ} (x : Ground → ZMod p) (terms : List Term) : ZMod p :=
  (terms.map fun t => (t.2 : ZMod p) * x t.1).sum

end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTableCorrect
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the natural rectangle-gate matrices -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable

variable {p : ℕ}

@[simp] theorem value_nil (x : Ground → ZMod p) : value x [] = 0 := rfl

@[simp] theorem value_cons (x : Ground → ZMod p) (u : Role) (k c : ℕ) (ts : List Term) :
    value x (term u k c :: ts) = (c : ZMod p) * x (u,k) + value x ts := rfl

@[simp] theorem value_append (x : Ground → ZMod p) (a b : List Term) :
    value x (a++b) = value x a + value x b := by simp [value]

@[simp] theorem value_ite (x : Ground → ZMod p) (P : Prop) [Decidable P] (a b : List Term) :
    value x (if P then a else b) = if P then value x a else value x b := by split <;> rfl

@[simp] theorem value_across (x : Ground → ZMod p) (n : ℕ) (f : ℕ → List Term) :
    value x (across n f) = ∑ i : Fin n, value x (f i) := by
  have eq : (List.range n).map (fun i => value x (f i)) = List.ofFn (fun i : Fin n => value x (f i)) := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp
  have flatten (l : List ℕ) : value x (l.flatMap f) = (l.map fun i => value x (f i)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih]
  exact (flatten _).trans ((congrArg List.sum eq).trans List.sum_ofFn)

variable (g : Data)

noncomputable abbrev L := Fin g.labels
noncomputable abbrev B := Fin g.rectangles
noncomputable abbrev H := Fin g.ranks
noncomputable abbrev Q := Fin g.queries
noncomputable abbrev D := Fin g.lanes

variable {g}
  {I J : H g → L g}

noncomputable def rRole (z : Q g × B g) : Role := rect z.1 z.2
noncomputable def mRole (z : Q g × H g) : Role := mixed z.1 z.2
noncomputable def lRole (z : Q g × L g) : Role := label z.1 z.2

noncomputable abbrev native {g : Data} (v : L g) : Role := plain v

end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTableMatrix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical rectangle matrices in the numbered stage banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable
open InterchangeROMStage

noncomputable def read (cols : ℕ) (a : List ℕ) (i j : ℕ) : ℕ := (a[i*cols+j]?).getD 0

noncomputable def expandRoles (roles : List Role) (d : ℕ) : List Ground :=
  roles.flatMap fun role => (List.range d).map fun k => (role,k)

noncomputable def normalize (p : ℕ) (m : List (List ℕ)) : List (List ℕ) := m.map fun row => row.map (· % p)

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROMTable

end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageTableCoverage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source-row coverage of the five rectangle tables

Every emitted coefficient has an input register in the typed bank of its gate.
The lane also lies in the ground field's fixed lane range. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStageTable

/-- All source terms have preimages among the encoded rows and lanes. -/
noncomputable def Covers {A : Type} (src : A → Role) (lanes : ℕ) (ts : List Term) : Prop :=
  ∀ t ∈ ts, ∃ a : A × Fin lanes, (src a.1, a.2.val) = t.1

variable {g : Data}
  {I J : H g → L g}

/-- The five table gates occur at the even input boundaries 2 through 10. -/
noncomputable def inputBoundary (tag : Fin 5) := 2*(tag.val+1)

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROMTable

end InterchangeROMStageTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyTrajectory
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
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
open InterchangeROMStageTable InterchangeROMRepair

variable {X : Type}

/-- Input boundaries of the six movement instructions. -/
noncomputable def routePos : Fin 6 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 5
  | 4 => 7
  | 5 => 9

end InterchangeROMStage.Frame.Realization

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageExecute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical execution of the numbered sparse movement banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage
open IntegerMultiplication IntegerMultiplication.Code InterchangeROM

/-- Sum of unscaled individual step clocks, with one join per instruction. -/
noncomputable def traceClock (time : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 1
  | len+1 => time start + traceClock time (start+1) len + 2

end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageJoin
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Joining the six sparse movements and five matrix scans on one live deck -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage
open IntegerMultiplication IntegerMultiplication.Code InterchangeROM
  InterchangeROMStageTable Frame.Realization

noncomputable def rate (r : Fin 6 → ℕ) (t : Fin 5 → ℕ) : ℕ → ℕ
  | 0 => r 0 | 1 => r 1 | 2 => t 0 | 3 => r 2 | 4 => t 1 | 5 => r 3
  | 6 => t 2 | 7 => r 4 | 8 => t 3 | 9 => r 5 | 10 => t 4 | _ => 0

end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterMass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-width allowance for the grouped cubic bank

The clock of the emitted repair program may enlarge its *local accounting width* by
a fixed power of the grouped header size. Each transmitted child still uses the
parent's physical record width. Both volume formulas below retain the chosen degree.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code InterchangeAddress

/-- Fixed-degree price of the grouped geometry in units of parent local mass. -/
noncomputable def groupedRate (b n e : ℕ) := 2*((overhead b n + 1)^e + 2)

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMOuterRulersBuffers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical sizes of the unbanked and grouped center packets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMOuter

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip

noncomputable def bufferCost (W cell : ℕ) := (W+2)*(cell+3)

end InterchangeROMOuter

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.instPrimcodableLeaf _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shared time and peak bounds of the physical ground repair -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip InterchangeROM

/-- The exact public domains of the nine leaves. -/
inductive Inputs {E W S : Type} (wide : W → List E) (short : S → List E) : Leaf → List E → Prop
  | duplicate x : Inputs wide short .duplicate (wide x)
  | stage x : Inputs wide short .stage (wide x)
  | extract x y : Inputs wide short .extract (wide x ++ wide y)
  | forward x y : Inputs wide short .forward (short x ++ short y)
  | correct x y : Inputs wide short .correct (short x ++ short y)
  | backward x y : Inputs wide short .backward (short x ++ short y)
  | restore x y z : Inputs wide short .restore (wide x ++ (short y ++ short z))
  | copyCube x y z : Inputs wide short .copyCube ((wide x ++ wide y) ++ wide z)
  | finish x y z w : Inputs wide short .finish (((wide x ++ wide y) ++ wide z) ++ wide w)

end InterchangeROMRepair.Physical

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalMaskPrice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable row-linear price for selected-field mask commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Mask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic InterchangeAddress

/-- An explicit multiplier in the varying template parameters. -/
noncomputable def linearPrice (C D A b n : ℕ) : ℕ := C*((4*b+8*n+24)^D*A+2)

end InterchangeROMRepair.Physical.Mask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalOpenSchedule
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.instPrimcodableLeaf _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The actual recursive requests of a sequential, parked repair command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical

open IntegerMultiplication IntegerMultiplication.Code InterchangeROM
  InterchangeSpace

/-- Requests concatenate in tape execution order. Each leaf reads the current
active suffix, after the preceding leaves have transformed it. -/
noncomputable def docket {E Q : Type} (leaf : Leaf → List E → List E) (emit : Leaf → List E → List Q) :
    List Step → List E → List Q
  | [], _ => []
  | s::ss, xs => emit s.2 (xs.drop s.1) ++ docket leaf emit ss (applyStep leaf xs s)

noncomputable def withChildren {Q : Type} (a : Allowance) (q : List Q) (time data depth : Q → ℕ) : Allowance :=
  ⟨a.time+(q.map time).sum,a.cap+childPeak data q,a.depth+childPeak depth q⟩

end InterchangeROMRepair.Physical

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMTableCorrection
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete two-output correction on independent packed labels

The raw instruction reads both correction inputs per packed label and computes
both outputs in one physical lookup. Each coordinate is (input/output bit,
label, check row). The slot field above the row bank is the current sign mask.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMTable

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open InterchangeROMRepair

noncomputable abbrev CheckRole (D : Type) (s : ℕ) := Bool × D × Fin s
noncomputable abbrev CheckIndex := Bool × ℕ × ℕ

noncomputable def checkIndex {s : ℕ} {D : Type} (lane : D → ℕ) (r : CheckRole D s) : CheckIndex :=
  (r.1,lane r.2.1,r.2.2.val)

noncomputable def correctionMatrix {R D : Type} [Zero R] [DecidableEq D] {s : ℕ}
    (M : Bool → Bool → Matrix (Fin s) (Fin s) R) :
    Matrix (CheckRole D s) (CheckRole D s) R :=
  fun u v => if u.2.1 = v.2.1 then M u.1 v.1 u.2.2 v.2.2 else 0

end InterchangeROMTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedIndices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The recorded order of the two sign-correction blocks. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.Physical.Selected

open IntegerMultiplication IntegerMultiplication.Strip InterchangeROMTable

/-- The first block is the value at the false selector. -/
noncomputable def indices (l s : ℕ) : List CheckIndex :=
  let block (b : Bool) := (List.range (l*s)).map fun i => (b,i/s,i%s)
  block false ++ block true

end InterchangeROMRepair.Physical.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSelectedRelease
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
  IntegerMultiplication.Strip.Dims InterchangeROM InterchangeAddress
  InterchangeSpectralFibre

noncomputable def overheadRate (p n q : ℕ) := 256*(4+(7*n+2*q)*(2*p+6))

noncomputable def releaseRate (p n q s L : ℕ) :=
  let o := overheadRate p n q
  3+L+o+(4*s+8)*(L+3*n*o+2)

end InterchangeROMRepair.Physical.Selected

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankLedger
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
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic InterchangeROM InterchangeAddress InterchangeBatch LoomRegisters
open Physical (Allowance )

variable {J A : Type} {D : A → Type}

variable {P G S : Dims.Tape} {p a m l s b f w : ℕ} {E : Type}

noncomputable def noneCost : Allowance := ⟨0,0,0⟩

noncomputable def Split (a z d : Allowance) : Prop :=
  a.time = z.time+d.time ∧ a.cap ≤ z.cap+d.cap ∧ a.depth ≤ z.depth+d.depth

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMRepairPhysicalSweepBankEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform volume bounds for the two check-bank sweeps -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMRepair.SweepBank

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic InterchangeROM InterchangeAddress InterchangeBatch
open Physical (Allowance )

variable {A J : Type} {D : A → Type}

noncomputable def packetRate (n p H : ℕ) := H+n*(2*p+12)+3
noncomputable def clockRate (m n k v : ℕ) := 1+m*((n+2)*(160*v)+n*k+2)
noncomputable def spaceRate (k v : ℕ) := 172*v+k

end InterchangeROMRepair.SweepBank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMStageVerifyPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Price of the actual six sparse movement banks in the generated script -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMStage

open InterchangeROM

variable {T : Type}

/-- A table contributes no recursive calls. Each occurrence of a physical
movement instruction contributes the price of the word in that occurrence. -/
noncomputable def charge (price : Frame.Move → ℕ) : Instruction T Frame.Move → ℕ
  | .inl _ => 0
  | .inr entries => (entries.map fun e => price e.2).sum

noncomputable def scriptCharge (price : Frame.Move → ℕ) (l : List (Instruction T Frame.Move)) :=
  (l.map (charge price)).sum

end InterchangeROMStage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveTranspose
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Repeated fixed commands for gathering and scattering a row bank

The input arity determines how often to prepend a row to the per-address
tuples. The output arity determines how often to split off one row. Both
iterations use a fixed state type, including at arity zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveTranspose

open IntegerMultiplication IntegerMultiplication.Code MixBankLayout

variable {X : Type} [Codec X] (d : X)

noncomputable abbrev Bank (α : Type) := List (List α)

noncomputable def prepend (row : List X) (columns : Bank X) : Bank X :=
  (zipFair d [] (row,columns)).map fun p => p.1 :: p.2

noncomputable def gatherStep (p : Bank X × Bank X) : Bank X × Bank X :=
  (p.1.tail,prepend d (p.1.headD []) p.2)

noncomputable def scatterInit (columns : Bank X) : Bank X × Bank X := (columns,[])

noncomputable def scatterStep (p : Bank X × Bank X) : Bank X × Bank X :=
  (p.1.map List.tail, (p.1.map (fun e => e.headD d)) :: p.2)

noncomputable def scatterDone (p : Bank X × Bank X) : Bank X := p.2.reverse

noncomputable def distribute (n : ℕ) (p : Bank X) : Bank X := scatterDone ((scatterStep d)^[n] (scatterInit p))

open Filter

end KernelEffectiveTranspose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileChildLiteral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective source specialization of the recursive descriptor command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileChild

open IntegerMultiplication Code Strip
open Filter

noncomputable abbrev Control := ℕ × ℕ × ℕ

end PhysicalWalshCompileChild

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapOrdinal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinals of the two wings in a rectangular interchange

The physical stock places its two active words on opposite sides of a fixed
gap. Each other coordinate may itself have an arbitrary mixed-radix layout.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SwapOrdinal

open IntegerMultiplication Strip Strip.Dims Adic Code

/-- Row-major address with equal active dimensions `H` and spectator dimensions
`G` and `B` between and after them. -/
noncomputable def rank (H G B p u g v b : ℕ) : ℕ := (((p*H+u)*G+g)*H+v)*B+b

/-- Source address obtained by interchanging the two active fields. -/
noncomputable def source (H G B n : ℕ) : ℕ :=
  rank H G B (n/B/H/G/H) (n/B%H) (n/B/H%G) (n/B/H/G%H) (n%B)

end PhysicalWalshNode.SwapOrdinal

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeSwap
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interchanging two wide slots of a recursive Walsh node

A rectangular command sees only the three unary field widths. The suffix,
including the reserved low bits of the last moving field, travels with every
record. Both runtime and peak space charge this payload at its actual size.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SlotSwap

open IntegerMultiplication Code Strip Strip.Dims Adic

structure Geometry where
  pre : ℕ
  gap : ℕ
  wing : ℕ

/-- An instance contains its physical bitstring at each rectangular address. -/
structure Packet where
  geometry : Geometry
  width : ℕ
  bits : ℕ → List Bool
  exactWidth : ∀ x, (bits x).length = width

end PhysicalWalshNode.SlotSwap

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapRulers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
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

open IntegerMultiplication Code Strip Carry PhysicalWalsh PhysicalWalshNode

noncomputable abbrev Control := ℕ × ℕ × ℕ × ℕ × ℕ

end PhysicalWalshCompileSwapRulers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeXorBits
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Address bits of an aligned column XOR

The active axis slots occupy consecutive equal-width windows in MSF order.
Their low-to-high offsets are independent of the two spectator ranges. A
column XOR consequently copies an entire masked integer window into another
by bitwise XOR and preserves all other positions, including prefix bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode
namespace XorBits
open IntegerMultiplication

noncomputable def little {h : ℕ} (t : Fin h) (b : Fin 2) : Fin (2*h) :=
  ⟨2*h-1-(2*t.val+b.val), by have := t.isLt; omega⟩

/-- A single source bit conditionally toggles a single destination bit. -/
noncomputable def single (src dst j n : ℕ) := if n.testBit (src+j) then n ^^^ 2^(dst+j) else n

theorem single_bit (src dst j n i : ℕ) :
    (single src dst j n).testBit i = if i=dst+j then
      Bool.xor (n.testBit i) (n.testBit (src+j)) else n.testBit i := by
  cases h : n.testBit (src+j) <;> by_cases he : i=dst+j <;>
    simp [single,h,he,eq_comm]

end XorBits
end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryGate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A four-lane gate on two physical address bits

With arbitrary prefix, gap and suffix spectators, two pairs of rectangular
cuts expose the four possible bit pairs. Each resulting list keeps the common
spectator order. A fixed finite rewiring followed by the inverse cuts performs
one gate with time and peak storage linear in the encoded rectangle.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.ElementaryGate

open IntegerMultiplication Code
open ChildLanes (stream rows)

noncomputable abbrev Bits2 := Fin 2 × Fin 2
noncomputable abbrev Cell (P G : ℕ) (R : Type) := Fin P → Fin 2 → Fin G → Fin 2 → List R

noncomputable def flat {R : Type} (P G : ℕ) (x : Cell P G R) :=
  stream (List.finRange P) fun p h => stream (List.finRange G) (x p h)

noncomputable def move {P G : ℕ} {R : Type} (σ : Bits2 → Bits2) (x : Cell P G R) : Cell P G R :=
  fun p h g l => x p (σ (h,l)).1 g (σ (h,l)).2

noncomputable def pg (P G : ℕ) :=
  (List.finRange P).flatMap fun p => (List.finRange G).map (p,·)

noncomputable def quarters {P G : ℕ} {R : Type} (x : Cell P G R) :=
  List.ofFn fun h : Fin 2 => rows (pg P G) (fun z => x z.1 h z.2)

/-- Time for one gate includes its physical record list and the construction
of the repeated cut rulers. Both rulers have linear total size. -/
noncomputable def budget (P G B n : ℕ) := n + (P+1)*(G+1)*(B+1)

end PhysicalWalsh.ElementaryGate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryOrdinal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical ordinal of a four-lane address-bit gate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.ElementaryGate

open IntegerMultiplication Code

/-- Rank in prefix, high bit, gap, low bit, suffix order. -/
noncomputable def rank (G B p h g l b : ℕ) := (((p*2+h)*G+g)*2+l)*B+b

noncomputable def cells {R : Type} (P G B : ℕ) (x : ℕ → R) : Cell P G R := fun p h g l =>
  List.ofFn fun b : Fin B => x (rank G B p h g l b)

/-- Source ordinal of a physical gate output. -/
noncomputable def natAction (G B : ℕ) (σ : Bits2 → Bits2) (n : ℕ) :=
  let lo : Fin 2 := ⟨n/B%2,Nat.mod_lt _ (by decide)⟩
  let hi : Fin 2 := ⟨n/B/2/G%2,Nat.mod_lt _ (by decide)⟩
  let t := σ (hi,lo)
  rank G B (n/B/2/G/2) t.1 (n/B/2%G) t.2 (n%B)

end PhysicalWalsh.ElementaryGate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshElementaryIndex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The effect of a physical elementary gate on an ordinal

A record's ordinal can be read as a prefix, a higher bit, an intervening
gap, a lower bit, and a suffix. Toggling either bit, conditionally on the
other, gives exactly the corresponding XOR on the binary address above the
possibly non-power-of-two spectator stride. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.ElementaryIndex

open PhysicalWalsh.ElementaryGate (rank natAction Bits2)

/-- The source bit and destination bit are numbered from the low end of the address. -/
noncomputable def toggle (src dst stride n : ℕ) :=
  (if (n/stride).testBit src then (n/stride) ^^^ 2^dst else n/stride)*stride+n%stride

theorem div_keep (d a b : ℕ) (hd : 0 < d) :
    (a*d+b)/d = a + b/d := by rw [Nat.mul_comm a d,Nat.mul_add_div hd]

theorem xor_one (a v : ℕ) (hv : v < 2) : (a*2+v) ^^^ 1 = a*2+(1-v) := by
  have div : ((a*2+v) ^^^ 1)/2 = a := by rw [Nat.xor_div_two]; simp; omega
  have rem := @Nat.xor_mod_two_eq (a*2+v) 1
  omega

theorem toggle_digit (dest stride outer v tail : ℕ) (hs : 0 < stride) (hv : v < 2)
    (ht : tail < 2^dest*stride) :
    let n := (outer*2+v)*(2^dest*stride)+tail
    (n/stride ^^^ 2^dest)*stride+n%stride =
      (outer*2+(1-v))*(2^dest*stride)+tail := by
  intro n
  let m := 2^dest
  have hm : 0 < m := pow_pos (by decide) _
  have small : tail/stride < m := (Nat.div_lt_iff_lt_mul hs).mpr ht
  have quo : n/stride = (outer*2+v)*m + tail/stride := by
    unfold n; rw [← Nat.mul_assoc,div_keep _ _ _ hs]
  have remain : n%stride = tail%stride := by
    unfold n; rw [← Nat.mul_assoc, Nat.mul_add_mod_self_right]
  let y := n/stride ^^^ 2^dest
  have yq : y/m = outer*2+(1-v) := by
    change (n/stride ^^^ 2^dest)/2^dest = _
    rw [Nat.xor_div_two_pow, quo]
    change (((outer*2+v)*m + tail/stride)/m ^^^ m/m) = _
    rw [div_keep m _ _ hm,Nat.div_eq_of_lt small, Nat.add_zero, Nat.div_self hm, xor_one _ _ hv]
  have yr : y%m = tail/stride := by
    change (n/stride ^^^ 2^dest)%2^dest = _
    rw [Nat.xor_mod_two_pow, quo]
    change (((outer*2+v)*m + tail/stride)%m ^^^ m%m) = _
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt small,Nat.mod_self,Nat.xor_zero]
  have eq := Nat.div_add_mod' y m
  rw [yq,yr] at eq
  change y*stride+_ = _
  rw [← eq,remain,Nat.add_mul,Nat.add_assoc,Nat.div_add_mod']
  simp only [m,Nat.mul_assoc]

theorem read_digit (pos stride outer v tail : ℕ) (hs : 0 < stride) (hv : v < 2)
    (ht : tail < 2^pos*stride) :
    (((outer*2+v)*(2^pos*stride)+tail)/stride).testBit pos = decide (v=1) := by
  have small := (Nat.div_lt_iff_lt_mul hs).mpr ht
  rw [Nat.testBit_eq_decide_div_mod_eq,← Nat.mul_assoc,div_keep _ _ _ hs,div_keep _ _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt small, Nat.add_zero,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hv]

theorem dimensions {lo hi : ℕ} (h : lo < hi) : 2^(hi-(lo+1))*2*2^lo = 2^hi := by
  rw [← pow_succ, ← pow_add, show hi-(lo+1)+1+lo = hi by omega]

theorem upper_split {lo hi stride p h g l b : ℕ} (lowHigh : lo < hi) :
    let G := 2^(hi-(lo+1))
    let B := 2^lo*stride
    rank G B p h g l b = (p*2+h)*(2^hi*stride) + ((g*2+l)*B+b) := by
  intro G B
  rw [← dimensions lowHigh]
  unfold rank G B
  ring

theorem upper_small {lo hi stride g l b : ℕ} (lowHigh : lo < hi)
    (hg : g < 2^(hi-(lo+1))) (hl : l < 2) (hb : b < 2^lo*stride) :
    (g*2+l)*(2^lo*stride)+b < 2^hi*stride := by
  have h := calc
    (g*2+l)*(2^lo*stride)+b < (g*2+l+1)*(2^lo*stride) := by rw [Nat.succ_mul]; omega
    _ ≤ (2^(hi-(lo+1))*2)*(2^lo*stride) := Nat.mul_le_mul_right _ (by omega)
    _ = 2^hi*stride := by rw [← Nat.mul_assoc,dimensions lowHigh]
  exact h

/-- A high control bit selects whether the low bit is complemented. -/
theorem low_target {lo hi stride p h g l b : ℕ} (lowHigh : lo < hi) (hs : 0 < stride)
    (hh : h < 2) (hg : g < 2^(hi-(lo+1))) (hl : l < 2) (hb : b < 2^lo*stride) :
    let G := 2^(hi-(lo+1))
    let B := 2^lo*stride
    rank G B p h g (if h=1 then 1-l else l) b = toggle hi lo stride (rank G B p h g l b) := by
  intro G B
  have e := upper_split (p:=p) (h:=h) (g:=g) (l:=l) (b:=b) (stride:=stride) lowHigh
  have small := upper_small lowHigh hg hl hb
  change rank G B p h g l b = _ at e
  have read : ((rank G B p h g l b)/stride).testBit hi = decide (h=1) := by
    rw [e,read_digit hi stride p h _ hs hh small]
  unfold toggle
  rw [read]
  by_cases yes : h = 1
  · simp only [yes,decide_true, ↓reduceIte]
    exact (toggle_digit lo stride ((p*2+1)*G+g) l b hs hl hb).symm
  · simp [yes, Nat.div_add_mod']

/-- A low control bit selects whether the high bit is complemented. -/
theorem high_target {lo hi stride p h g l b : ℕ} (lowHigh : lo < hi) (hs : 0 < stride)
    (hh : h < 2) (hg : g < 2^(hi-(lo+1))) (hl : l < 2) (hb : b < 2^lo*stride) :
    let G := 2^(hi-(lo+1))
    let B := 2^lo*stride
    rank G B p (if l=1 then 1-h else h) g l b = toggle lo hi stride (rank G B p h g l b) := by
  intro G B
  have read := read_digit lo stride ((p*2+h)*G+g) l b hs hl hb
  change ((rank G B p h g l b)/stride).testBit lo = decide (l=1) at read
  unfold toggle
  rw [read]
  by_cases yes : l = 1
  · simp only [yes,decide_true, ↓reduceIte]
    have e := upper_split (p:=p) (h:=h) (g:=g) (l:=1) (b:=b) (stride:=stride) lowHigh
    have f := upper_split (p:=p) (h:=1-h) (g:=g) (l:=1) (b:=b) (stride:=stride) lowHigh
    change rank G B p h g 1 b = _ at e
    change rank G B p (1-h) g 1 b = _ at f
    rw [e,f]
    exact (toggle_digit hi stride p h _ hs hh (upper_small lowHigh hg (by decide : 1<2) hb)).symm
  · simp [yes, Nat.div_add_mod']

noncomputable def flip (v : Fin 2) : Fin 2 := ⟨1-v.val, by omega⟩

/-- The finite four-lane selector for fixed source and destination slots. -/
noncomputable def rewire {A : ℕ} (src dst : Fin A) (v : Bits2) : Bits2 :=
  if src.val < dst.val then (v.1, if v.1.val=1 then flip v.2 else v.2)
  else (if v.2.val=1 then flip v.1 else v.1, v.2)

theorem coordinates (G B n : ℕ) :
    rank G B (n/B/2/G/2) (n/B/2/G%2) (n/B/2%G) (n/B%2) (n%B) = n := by
  unfold rank
  rw [Nat.div_add_mod', Nat.div_add_mod', Nat.div_add_mod', Nat.div_add_mod']

end PhysicalWalshNode.ElementaryIndex

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeSwapWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exchanging two complete bit fields of a binary ordinal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SwapWord

/-- Source position of a bit after exchanging the nonoverlapping windows. -/
noncomputable def pos (lo hi w i : ℕ) := if lo ≤ i ∧ i < lo+w then i-lo+hi else
  if hi ≤ i ∧ i < hi+w then i-hi+lo else i

/-- The width-`w` binary field above position `p`. -/
noncomputable def field (p w n : ℕ) := n/2^p%2^w

noncomputable def join (w p b : ℕ) := p*2^w+b

/-- Concatenating the same five pieces in their new positions needs no
power-of-two assumption on the leading row count. -/
noncomputable def run (lo hi w n : ℕ) :=
  join lo (join w (join (hi-(lo+w)) (join w (n/2^(hi+w)) (field lo w n))
    (field (lo+w) (hi-(lo+w)) n)) (field hi w n)) (n%2^lo)

end PhysicalWalshNode.SwapWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileLowWalk
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One physical elementary walker for all arities and ticket streams -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileLowWalk
open IntegerMultiplication Code Strip Carry PhysicalWalsh PhysicalWalshNode
open ElementaryGate (Bits2 natAction)

noncomputable abbrev Triple := ℕ × ℕ × ℕ

end PhysicalWalshCompileLowWalk

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileElementaryRelease
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective physical prefix-XOR commands for varying Walsh templates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileElementaryRelease
open IntegerMultiplication Code PhysicalWalsh PhysicalWalshNode
open Filter
open PhysicalWalshCompileSwapRulers (Control )
open ElementaryGate (Bits2)

noncomputable def direction (b : Bool) : Bits2 → Bits2 :=
  if b then ElementaryIndex.rewire (0 : Fin 2) 1 else ElementaryIndex.rewire (1 : Fin 2) 0

theorem direction_eq {A : ℕ} (i j : Fin A) : direction (decide (i.val<j.val)) = ElementaryIndex.rewire i j := by
  funext v
  by_cases h : i.val<j.val <;> simp [direction,ElementaryIndex.rewire,h]

end PhysicalWalshCompileElementaryRelease

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapCodec
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-width Walsh records on a binary interchange tape

The real and imaginary words are consecutive in each bitstring. They occupy
identical widths, so their boundary can be recovered by halving the length of
the stored bitstring. Both conversions run in linear time and space.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshSwapCodec

open IntegerMultiplication Code Strip

variable {I : Type}
  (w : I → ℕ)

theorem count_flat {Z : Type} (gs : List (List Z)) (b : ℕ)
    (h : ∀ x ∈ gs, x.length = b) : gs.flatten.length = gs.length*b := by
  induction gs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.forall_mem_cons.mp h
    simp only [List.flatten_cons,List.length_append,List.length_cons,ih hs,hx,Nat.succ_mul]
    omega

variable (b : I → ℕ)

noncomputable def block {Z : Type} (b : ℕ) (x : ℕ → Z) (n : ℕ) :=
  (List.range b).map (fun j => x (n*b+j))

noncomputable def blocks {Z : Type} (n b : ℕ) (x : ℕ → Z) := (List.range n).map (block b x)

theorem block_length {Z : Type} (b : ℕ) (x : ℕ → Z) (j : ℕ) :
    (block b x j).length = b := by simp [block]

theorem flatten_blocks {Z : Type} (n b : ℕ) (x : ℕ → Z) :
    (blocks n b x).flatten = (List.range (n*b)).map x := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks,List.range_succ,List.map_append,List.flatten_append]
    rw [← blocks,ih,Nat.succ_mul,List.range_add]
    simp [block,List.map_map,Function.comp_def]

theorem block_uniform {Z : Type} (n b : ℕ) (x : ℕ → Z) (v : List Z)
    (h : v ∈ blocks n b x) : v.length=b := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact block_length ..

theorem reduced_charge {n b w : ℕ} (hn : 0 < n) (hb : 0 < b) :
    (n+1)*(b+1)*(w+1)+1 ≤ 4*((n*b+1)*(w+1)+1) := by
  have ge : (n+1)*(b+1) ≤ 4*(n*b+1) := by
    have := Nat.le_mul_of_pos_left b hn
    have := Nat.le_mul_of_pos_right n hb
    rw [Nat.add_mul,Nat.mul_add]; omega
  have h := Nat.mul_le_mul_right (w+1) ge
  rw [Nat.mul_assoc 4] at h
  omega

end PhysicalWalshSwapCodec

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorThreshold
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Thresholds for the interior three-field XOR

A single active field on each side of the three native fields pays for
the polynomial table reserve and the sublinear row-interpreter factor.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorThreshold

open IntegerMultiplication IntegerMultiplication.Strip

/-- The row-interpreter exponent acts on the three-field window. -/
noncomputable def factor (ρ : ℝ) (L : ℕ) := ⌈2*((3*L+1 : ℕ):ℝ)^ρ⌉₊

end PhysicalWalsh.XorThreshold

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorSquare
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable reserve independent of the native interpreter degree

When a field exceeds the square of the descriptor logarithm, its payload
absorbs every fixed polynomial up to a template-dependent constant. That
constant enlarges only the resource estimate and adds no bits to the tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorSquare
open IntegerMultiplication Code Strip Carry XorThreshold PhysicalWalshNode

noncomputable def cut (Q : ℕ) := (Nat.clog 2 (Q+1))^2

end PhysicalWalsh.XorSquare

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapUpper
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

open IntegerMultiplication Code PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileSwapRulers (Control)
open Filter

noncomputable def AW (p : Control) := (p.1,p.2.1)

end PhysicalWalshCompileSwapUpper

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorSelect
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective choice of the five physical passes for a directed column XOR -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorRoute

open IntegerMultiplication Code

/-- The destination's new number after interchanging the source with the
canonical source slot. -/
noncomputable def exchange (src newSrc dst : ℕ) := if dst=src then newSrc else if dst=newSrc then src else dst

/-- At arity at least three the canonical directed pair is (2,1). At arity
two the same compiler selects (1,0). -/
noncomputable def canonicalTarget (A : ℕ) := if 2 < A then 2 else A-1

noncomputable def canonicalSource (A : ℕ) := if 2 < A then 1 else 0

theorem target_lt (a : ℕ) : canonicalTarget (a+1) < a+1 := by unfold canonicalTarget; split <;> omega

theorem source_lt (a : ℕ) : canonicalSource (a+1) < a+1 := by unfold canonicalSource; split <;> omega

end PhysicalWalshCompileXorRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileXorConjugate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical correctness of the emitted five-pass Walsh column route -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileXorRoute

open IntegerMultiplication Code PhysicalWalshNode

variable {R a W : ℕ}

/-- Canonical finite target and source used by the fast gate. -/
noncomputable def targetAxis (a : ℕ) : Fin (a+1) := ⟨canonicalTarget (a+1), target_lt a⟩

noncomputable def sourceAxis (a : ℕ) : Fin (a+1) := ⟨canonicalSource (a+1), source_lt a⟩

end PhysicalWalshCompileXorRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPadProjection
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinates and Euclidean error for padded spectator rows

Padding appends entire zero rows to the original prefix. Truncation reads the
same low ordinals after the computation. Each spectator transform acts within
one row, so the original result survives projection even if rounded operations
introduced error on the extra rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Padding

open IntegerMultiplication
open scoped BigOperators

variable {n m e R : ℕ}

/-- The prefix selected by the physical truncate command. -/
noncomputable def project {α : Type*} (h : n ≤ m) (y : Fin m → α) : Fin n → α :=
  fun i => y (i.castLE h)

/-- Embed an array in a longer flat array with zeros at all new coordinates. -/
noncomputable def extend {α : Type*} [Zero α] (m : ℕ) (x : Fin n → α) : Fin m → α :=
  fun i => if lo : i.val < n then x ⟨i.val, lo⟩ else 0

@[simp] theorem project_extend {α : Type*} [Zero α] (h : n ≤ m) (x : Fin n → α) :
    project h (extend m x) = x := by
  funext i
  simp [project, extend, i.isLt]

end PhysicalWalsh.Padding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRowFusion
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fusion of adjacent Walsh fields in packed order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open Matrix Finset
noncomputable section

/-- Join high and low packed addresses, the low field varying fastest. -/
noncomputable def joinBits (hi lo : ℕ) : Fin (2^hi) × Fin (2^lo) ≃ Fin (2^(lo+hi)) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_add, Nat.mul_comm]))

end
end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPositionCommandRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native bit-cloth volume and the selected Walsh clock -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open FixedPoint

/-- Each addressed record carries one signed real and one signed imaginary component. -/
noncomputable def nativeVolume (k : ℕ) := 2^k * (2*(componentBits k+1))

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlanNode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ideal row operations corresponding to the recursive evaluator

Each row is a physical ordinal function. Only its finite initial range belongs
to a packet. The numerical norm below reads exactly that range.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace PhysicalWalshNode

open IntegerMultiplication Code PhysicalWalsh

noncomputable abbrev IdealRow := ℕ → ℂ

noncomputable def atWidth (n : ℕ) (y : IdealRow) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun j => y j.val)

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshLaneNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euclidean norms of the physical split and reassembled Walsh banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open PhysicalWalshNode

noncomputable def regroup {G B T U L : Type*} (e : L ≃ (G × T) × U) :
    ((G × B × T) × U) ≃ B × L where
  toFun x := (x.1.2.1, e.symm ((x.1.1,x.1.2.2),x.2))
  invFun x := (((e x.2).1.1,x.1,(e x.2).1.2), (e x.2).2)
  left_inv x := by simp only [Equiv.apply_symm_apply]
  right_inv x := by
    change (x.1,e.symm (e x.2)) = x
    rw [e.symm_apply_apply]

end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRectangleFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Jointly compiling the same supplied rectangle source at arbitrary position reserves -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code

noncomputable section

/-- The exponent is the first component. The other two digits are the literal low-
and high-end reserves of the selected rectangular position program. -/
noncomputable abbrev RouteGuess := ℕ × ℕ × ℕ

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshTotalFibres
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding a closed command on fibres with finite physical boundaries -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.ClosedRuns

open IntegerMultiplication Code

/-- A finite collection containing all Boolean trees with at most `n` nodes. -/
noncomputable def trees : ℕ → Finset Tree
  | 0 => ∅
  | n+1 => {.atom false,.atom true} ∪ ((trees n) ×ˢ (trees n)).image (fun p => .fork p.1 p.2)

end PhysicalWalsh.ClosedRuns

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorInterior
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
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

open IntegerMultiplication Code PhysicalWalsh XorThreshold

noncomputable def axes (a : ℕ) (ha : 4 ≤ a) : Fin (a+1) × Fin (a+1) := (⟨2,by omega⟩,⟨1,by omega⟩)

end PhysicalWalshNode.Interior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_Schedule
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometric dovetailing of fenced multiplication attempts

Round `s` runs indices `i = 0, …, s-1` from scratch for `2^(s-1-i)` interpreter
ticks each. Index zero is reserved for schoolbook multiplication. A round accepts
its first completed answer. Generation, input copying, splitting into chunks and
tentative output can all be states of the same tick function. A rejected attempt
(e.g. a fence crossing) has no answer. The results here concern the scheduling
algorithm on interpreter ticks and its accounting interface for physical costs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Schedule

variable {σ α : Type*}

/-- The candidate may finish, take another tick, or abort the current attempt. -/
inductive Tick (σ α : Type*) where
  | more (next : σ)
  | done (answer : α)
  | abort

/-- Run at most the specified number of interpreter transitions. -/
noncomputable def tryFor (tick : σ → Tick σ α) : ℕ → σ → Option α
  | 0, _ => none
  | b + 1, st =>
    match tick st with
    | .more st' => tryFor tick b st'
    | .done x => some x
    | .abort => none

/-- Index zero is the fallback. Each pair `(j+1,k)` selects template `j+1`
and a split into `2^k` chunks. -/
noncomputable def parameters : ℕ → Option (ℕ × ℕ)
  | 0 => none
  | i + 1 => some ((Nat.unpair i).1 + 1, (Nat.unpair i).2)

/-- `slots trial i k` tries `k` candidates, starting at index `i`. -/
noncomputable def slots (trial : ℕ → ℕ → Option α) (i : ℕ) : ℕ → Option α
  | 0 => none
  | k + 1 =>
    match trial i (2^k) with
    | some x => some x
    | none => slots trial (i+1) k

/-- First answer from the first `s` rounds, or `none` if none has halted yet. -/
noncomputable def through (trial : ℕ → ℕ → Option α) : ℕ → Option α
  | 0 => none
  | s + 1 =>
    match through trial s with
    | some x => some x
    | none => slots trial 0 (s+1)

/-- An upper bound for a full round's attempt costs, allowing a different charge
for each candidate and clock exponent, including cleanup after a timeout. -/
noncomputable def slotCost (charge : ℕ → ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => charge i k + slotCost charge (i+1) k

/-- Cumulative cost for the first `s` rounds, including per-round bookkeeping. -/
noncomputable def prefixCost (cost : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 => prefixCost cost s + cost (s+1)

end Schedule

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleAsymptotic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Worst-case time of one geometric schedule

The inputs at a given length form a finite type. The maximum is computed from
the same run-length function before a comparison candidate is chosen. Each
accuracy index selects a single candidate uniformly for all sufficiently
large inputs. The scheduler itself takes neither of those indices as input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Schedule

open Filter

variable {X : ℕ → Type*} [∀ n, Fintype (X n)]

/-- The same length-dependent time majorant serves every pair of inputs. -/
noncomputable def worstTime (time : (n : ℕ) → X n → ℕ) (n : ℕ) : ℕ :=
  Finset.univ.sup (time n)

end Schedule

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleChunkWidth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing a dyadic chunk width with one stack program

A live record consists of three unary lists: the remaining exponent, the
current width, and the current number of chunks. Doubling the chunk count
uses list append. Halving the width uses the two-state stream transducer
`Toom.piece 2`. The exponent is input data throughout.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Dyadic
open IntegerMultiplication IntegerMultiplication.Code

/-- The ghost stage tracks acceptance and the position in the unary counter. -/
structure Index where
  n : ℕ
  k : ℕ
  d : ℕ
  fits : 2 ^ k ≤ n
  within : d ≤ k

noncomputable def next (i : Index) : Option Index :=
  if h : i.d < i.k then some { i with d := i.d+1, within := h } else none

/-- The potential pays for halving, doubling, and the repeated linear scans of the
remaining unary exponent. At termination the count `2^k` still has to be read. -/
noncomputable def credit (i : Index) :=
  let rem := i.k - i.d
  4 * (i.n ⌈/⌉ 2 ^ i.d) + 2 * (2 ^ i.k - 2 ^ i.d) +
    2 * rem ^ 2 + 10 * rem + 2 * 2 ^ i.k + 10

end Uniform.Dyadic

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleClock
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpreter budget clock

The clock uses two binary stacks compiled by P192’s two-step physical tape simulation.
The second stack first carries the unary exponent. The first stack then stores the
little-endian integer one less than the remaining number of ticks. Crossing a zero
moves one marker to the second stack. Rewind restores one bit at a time. Underflow
signals expiration, including when the clock has zero bits (a budget of one).
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleClock

open IntegerMultiplication

inductive State
  | initialize_ | ready | borrow | writeZero | rewind | expired
  deriving DecidableEq

noncomputable instance instFintypeState : Fintype State :=
  ⟨{.initialize_, .ready, .borrow, .writeZero, .rewind, .expired}, by
    intro q
    cases q <;> simp⟩

/-- `false` is the binary stack, `true` the unary exponent/rewind stack. -/
noncomputable def pair {α : Type*} (x y : α) : Bool → α
  | false => x
  | true => y

noncomputable def cfg (q : State) (bits scratch : List Bool) : SM.Config Bool State Bool :=
  ⟨q, pair bits scratch⟩

noncomputable def rule : SM.Rule Bool State Bool
  | .initialize_, top =>
    match top true with
    | some _ => some (.initialize_, pair (.push true) .pop)
    | none => some (.ready, pair .skip .skip)
  | .ready, _ => some (.borrow, pair .skip .skip)
  | .borrow, top =>
    match top false with
    | some false => some (.borrow, pair .pop (.push true))
    | some true => some (.writeZero, pair .pop .skip)
    | none => some (.expired, pair .skip .skip)
  | .writeZero, _ => some (.rewind, pair (.push false) .skip)
  | .rewind, top =>
    match top true with
    | some _ => some (.rewind, pair (.push true) .pop)
    | none => some (.ready, pair .skip .skip)
  | .expired, _ => none

noncomputable abbrev Step := SM.advance rule
noncomputable abbrev PhysicalRule := SM.toTM rule

noncomputable def value : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * value bs + b.toNat

noncomputable def mass (x : SM.Config Bool State Bool) : ℕ :=
  (x.stack false).length + (x.stack true).length + if x.pc = .writeZero then 1 else 0

end ScheduleClock

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorInput
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical preparation of the generator's unary input

The two-tape adapter copies the index marks and appends the encoded positive
terminator. A reverse scan on the read-only source restores both heads to
their initial positions. The source word may start at any absolute address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Input
open IntegerMultiplication TM

variable {D : Type}

noncomputable def atOffset (H q : ℤ) (f : ℤ → D) : Tape D :=
  ⟨H+q,fun k => f (q+k)⟩

noncomputable def partialWord (blank : D) (w : List D) (k : ℕ) (z : ℤ) :=
  if z < k then (Tape.loaded blank w).view z else blank

end Generator.Input

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorInputRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Starting the generator and interpreter from an ordinary unary tape

The extra tape holds the scheduler's unary index at an arbitrary address.
The adapter populates the generator's main tape, then a single transition
dispatches to the fixed generation, decoding and interpretation pipeline.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorInputRun
open IntegerMultiplication TM Universal Turing.ToPartrec Turing.PartrecToTM2
open scoped Classical
noncomputable section

variable {A I : Type} {M : ℕ}

noncomputable instance instFintypeK'_solutions_p1 : Fintype K' := ⟨{.main,.rev,.aux,.stack},by intro k; cases k <;> simp⟩

end
end GeneratorInputRun

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorROMExecute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform generation and interpretation of finite transition tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorPipeline
open IntegerMultiplication TM Turing Turing.ToPartrec Turing.PartrecToTM2 Universal
variable {A Q I : Type} {M N : ℕ}

noncomputable instance instFintypeK'_solutions : Fintype K' :=
  ⟨{.main,.rev,.aux,.stack},by intro k; cases k <;> simp⟩

end GeneratorPipeline

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterClockPulse
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ticks issued by the binary budget clock

A visit to the ready state marks one interpreter step. We count the outgoing
transition from that state. The intermediate write phase in the stack-to-tape
simulation issues no tick.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleClock

open IntegerMultiplication

noncomputable abbrev ClockConfiguration := TM.Config (Option Bool) (SM.PC Bool State Bool) Bool

noncomputable def physicalPulse : SM.PC Bool State Bool → Bool
  | .inl .ready => true
  | _ => false

/-- The natural number records issued pulses externally to the physical clock. -/
noncomputable def countedStep (z : ClockConfiguration × ℕ) : Option (ClockConfiguration × ℕ) :=
  (TM.advance PhysicalRule z.1).map fun c => (c, z.2 + (physicalPulse z.1.pc).toNat)

noncomputable def remaining (x : SM.Config Bool State Bool) : ℕ :=
  let w := 2 ^ (x.stack true).length
  let v := value (x.stack false)
  match x.pc with
  | .initialize_ | .rewind => w*(v+1)
  | .ready => w*v + 1
  | .borrow => w*v
  | .writeZero => w*(2*v+1)
  | .expired => 0

end ScheduleClock

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Space fences on simulated multitape steps

A fence attaches two read-only bits to each symbol. At an endpoint an outward move
of any head causes the whole attempted transition to abort. The aborted state is
distinguishable from an ordinary halt. The test is performed by finite control
on the symbols under the physical heads and costs one transition.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Fence

open IntegerMultiplication TM

variable {A Q I : Type}

noncomputable def within (lo hi : I → ℤ) (x : Config A Q I) : Prop :=
  ∀ i, lo i ≤ (x.tape i).pos ∧ (x.tape i).pos ≤ hi i

noncomputable instance instDecidableWithinOfFintype [Fintype I] (lo hi : I → ℤ) (x : Config A Q I) : Decidable (within lo hi x) :=
  inferInstanceAs (Decidable (∀ i, lo i ≤ (x.tape i).pos ∧ (x.tape i).pos ≤ hi i))

end Uniform.Fence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterTimed
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical time slicing of a fixed multitape interpreter

The clock runs on its own tapes. At an outgoing pulse the executor advances
on its own tapes in the very same transition. Its heads and symbols otherwise
stay put. A halt consulted at a pulse finishes the trial immediately. Reaching
the clock's halt without a finished trial signals timeout.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Timed

open IntegerMultiplication TM

variable {A Q I B R J : Type}

noncomputable def mapTape {D E : Type} (f : D → E) (t : Tape D) : Tape E :=
  ⟨t.pos, f ∘ t.view⟩

noncomputable def actions (w : I → A × Move) (u : J → B × Move) :
    (I ⊕ J) → (A ⊕ B) × Move :=
  Sum.elim (fun i => (.inl (w i).1, (w i).2)) (fun j => (.inr (u j).1, (u j).2))

end Uniform.Timed

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterInit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing the space fences

Two passes over the first input word place immutable boundary bits at the
two signed addresses `-n` and `n` on every initially blank work tape. The
input is read-only. All heads return to their initial positions. The five
control states and transition table are independent of the input length.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.FenceInit

open IntegerMultiplication TM

noncomputable def signed (right : Bool) (p : ℤ) := if right then p else -p

end Uniform.FenceInit

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterParallel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running independent scratch routines on all physical tapes

The finite state keeps one local control state per tape. Finished heads
remain still while the other heads finish. A common upper bound on the
individual running times therefore bounds the entire physical trace.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Parallel

open IntegerMultiplication TM

variable {A Q I : Type}

noncomputable def pack (localCfg : I → Config A Q Unit) : Config A (I → Q) I :=
  ⟨fun i => (localCfg i).pc, fun i => (localCfg i).tape ()⟩

noncomputable def padded (m : Rule A Q Unit) (c : Config A Q Unit) : Config A Q Unit :=
  (advance m c).getD c

end Uniform.Parallel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterAttempt
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A clocked and restartable physical attempt

One fixed transition function performs the guarded interpreter trial and its
physical rollback. On any unsuccessful trial the contents, heads and frontier
bits of every tape, including the clock tapes, return to their entry values.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Attempt

open IntegerMultiplication TM

variable {A Q I : Type}

noncomputable def clockAlive : SM.PC Bool ScheduleClock.State Bool → Bool
  | .inl .expired => false
  | _ => true

/-- At a stopped trial this finite-control predicate recognizes a completed
candidate and excludes both the clock's timeout and the protected tape abort. -/
noncomputable def accept (q : (Bool × Q) × SM.PC Bool ScheduleClock.State Bool) : Bool :=
  clockAlive q.2 && !q.1.1

end Uniform.Attempt

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterCopy
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Copying the successful tentative product to the literal output tape

The source has frontier and origin marks. Its head first finds the left frontier,
then the original zero position. From there both heads move to the right once per
decoded product bit. Other work tapes stay still. The dedicated output tape
starts blank and ends with the exact bit string at addresses starting at zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Copy

open IntegerMultiplication TM

variable {A I : Type} [DecidableEq I]

inductive Phase | seek | rewind | copy deriving DecidableEq

noncomputable instance instFintypePhase : Fintype Phase := ⟨{.seek,.rewind,.copy}, by intro q; cases q <;> simp⟩

noncomputable def ops (src : I) (heads : Option I → A) (v : A) (input output : Move) :
    Option I → A × Move
  | none => (v,output)
  | some i => (heads (some i), if i = src then input else .stay)

/-- The requested literal output layout, addressed independently of its head. -/
noncomputable def rendering (blank : A) (bit : Bool → A) (z : List Bool) (p : ℤ) : A :=
  (Tape.loaded blank (z.map bit)).absolute p

/-- Contents of the literal output tape after writing its first `k` bits. -/
noncomputable def written (blank : A) (bit : Bool → A) (z : List Bool) (k : ℕ) (p : ℤ) : A :=
  if p < k then rendering blank bit z p else blank

end Uniform.Copy

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterRelease
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical dispatch from a completed attempt to the output tape

A separate output tape is stationary until a trial reports success. On success
a charged transition selects the three-state copy table. A rejected trial halts
with exactly the tapes required for the next slot.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Release

open IntegerMultiplication TM

variable {A Q I : Type}

noncomputable abbrev Control (Q : Type) := Q ⊕ Copy.Phase

end Uniform.Release

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterOutput
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clocked attempt with physical product publication

All internal passes, the binary clock, rollback and the final literal output
copy execute in one transition table. The caller supplies a unary slot budget
and an already fenced trial. The space estimate for the final scan uses the
actual displacement of its frontier marks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.PublishedAttempt

open IntegerMultiplication TM

/-- A successful return is in the output-copy phase. A rejected return is
in the trial phase with all tapes restored. -/
noncomputable def accepted {Q : Type} : Release.Control Q → Bool
  | .inr _ => true
  | .inl _ => false

end Uniform.PublishedAttempt

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRoundControl
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical enumeration of geometric scheduling slots

Two one-dimensional tapes have a single mark at the origin. Their head offsets
are the zero-based candidate index and the current clock exponent. Thus the
last slot of round `s` has offsets `(s-1,0)`. Transferring the index back to the
other head starts the next round without multiplying or dividing any counters.
The state `offer` is the boundary at which a caller can suspend this control
during a bounded attempt.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RoundControl
open IntegerMultiplication

inductive State
  | initialize_ | offer | rollover
  deriving DecidableEq

noncomputable instance instFiniteState : Finite State := Finite.of_injective
  (fun x : State => match x with | .initialize_ => (0 : Fin 3) | .offer => 1 | .rollover => 2)
  (by intro x y h; cases x <;> cases y <;> simp_all)

/-- Tape `false` holds the index, tape `true` the clock exponent. -/
noncomputable def rule : TM.Rule Bool State Bool := fun st v =>
  let go (st' : State) (mi ma : TM.Move) := some (st', fun j => (v j, if j then ma else mi))
  match st with
  | .initialize_ => some (.offer, fun _ => (true, .stay))
  | .offer => if v true then go .rollover .stay .stay else go .offer .right .left
  | .rollover => if v false then go .offer .stay .right else go .rollover .left .right

noncomputable def cursor (p : ℤ) : TM.Tape Bool := ⟨p, fun h => decide (p+h=0)⟩

noncomputable def cfg (st : State) (i a : ℕ) : TM.Config Bool State Bool :=
  ⟨st, fun j => cursor (if j then a else i)⟩

end RoundControl

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRoundExpose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exposing the round controller's head position as a unary word

Sweep the cursor left to its origin, writing one true bit per step. Then cross the
word in reverse while restoring the cursor. The blank just left of the word stops
the return sweep, leaving the unary output under its low-end head.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RoundExpose

open IntegerMultiplication TM

inductive State
  | scan | rewind | done
  deriving DecidableEq

noncomputable instance instFiniteState : Finite State := Finite.of_injective (fun q : State => match q with
  | .scan => (0 : Fin 3) | .rewind => 1 | .done => 2) (by intro x y h; cases x <;> cases y <;> simp_all)

noncomputable def letter (b : Bool) : Option Bool := if b then some true else none

noncomputable def cursor (p : ℤ) : Tape (Option Bool) :=
  ⟨(RoundControl.cursor p).pos, fun d => letter ((RoundControl.cursor p).view d)⟩

noncomputable def ops (a b : Move) (u v : Option Bool) (i : Bool) :=
  if i then (v,b) else (u,a)

noncomputable def rule : Rule (Option Bool) State Bool := fun q heads =>
  match q with
  | .scan =>
    if (heads false).isSome then some (.rewind,ops .stay .left (heads false) (heads true))
    else some (.scan,ops .left .right (heads false) (some true))
  | .rewind =>
    if (heads true).isSome then some (.rewind,ops .right .left (heads false) (heads true))
    else some (.done,ops .stay .right (heads false) (heads true))
  | .done => none

end RoundExpose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRoundExposeBoth
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exposing both the candidate index and budget exponent in one physical call -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RoundExpose
open IntegerMultiplication TM

section
variable {A Q I : Type}

/-- Freeze the other bank while running the current machine. -/
noncomputable def bankRule (b : Bool) (m : Rule A Q I) : Rule A Q (Bool × I) := fun q v =>
  (m q (fun i => v (b,i))).map fun (q',acts) => (q',fun j =>
    if j.1 = b then acts j.2 else (v j,.stay))

end

end RoundExpose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotTracks
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running a physical transition table with a stationary auxiliary track

A cell's logical symbol is stored alongside address-dependent fence and snapshot
information. A local write updates both components, preserving any immutable
marks at the old address. Extending the rule to more heads costs no transitions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotTracks
open IntegerMultiplication TM
variable {A D Q J : Type}

noncomputable def rule (write : J → A → D → D) (m : Rule A Q J) : Rule (A × D) Q J := fun q v =>
  (m q (fun j => (v j).1)).map fun (q',op) =>
    (q', fun j => (((op j).1,write j (op j).1 (v j).2),(op j).2))

/-- Run on the data component. The tally track at each absolute address
survives all attempted work and rollback. -/
noncomputable def dataRule {T : Type} (m : Rule D Q J) : Rule (T × D) Q J := fun q v =>
  (m q (fun j => (v j).2)).map fun (q',op) =>
    (q',fun j => (((v j).1,(op j).1),(op j).2))

end Uniform.SlotTracks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotErase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Erasing a scheduler tally and rewinding to its marked origin -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotErase
open IntegerMultiplication TM

variable {D : Type}

noncomputable abbrev State := RoundExpose.State

noncomputable def rule (clear : D → D) (origin : D → Bool) : Rule (Option Bool × D) State Unit := fun q h =>
  let c := h ()
  match q with
  | .scan => if c.1.isSome then some (.scan, fun _ => ((none,clear c.2),.right))
    else some (.rewind,fun _ => (c,.stay))
  | .rewind => if origin c.2 then some (.done,fun _ => (c,.stay))
    else some (.rewind,fun _ => (c,.left))
  | .done => none

end Uniform.SlotErase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleMachine
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed physical schedule around a restartable candidate executor

The two counter heads of the schedule are exposed to the executor. The executor
can read their offsets by scanning to the origin marks. Its unsuccessful return
must restore these heads and the reusable work tapes. The combined machine delegates
each executor instruction to the same finite tape transition table, then resumes
the geometric enumeration. An accepting return halts the combined rule in place.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleMachine
open IntegerMultiplication
variable {A Q I : Type}

noncomputable abbrev PC (Q : Type) := RoundControl.State ⊕ Q

noncomputable def letter (blank mark : A) (b : Bool) : A := if b then mark else blank

noncomputable def mapTape {B C : Type} (g : B → C) (t : TM.Tape B) : TM.Tape C :=
  ⟨t.pos, fun h => g (t.view h)⟩

noncomputable def continuation (start : Q) : RoundControl.State → PC Q
  | .offer => .inr start
  | s => .inl s

noncomputable def next (i a : ℕ) : ℕ × ℕ := match a with
  | 0 => (0,i+1)
  | k+1 => (i+1,k)

end ScheduleMachine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotCommonBlank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recode a physical slot by independent tape-alphabet permutations

Different tape banks may use different symbols on their infinite blank tails.
A fixed permutation on each head recodes the local read and write. Keeping the
permutations on the two counters and the designated output equal to the identity
preserves the scheduler interface, including literal publication and exact rollback.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotBlank

open IntegerMultiplication TM ScheduleMachine

variable {A Q J : Type}

noncomputable def rule (e : J → Equiv.Perm A) (m : Rule A Q J) : Rule A Q J := fun q seen =>
  (m q (fun j => (e j).symm (seen j))).map fun (q',op) =>
    (q', fun j => (e j (op j).1,(op j).2))

end Uniform.SlotBlank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotDispatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Conditional phase dispatch for a physical scheduler slot

After preparing the workspace, run the trial on the same tapes. Acceptance
halts at the trial's output. A rejected trial passes the tapes to cleanup,
whose halting configuration is the completed retry.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotDispatch

open IntegerMultiplication TM

variable {A P T C I : Type}

/-- A phase tag changes only finite control. -/
noncomputable abbrev PC (P T C : Type) := P ⊕ (T ⊕ C)

noncomputable def accepted (accept : T → Bool) : PC P T C → Bool
  | .inr (.inl q) => accept q
  | _ => false

noncomputable def after (trial : Rule A T I) (cleanup : Rule A C I)
    (beginCleanup : C) (accept : T → Bool) : Rule A (T ⊕ C) I
  | .inl q, read =>
    match trial q read with
    | some (r, ops) => some (.inl r, ops)
    | none => if accept q then none else some (.inr beginCleanup, fun i => (read i, .stay))
  | .inr q, read => (cleanup q read).map fun (r, ops) => (.inr r, ops)

end Uniform.SlotDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Time and radius of a physical trial slot

The alphabet and tape count are fixed. The raw tape widths and publication
length may grow with the input, while the two slot counters contribute only
their current offsets to the common radius.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotCost

variable (I : Type) [Fintype I]

noncomputable def space (W a : ℕ) : ℕ := Fintype.card (I ⊕ Bool)*(2*(W+2*(a+3))+1)

noncomputable def radius (W N i a : ℕ) : ℕ :=
  let s := space I W a
  max (3*(i+a)+5) (s+1+Fintype.card (Option (I ⊕ Bool))*(8*s+2*N+7))

noncomputable def coefficient (K H : ℕ) : ℕ :=
  let B := Fintype.card (I ⊕ Bool)*(2*(K+6)+1)
  max 5 (B+1+Fintype.card (Option (I ⊕ Bool))*(8*B+2*H+7))

end Uniform.SlotCost

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotPreparation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical preparation and retraction of both unary slot parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotLayout
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq I]

noncomputable abbrev Prep := RoundExpose.State ⊕ RoundExpose.State

end Uniform.SlotLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleMultiplication
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduction of uniform multiplication to a restartable physical executor

The physical input setup and the slot executor are each a single finite-control
machine. A slot receives the index and the clock exponent on the two counter
heads. Every failed slot restores its full tape layout. The hypotheses below
separate these implementation obligations from the time and space analysis of
the round controller.

The polynomial fallback is used to bound the space of one halting execution.
Determinism identifies its halting time with that witnessed by each of the
arbitrarily fast comparison candidates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleMachine

open IntegerMultiplication Filter

variable {A G Q I σ α : Type}

namespace MultiplierDriver

variable [Finite A]

noncomputable def radius (D E n s : ℕ) : ℕ := (D+E+4)*(n+s+2)

noncomputable def charges (C i a : ℕ) := C*(2^a+i+a+1)+(i+3)

end MultiplierDriver
end ScheduleMachine

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotInstallPhase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One signed fence-installation sweep

The gauge specifies when all heads have reached their endpoints. A stationary
write updates every endpoint, after which the gauge's origin tells every head
when to halt. Each physical head can move in its own fixed direction.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.InstallPass
open IntegerMultiplication TM

variable {A I : Type}

noncomputable def direction (outward positive : Bool) : Move :=
  if outward == positive then .right else .left

end Uniform.InstallPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotInstall
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing a symmetric fence on every raw tape

The first outward pass reads the input and marks its first trailing blank on
every tape. In each of the next two passes a different head measures that
distance by scanning to its right marker while all other heads move left.
Both passes rewind to the temporary origin stamps. The final tick at the
origin erases the stamps, leaving just the two endpoints and the original data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotInstall
open IntegerMultiplication TM
variable {A I : Type} [DecidableEq I]

noncomputable def along (reference : I) (j : I) := decide (j=reference)

end Uniform.SlotInstall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotScaledBroadcast
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Broadcasting a measured fence to every head

The auxiliary tape carries a right-end bit at the measured absolute radius.
All heads advance to it, mark it, and rewind. Two mirrored passes then mark
the left boundary on every tape, using distinct input and auxiliary gauges.
The final stationary step removes the temporary origin bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotScaledBroadcast
open IntegerMultiplication TM SlotInstall
variable {A I : Type} [DecidableEq I]

noncomputable abbrev PC := Bool ⊕ (Bool ⊕ (Bool ⊕ Bool))

noncomputable def start : PC := .inl false

noncomputable def done : PC := .inr (.inr (.inr true))

end Uniform.SlotScaledBroadcast

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotScaledRuler
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Measuring a fixed multiple of the packed input length

In each of `D` passes the input and auxiliary heads move right together to
the first trailing blank. Only the input rewinds. After the last pass the
auxiliary head is at `D * L`; it sets its right boundary bit and rewinds.
All the other heads stay at the origin throughout. The number of passes is
stored in the finite control of the installer.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotScaledRuler
open IntegerMultiplication TM
variable {A I : Type}

inductive PC (D : ℕ)
  | scan (remaining : Fin (D+1))
  | back (remaining : Fin (D+1))
  | home
  deriving DecidableEq, Fintype

noncomputable def start (D : ℕ) : PC D := .scan ⟨D, Nat.lt_succ_self _⟩
noncomputable def done (D : ℕ) : PC D := .home

noncomputable def pick [DecidableEq I] {V : Type} (inp aux : I) (x y z : V) (j : I) : V :=
  if j = inp then x else if j = aux then y else z

noncomputable def rewindCount {D : ℕ} (r : Fin (D+1)) : Fin (D+1) := ⟨r.val-1, by omega⟩

end Uniform.SlotScaledRuler

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotScaledInstall
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing an arbitrary fixed multiple of the input length as a fence -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotScaledInstall
open IntegerMultiplication TM SlotInstall
variable {A I : Type} [DecidableEq I]

noncomputable abbrev PC (D : ℕ) := Bool ⊕ (SlotScaledRuler.PC D ⊕ SlotScaledBroadcast.PC)

noncomputable def start (D : ℕ) : PC D := .inl false
noncomputable def done (D : ℕ) : PC D := .inr (.inr SlotScaledBroadcast.done)

noncomputable def time (D L : ℕ) := 9*D*L+2*D+11

end Uniform.SlotScaledInstall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotScaledDriver
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed input and the scaled physical multiplication driver

A fixed positive multiplier sets the reach of the common fence on every
candidate tape. The prelude_ installs it from the packed input before the
geometric scheduler begins.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.IndexedSlot.Source
open IntegerMultiplication TM ScheduleMachine SlotLayout

variable {A Q I : Type}

noncomputable def scaledLower (D n : ℕ) (_ : I) : ℤ := -((D*(2*n+1) : ℕ) : ℤ)
noncomputable def scaledUpper (D n : ℕ) (_ : I) : ℤ := ((D*(2*n+1) : ℕ) : ℤ)

end Uniform.IndexedSlot.Source

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCandidate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The literal unary executor of an effective family of staged candidate programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorInputRun
open IntegerMultiplication TM Universal Turing.ToPartrec Turing.PartrecToTM2 ScheduleMachine
open Uniform.IndexedSlot
open scoped Classical
noncomputable section
variable {A I : Type} {M : ℕ}

noncomputable instance instFintypeK'_solutions_p0 : Fintype K' := ⟨{.main,.rev,.aux,.stack},by intro k; cases k <;> simp⟩

end
end GeneratorInputRun

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorNumberedTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective ROM serialization with numbered states, letters, and tracks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

open IntegerMultiplication Universal

/-- The ROM starts at row zero, so the entry and zero exchange addresses. -/
noncomputable def swapEntry (e n : ℕ) := if n = e then 0 else if n = 0 then e else n

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPublicProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective four-letter machine installation from arbitrary numbered source machines -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.PublicProgram
open IntegerMultiplication TM

noncomputable def bitRank (z o n : ℕ) : ℕ := if n = z then 1 else if n = o then 2 else 0

end Generator.PublicProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorRace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single literal multitape multiplier from effective staged candidates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GeneratorInputRun
open IntegerMultiplication TM Universal ScheduleMachine Filter Uniform.IndexedSlot
open scoped Classical
noncomputable section
variable {A I : Type} {M : ℕ}

noncomputable instance instFintypeK'_solutions_p2 : Fintype Turing.PartrecToTM2.K' :=
  ⟨{.main,.rev,.aux,.stack},by intro k; cases k <;> simp⟩

end
end GeneratorInputRun

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSyntaxCompleteEffective
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective families of physical stack machines with an output copy -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.CompleteRows

open IntegerMultiplication

variable {X : Type*} [Primcodable X]

noncomputable abbrev Frame := ℕ × ℕ × ℕ × ℕ × ℕ × Option (ℕ × ℕ)

end Generator.CompleteRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTagCoded
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The numeric finite transition table for the scale selector -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTagCoded
open IntegerMultiplication Code

noncomputable abbrev P := ℕ × ℕ × List ℕ
noncomputable def modulus (p : P) := 2^p.2.1
noncomputable def stateCount (p : P) := (2^(p.1+1)+1)*modulus p

end RegisterTagCoded

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterTagCodedSpell
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal spellings of the scale-pass registers

A nested column places a fork marker before each bit except its final bit.
The parity register and the saved column rank use unary rulers. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterTagCoded

open IntegerMultiplication.Code

noncomputable def fromDigits (a : ℕ) (d : ℕ → ℕ) : List ℕ :=
  (List.range a).flatMap (fun i => [2,d i]) ++ [d a]

end RegisterTagCoded

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingCycle
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Repeated handoff between the controller and the physical digit routine

The two finite transition tables share one bank of tapes. A paused controller
starts the digit routine. A returning digit routine resumes the controller at
a fixed instruction. Each handoff is one stationary physical transition.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingCycle

open IntegerMultiplication TM

variable {A C D I : Type}

noncomputable def digit (x : Config A D I) : Config A (C ⊕ D) I := ⟨.inr x.pc,x.tape⟩

end StagingCycle

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleStagingStartupRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From a literal pair to the call-ready physical workspace

The initialization executes the split check, copies the serialized request,
generates the radius, installs both marker layers, and hands off at the
prescribed control state. Every intermediate state counts towards its clock.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace StagingStartup

open IntegerMultiplication TM Code Bits

variable {I P Q A X Y : Type}

variable [DecidableEq I]

noncomputable def budget (C n : ℕ) := (24*(C+50)+77)*(n+1)

end StagingStartup

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common accounting function for the emitted fixed-candidate stages -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget
open IntegerMultiplication FixedLayer Filter
open IntegerMultiplication.Code

/-- A finite list can include both directions of every permutation, the Walsh
commands and both CRT commands. Repetitions in the list preserve the bounds. -/
noncomputable def sumAt {L P : Type*} (stages : List L) (f : L → P → ℕ → ℕ) (p : P) (n : ℕ) :=
  (stages.map fun l => f l p n).sum

noncomputable def commonArena {L P : Type*} (stages : List L) (s : L → P → ℕ → ℕ) (p : P) (n : ℕ) :=
  n+sumAt stages s p n

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end


