-- Prove2me | Definitions.hex_41.hex_4d.Def_OAIQ684N001
-- name    : OAIQ684N001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:20:20.205618+00:00
-- url     : https://prove2.me/theorems/414d0453-fe85-548b-8fbf-8eb9dd6ea0b4
-- title:
--   Definitions bundle OAIQ684N001 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1058 declarations of OpenAI's Lean: 496 definitions, 20 inductive types or structures, 2 instances and 540 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Atoll.debt`, `OAI.Computability.IntegerMultiplication.Atoll.go`, `OAI.Computability.IntegerMultiplication.Atoll.march`, `OAI.Computability.IntegerMultiplication.Atoll.undo_`, `OAI.Computability.IntegerMultiplication.Axon.Drop`, `OAI.Computability.IntegerMultiplication.Axon.layers`, `OAI.Computability.IntegerMultiplication.Brief.extend`, `OAI.Computability.IntegerMultiplication.Brief.measure`, `OAI.Computability.IntegerMultiplication.Cap.inverse`, `OAI.Computability.IntegerMultiplication.Cap.score`, `OAI.Computability.IntegerMultiplication.Code.Acc`, `OAI.Computability.IntegerMultiplication.Code.Finger`, `OAI.Computability.IntegerMultiplication.Code.Meter`, `OAI.Computability.IntegerMultiplication.Code.Oracle`, `OAI.Computability.IntegerMultiplication.Code.Oracle.reserve`, `OAI.Computability.IntegerMultiplication.Code.Task.Event`, `OAI.Computability.IntegerMultiplication.Code.Task.Event.more`, `OAI.Computability.IntegerMultiplication.Code.Task.Event.signal`, `OAI.Computability.IntegerMultiplication.Code.Task.Event.sound`, `OAI.Computability.IntegerMultiplication.Code.Task.askCode`, `OAI.Computability.IntegerMultiplication.Code.Task.decodeBit`, `OAI.Computability.IntegerMultiplication.Code.Task.splitBody`, `OAI.Computability.IntegerMultiplication.Code.Task.stackBody`, `OAI.Computability.IntegerMultiplication.Code.Tunnel`, `OAI.Computability.IntegerMultiplication.Code.Tunnel.Twins`, `OAI.Computability.IntegerMultiplication.Code.Tunnel.crest`, `OAI.Computability.IntegerMultiplication.Code.Tunnel.issue`, `OAI.Computability.IntegerMultiplication.Code.Tunnel.wing`, `OAI.Computability.IntegerMultiplication.Code.arity`, `OAI.Computability.IntegerMultiplication.Code.begin0`, `OAI.Computability.IntegerMultiplication.Code.charge`, `OAI.Computability.IntegerMultiplication.Code.dial`, `OAI.Computability.IntegerMultiplication.Code.scaleUnit`, `OAI.Computability.IntegerMultiplication.Cone.Measure`, `OAI.Computability.IntegerMultiplication.Curtain.here`, `OAI.Computability.IntegerMultiplication.Curtain.ice`, `OAI.Computability.IntegerMultiplication.Curtain.iron`, `OAI.Computability.IntegerMultiplication.Curtain.points`, `OAI.Computability.IntegerMultiplication.Curtain.pole`, `OAI.Computability.IntegerMultiplication.Curtain.rest` and 476 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `FiniteFourier_PrimeQuery`, `FiniteFourier_PrimeQueryProduct`, `FiniteFourier_PrimeQueryTuple`, `FiniteFourier_PrimeSpectrumEquiv`, `FiniteFourier_PrimeSpectrumQueries`, `IntegerMultiplication_Atoll_Dye`, `IntegerMultiplication_Atoll_Ensemble`, `IntegerMultiplication_Atoll_Rafter`, `IntegerMultiplication_Atoll_Shift`, `IntegerMultiplication_Axon_Factor`, `IntegerMultiplication_Axon_Tuple`, `IntegerMultiplication_Binary`, `IntegerMultiplication_Birch_Shell`, `IntegerMultiplication_Brief_Launch`, `IntegerMultiplication_Brief_News`, `IntegerMultiplication_Brief_Signed`, `IntegerMultiplication_Cap_Convolve`, `IntegerMultiplication_Cap_Inverse`, `IntegerMultiplication_Carry_Figure`, `IntegerMultiplication_Code_Altitude`, `IntegerMultiplication_Code_Binary`, `IntegerMultiplication_Code_Decompose`, `IntegerMultiplication_Code_Oracle`, `IntegerMultiplication_Code_Padding`, `IntegerMultiplication_Code_Repeat`, `IntegerMultiplication_Code_Task`, `IntegerMultiplication_Code_Zip`, `IntegerMultiplication_Cone_Brigade`, `IntegerMultiplication_Curtain_Circle`, `IntegerMultiplication_Curtain_Produce`, `IntegerMultiplication_Direct`, `IntegerMultiplication_Dune_Channel`, `IntegerMultiplication_Earth_Charge`, `IntegerMultiplication_Earth_Splint`, `IntegerMultiplication_Echo_Field`, `IntegerMultiplication_Fix_Roster`, `IntegerMultiplication_Fourier_Accuracy`, `IntegerMultiplication_Fourier_Bounds`, `IntegerMultiplication_Fourier_Coefficient`, `IntegerMultiplication_Fourier_CosTail`, `IntegerMultiplication_Fourier_NumericalBound`, `IntegerMultiplication_Fourier_Residual`, `IntegerMultiplication_Fourier_Window`, `IntegerMultiplication_Garden_Air`, `IntegerMultiplication_Garden_Burst`, `IntegerMultiplication_Garden_Flurry`, `IntegerMultiplication_Garden_Furrow`, `IntegerMultiplication_Garden_Walk`, `IntegerMultiplication_Grid_Comp`, `IntegerMultiplication_Grid_Estimate`, `IntegerMultiplication_Grid_Faith`, `IntegerMultiplication_Grid_Signs`, `IntegerMultiplication_Hook_Frequency`, `IntegerMultiplication_Hook_Place`, `IntegerMultiplication_Hook_Plain`, `IntegerMultiplication_Hook_Swap`, `IntegerMultiplication_Interface`, `IntegerMultiplication_Invalid`, `IntegerMultiplication_Lea_Crops`, `IntegerMultiplication_Lea_Output`, `IntegerMultiplication_Loom_Arrivals`, `IntegerMultiplication_Loom_Canal`, `IntegerMultiplication_Loom_Horizon`, `IntegerMultiplication_Loom_Network`, `IntegerMultiplication_Loom_Pleat`, `IntegerMultiplication_Loom_Thread`, `IntegerMultiplication_Moira_Sheet`, `IntegerMultiplication_Morse_Canon`, `IntegerMultiplication_Morse_Opus`, `IntegerMultiplication_Morse_Pilot`, `IntegerMultiplication_Morse_Valve`, `IntegerMultiplication_Net_Count`, `IntegerMultiplication_Net_Itinerary`, `IntegerMultiplication_Net_Reward`, `IntegerMultiplication_Olive_Grove`, `IntegerMultiplication_Packed_Dance`, `IntegerMultiplication_Packed_Offset`, `IntegerMultiplication_Packed_Prob`, `IntegerMultiplication_Packed_Sequence`, `IntegerMultiplication_Packed_Tags`, `IntegerMultiplication_Param_Base`, `IntegerMultiplication_Param_Costs`, `IntegerMultiplication_Param_Saves`, `IntegerMultiplication_Param_Space`, `IntegerMultiplication_Phase_Coast`, `IntegerMultiplication_Phase_Dew`, `IntegerMultiplication_Phase_Layout`, `IntegerMultiplication_Phase_Plateau`, `IntegerMultiplication_Phase_Room`, `IntegerMultiplication_Phase_Venue`, `IntegerMultiplication_Phase_Wing`, `IntegerMultiplication_Port_Specialize`, `IntegerMultiplication_Port_Token`, `IntegerMultiplication_Prog_Compile`, `IntegerMultiplication_Rivulet_Order`, `IntegerMultiplication_Rivulet_Pass`, `IntegerMultiplication_SM_Output`, `IntegerMultiplication_SM_Stack`, `IntegerMultiplication_Scale_Hoard`, `IntegerMultiplication_Scale_Season`, `IntegerMultiplication_Spindle_Mint`, `IntegerMultiplication_Spindle_Orbit`, `IntegerMultiplication_Spindle_Power`, `IntegerMultiplication_Staff_Tabs`, `IntegerMultiplication_Star_Arc`, `IntegerMultiplication_Star_Clock`, `IntegerMultiplication_Star_Disk`, `IntegerMultiplication_Strip_Header`, `IntegerMultiplication_Strip_Lens`, `IntegerMultiplication_Strip_Profile`, `IntegerMultiplication_TMModel`, `IntegerMultiplication_TMProgram`, `IntegerMultiplication_Thin_Edge`, `IntegerMultiplication_Thin_Flight`, `IntegerMultiplication_Thin_Rank`, `IntegerMultiplication_Thin_Wisp`, `IntegerMultiplication_Wave_Numbers`, `IntegerMultiplication_Wave_Ordinal`, `IntegerMultiplication_Wave_Reel`, `NearSquareRoot_Asymptotic`, `NearSquareRoot_BoxCoprimeTest`, `NearSquareRoot_BoxFin`, `NearSquareRoot_BoxMask`, `NearSquareRoot_BoxMaskStep`, `NearSquareRoot_BoxMaskedRecords`, `NearSquareRoot_BoxOrder`, `NearSquareRoot_BoxRank`, `NearSquareRoot_BoxScale`, `NearSquareRoot_BoxShape`, `NearSquareRoot_CRTControlledBatches`, `NearSquareRoot_CRTControlledBenes`, `NearSquareRoot_CRTControlledBenesParallel`, `NearSquareRoot_CRTControlledBenesRead`, `NearSquareRoot_CRTControlledBenesRun`, `NearSquareRoot_CRTControlledBenesSplit`, `NearSquareRoot_CRTControlledBudget`, `NearSquareRoot_CRTControlledFlat`, `NearSquareRoot_CRTControlledMask`, `NearSquareRoot_CRTControlledReserveShortTape`, `NearSquareRoot_CRTControlledResidues`, `NearSquareRoot_CRTControlledRow`, `NearSquareRoot_CRTControlledSizes`, `NearSquareRoot_CRTIsomorphism`, `NearSquareRoot_CRTPositionBorrowRows`, `NearSquareRoot_CRTPositionClock`, `NearSquareRoot_CRTPositionLayerTable`, `NearSquareRoot_CRTPositionPairs`, `NearSquareRoot_CRTPositionProgramGather`, `NearSquareRoot_CRTPositionProgramPassAction`, `NearSquareRoot_CRTPositionRoundAction`, `NearSquareRoot_CRTPositionShort`, `NearSquareRoot_CRTTableCoefficients`, `NearSquareRoot_CRTTableField`, `NearSquareRoot_CRTTablePadded`, `NearSquareRoot_CRTTableWordEquiv`, `NearSquareRoot_ChirpIncrement`, `NearSquareRoot_ChirpPartition`, `NearSquareRoot_CommonRegisters`, `NearSquareRoot_CoprimeBox`, `NearSquareRoot_FourierBatchDirectory`, `NearSquareRoot_InterchangeBatchIndices`, `NearSquareRoot_InterchangeROMAddressAffineBudget`, `NearSquareRoot_InterchangeROMAffineMask`, `NearSquareRoot_InterchangeROMBinaryHaloMask`, `NearSquareRoot_InterchangeROMBinaryHaloOrdinals`, `NearSquareRoot_InterchangeROMBinaryHaloPhysical`, `NearSquareRoot_InterchangeROMBinaryHaloTypes`, `NearSquareRoot_InterchangeRectangle`, `NearSquareRoot_InterchangeSlots`, `NearSquareRoot_InterchangeStageLedger`, `NearSquareRoot_InterchangeStageLift`, `NearSquareRoot_InterchangeStageRoute`, `NearSquareRoot_KernelBinaryQueries`, `NearSquareRoot_KernelBinaryQueryLift`, `NearSquareRoot_KernelBinaryQuerySigns`, `NearSquareRoot_KernelColumn`, `NearSquareRoot_KernelNormalization`, `NearSquareRoot_KernelPass`, `NearSquareRoot_KernelPassAxes`, `NearSquareRoot_KernelPassBank`, `NearSquareRoot_KernelPassFactors`, `NearSquareRoot_KernelPassFrequency`, `NearSquareRoot_KernelPassMatrixTable`, `NearSquareRoot_KernelPassMonomial`, `NearSquareRoot_PermutationLayoutCompile`, `NearSquareRoot_PermutationLayoutDirectory`, `NearSquareRoot_PermutationLayoutMask`, `NearSquareRoot_PermutationLayoutPorts`, `NearSquareRoot_PermutationLayoutSlots`, `NearSquareRoot_PrecisionBlockPhaseRank`, `NearSquareRoot_PrecisionGridInstruction`, `NearSquareRoot_PrecisionGridSplitRank`, `NearSquareRoot_PrecisionGridTask`, `NearSquareRoot_PrecisionOuterChirp`, `NearSquareRoot_ScheduleRegisterWitness`, `NearSquareRoot_SynchronizedAddress`, `NearSquareRoot_SynchronizedAuxiliaryLayout`, `NearSquareRoot_SynchronizedAxisLayout`, `NearSquareRoot_SynchronizedAxisProduct`, `NearSquareRoot_SynchronizedAxisSemantics`, `NearSquareRoot_SynchronizedBatchDecode`, `NearSquareRoot_SynchronizedBatchMatching`, `NearSquareRoot_SynchronizedBatchPlacement`, `NearSquareRoot_SynchronizedBatchRouteRead`, `NearSquareRoot_SynchronizedBatchSlots`, `NearSquareRoot_SynchronizedBitAddress`, `NearSquareRoot_SynchronizedBlockCardinality`, `NearSquareRoot_SynchronizedBlockPermutationQuery`, `NearSquareRoot_SynchronizedBlockPermutationTable`, `NearSquareRoot_SynchronizedBlockSlots`, `NearSquareRoot_SynchronizedBlocks`, `NearSquareRoot_SynchronizedBorrowedPhases`, `NearSquareRoot_SynchronizedBorrowing`, `NearSquareRoot_SynchronizedBoxLayout`, `NearSquareRoot_SynchronizedBoxPhysicalLayout`, `NearSquareRoot_SynchronizedBoxPlan`, `NearSquareRoot_SynchronizedBoxRow`, `NearSquareRoot_SynchronizedChirp`, `NearSquareRoot_SynchronizedChirpBound`, `NearSquareRoot_SynchronizedCirculant`, `NearSquareRoot_SynchronizedDilation`, `NearSquareRoot_SynchronizedDilationPairs`, `NearSquareRoot_SynchronizedFiberWord`, `NearSquareRoot_SynchronizedFixedSemantics`, `NearSquareRoot_SynchronizedHalfTables`, `NearSquareRoot_SynchronizedIdleWalsh`, `NearSquareRoot_SynchronizedLayerTensor`, `NearSquareRoot_SynchronizedLayers`, `NearSquareRoot_SynchronizedNumberedBits`, `NearSquareRoot_SynchronizedPackedPorts`, `NearSquareRoot_SynchronizedPaddedChirp`, `NearSquareRoot_SynchronizedPadding`, `NearSquareRoot_SynchronizedPair`, `NearSquareRoot_SynchronizedPairBounds`, `NearSquareRoot_SynchronizedPermutationActiveIDs`, `NearSquareRoot_SynchronizedPermutationActivePorts`, `NearSquareRoot_SynchronizedPermutationActual`, `NearSquareRoot_SynchronizedPermutationBatchBits`, `NearSquareRoot_SynchronizedPermutationBatchSemantics`, `NearSquareRoot_SynchronizedPermutationBudget`, `NearSquareRoot_SynchronizedPermutationBudgetBox`, `NearSquareRoot_SynchronizedPermutationBudgetRate`, `NearSquareRoot_SynchronizedPermutationBudgetShape`, `NearSquareRoot_SynchronizedPermutationDirectoryCorrect`, `NearSquareRoot_SynchronizedPermutationDirectoryOffsets`, `NearSquareRoot_SynchronizedPermutationSweepDirectory`, `NearSquareRoot_SynchronizedPhysicalRouting`, `NearSquareRoot_SynchronizedPlacedMatching`, `NearSquareRoot_SynchronizedPlacedPermutation`, `NearSquareRoot_SynchronizedPlacedRoutes`, `NearSquareRoot_SynchronizedPlacedSlots`, `NearSquareRoot_SynchronizedPlacedTables`, `NearSquareRoot_SynchronizedPlacedWord`, `NearSquareRoot_SynchronizedPlacementAddress`, `NearSquareRoot_SynchronizedPlacementRelabel`, `NearSquareRoot_SynchronizedRadixAddress`, `NearSquareRoot_SynchronizedRecovery`, `NearSquareRoot_SynchronizedRoutedWalsh`, `NearSquareRoot_SynchronizedRoutingEmbedding`, `NearSquareRoot_SynchronizedRoutingProgram`, `NearSquareRoot_SynchronizedRoutingTable`, `NearSquareRoot_SynchronizedRowMembership`, `NearSquareRoot_SynchronizedScheduleProgram`, `NearSquareRoot_SynchronizedScheduleSemantics`, `NearSquareRoot_SynchronizedShortAxis`, `NearSquareRoot_SynchronizedShortTransform`, `NearSquareRoot_SynchronizedSlotTable`, `NearSquareRoot_SynchronizedTensor`.
--
--   **Imports.** It imports the published bundles `Def_OAIIntMulTapeModel`, `Def_OAIIntMulTapes`, `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002`, `Def_OAIQ684E003`, `Def_OAIQ684E004`, `Def_OAIQ684E006`, `Def_OAIQ684E008` and `Def_OAIQ684E010`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N005`, `OAIQ684N006`, `OAIQ684N007`, `OAIQ684N008`, `OAIQ684N009` and `OAIQ684N010`; the statement `OAI_Computability_NearSquareRoot_PhaseTable_scaleByImaginary_error_q684`; the proof of `OAI_Computability_NearSquareRoot_PhaseTable_scaleByImaginary_error_q684`.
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
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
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
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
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
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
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
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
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
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004
import Definitions.hex_4d.hex_a3.Def_OAIQ684E006
import Definitions.hex_78.hex_47.Def_OAIQ684E008
import Definitions.hex_bb.hex_ed.Def_OAIQ684E010

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeQuery
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The quadratic query on two Fourier digits

The positive-sign transform uses the phase `ζ^(xX)`. Summing the
quadratic multiplier in both frequencies gives a scaled Fourier matrix
with the input digits exchanged and one diagonal phase on each side.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Kronecker

variable {ℓ : ℕ} [NeZero ℓ]

section Coefficients
variable {K : Type*} [CommRing K] {ζ : K}

/-- Evaluate a phase at a residue, using its least nonnegative representative. -/
noncomputable def digitPhase (hζ : IsPrimitiveRoot ζ ℓ) : AddChar (ZMod ℓ) K :=
  AddChar.zmodChar ℓ hζ.pow_eq_one

theorem digitPhase_apply (hζ : IsPrimitiveRoot ζ ℓ) (x : ZMod ℓ) :
    digitPhase hζ x = ζ ^ x.val := rfl

/-- Orthogonality for the chosen root of unity in the coefficient ring. -/
class PrimeSpectrumOrthogonal (hζ : IsPrimitiveRoot ζ ℓ) : Prop where
  sum_eq (b : ZMod ℓ) :
    ∑ z : ZMod ℓ, digitPhase hζ (z * b) = if b = 0 then (ℓ : K) else 0

noncomputable instance instPrimeSpectrumOrthogonalOfIsDomain [IsDomain K] (hζ : IsPrimitiveRoot ζ ℓ) : PrimeSpectrumOrthogonal hζ where
  sum_eq b := by
    have h := AddChar.sum_mulShift b (AddChar.zmodChar_primitive_of_primitive_root ℓ hζ)
    by_cases hb : b = 0
    · simp [hb, ZMod.card]
    · simpa [digitPhase, hb] using h

end Coefficients

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeQueryTuple
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary kernel of the quadratic multiplier on digit tuples

Each paired coordinate contributes one chirp on each side of a swapped
Fourier transform and a factor of the inverse radix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K : Type*} [CommRing K] {ℓ : ℕ} [NeZero ℓ] {ζ : K}

variable {ι : Type*} [Fintype ι]
open scoped Classical

/-- A phase on a sum of digit exponents factors into coordinate phases. -/
theorem digitPhase_sum (hζ : IsPrimitiveRoot ζ ℓ) (f : ι → ZMod ℓ) :
    digitPhase hζ (∑ i, f i) = ∏ i, digitPhase hζ (f i) := by
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeQueryProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Product of the prime-tensor query multipliers -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable {ℓ : ℕ} {C J U K : Type*} [Fintype C] [Fintype J] [Fintype U] [CommRing K]

/-- The distinguished digit selected by query `j` and all auxiliary digits
contribute in each column. In the manuscript `C`, `J`, and `U` have
cardinalities `f`, `m`, and `D-1`. -/
noncomputable def primeQueryExponent (X Z : C → J ⊕ U → ZMod ℓ) (j : J) : ZMod ℓ :=
  ∑ c, (X c (.inl j) * Z c (.inl j) + ∑ i : U, X c (.inr i) * Z c (.inr i))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeSpectrumEquiv
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier inversion for a pair of digit tuples

The additive character of a primitive root pairs each digit with its corresponding
frequency. Orthogonality on each coordinate gives the normalized negative-sign inverse.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open scoped Classical

/-- Two tuples of digits, used for both the ordinary and the frequency indices. -/
noncomputable abbrev PrimeSpectrumDigits (ι : Type*) (ℓ : ℕ) := (ι → ZMod ℓ) × (ι → ZMod ℓ)

variable {ι : Type*} [Fintype ι] {ℓ : ℕ}

/-- The sum of the two coordinatewise digit pairings. -/
noncomputable def primeSpectrumPair (x ω : PrimeSpectrumDigits ι ℓ) : ZMod ℓ :=
  ∑ i, (x.1 i * ω.1 i + x.2 i * ω.2 i)

theorem primeSpectrumPair_comm (x ω : PrimeSpectrumDigits ι ℓ) :
    primeSpectrumPair x ω = primeSpectrumPair ω x := by
  unfold primeSpectrumPair
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (x.1 i), mul_comm (x.2 i)]

variable [NeZero ℓ] {K : Type*} [CommRing K] {ζ : K}

theorem tupleOrthogonality (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (x y : ι → ZMod ℓ) :
    (∑ ω : ι → ZMod ℓ, digitPhase hζ (∑ i, ω i * (x i - y i))) =
      if x = y then (ℓ : K) ^ Fintype.card ι else 0 := by
  simp_rw [digitPhase_sum]
  rw [← Fintype.prod_sum (fun i (z : ZMod ℓ) => digitPhase hζ (z * (x i - y i)))]
  simp_rw [PrimeSpectrumOrthogonal.sum_eq, sub_eq_zero]
  split_ifs with h
  · subst y
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Row orthogonality for the Fourier transform on two digit tuples. -/
theorem primeSpectrum_orthogonality (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (x y : PrimeSpectrumDigits ι ℓ) :
    (∑ ω : PrimeSpectrumDigits ι ℓ, digitPhase hζ (primeSpectrumPair x ω - primeSpectrumPair y ω)) =
      if x = y then (ℓ : K) ^ (2 * Fintype.card ι) else 0 := by
  have phases (ω : PrimeSpectrumDigits ι ℓ) :
      primeSpectrumPair x ω - primeSpectrumPair y ω =
        (∑ i, ω.1 i * (x.1 i - y.1 i)) + ∑ i, ω.2 i * (x.2 i - y.2 i) := by
    rw [primeSpectrumPair, primeSpectrumPair, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [phases, AddChar.map_add_eq_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, tupleOrthogonality]
  by_cases h₁ : x.1 = y.1 <;> by_cases h₂ : x.2 = y.2 <;>
    simp [Prod.ext_iff, h₁, h₂, two_mul, pow_add]

noncomputable def spectrumForward (hζ : IsPrimitiveRoot ζ ℓ) :
    (PrimeSpectrumDigits ι ℓ → K) →ₗ[K] (PrimeSpectrumDigits ι ℓ → K) where
  toFun v ω := ∑ x, digitPhase hζ (primeSpectrumPair x ω) * v x
  map_add' v w := by
    ext ω
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext ω
    simp [Finset.mul_sum, mul_left_comm]

variable [Invertible (ℓ : K)]

noncomputable def spectrumInverse (hζ : IsPrimitiveRoot ζ ℓ)
    (v : PrimeSpectrumDigits ι ℓ → K) (x : PrimeSpectrumDigits ι ℓ) : K :=
  (⅟ (ℓ : K)) ^ (2 * Fintype.card ι) *
    ∑ ω, digitPhase hζ (-(primeSpectrumPair x ω)) * v ω

theorem spectrum_leftInverse (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] :
    Function.LeftInverse (spectrumInverse (ι := ι) hζ) (spectrumForward hζ) := by
  intro v
  ext x
  change (⅟ (ℓ : K)) ^ (2 * Fintype.card ι) *
    (∑ ω, digitPhase hζ (-(primeSpectrumPair x ω)) *
      ∑ y, digitPhase hζ (primeSpectrumPair y ω) * v y) = v x
  have inner (ω : PrimeSpectrumDigits ι ℓ) :
      digitPhase hζ (-(primeSpectrumPair x ω)) *
        (∑ y, digitPhase hζ (primeSpectrumPair y ω) * v y) =
      ∑ y, digitPhase hζ (primeSpectrumPair y ω - primeSpectrumPair x ω) * v y := by
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_eq_sub]
  simp_rw [inner]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, primeSpectrum_orthogonality, ite_mul, zero_mul]
  simp [← mul_assoc, ← mul_pow]

theorem spectrum_rightInverse (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] :
    Function.RightInverse (spectrumInverse (ι := ι) hζ) (spectrumForward hζ) := by
  intro v
  ext ω
  let c : K := (⅟ (ℓ : K)) ^ (2 * Fintype.card ι)
  change (∑ x, digitPhase hζ (primeSpectrumPair x ω) *
    (c * ∑ ν, digitPhase hζ (-(primeSpectrumPair x ν)) * v ν)) = v ω
  have inner (x : PrimeSpectrumDigits ι ℓ) :
      digitPhase hζ (primeSpectrumPair x ω) *
        (∑ ν, digitPhase hζ (-(primeSpectrumPair x ν)) * v ν) =
      ∑ ν, digitPhase hζ (primeSpectrumPair ω x - primeSpectrumPair ν x) * v ν := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν _
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
      primeSpectrumPair_comm x ω, primeSpectrumPair_comm x ν]
  simp_rw [mul_left_comm _ c, inner]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, primeSpectrum_orthogonality, ite_mul, zero_mul]
  simp [c, ← mul_assoc, ← mul_pow]

/-- The positive-sign Fourier transform on both digit tuples, with its normalized inverse. -/
noncomputable def primeSpectrumEquiv (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] :
    (PrimeSpectrumDigits ι ℓ → K) ≃ₗ[K] (PrimeSpectrumDigits ι ℓ → K) :=
  { spectrumForward hζ with
    invFun := spectrumInverse hζ
    left_inv := spectrum_leftInverse hζ
    right_inv := spectrum_rightInverse hζ }

theorem primeSpectrumEquiv_apply (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (v : PrimeSpectrumDigits ι ℓ → K) (ω : PrimeSpectrumDigits ι ℓ) :
    primeSpectrumEquiv hζ v ω = ∑ x, digitPhase hζ (primeSpectrumPair x ω) * v x := rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeSpectrumQueries
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinary matrices of diagonal Fourier multipliers on paired tuples

Conjugating a pointwise multiplier by the positive-sign Fourier transform
gives its normalized inversion sum. Query powers and the full dot-product
query use the same conjugating equivalence.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open scoped Classical

variable {K ι : Type*} [CommRing K] [Fintype ι] {ℓ : ℕ} [NeZero ℓ] [Invertible (ℓ : K)] {ζ : K}

/-- Apply the frequency-dependent scalar `f` in the Fourier coordinates of a pair of tuples. -/
noncomputable def primeSpectrumMultiplier (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (f : PrimeSpectrumDigits ι ℓ → K) :
    Module.End K (PrimeSpectrumDigits ι ℓ → K) :=
  let S := primeSpectrumEquiv (ι := ι) hζ
  S.symm.toLinearMap.comp ((LinearMap.mulLeft K f).comp S.toLinearMap)

theorem primeSpectrumMultiplier_apply (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (f v : PrimeSpectrumDigits ι ℓ → K) :
    primeSpectrumMultiplier hζ f v = (primeSpectrumEquiv hζ).symm (f * primeSpectrumEquiv hζ v) := rfl

/-- The Fourier values of the ordinary conjugate are pointwise eigenvalues. -/
theorem primeSpectrumEquiv_multiplier (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (f v : PrimeSpectrumDigits ι ℓ → K) (ω : PrimeSpectrumDigits ι ℓ) :
    primeSpectrumEquiv hζ (primeSpectrumMultiplier hζ f v) ω = f ω * primeSpectrumEquiv hζ v ω := by
  rw [primeSpectrumMultiplier_apply, LinearEquiv.apply_symm_apply, Pi.mul_apply]

/-- The query whose phase exponent at the paired frequency `ω` is `k ω`. -/
noncomputable def primeSpectrumQuery (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (k : PrimeSpectrumDigits ι ℓ → ZMod ℓ) :
    Module.End K (PrimeSpectrumDigits ι ℓ → K) :=
  primeSpectrumMultiplier hζ (fun ω => digitPhase hζ (k ω))

theorem primeSpectrumEquiv_query (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (k : PrimeSpectrumDigits ι ℓ → ZMod ℓ)
    (v : PrimeSpectrumDigits ι ℓ → K) (ω : PrimeSpectrumDigits ι ℓ) :
    primeSpectrumEquiv hζ (primeSpectrumQuery hζ k v) ω =
      digitPhase hζ (k ω) * primeSpectrumEquiv hζ v ω :=
  primeSpectrumEquiv_multiplier hζ _ _ _

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Window
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A window with finite Fourier expansion
-/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open scoped BigOperators Real
open Finset Complex

noncomputable def offset (D r : ℕ) : ℤ := (r : ℤ)-D

theorem pow_two_D (D : ℕ) : (2 : ℂ)^(2*D)=(4:ℂ)^D := by rw [pow_mul]; norm_num

theorem twoD_sub (r D : ℕ) (h : r∈range (2*D+1)) :
    ((2*D-r:ℕ):ℝ) = 2*(D:ℝ)-r := by rw [Nat.cast_sub (by simp at h; omega)]; push_cast; rfl

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Bounds
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Pointwise ("max") norms, often without the need to pack together maxima. -/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset
noncomputable def Bound {X : Type*} (f : X → ℂ) (B : ℝ) : Prop :=
  ∀ i, ‖f i‖ ≤ B

noncomputable def Gap {X : Type*} (f g : X → ℂ) (E : ℝ) : Prop :=
  ∀ i, ‖f i - g i‖ ≤ E

section Bound
variable {X Y : Type*} {f g u v : X → ℂ} {B C : ℝ}

theorem Gap.mono (h : Gap f g B) (e : B ≤ C) : Gap f g C := fun i => (h i).trans e
theorem Bound.mono (h : Bound f B) (e : B ≤ C) : Bound f C := fun i => (h i).trans e
theorem Gap.symm (h : Gap f g B) : Gap g f B := fun i => by rw [norm_sub_rev]; exact h i
theorem Gap.refl (f : X → ℂ) : Gap f f 0 := by simp [Gap]
theorem Gap.trans (h : Gap f g B) (e : Gap g u C) : Gap f u (B+C) := by
  intro i
  rw [show f i-u i=(f i-g i)+(g i-u i) by ring]
  exact (norm_add_le ..).trans (add_le_add (h i) (e i))

-- summing weighted applications (not necessarily injective index map)
theorem Bound.weight {w : Y → ℂ} {s : Finset Y} (e : Bound f B) (hb : 0 ≤ B)
    (h : ∑ i ∈ s, ‖w i‖ ≤ C) (j : Y → X) :
    ‖∑ i ∈ s, w i * f (j i)‖ ≤ C * B :=
  (norm_sum_le_of_le s (f := fun i => w i*f (j i)) (n := fun i => ‖w i‖*B) (fun i _ => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (e _) (norm_nonneg _))).trans <|
    (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right h hb)

theorem Gap.of_weight {w : Y → ℂ} {s : Finset Y} (e : Gap f g B) (hb : 0 ≤ B)
    (h : ∑ i ∈ s, ‖w i‖ ≤ C) (j : Y → X) :
    ‖(∑ i ∈ s, w i*f (j i))-(∑ i ∈ s, w i*g (j i))‖≤ C*B := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact Bound.weight (f := fun x => f x - g x) e hb h j

end Bound

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_CosTail
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset Real

/-- Reduce to a centered signed residue (either side if a tie). -/
theorem represent_near (n : ℕ) [NeZero n] (i : ℤ) :
    ∃ j u : ℤ, i=j+u*n ∧ 2*|j| ≤ (n:ℤ) := by
  have hh := Int.emod_add_mul_ediv i (n:ℤ)
  let a := i%(n:ℤ)
  have hn : (0:ℤ)<n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hg : 0≤a := Int.emod_nonneg _ (by omega)
  have hm : a < n := Int.emod_lt_of_pos i hn
  change a+_=i at hh
  by_cases h : 2*a≤(n:ℤ)
  · exact ⟨a,i/n,by rw [mul_comm (i/(n:ℤ)),hh],by rwa [abs_of_nonneg hg]⟩
  · refine ⟨a-n,i/n+1,?_,?_⟩
    · rw [add_mul,one_mul,mul_comm (i/(n:ℤ))]
      omega
    rw [abs_of_nonpos (by omega)]
    omega

theorem cos_sq_le {x : ℝ} (h : |x|≤1/2) :
    Real.cos (π*x)^2 ≤ Real.exp (-(4*x^2)) := by
  have hh := Real.le_sin_mul (x := 2*|x|) (by positivity) (by linarith)
  rw [show π/2*(2*|x|)=π*|x| by ring] at hh
  have e : (2*|x|)^2 ≤ Real.sin (π*x)^2 := by
    apply (pow_le_pow_left₀ (by positivity) hh 2).trans
    cases le_total 0 x with
    | inl h => simp [abs_of_nonneg h]
    | inr h => simp [abs_of_nonpos h]
  have hk := Real.cos_sq_add_sin_sq (π*x)
  have hp := Real.add_one_le_exp (-(4*x^2))
  nlinarith [sq_abs x]

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Coefficient
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset Real


theorem exp_trick {x : ℝ} (h : 0≤x) (e : x≤2⁻¹) :
    Real.exp (-(2*x)) ≤ 1-x := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hu : 1 ≤ (1-x)*(2*x+1) := by
    norm_num1 at e
    nlinarith
  have : 2*x+1 ≤ Real.exp (2*x) := Real.add_one_le_exp _
  nlinarith

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Residual
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset Real

/-- Real inequalities controlling weight drop. -/
theorem separation {s t x delta m : ℝ} (hs : 0 ≤ s) (ht : s≤t)
    (hb : |delta| ≤ s/2) (hm : |x| = m) (h : 1 ≤ m) :
    t*m*(t*m-s) ≤ (delta-t*x)^2 - delta^2 := by
  have hu : |delta-t*x| ≥ t*m-|delta| := by
    have e := abs_add_le (t*x-delta) delta
    rw [sub_add_cancel,abs_mul,abs_of_nonneg (hs.trans ht),hm,abs_sub_comm] at e
    linarith
  have hp : s ≤ t*m := by nlinarith
  have : |delta|≤t*m := by linarith
  have hk : (t*m-|delta|)^2 ≤ (delta-t*x)^2 :=
    (pow_le_pow_left₀ (by linarith) hu 2).trans (sq_abs _).le
  have he := sq_abs delta
  nlinarith

theorem all_separation {s t x delta g m : ℝ} (hs : 0 ≤ s) (h : 1≤g)
    (ht : (1+1/g)*s≤t) (hm : |x|=m) (hk : 1 ≤ m) (hδ : |delta| ≤ s/2) :
    s^2*m^2/g ≤ (delta-t*x)^2-delta^2 := by
  have hg : 0<g := by linarith
  have hn : 0≤ 1 / g*s := by positivity
  rw [add_mul,one_mul] at ht
  have he := separation hs (by linarith : s ≤ t) hδ hm hk
  have ha : (s/g)*m ≤ t*m - s := by
    have e := mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ m)
    rw [add_mul] at e
    have mono : s ≤ s * m := by nlinarith
    have : s/g=1/g*s := by ring
    rw [this]
    linarith
  have hb : s*m*((s/g)*m) ≤ t*m*(t*m-s) := by
    have hm' : 0 ≤ m := by linarith
    have ht' : 0≤t := by linarith
    refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hm') ha ?_ (mul_nonneg ht' hm')
    exact mul_nonneg (div_nonneg hs hg.le) hm'
  rw [show s^2*m^2/g=s*m*((s/g)*m) by ring]
  exact hb.trans he

theorem far_separation {s t x delta m : ℝ} (hs : 0 ≤ s) (ht : s≤t)
    (hδ : |delta| ≤ s/2) (hm : |x|=m) (hk : 2 ≤ m) :
    s^2*m^2/2 ≤ (delta-t*x)^2-delta^2 := by
  have hh := separation hs ht hδ hm (by linarith : 1 ≤ m)
  have hu : s*m≤t*m := mul_le_mul_of_nonneg_right ht (by linarith)
  have he := mul_le_mul hu (show s*m/2≤t*m-s by nlinarith)
    (show 0 ≤ s*m/2 by exact div_nonneg (mul_nonneg hs (by linarith)) (by linarith))
    (show 0≤t*m by exact mul_nonneg (hs.trans ht) (by linarith))
  linarith [show s^2*m^2/2=s*m*(s*m/2) by ring]

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_NumericalBound
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier

/- Coarse exponent accounting for the three errors in line_est. -/

theorem expo_merge (u v : ℝ) : Real.exp u*Real.exp v=Real.exp (u+v) :=
  (Real.exp_add u v).symm

theorem combine_errors
    (H P C t s q qpow cut tail : ℝ)
    (hP : 4≤P) (hH : 0≤H)
    (_hc' : 0≤C) (hs' : 0 ≤ s) (ht' : 0≤t) (_hq' : 0≤q)
    (hqpow' : 0≤qpow) (hcut' : 0 ≤ cut) (_htail' : 0≤tail)
    (hc : C≤Real.exp (4*P)) (ht : t≤Real.exp P) (hs : s≤Real.exp P) (hq : q≤1/2)
    (hqpow : qpow ≤ Real.exp (-(H+12)*P)) (hcut : cut≤Real.exp (-(H+12)*P))
    (htail : tail ≤ Real.exp (-(H+12)*P)) :
    2*(C*(t*(s*cut)))+qpow*((q+tail)*s)+2*(tail*s) ≤ Real.exp (-H*P) := by
  have hp : 0≤P := by linarith
  have htail₁ : tail ≤ 1 := htail.trans (Real.exp_le_one_iff.mpr (by nlinarith))
  let Z := Real.exp (-(H+1)*P)
  have h₁ : C*(t*(s*cut)) ≤ Z := by
    calc
      _ ≤ Real.exp (4*P)*(Real.exp P*(Real.exp P*Real.exp (-(H+12)*P))) := by gcongr
      _ ≤ Z := by simp only [expo_merge]; apply Real.exp_le_exp.mpr; nlinarith
  have h₂ : qpow*s ≤ Z :=
    calc
      _ ≤ Real.exp (-(H+12)*P)*Real.exp P := by gcongr
      _ ≤ Z := by simp only [expo_merge]; apply Real.exp_le_exp.mpr; nlinarith
  have h₃ : tail*s ≤ Z :=
    calc
      _ ≤ Real.exp (-(H+12)*P)*Real.exp P := by gcongr
      _ ≤ Z := by simp only [expo_merge]; apply Real.exp_le_exp.mpr; nlinarith
  have h₂' : qpow*((q+tail)*s) ≤ 2*Z := by
    rw [show qpow*((q+tail)*s)=(q+tail)*(qpow*s) by ring]
    have := mul_le_mul_of_nonneg_right (show q+tail≤2 by linarith) (mul_nonneg hqpow' hs')
    linarith
  have hh : 6≤Real.exp P := by
    have h := Real.add_one_le_exp (P/2)
    rw [show P=P/2+P/2 by ring,Real.exp_add] -- rewrites within? kinds
    nlinarith
  have ee : Real.exp P*Z=Real.exp (-H*P) := by rw [expo_merge]; congr 1; ring
  rw [← ee]
  have : 0 ≤ Z := (Real.exp_pos _).le
  nlinarith

/- Parameter choices work for all sufficiently large integer dimensions d.
No special arithmetic assumptions on s,t. -/

noncomputable def paramPrec (d : ℕ) := d^32
noncomputable def paramR (d : ℕ) := d^16
noncomputable def paramJ (d : ℕ) := d^9
noncomputable def paramK (d : ℕ) := d^18 -- Neumann k; DIFFERENT K from chunk width
noncomputable def paramL (d : ℕ) := d^26
noncomputable def paramD (d s : ℕ) := s^2 / paramR d

-- record natural-rank facts
theorem paramD_spec {d s : ℕ} (h : 2 ≤ d) (hs : paramPrec d ≤ s) :
    let D := paramD d s
    let R := paramR d
    R*D ≤ s^2 ∧ s^2 ≤ 2*R*D ∧ 4*s≤D := by
  let D := paramD d s
  let R := paramR d
  change R*D ≤ _ ∧ _ ≤ 2*R*D ∧ _≤D
  have hr : 0<R := pow_pos (by omega) _
  have h₁ : R*D ≤ s^2 := by
    rw [mul_comm]
    apply Nat.div_mul_le_self
  have hh : 4*R ≤ s := by
    have hP : 4 ≤ d^16 :=
      calc
        _ ≤ d^2 := by nlinarith
        _ ≤ d^16 := pow_le_pow_right₀ (by omega) (by norm_num)
    exact (show 4*d^16 ≤ d^32 by
      rw [show 32=16+16 from rfl,pow_add]
      exact Nat.mul_le_mul_right _ hP).trans hs
  have heq : s^2 < R*(D+1) := by
    have hm := Nat.mod_add_div (s^2) R
    change _ + R * D = _ at hm
    have hu := Nat.mod_lt (s^2) hr
    rw [Nat.mul_add, mul_one]
    omega
  have hq : 4*s≤D := by
    unfold D paramD
    apply (Nat.le_div_iff_mul_le hr).mpr
    nlinarith
  refine ⟨h₁,?_,hq⟩
  have hp := Nat.mul_le_mul_left R (show D+1≤ D+D by omega)
  nlinarith

theorem huge {d : ℕ} {H : ℝ} (hd : 64*(H+20) ≤ (d:ℝ)) (hH : 0 ≤ H) :
    2 ≤ d := by
  by_contra! h
  exact absurd (show (d:ℝ) < 2 from by exact_mod_cast h) (by linarith)

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Accuracy
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset Real
variable {s t : ℕ} [NeZero s] [NeZero t]

theorem param_geom {d s : ℕ} (h : 2≤d) (hs : paramPrec d ≤ s) :
    2*paramL d < s ∧ 2*(paramK d*paramJ d) < s ∧ paramJ d ≤ 2*paramD d s ∧ s ≤ paramD d s := by
  have hd1 : 1 ≤ d := by omega
  have he :
      2*d^27 < d^32 := by
    rw [show 32=5+27 by norm_num,pow_add]
    have ha : 2<d^5 := lt_of_lt_of_le (by norm_num : 2<(2:ℕ)^5)
      (Nat.pow_le_pow_left h 5)
    exact Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (by omega))
  have hL : 2*d^26 ≤ 2*d^27 :=
    Nat.mul_le_mul_left _ (pow_le_pow_right₀ hd1 (by omega))
  have hJ : d^9 ≤ d^32 := pow_le_pow_right₀ hd1 (by norm_num)
  have hhs := paramD_spec h hs
  change 2*d^26 < _ ∧ 2*(d^18*d^9)<_ ∧ d^9≤_ ∧ _
  rw [← pow_add, show 18+9=27 by norm_num]
  change d^32 ≤ s at hs
  omega

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_TMModel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed deterministic finite-alphabet multitape model

We use bi-infinite one-dimensional tapes, finitely many via a `Finite` instance at the
application site. Step rule: simultaneous read, dependence only on reads and finite
control, halt or simultaneous write (choose the same symbol to skip writing)
and move left, stay or move right on each tape.
-/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Trace
variable {X : Type*} {step : X → Option X}

theorem single {x y} (h : step x = some y) : Trace step x 1 y :=
  .cons h (.nil _)

theorem trans {x y z n k} (h : Trace step x n y) (g : Trace step y k z) :
    Trace step x (n+k) z := by
  induction h with
  | nil => simpa using g
  | @cons x b c n s _ ih =>
    rw [add_assoc]
    exact .cons s (ih g)

end Trace

namespace TM

namespace Tape
variable {A : Type*}

theorem absolute_apply (op : A × Move) (T : Tape A) (i : ℤ) :
    absolute (apply op T) i = if i = T.pos then op.1 else T.absolute i := by
  simp only [absolute, apply]
  have h : i - (T.pos + op.2.shift) + op.2.shift = i - T.pos := by omega
  simp only [h, sub_eq_zero]

end Tape

end TM

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_SM_Stack
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace SM
variable {A Q I : Type}

/-!
## Simulation on tapes

Represent a stack with symbols A by symbols Option A, with the top under the head
and the rest to the right, everywhere else blank. Arbitrary absolute position.
-/

open TM (Tape)

theorem display_loaded (s : List A) :
    (Tape.loaded (none : Option A) (s.map some)).view = display s := by
  funext i
  cases i with
  | ofNat n =>
    simp only [Tape.loaded, display, List.getElem?_map]
    cases s[n]? <;> rfl
  | negSucc n => rfl

namespace Action
variable (act : Action A)

-- push identity for relative array
theorem push_array (a : A) (s : List A) (i : ℤ) :
    (if i = 0 then some a else display s (i-1)) = display (a::s) i := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      have h : Int.ofNat (n+1) ≠ 0 := by
        exact fun g => Nat.succ_ne_zero n (Int.ofNat.inj g)
      have e : Int.ofNat (n+1) - 1 = Int.ofNat n := by change (↑(n+1) : ℤ) - 1 = n; omega
      rw [ite_eq_right h, e]; rfl
  | negSucc n =>
    have h : Int.negSucc n ≠ 0 := by omega
    have e : Int.negSucc n - 1 = Int.negSucc (n+1) := by omega
    simp [h, e, display]

theorem pop_array (a : A) (s : List A) (i : ℤ) :
    (if i + 1 = 0 then none else display (a::s) (i+1)) = display s i := by
  cases i with
  | ofNat n =>
    have h : Int.ofNat n + 1 = Int.ofNat (n+1) := rfl
    have e : Int.ofNat (n+1) ≠ 0 := by
        exact fun g => Nat.succ_ne_zero n (Int.ofNat.inj g)
    rw [h, ite_eq_right e]; rfl
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      have h : Int.negSucc (n+1) + 1 = Int.negSucc n := by omega
      have e : Int.negSucc n ≠ 0 := by omega
      simp [h, e, display]

theorem apply_stay {A' : Type} (T : Tape A') :
    T.apply (T.view 0, .stay) = T := by
  unfold Tape.apply
  simp only [TM.Move.shift, add_zero]
  have h : (fun i : ℤ => if i = 0 then T.view 0 else T.view i) = T.view := by
    funext i; split <;> simp_all
  rw [h]

theorem represent_perform (T : Tape (Option A)) (s : List A) (hs : T.view = display s) :
    let T' := T.apply (act.first (T.view 0))
    (T'.apply (act.second (T'.view 0))).view = display (act.perform s) := by
  cases act with
  | skip =>
    change ((T.apply (T.view 0, .stay)).apply (_, .stay)).view = display s
    simpa only [first, apply_stay] using hs
  | pop =>
    dsimp
    rw [show second (pop : Action A) = (fun top => (top, TM.Move.stay)) from rfl, apply_stay]
    cases s with
    | nil =>
      have e : T.view 0 = none := by rw [hs]; rfl
      rw [e, first, ← e, apply_stay]
      exact hs
    | cons a s =>
      have e : T.view 0 = some a := by rw [hs]; rfl
      funext i
      rw [e]
      simp only [perform, List.tail_cons, first, Tape.apply, TM.Move.shift, hs, pop_array]
  | push a =>
    funext i
    dsimp [perform, first, second, Tape.apply, TM.Move.shift]
    -- the first step wrote the same symbol and moved left
    simp only [add_zero, hs, show i + (-1 : ℤ) = i - 1 by omega]
    rw [ite_congr rfl (fun _ => rfl)
      (show ¬i = 0 → (if i - 1 = 0 then display s 0 else display s (i - 1)) =
        display s (i - 1) by
          intro _; split <;> simp_all)]
    exact push_array a s i
end Action

theorem simulate {m : Rule A Q I} {x y : Config A Q I} {n}
    (h : Trace (advance m) x n y) (T : I → Tape (Option A)) (he : faithful x.stack T) :
    ∃ T', faithful y.stack T' ∧
      Trace (TM.advance (toTM m)) ⟨.inl x.pc, T⟩ (2*n) ⟨.inl y.pc, T'⟩ := by
  induction h generalizing T with
  | nil z => exact ⟨T, he, by simpa using (Trace.nil (step := TM.advance (toTM m)) (TM.Config.mk (Sum.inl z.pc) T))⟩
  | @cons x u v n h _ ih =>
    cases hy : m x.pc (tops x) with
    | none => simp [advance, hy] at h
    | some y =>
      simp only [advance, hy, Option.map_some, Option.some.injEq] at h
      subst u
      have ht : (fun i => (T i).view 0) = tops x := by funext i; rw [he]; simp [tops]
      let T₁ : I → Tape (Option A) := fun i => (T i).apply ((y.2 i).first ((T i).view 0))
      let T₂ : I → Tape (Option A) := fun i => (T₁ i).apply ((y.2 i).second ((T₁ i).view 0))
      have h₁ : TM.advance (toTM m) ⟨.inl x.pc, T⟩ = some ⟨.inr y, T₁⟩ := by
        unfold TM.advance
        simp only [toTM, ht, hy, Option.map_some]
        simp [T₁]
      have h₂ : TM.advance (toTM m) ⟨.inr y, T₁⟩ = some ⟨.inl y.1, T₂⟩ := rfl
      obtain ⟨T', he', hr⟩ := ih T₂ fun i =>
        (y.2 i).represent_perform (T i) (x.stack i) (he i)
      refine ⟨T', he', ?_⟩
      rw [show 2*(1+n)=1+(1+2*n) by omega]
      exact Trace.cons h₁ (Trace.cons h₂ hr)

theorem simulate_halt {m : Rule A Q I} {x : Config A Q I}
    (h : advance m x = none) {T} (he : faithful x.stack T) :
    TM.advance (toTM m) ⟨.inl x.pc, T⟩ = none := by
  cases hy : m x.pc (tops x) with
  | some y => simp [advance, hy] at h
  | none =>
    have ht : (fun i => (T i).view 0) = tops x := by funext i; rw [he]; simp [tops]
    simp [TM.advance, toTM, ht, hy]

end SM

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_TMProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Prog
variable {A : Type}

/-- Injective substitution of registers in a program. -/
noncomputable def rename (j : ℕ → ℕ) (p : Prog A) : Prog A :=
  match p with
  | .pass => .pass
  | .push i x => .push (j i) x
  | .pop i => .pop (j i)
  | .look i c => .look (j i) (fun v => rename j (c v))
  | .join c d => .join (rename j c) (rename j d)
  | .tie c => .tie (rename j c)
  | .again i => .again i

/-- Replace all renamed registers in w via the old register assignment r. This def
is for reasoning; it's not a machine operation. -/
noncomputable def paint (j : ℕ → ℕ) (r w : Reg A) : Reg A :=
  open Classical in fun i => if h : ∃ l, i=j l then r (choose h) else w i

end Prog

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Task
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send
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

-- avoid issue renamed env isn't arbitrary: run with original env = []; Run has weaken-outer lemma.
theorem append_scope {A : Type} (k : Scope A) {env : Scope A} {c r n t}
    (h : Prog.Run env c r n t) : Prog.Run (env++k) c r n t := by
  induction h with
  | pass => exact .pass
  | push => exact .push
  | pop => exact .pop
  | look _ ih => exact .look ih
  | join _ _ ih jh => exact .join ih jh
  | tie _ ih => exact .tie ih
  | @again G i b r n s e _ ih =>
    have hlen : i < G.length := by
      by_contra! hf
      simp [List.getElem?_eq_none (by omega : G.length ≤ i)] at e
    refine .again (i := i) (by rw [List.getElem?_append_left hlen, e]) ?_
    simpa [List.drop_append, Nat.sub_eq_zero_of_le (Nat.le_of_lt hlen)] using ih

theorem Fits.weaken {env c r t n} (h : Fits env c r t n) (d : Env) :
    Fits (env++d) c r t n := by
  obtain ⟨x,e,h⟩ := h
  exact ⟨x,e,append_scope d h⟩

namespace Task
variable {b b' : X → ℕ} {p q r : X → Tree}

theorem make (c : Cmd) (C : ℕ)
    (h : ∀ x, Fits.value [] c 0 (p x) (q x) (C*(b x+1))) : Task b p q :=
  ⟨c,C,fun x env r => by simpa using ((h x r).weaken env)⟩

end Task

export Codec (send)

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Zip
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code.Task
variable {X : Type*}

noncomputable def splitBody : Cmd :=
  -- return g stream on 0 and f stream on 1
  splitRoot 0 (fun _ => .join (give 0 false) (give 1 false))
  <| splitRoot 0 (fun _ => .pass) <|
    .join (move 0 4 2) <| -- left parked on 4
    .join (move 0 3 2) <| -- right parked on 3
    .join (.again 0) <|
      -- result lists on 0,1 (from recursion), above parked heads. Can't access f head on 1!
      -- need park f on separate fixed stack 4, not 1.
      .join (move 4 1 2) <| .join (move 3 0 2) <| .join (pack 1) (pack 0)

theorem unzipTrees (f g : X → Tree) :
    Task (fun l : List X => (forest (fun x => .fork (f x) (g x)) l).count)
      (fun l => forest (fun x => .fork (f x) (g x)) l)
      (fun l => .fork (forest f l) (forest g l)) := by
  let j := fun x => Tree.fork (f x) (g x)
  let b := splitBody
  refine ⟨(Prog.tie b).join ((move 1 0 2).join (pack 0)),190,fun l E r => ?_⟩
  change Fits _ _ (pile 0 (forest j l) r) _ (190*((forest j l).count+1))
  suffices hs : Fits (b::E) b (pile 0 (forest j l) r)
      (pile 1 (forest f l) (pile 0 (forest g l) r)) (125*(forest j l).count) by
    refine (hs.tie.join ((fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide)
      (forest f l) E _).join (fits_pack _ _ _ _ _))).mono ?_
    have hh : (forest f l).count ≤ (forest j l).count := by
      clear hs
      induction l with
      | nil => rfl
      | cons x l ih =>
        simp only [j,forest_cons,Tree.count]; dsimp only [j] at ih; omega
    omega
  let env := b::E
  induction l generalizing r with
  | nil =>
    have hu := (fits_give false r 0 env).join (fits_give false _ 1 env)
    refine (fits_bit (c := fun _ => _) (b:=false) hu).mono (by simp [Tree.count])
  | cons x l ih =>
    have h₁ := fits_move (i:=0) (j:=4) (u:=2) (by decide) (by decide) (f x) env
      (pile 0 (g x) (pile 0 (forest j l) r))
    have h₂ := fits_move (i:=0) (j:=3) (u:=2) (by decide) (by decide) (g x) env
      (pile 0 (forest j l) (pile 4 (f x) r))
    rw [pile_comm 4 _ _ 0 _ (by decide), pile_comm 4 _ r 0 _ (by decide)] at h₁
    rw [pile_comm 3 _ _ 0 _ (by decide)] at h₂
    have he := ih (pile 3 (g x) (pile 4 (f x) r))
    have h₃ := fits_move (i:=4) (j:=1) (u:=2) (by decide) (by decide) (f x) env
      (pile 1 (forest f l) (pile 0 (forest g l) (pile 3 (g x) r)))
    rw [pile_comm 4 _ _ 1 _ (by decide),
        pile_comm 4 _ _ 0 _ (by decide),
        pile_comm 4 _ r 3 _ (by decide)] at h₃
    have h₄ := fits_move (i:=3) (j:=0) (u:=2) (by decide) (by decide) (g x) env
      (pile 1 (f x) (pile 1 (forest f l) (pile 0 (forest g l) r)))
    -- commute input 3 past 1,1,0 and output 0 past 1,1
    rw [pile_comm 3 _ _ 1 _ (by decide), pile_comm 3 _ _ 1 _ (by decide),
      pile_comm 3 _ _ 0 _ (by decide), pile_comm 0 (g x) _ 1 _ (by decide),
      pile_comm 0 (g x) _ 1 _ (by decide)] at h₄
    have h₅ := fits_pack (f x) (forest f l) (pile 0 (g x) (pile 0 (forest g l) r)) 1 env
    have h₆ := fits_pack (g x) (forest g l) (pile 1 (Tree.fork (f x) (forest f l)) r) 0 env
    rw [pile_comm 0 (forest g l) r 1 _ (by decide), pile_comm 0 (g x) _ 1 _ (by decide),
        pile_comm 0 (.fork ..) r 1 _ (by decide)] at h₆
    have hc := h₁.join (h₂.join ((Fits.again0 he).join (h₃.join (h₄.join (h₅.join h₆)))))
    exact (fits_pair (fits_pair hc)).mono (by simp only [forest_cons,j,Tree.count]; omega)

end Code.Task

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Itinerary
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Circuit
variable {W L A : Type}

noncomputable def toll [AddMonoid A] (b : L → L → A) : L → List L → A
| _, [] => 0
| i, e::t => b i e + toll b e t

end Net.Circuit

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Count
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Motif

-- savings even with bit opening allowance and phase larger number of centers
noncomputable def radix : ℕ := 1000000
noncomputable def sigma : ℝ := 1-(1:ℝ)/(2^64)
theorem sigma_range : 0 < sigma ∧ sigma < 1 := by norm_num [sigma]
end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Reward
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Triple
open Finset Matrix
variable {J R : Type} [Fintype J] [DecidableEq J] [CommRing R]

theorem double (r : ZMod 2) : r+r=0 := by
  rw [← two_mul, show (2:ZMod 2)=0 by decide, zero_mul]

end Net.Triple

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Repeat
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code.Task
variable {X : Type*}

/-- Suspension protocol for recursion tasks on `X`:
* Stop with the answer,
* loop on a new query of the same task,
* or push a parked tree z, compute the answer on a child, then pair
(answer, z) and loop on that as a fresh query.
Parking a tree for this protocol (and combining with or stripping the resulting
pairs) uses the tail below the active value and costs a *constant*, independent of
the parked or active sizes. It is the *producer* of z and the rest of the arguments
that must usually charge linear time for the parts it computes/traverses.
-/
inductive Event (X : Type*)
  | done
  | jump (next : X)
  | ask (child : X) (z : Tree) (next : X)

namespace Event

noncomputable def signal (p f : X → Tree) (x : X) : Event X → Tree
  | done => .fork (.atom false) (f x)
  | jump y => .fork (.atom true) (.fork (.atom false) (p y))
  | ask y z _ => .fork (.atom true) (.fork (.atom true) (.fork (p y) z))

/-- Consistency of responses. -/
noncomputable def sound (p f : X → Tree) (x : X) : Event X → Prop
  | done => True
  | jump k => f k=f x
  | ask y z k => f k=f x ∧ p k=.fork (f y) z

noncomputable def more (b : X → ℕ) : Event X → ℕ
  | done => 0
  | jump k => b k
  | ask y _ k => b y+b k

end Event

noncomputable def askCode : Cmd :=
  splitRoot 0 (fun _ => .pass) (.join (.again 0) (.join (pack 0) (.again 0)))

noncomputable def decodeBit (c d : Cmd) : Cmd :=
  splitRoot 0 (fun _ => .pass) (splitRoot 0 (fun i => bif i then d else c) .pass)

theorem fits_decodeBit {b : Bool} {x y : Tree} {r env n} {c d : Cmd}
    (h : Fits env (bif b then d else c) (pile 0 x r) (pile 0 y r) n) :
    Fits env (decodeBit c d) (pile 0 (.fork (.atom b) x) r) (pile 0 y r) (n+4+4) :=
  fits_pair (fits_bit h)

noncomputable def stackBody (step : Cmd) : Cmd :=
  .join step <| decodeBit .pass <| decodeBit (.again 0) askCode

theorem bc_p0 {C D a b m : ℕ} (h : a+1+m ≤ b) (e : C+29 ≤ D) :
    C*(a+1)+D*m+29 ≤ D*b := by
  have h₁ : D * (a+1+m) ≤ D*b := Nat.mul_le_mul_left _ h
  have h₂ : (C+29)*(a+1) ≤ D*(a+1) := Nat.mul_le_mul_right _ e
  rw [Nat.add_mul] at h₂
  rw [Nat.mul_add] at h₁
  omega

theorem loop {a b : X → ℕ} {p f : X → Tree} (g : X → Event X)
    (h : Task a p fun x => Event.signal p f x (g x)) (hg : ∀ x, Event.sound p f x (g x))
    (ht : ∀ x, a x+1+Event.more b (g x) ≤ b x) : Task b p f := by
  obtain ⟨c,C,h⟩ := h
  let D := C+29
  let m := stackBody c
  refine ⟨.tie m,D+1,fun x E r => ?_⟩
  suffices hh : ∀ (x : X), Fits.value (m::E) m 0 (p x) (f x) (D*b x) from
    (Fits.tie (hh x r)).mono (by simp only [D,Nat.add_mul,Nat.one_mul,Nat.mul_add]; omega)
  intro i
  -- strong induction on budget
  suffices h' : ∀ n : ℕ, ∀ x, b x=n → Fits.value (m::E) m 0 (p x) (f x) (D*b x) by
    exact h' (b i) i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y ey w
    subst n
    have ha := h y (m::E) w
    -- reduce signal, sound and more together
    dsimp only at ha
    cases he : g y with
    | done =>
      have ht := ht y
      rw [he] at ha ht
      dsimp [Event.signal,Event.more] at ha ht
      exact (ha.join (fits_decodeBit (b := false) (c := Prog.pass) (Fits.pass _))).mono
        (Nat.le_trans (by omega : C*(a y+1)+ (1+4+4)+2 ≤ C*(a y+1)+D*0+29) (bc_p0 ht (Nat.le_refl _)))
    | jump k =>
      have eg := hg y
      have et := ht y
      rw [he] at ha eg et
      dsimp [Event.signal,Event.sound,Event.more] at ha eg et
      have hk := ih (b k) (by omega) k rfl w
      rw [eg] at hk
      refine (ha.join (fits_decodeBit (b := true) (d := _)
        (fits_decodeBit (b := false) (c := Prog.again 0) (Fits.again0 hk)))).mono
          (Nat.le_trans (by omega) (bc_p0 (D := D) et (Nat.le_refl _)))
    | ask k z j =>
      have eg := hg y
      have et := ht y
      rw [he] at ha eg et
      dsimp [Event.signal,Event.sound,Event.more] at ha eg et
      have hk := ih (b k) (by omega) k rfl (pile 0 z w)
      have hj := ih (b j) (by omega) j rfl w
      rw [eg.2, eg.1] at hj
      have he := (Fits.again0 hk).join ((fits_pack _ _ _ _ _).join (Fits.again0 hj))
      refine (ha.join (fits_decodeBit (b := true) (fits_decodeBit (b := true)
        (d := askCode) (fits_pair he)))).mono ?_
      have hp := bc_p0 (D := D) et (Nat.le_refl _)
      simp only [Nat.mul_add] at hp ⊢
      omega

end Code.Task

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Lens
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
/-! Math interface. Lens orders a selected address relative to the
contiguous tape address Ω. Does not by itself encode any complexity assumptions. -/
open Matrix Finset

namespace Optic
variable {A B O I K J L M R : Type}

/-- Move entries by an address permutation. -/
noncomputable def travel (e : O ≃ O) (x : O→A) : O→A :=
  x ∘ e.symm

theorem completed (e : O ≃ O) (x : O→A) (i : O) :
    travel e x (e i) = x i := by simp [travel]
theorem succession (d e : O ≃ O) (x : O→A) :
    travel d (travel e x) = travel (e.trans d) x := rfl

end Optic
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Header
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task

namespace Regime
variable {X Y Z : Type*} (r : Regime X)

variable {r}

-- Can run all polynomial allowances under a "wide" regime where arbitrary powers
-- absorbed by the given budget. Often holds asymptotically due suffix. Else use
-- fat allowance
noncomputable def ripe (w : X→ℝ) :=
  (∀x,1≤w x) ∧ ∀ n : ℕ, ∃ C : ℕ, ∀ i, ((r.scale i+1:ℕ)^n:ℕ) ≤ (C:ℝ)*w i

end Regime
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Thread
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims
variable {X J : Type}
  [DecidableEq J]
  {n : ℕ}
  (f : J ≃ Fin n)
noncomputable def fromOrder (X : Type) : (Fin n → X) ≃ (J→X) where
  toFun w := w ∘ f
  invFun w := w ∘ f.symm
  left_inv w := by ext; simp
  right_inv w := by ext; simp
omit [DecidableEq J] in
@[simp] theorem use_f (w : J→X) (q : Fin n) :
    (fromOrder f X).symm w q=w (f.symm q) := rfl

end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Pleat
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims
variable {X J : Type}

variable {m n : ℕ}

noncomputable def place_ (f : J≃Fin m) (n : ℕ) : J × Fin n ≃ Fin (n*m) :=
  ((f.prodCongr (Equiv.refl _)).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm m n))
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Oracle
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Prog
variable {X Y Z : Type*}
noncomputable def Meter (env : Env) (c : Cmd) (p q : Deck) (w : ℝ) :=
  ∃ n : ℕ, (n:ℝ) ≤ w ∧ Fits env c p q n
namespace Meter
variable {env : Env} {a b : Cmd} {p q r} {w u : ℝ}
theorem mono (e : Meter env a p q w) (h : w ≤ u) : Meter env a p q u := by
  obtain ⟨n,d,e⟩ := e; exact ⟨n,d.trans h,e⟩
theorem cast {n} (e : Fits env a p q n) : Meter env a p q n := ⟨n,le_rfl,e⟩
theorem join (i : Meter env a p q w) (h : Meter env b q r u) :
    Meter env (.join a b) p r (w+u+2) := by
  obtain ⟨n,d,i⟩ := i; obtain ⟨k,e,h⟩ := h
  exact ⟨_,by push_cast <;> linarith,i.join h⟩
theorem opened {i x y f w r} (h : Meter env a (pile i x (pile i y r)) q w) :
    Meter env (splitRoot i f a) (pile i (.fork x y) r) q (w+4) := by
  obtain ⟨n,e,d⟩ := h; exact ⟨_,by push_cast <;> linarith,fits_pair d⟩
theorem tagged {i r a} {f : Bool → Cmd} (h : Meter env (f a) r q w) :
    Meter env (splitRoot i f b) (pile i (.atom a) r) q (w+4) := by
  obtain ⟨n,e,d⟩ := h; exact ⟨_,by push_cast <;> linarith,fits_bit d⟩
end Meter
structure Oracle (X : Type*) where
  fare : X → ℝ
  query : X → Tree
  reply : X → Tree

noncomputable def Oracle.reserve (o : Oracle X) (l : List X) := (l.map o.fare).sum
@[simp] theorem Oracle.cat (o : Oracle X) (l r : List X) :
    o.reserve (l++r)=o.reserve l + o.reserve r := by simp [Oracle.reserve]

noncomputable def Acc (env : Env) (c : Cmd) (p q : Tree) (m : ℝ) :=
  ∀ r, Meter env c (pile 0 p r) (pile 0 q r) m

/-- In-scope procedure using a bounded list of calls to growing-time procedure;
'local time' excludes exactly call time, but includes .again overhead. Lists are
multisets for this purpose. All passed commands MUST execute with foreign ancestor
env; all Fits-based algorithms carrying ∀env proof can thus be run without change. -/
structure Tunnel (o : Oracle X) (w : Y → ℝ) (allow : Y → List X) (p q : Y → Tree) : Prop where
  pos : ∀ x, 1≤w x
  build :
    ∃ (c : Cmd) (K : ℕ), ∀ (x : Y) (parent : Cmd) (env : Env) (D : ℕ),
      (∀ y∈allow x, Acc (parent::env) parent (o.query y) (o.reply y) ((D:ℝ)*o.fare y)) →
        Acc (parent::env) c (p x) (q x) ((K:ℝ)*w x + (D:ℝ)*o.reserve (allow x))
namespace Tunnel
variable {o : Oracle X} {w u : Y → ℝ} {a b : Y → List X} {p q r : Y → Tree}

theorem slide (h : Tunnel o w a p q) (f : Z → Y) :
    Tunnel o (w ∘ f) (a ∘ f) (p ∘ f) (q ∘ f) := by
  obtain ⟨e,c,K,u⟩ := h
  exact ⟨fun _ => e _, c,K,fun _ => u _⟩

theorem join (f : Tunnel o w a p q) (g : Tunnel o w b q r) :
    Tunnel o w (fun i => a i ++ b i) p r := by
  obtain ⟨d,c,K,h⟩ := f
  obtain ⟨_,m,U,z⟩ := g
  refine ⟨d,.join c m,K+U+2,fun x par E D allow j => ?_⟩
  have e := (h x par E D (fun y hy => allow y (List.mem_append.mpr (.inl hy))) j).join
    (z x par E D (fun y hy => allow y (List.mem_append.mpr (.inr hy))) j)
  apply e.mono
  rw [Oracle.cat]; push_cast; have := d x; linarith

theorem summon (f : Y → X) (d : ∀ x,1≤w x) :
    Tunnel o w (fun x => [f x]) (o.query ∘ f) (o.reply ∘ f) := by
  refine ⟨d,.again 0,2,fun x par E D q j => ?_⟩
  obtain ⟨n,h,v⟩ := q (f x) (by simp) j
  apply (Meter.cast v.again0).mono
  simp [Oracle.reserve]
  have := d x; linarith

theorem surround (h : Tunnel o w a p q) (l : Y → Tree) :
    Tunnel o w a (fun x => Tree.fork (p x) (l x)) (fun x => Tree.fork (q x) (l x)) := by
  obtain ⟨i,c,K,g⟩ := h
  refine ⟨i,splitRoot 0 (fun _ => .pass) (.join c (pack 0)),K+12,fun x par env D t j => ?_⟩
  apply (Meter.opened ((g x par env D t _).join (Meter.cast (fits_pack ..)))).mono
  push_cast; have := i x; linarith

theorem fork (d : Y→Bool) (h : Tunnel o (fun x : {x // d x=false} => w x) (fun x => a x)
      (fun x => p x) (fun x => q x))
    (g : Tunnel o (fun x : {x // d x=true} => w x) (fun x => a x) (fun x => p x) (fun x => q x)) :
    Tunnel o w a (fun x => .fork (.atom (d x)) (p x)) q := by
  obtain ⟨i,c,K,h⟩ := h
  obtain ⟨j,m,V,g⟩ := g
  have e (x : Y) : 1 ≤ w x := by cases d' : d x <;> first | exact i ⟨x,d'⟩ | exact j ⟨x,d'⟩
  refine ⟨e,splitRoot 0 (fun _ => .pass) (splitRoot 0 (fun i => bif i then m else c) .pass),
    K+V+8,fun x par env D t s => ?_⟩
  cases d' : d x
  · apply (Meter.opened (Meter.tagged (f:=fun i => bif i then m else c)
      (a:=false) (h ⟨x,d'⟩ par env D t s))).mono
    dsimp only; push_cast; have := e x
    have : 0≤(V:ℝ)*w x := mul_nonneg (by positivity) (by linarith)
    linarith
  apply (Meter.opened (Meter.tagged (f:=fun i => bif i then m else c) (a:=true)
    (g ⟨x,d'⟩ par env D t s))).mono
  dsimp only; push_cast; have := e x
  have : 0≤(K:ℝ)*w x := mul_nonneg (by positivity) (by linarith)
  linarith

end Tunnel
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Binary
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
variable {I : Type}
namespace Tunnel
variable {f s : I→ℝ} {p q t : I→Tree}
variable (nest : I→ Option (I × I))

noncomputable def wing (p q t : I→Tree) (i:I) : Tree :=
  match nest i with
  | .none => q i
  | .some (x,y) => .fork (p x) (.fork (p y) (t i))
noncomputable def crest (p q t : I→Tree) (i:I) :=
  Tree.fork (Tree.atom (nest i).isSome) (wing nest p q t i)
structure Twins (nest : I→ Option (I×I)) where
  main : I
  x : I
  y : I
  agree : nest main=some (x,y)

noncomputable def issue (b : Twins nest) (p t : I→Tree) :=
  Tree.fork (p b.x) (.fork (p b.y) (t b.main))

end Tunnel
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fix_Roster
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fix
open Code

variable {A B : Type}
noncomputable def leaf {Y : Type} [DecidableEq Y] (y : Y) (i : Y × A) :=
  if i.1=y then [i.2] else []
end Fix

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Padding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open _root_.OAI.Computability.IntegerMultiplication.Code.Task

theorem aligned (n : ℕ) (l : Tally) :
    alignment n l ≤ n ∧ (n+1) ∣ l.length + alignment n l := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [next,List.length_cons]
    split
    next eq =>
      rw [eq, Nat.add_zero] at ih
      exact ⟨le_rfl,(show n+1 ∣ l.length+(n+1) from Nat.dvd_add ih.2 (dvd_refl _)) |> fun v =>
        (by rwa [Nat.add_assoc,Nat.add_comm 1])⟩
    next ne => exact ⟨(Nat.sub_le ..).trans ih.1,by rw [show l.length+1+(alignment n l-1)=l.length+alignment n l by omega]; exact ih.2⟩

noncomputable def charge (n : ℕ) (l : Tally) :=
  if alignment n l=0 then n else 0

noncomputable def dial (z : Tally × Tally) :=
  tally (alignment z.2.length z.1)
-- maybe calculate if needed
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Port_Token
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Interpreting finitely many rational constants in Z/q^e.
A ticket uses any denominator unit at the given modulus. -/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Port
variable {R : Type} [CommRing R]

noncomputable def Token (t : ℚ) (v : R) :=
  ∃ d u : ℤ, IsUnit (d:R) ∧ (d:R)*v=(u:R) ∧ (d:ℚ)*t=u
namespace Token
variable {t s : ℚ} {v w : R}
theorem unique (h : Token t v) (e : Token t w) : v=w := by
  obtain ⟨a,b,x,f,g⟩ := h; obtain ⟨c,d,y,i,j⟩ := e
  have hh : a*d=c*b := by
    have : (a:ℚ)*d=(c:ℚ)*b := by rw [← g, ← j,mul_left_comm]
    exact_mod_cast this
  apply (IsUnit.mul_right_inj (x.mul y)).mp
  calc
   _ = (c:R)*((a:R)*v) := by ring
   _ = (a:R)*((c:R)*w) := by rw [i,show (a:R)*v=b from f,← Int.cast_mul,← hh]; simp
   _ = _ := by ring

theorem whole (a : ℤ) : Token (↑a) (↑a:R) :=
  ⟨1,a,by simp⟩
protected theorem nat (a : ℕ) : Token (a:ℚ) (a:R) := by exact_mod_cast (whole (R:=R) (a:ℤ))
protected theorem unit : Token 1 (1:R) := by simpa using (whole (R:=R) 1)
protected theorem zero : Token 0 (0:R) := by simpa using (whole (R:=R) 0)
protected theorem add (h : Token t v) (e : Token s w) : Token (t+s) (v+w) := by
  obtain ⟨a,b,x,f,g⟩ := h; obtain ⟨c,d,y,i,j⟩ := e
  refine ⟨a*c,c*b+a*d, by rw [Int.cast_mul]; exact x.mul y,?_,?_⟩
  · calc
     _ = (c:R)*((a:R)*v)+(a:R)*((c:R)*w) := by push_cast <;> ring
     _ = _ := by rw [f,i]; push_cast; rfl
  calc
   _ = (c:ℚ)*((a:ℚ)*t)+(a:ℚ)*((c:ℚ)*s) := by push_cast <;> ring
   _ = _ := by rw [g,j]; push_cast; rfl
protected theorem mul (h : Token t v) (e : Token s w) : Token (t*s) (v*w) := by
  obtain ⟨a,b,x,f,g⟩ := h; obtain ⟨c,d,y,i,j⟩ := e
  refine ⟨a*c,b*d, by rw [Int.cast_mul]; exact x.mul y,?_,?_⟩
  · calc
     _ = ((a:R)*v)*((c:R)*w) := by push_cast <;> ring
     _ = _ := by rw [f,i]; push_cast; rfl
  calc
   _ = ((a:ℚ)*t)*((c:ℚ)*s) := by push_cast <;> ring
   _ = _ := by rw [g,j]; push_cast; rfl
protected theorem neg (h : Token t v) : Token (-t) (-v) := by
  obtain ⟨a,b,x,f,g⟩ := h
  exact ⟨a,-b,x,by simp [f],by simp [g]⟩
protected theorem sub (h : Token t v) (e : Token s w) : Token (t-s) (v-w) := by
  simpa [sub_eq_add_neg] using h.add e.neg

theorem inv (h : Token t v) (u : Rˣ) (hv : ↑u=v) (ht : t≠0) : Token (t⁻¹) ((↑u⁻¹:R)) := by
  subst v
  obtain ⟨a,b,x,f,g⟩ := h
  refine ⟨b,a,f ▸ x.mul u.isUnit,?_,?_⟩
  · rw [← f,mul_assoc,Units.mul_inv, mul_one]
  rw [← g,mul_assoc,mul_inv_cancel₀ ht,mul_one]

end Token
end Port

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Port_Specialize
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Port
open Finset
noncomputable section

theorem eventually (s : Finset ℚ) :
    ∃ p, p.Prime ∧ 2<p ∧ ∀ x ∈ s, (x:ℚ).den<p ∧ x.num.natAbs<p := by
  let top := ∑ x∈s, (x.den+x.num.natAbs)
  obtain ⟨p,h,u⟩ := Nat.exists_infinite_primes (3+top)
  refine ⟨p,u,by omega,fun x hx => ?_⟩
  have : x.den+x.num.natAbs ≤ top := Finset.single_le_sum (f:=fun x : ℚ => x.den+x.num.natAbs) (fun _ _ => Nat.zero_le _) hx
  omega
end
end Port

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Arrivals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims Adic Port Code
variable {I : Type} {q : ℕ} [NeZero q] (hq : 2 ≤ q)
variable {r : Regime I} {l : I→ℕ}

variable (j : I→ℕ)
  {A : I→Type}
variable {P G B : I→Tape}
include hq

/-- translation of the later element in a pair, controlled by the first -/
noncomputable def slideOver {X Y : Type} (k : X→Y≃Y) : (X × Y) ≃ X × Y where
  toFun v := (v.1,k v.1 v.2)
  invFun v := (v.1,(k v.1).symm v.2)
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Horizon
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims Optic IntegerMultiplication.Port Adic Net
open Matrix
variable {J : Type} [DecidableEq J] [Fintype J] {p j : ℕ} [NeZero p] {P G B : Tape}

noncomputable section

-- pullback of VALUES by address actions.
noncomputable def ship {O R : Type} (z : Equiv.Perm O) : (O→R) ≃ (O→R) where
  toFun := travel z
  invFun := travel z.symm
  left_inv f := by ext i; simp [travel]
  right_inv f := by ext i; simp [travel]

end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Network
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Net IntegerMultiplication.Port Matrix Finset Strip Optic Dims Adic
variable (J W L : Type) [DecidableEq J] [Fintype J] [Fintype W]
noncomputable abbrev dim (T : Type) [Fintype T] := Fintype.card T
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Canal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Net Strip Dims Adic Code Port Optic
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W]
variable {p : ℕ} [NeZero p] {discount : ℝ} {k : I→ℕ}
variable {r : Regime I}
variable (c : I→ℕ)

noncomputable abbrev totalLoom := fun i => c i * dim W ^ (k i+1)
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Mint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Code Strip
variable (b : ℕ)

theorem growth {I} (s : I→ℕ) (k : I→ℕ) (D : ℕ)
    (h : Dom s (fun i => D^k i)) (e : 2≤D) :
    Dom s (fun i => b^k i) := by
  -- b ≤ D^b
  have hi : ∀ i : ℕ, i ≤ D^i := by
    intro i; induction i with
    | zero => simp
    | succ i hi =>
      have t := Nat.one_le_pow i D (by omega)
      rw [pow_succ]
      have c := Nat.mul_le_mul_left (D^i) e
      omega
  apply (h.pow b).mono
  intro i
  rw [← pow_mul, Nat.mul_comm (k i), pow_mul]
  exact Nat.pow_le_pow_left (hi b) _
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Decompose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Strip
variable (D : ℕ) (d : 2 ≤ D)
noncomputable abbrev Finger (D : ℕ) := Fin D
noncomputable def begin0 : Finger D := ⟨0,by omega⟩
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Altitude
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Strip Adic
variable (q : ℕ) [NeZero q] (h : 2≤q)
noncomputable def scaleUnit : Fin q := ⟨1,h⟩
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Power
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Code Strip Adic Loom Net
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] {p : ℕ} [NeZero p]
variable {discount : ℝ}
  {r : Regime I}
  (k : I→ℕ)
variable {A : I→Type}
noncomputable section

variable {l : I→ℕ}
variable (c : I→ℕ)
noncomputable def gust (m : ℕ) (τ : ℝ) (i : I) := ((m:ℝ)^τ)^(k i)
theorem mild (m : ℕ) (z : 1≤ m) (h : 0≤discount) (i : I) :
    1 ≤ gust k m discount i :=
  one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast z) h)

end
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Orbit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Strip Dims Loom Code Adic
variable {I J W L X : Type} [DecidableEq J] [Fintype J] [Fintype W]
variable {p : ℕ} [NeZero p] {τ : ℝ} {r : Regime I}
variable (s G B : I→Tape) (t : I→ℕ)
noncomputable section

noncomputable abbrev modes := fun i : I => ((t i+1:ℕ):ℝ)^τ
theorem belly (h : 0≤τ) (i:I) : 1 ≤ modes (τ:=τ) t i :=
  Real.one_le_rpow (by push_cast <;> simp) h
end
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Profile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code _root_.OAI.Computability.IntegerMultiplication.Fix
variable {I J O T K B A C X : Type}
noncomputable def intercept [DecidableEq I] (t : O → I) (i : I) (v : O→X) :=
  fun x:O => if t x = i then [v x] else []
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Direct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fix
open Strip Code Optic
variable {O A B X : Type} [DecidableEq X] [Codec A]

variable (q : X≃X)
  (bad : X→Bool)
variable (f : O→A)
-- correction support-only if external x good
variable (S : ∀ x,bad x=false → q x=x)
include S
omit [DecidableEq X] in
theorem invert x (h : bad x=false) : q.symm x=x := by
  apply q.injective
  simpa only [Equiv.apply_symm_apply] using (S x h).symm
omit [DecidableEq X] in
theorem tail_works x : bad (q x)=bad x := by
  cases e : bad x
  · rw [S x e,e]
  cases h: bad (q x)
  · have t := invert q bad S _ h
    rw [Equiv.symm_apply_apply] at t
    rw [← t,e] at h
    contradiction
  rfl

end Fix

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Dance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
noncomputable abbrev Twirl := ℤ × ℤ
-- branch name update on right (true)
structure Turn where
  wing : Bool
  test : ℤ
  shift : ℤ
deriving DecidableEq

noncomputable def compare_ (t : Turn) (c k : ℤ) := if c=1 ∧ k%2=t.test then t.shift else 0
noncomputable def dance (t : Turn) (c : ℤ) (x : Twirl) : Twirl :=
  bif t.wing then (x.1,x.2+compare_ t c x.1) else (x.1+compare_ t c x.2,x.2)
noncomputable def order : List Turn := [
  ⟨false,0,-1⟩,⟨true,0,-1⟩,⟨false,0,1⟩,⟨true,0,1⟩,
  ⟨true,1,1⟩,⟨false,1,1⟩,⟨true,1,-1⟩,⟨false,1,-1⟩]
noncomputable abbrev ball (c : ℤ) (x : Twirl) (o : List Turn) :=
  o.foldl (fun x a => dance a c x) x
theorem all (c u v : ℤ) :
    ball c (u,v) order = (if c=1 then u+(1-2*(u%2)) else u,v) := by
  by_cases e:c=1
  · subst c
    have x : u%2=0 ∨ u%2=1 := by omega
    have y : v%2=0 ∨ v%2=1 := by omega
    rcases x with x|x <;> rcases y with y|y
    all_goals
      simp only [ball,order,List.foldl_cons,List.foldl_nil,dance,Bool.cond_false,Bool.cond_true,
        compare_,ite_true, if_true,true_and]
      -- omega explosions? rewrite ite cond %2 normalized add_mod %2. simp
      simp [Int.add_emod,x,y]
  · simp [ball,order,dance,compare_,e]
theorem safe (t : Turn) (h : t∈order) : -1≤t.shift ∧ t.shift≤1 := by
  simp only [order,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with v|v|v|v|v|v|v|v <;> subst t <;> decide

theorem moves (c k : ℤ) (t : Turn) (h : t∈order) :
    -1 ≤ compare_ t c k ∧ compare_ t c k ≤ 1 := by
  unfold compare_
  split
  · exact safe t h
  omega

-- within length bound
theorem stretch (o : List Turn) (h : ∀ t∈o,t∈order) (c : ℤ) (u w : ℤ) :
    let v := ball c (u,w) o
    (u-o.length≤v.1 ∧ v.1≤u+o.length) ∧
      (w-o.length≤v.2 ∧ v.2≤w+o.length) := by
  dsimp only
  induction o generalizing u w with
  | nil => simp [ball]
  | cons x l ih =>
    simp only [ball,List.foldl_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    obtain ⟨a,b,e⟩ : ∃ (a b : ℤ), dance x c (u,w)=(a,b) := ⟨_,_,rfl⟩
    rw [e]
    have m := ih (fun t y => h t (List.mem_cons_of_mem _ y)) a b -- ..
    have v : u-1 ≤ a ∧ a≤u+1 ∧ w-1≤b ∧ b ≤ w+1 := by
      rw [dance] at e
      cases t:x.wing <;> rw [t] at e
      all_goals
        injection e with l r
        try dsimp only at l r
        first | have h := moves c u x (h x List.mem_cons_self); omega
              | have h := moves c w x (h x List.mem_cons_self); omega
    change (u-(_+1)≤(ball c (a,b) l).1 ∧ _ ) ∧
      (w-(_+1)≤(ball c (a,b) l).2 ∧ _)
    unfold ball at *
    omega
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Sequence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Adic Strip Dims Loom IntegerMultiplication.Port
variable {H L i : ℕ}
-- maybe cap ordering avoid Loom.Where.cap
noncomputable abbrev Span (R : Type) (i : ℕ) := Fin i → R -- Span collision open Port
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Prob
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Strip.Dims Adic Finset
-- low margin test. excludes 4 guard values each side.
variable {H L i n : ℕ}

-- conditional count through cart decomp
theorem projected {A U V : Type} [Fintype A] [Fintype U] [Fintype V]
    (e : A ≃ U × V) (p : U → Prop) [DecidablePred p] :
    (univ.filter fun a : A => p (e a).1).card * Fintype.card U =
      ((univ : Finset U).filter p).card * Fintype.card A := by
  classical
  rw [Fintype.card_congr e,Fintype.card_prod]
  have u : (univ.filter fun a : A => p (e a).1).card =
      (((univ : Finset U).filter p) ×ˢ (univ:Finset V)).card := by
    apply Finset.card_equiv e; intro; simp
  rw [u,card_product,Finset.card_univ]
  ring

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Offset
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Adic Code
variable {H L i : ℕ}
noncomputable def coin (t : Turn) (s : Fin 2 × Fin 2) : Fin 2 :=
  if (s.1.val:ℤ)=1 ∧ (s.2.val:ℤ)=t.test then 1 else 0

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Invalid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
noncomputable def arity (l : List Bool) := l.any id
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Tags
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Code Strip Adic
variable {H L i : ℕ}

noncomputable def title (p : Fin 2) : Bool := decide (p=1)

theorem title_identify : Function.Injective title := by
  intro a b; fin_cases a <;> fin_cases b <;> decide

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Binary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Strip Loom Code Dims Adic
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] {p : ℕ}
variable [NeZero p]
  {τ : ℝ}
variable {n M : I→ℕ}
noncomputable section
theorem magnify (h : 0<τ) (hf : τ≤1)
    (hx : ∀ i,n i ≤ M i+1) :
    ∀ i,modes (τ:=τ) n i ≤ 2*modes (τ:=τ) M i := by
  intro i
  dsimp [modes]
  have z : ((n i+1:ℕ):ℝ) ≤ 2*((M i+1:ℕ):ℝ) := by exact_mod_cast (show _ ≤ 2*(M i+1) by specialize hx i; omega)
  have e : (2:ℝ)^τ ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hf).trans_eq (Real.rpow_one _)
  apply (Real.rpow_le_rpow (by positivity) z h.le).trans
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  gcongr

end
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Room
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Strip Strip.Optic Matrix Finset
variable {O I J N K R : Type} [CommRing R] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]

noncomputable def project (z : Equiv.Perm I) : Equiv.Perm (N→I) :=
  Equiv.piCongrRight (fun _ => z)
omit [Fintype N] [DecidableEq N] in
theorem project_there (z : Equiv.Perm I) (x : N→I) :
    project z x = z ∘ x := rfl
omit [Fintype N] [DecidableEq N] in
@[simp] theorem project_symm (z : Equiv.Perm I) :
    (project (N:=N) z).symm = project z.symm := rfl

end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Layout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Strip Strip.Dims Strip.Optic Packed Loom
open Finset Matrix
variable {J N R K I : Type} {h g n m : ℕ} {P T D S : Tape}
variable [Fintype J] [DecidableEq J]
variable [Fintype N] [DecidableEq N] [CommRing R]

variable (P T) (h g n) (f : J≃Fin m)

noncomputable def huge (b : Type) : (J→ Fin n → b) ≃ (Fin (n*m)→b) where
  toFun v x := v ((place_ f n).symm x).1 ((place_ f n).symm x).2
  invFun u j i := u (place_ f n (j,i))
  left_inv v := by funext j i; dsimp <;> simp
  right_inv u := by funext i; dsimp <;> simp
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Venue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Strip Dims Loom Packed
variable {I J : Type} {P T d : Tape} {h g l m : ℕ}
variable [Fintype J] [DecidableEq J] (f : J≃Fin m)

include f in
theorem extra (e : 3 ≤ m) (j k : J) :
    ∃ i : J,i≠j ∧ i≠k := by
  by_contra! h
  have t : (Finset.univ : Finset J) ⊆ insert j ({k}:Finset J) := by
    intro a _
    by_cases y:a=j; simp [y]; simp [h a y]
  have ht := (Finset.card_le_card t).trans (Finset.card_insert_le ..)
  simp only [Finset.card_univ,Finset.card_singleton] at ht
  have a := Fintype.card_congr f
  simp only [Fintype.card_fin] at a
  omega

end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Wing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Strip Strip.Optic Strip.Dims Packed Loom
variable {J X : Type} [Fintype J] [DecidableEq J]
variable (j k : J)
variable {P T G C S Y : Tape} {h g m n b : ℕ}
noncomputable abbrev turns (l : List J) := ∀ i∈l,i≠j
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Coast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Strip Strip.Dims Strip.Optic Code Packed Loom
open Finset

variable {J W I : Type} {k : ℕ} [Fintype J]
noncomputable section
variable (φ : J≃Fin (dim J))
  (j : J)
theorem bsize (φ : J≃Fin (dim J)) (j : J) :
    (φ j).val + 1 + (dim J - (φ j).val - 1) = dim J := by
  have i := (φ j).isLt
  omega
end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Dew
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Strip Strip.Optic Strip.Dims Code Packed Loom
open Matrix Finset
variable {p v : Tape} {h g w : ℕ} {A : Type}
-- two element base case math
noncomputable section
noncomputable abbrev Tiny := Unit × ((Unit × Fin 2) × Unit) × Unit
noncomputable def switch_ : Equiv.Perm Tiny where
  toFun x := ((),(((),x.2.1.1.2+1),()),())
  invFun x := ((),(((),x.2.1.1.2+1),()),())
  left_inv := by decide
  right_inv := by decide
end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Plateau
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Strip Strip.Dims Strip.Optic Code Packed Loom
open Finset

noncomputable section
variable {I J W U : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
  {σ : ℝ}
variable (k : I→ℕ)
  {r : Regime I}
noncomputable abbrev gArea i := (dim J)^(k i)

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Charge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Strip Strip.Dims Strip.Optic Loom Adic Net Packed Phase
open Finset Matrix
variable {H K G N : ℕ} {J O U C R W : Type} [CommRing R]
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U]
variable [Fintype C] [DecidableEq C] [Fintype O]
noncomputable section

-- compatibility lemma with range filtering
variable (t : U↪J)
noncomputable def color_r (i : J) : Bool := decide (i ∈ Finset.univ.map t)

end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Axon_Factor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Axon
open Net IntegerMultiplication.Fourier
open Matrix Finset
variable {k:ℕ} (i:Fin k)
noncomputable section

-- run all l stages in increasing order.
noncomputable def layers (n:ℕ) := List.ofFn (id (α:=Fin n))
end
end Axon

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Axon_Tuple
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Axon
open Net Strip Code IntegerMultiplication.Fourier
open Matrix Finset
variable {k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
noncomputable section
noncomputable abbrev Drop (j : Fin k) := {q:Fin k // q≠j}
end
end Axon

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Signs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Code Bits Iter
theorem tag_v (s : Sign) : |tag s|=1 := by cases s <;> simp [tag]

noncomputable def slash (n:ℕ) (x : ℤ) := x.sign * (x.natAbs / 2^n : ℕ)

theorem signal (k:ℤ) (t u:ℕ) (d : |k|=1) (h : u ≤ t) :
    k* (u:ℕ) = (k*t).sign * (u:ℕ) := by
  cases lt_or_ge 0 t with
  | inl y =>
    have v : (0:ℤ) < ↑t := by exact_mod_cast y
    rcases eq_or_eq_neg_of_abs_eq d with q|q
    · rw [q,one_mul,one_mul,Int.sign_eq_one_of_pos v,one_mul]
    · simp only [q,neg_mul,one_mul]; rw [Int.sign_eq_neg_one_of_neg (neg_lt_zero.mpr v),neg_mul,one_mul]
  | inr e=> rw [show u=0 from (by omega)]; simp

end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Faith
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Finset
theorem clips (n:ℕ) (x:ℤ) :
    |(x:ℝ) - (slash n x:ℤ)*(2:ℝ)^n| ≤ (2:ℝ)^n := by
  have h : |x - slash n x*(2:ℤ)^n| ≤ 2^n := by
    unfold slash
    have s : x=x.sign*(x.natAbs:ℕ) := (Int.sign_mul_natAbs ..).symm
    nth_rw 1 [s]
    rw [mul_assoc, ← mul_sub, abs_mul]
    have e : |x.sign| ≤ 1 := by
      rcases lt_trichotomy (0:ℤ) x with h|h|h
      · simp [Int.sign_eq_one_of_pos h]
      · simp [← h]
      simp [Int.sign_eq_neg_one_of_neg h]
    let q : ℕ := x.natAbs
    have law : q = q /2^n*2^n+q%2^n := (Nat.div_add_mod' ..).symm
    have e2 : (q:ℤ)-((q/2^n:ℕ):ℤ)*2^n=↑(q%2^n) := by
      apply sub_eq_of_eq_add
      exact_mod_cast (law.trans (Nat.add_comm ..))
    change _ * |(q:ℤ)-((q/2^n:ℕ):ℤ)*2^n| ≤ _
    rw [e2,abs_of_nonneg (Int.natCast_nonneg _)]
    apply (show _ ≤ (1:ℤ)*(q%2^n:ℕ) from mul_le_mul_of_nonneg_right e (by positivity)).trans
    rw [one_mul]
    exact_mod_cast (Nat.mod_lt q (Nat.pow_pos (by decide))).le
  exact_mod_cast h

theorem slash_limit (k : ℕ) (x : ℤ) :
    |((slash k x:ℤ):ℝ)| ≤ (|((x:ℤ):ℝ)|/(2:ℝ)^k) := by
  rw [le_div_iff₀ (by positivity),slash]; rw [Int.cast_mul,Int.cast_natCast]
  rw [abs_mul]
  have e : |((x.sign:ℤ):ℝ)|≤1 := by
    rcases lt_trichotomy (0:ℤ) x with h|h|h
    · simp only [Int.sign_eq_one_of_pos h] <;> simp
    · simp [← h]
    simp only [Int.sign_eq_neg_one_of_neg h] <;> simp
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (x.natAbs/2^k:ℕ))]
  calc
    _ ≤ (1:ℝ)*((x.natAbs/2^k:ℕ):ℝ)*2^k := by gcongr
    _ ≤ ↑x.natAbs := by
      rw [one_mul]
      exact_mod_cast Nat.div_mul_le_self x.natAbs (2^k)
    _ = _ := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem box (n:ℕ) (x:ℤ) :
    |((slash n x:ℤ):ℝ) - (x:ℝ)/(2:ℝ)^n|≤1 := by
  have s := clips n x
  let e : ℝ := ↑(slash n x)
  have D : 0 < (2:ℝ)^n := by positivity
  rw [show e-(x:ℝ)/(2:ℝ)^n=(e*2^n-x)/(2:ℝ)^n from by field,abs_div, abs_of_pos D,
    div_le_one D] -- lemma
  rw [abs_sub_comm]; exact s

end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Circle
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Curtain
open Function
variable {L : ℕ} (p : Equiv.Perm (Fin L))
noncomputable def visit (x : Fin L) (k : ℕ) := (p : _ → _)^[k] x

theorem echo (x : Fin L) :
    ∃ k : ℕ, k ∈ Set.Icc 1 L ∧ visit p x k = x := by
  by_contra! h
  let v : Fin (L+1) → Fin L := fun i=> visit p x i.val
  suffices e : Function.Injective v by
    have u := Fintype.card_le_of_injective _ e
    simp at u --?
  have e : ∀ i j : Fin (L+1),i < j→ v i ≠ v j := by
    intro i j m t
    let k := j.val-i.val
    have q : j.val=i.val+k := by dsimp only [k]; exact (Nat.add_sub_of_le m.le).symm -- add_sub...?
    unfold v visit at t
    rw [q, Function.iterate_add_apply] at t
    apply h k ⟨by unfold k; exact Nat.sub_pos_of_lt m, (Nat.sub_le _ _).trans (by have := j.isLt; omega)⟩
    exact ((p.injective.iterate i.val) t).symm
  intro i j t; by_cases z : i=j
  · exact z
  rcases lt_or_gt_of_ne z with z|z
  · exact (e i j z t).elim
  exact (e j i z t.symm).elim

-- canonical orbit lists include all
noncomputable def points (x:Fin L) := List.ofFn fun i:Fin L=> visit p x i.val
@[simp] theorem land (x y : Fin L) : y∈points p x ↔ ∃ k<L,visit p x k=y := by
  unfold points
  rw [List.mem_ofFn]
  exact ⟨fun ⟨i,h⟩=>⟨i,i.isLt,h⟩,fun ⟨k,e,h⟩=>⟨⟨k,e⟩,h⟩⟩
theorem center (x : Fin L) : x∈points p x :=
  (land ..).2 ⟨0,Nat.zero_lt_of_lt x.isLt,rfl⟩

theorem refuge (x:Fin L) (q:ℕ) : visit p x q ∈ points p x := by
  obtain ⟨k,⟨k0,h⟩,e⟩ := echo p x
  rw [land]; refine ⟨q % k,(Nat.mod_lt q k0).trans_le h,?_⟩
  have u : q=q%k+q/k*k := (Nat.mod_add_div' ..).symm
  have v (m n : ℕ) : visit p x (n+m*k)=visit p x n := by
    induction m with
    | zero=> simp
    | succ a ih =>
      simp only [Nat.add_mul,Nat.one_mul,← Nat.add_assoc]
      change ((p : _ → _)^[n+a*k+k]) x = _
      rw [Function.iterate_add_apply,show (p : _→_)^[k] x=x from e]
      exact ih
  rw [← v (q/k),← u]
theorem set_s (x : Fin L) :
    ∀ y,y ∈ points p x ↔ y ∈ points p (p x) := by
  intro y
  have law (n) : visit p (p x) n=visit p x (n+1) := rfl -- iterate def?
  constructor
  · intro w; obtain ⟨i,h,rfl⟩ := (land ..).1 w
    cases i with
    | zero =>
      obtain ⟨k,⟨j,i⟩,e⟩ := echo p x
      rw [land]
      change ∃ k<L, _=x
      refine ⟨k-1,by omega,?_⟩
      rw [law,show k-1+1=k by omega,e]
    | succ i => rw [← law]; exact refuge ..
  intro w; obtain ⟨i,h,rfl⟩ := (land ..).1 w
  rw [law]; exact refuge ..
theorem set_t (x : Fin L) (k : ℕ) (y) :
    y ∈ points p x ↔ y ∈ points p (visit p x k) := by
  induction k with
  | zero=> rfl
  | succ k ih =>
    rw [ih]
    change _ ↔ y ∈ points p ((p : _→_)^[k+1] x)
    rw [Function.iterate_succ_apply']
    exact set_s p _ _

-- base determined by mem and is least. define easier via Finset.min' then relate tape
noncomputable def pole (x:Fin L) : Fin L :=
  (points p x).toFinset.min' (Finset.nonempty_of_ne_empty (by
    intro t
    have s : x∈(points p x).toFinset := by simp [center p x]
    rw [t] at s; contradiction))

theorem in_circle (x : Fin L) : pole p x ∈ points p x := by
  exact List.mem_toFinset.mp (Finset.min'_mem (points p x).toFinset _)
theorem first_circle (x y : Fin L) (h : y∈points p x) : pole p x≤y := by
  apply Finset.min'_le
  exact List.mem_toFinset.mpr h
theorem pole_s (x : Fin L) (q : ℕ) : pole p (visit p x q)=pole p x :=
  le_antisymm (first_circle _ _ _ ((set_t p x q _).1 (in_circle ..))) (first_circle _ _ _ ((set_t p x q _).2 (in_circle ..)))

section reflection
-- b arbitrary runtime tape-selected distance
variable (b : Fin L → ℕ) (h : ∀ x,visit p x (b x)=pole p x)
noncomputable def ice (x : Fin L) : Fin L := visit p (pole p x) (b x)
noncomputable def iron (x : Fin L) : Fin L := p (ice p b x)

include h
theorem glides (x : Fin L) (q : ℕ) :
    pole p (visit p (pole p x) q) = pole p x := by
  rw [pole_s]
  nth_rw 1 [← h x]; rw [pole_s]
theorem frozen (x : Fin L) :
    ice p b (ice p b x)=x := by
  let r := ice p b x
  have v := h r
  apply (p.injective.iterate (b x))
  change visit p (visit p (pole p r) (b r)) (b x)= _
  rw [← show visit p (pole p r) (b r+b x) = visit p (visit p (pole p r) (b r)) (b x) by
        simp only [visit,Nat.add_comm (b r),Function.iterate_add_apply],
      show visit p (pole p r) (b r+b x)=visit p (visit p (pole p r) (b x)) (b r) by
        simp only [visit,Function.iterate_add_apply]]
  rw [show pole p r=pole p x from glides p b h x _]
  change visit p r (b r)=visit p x (b x)
  rw [h,h]
  exact glides p b h x _
theorem shaped (x : Fin L) :
    iron p b (iron p b x)=x := by
  let n (x : Fin L):= b x+1
  let r := iron p b x
  have law (k : Fin L) : iron p b k=visit p (pole p k) (n k) := by simp [n,visit,iron,ice,Function.iterate_succ_apply']
  have fr : pole p r=pole p x := by dsimp only [r]; rw [law]; exact glides p b h x _
  have ho (x : Fin L) :
      visit p x (n x)=p (pole p x) := by
    simp [n,visit,Function.iterate_succ_apply', ← h x]
  apply p.injective.iterate (n x)
  change visit p (iron p b r) (n x)=visit p x (n x)
  rw [law,
      ← show visit p (pole p r) (n r+n x) = visit p (visit p (pole p r) (n r)) (n x) by
        simp only [visit,Nat.add_comm (n r),Function.iterate_add_apply],
      show visit p (pole p r) (n r+n x)=visit p (visit p (pole p r) (n x)) (n r) by
        simp only [visit,Function.iterate_add_apply], fr]
  rw [← law]
  change visit p r (n r) = _
  rw [ho,ho,fr]
theorem crossed (x : Fin L) : iron p b (ice p b x)=p x := by unfold iron; rw [frozen p b h]
end reflection
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Splint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Loom Strip Strip.Optic Strip.Dims Adic Net Phase Packed
open Finset Matrix
noncomputable section
variable {p t : Tape} {m n : ℕ}
noncomputable abbrev pills (m n : ℕ) := Fin m ⊕ Fin n
noncomputable abbrev rod (m n : ℕ) : pills m n ≃ Fin (m+n) := finSumFinEquiv

end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Produce
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Curtain
variable {L:ℕ} (g: Fin L→ Fin L) (e : ∀ x,g (g x)=x)

noncomputable def rest (d : Bool) := (List.ofFn id).filter (fun x => bif d then decide (x = g x) else decide (x < g x))
theorem rest_m (d) (x : Fin L) : x∈rest g d ↔ bif d then x=g x else x < g x := by
  cases d <;> simp [rest]
theorem rest_n d : List.Nodup (rest g d) := by
  apply List.Nodup.filter
  -- unknown
  exact List.nodup_ofFn.mpr (show Function.Injective (id : Fin L→Fin L) from fun _ _ h=>h)
noncomputable abbrev run (d) := (rest g d).length

section
variable {A : Type}
-- provide bounded cast list equival to elements for arbitrary injective list
noncomputable def sense (l : List A) (p : l.Nodup) : Fin l.length ↪ A where
  toFun i := l.get i
  inj' := fun _ _ => List.Nodup.get_inj_iff p |>.1 -- binder?
theorem listens (l : List A) (p : l.Nodup) (i:Fin l.length) : sense l p i ∈ l := List.get_mem ..
theorem temps {l : List A} (p : l.Nodup) {x : A} (v : x ∈ l) : ∃ i, sense l p i=x :=
  List.mem_iff_get.mp v
theorem mkL (l : List A) (p : l.Nodup) : List.ofFn (sense l p)=l := List.ofFn_get l
end

noncomputable abbrev here (d) := sense (rest g d) (rest_n g d)
theorem here_f (i) : here g true i=g (here g true i) :=
  (rest_m g true _).1 (listens ..)
theorem here_l (i) : here g false i < g (here g false i) :=
  (rest_m g false _).1 (listens ..)

open Net
include e

omit e
theorem noMore (d) : run g d≤L := by
  apply le_trans (b:=(List.ofFn (id (α:=Fin L))).length) (List.length_filter_le ..) List.length_ofFn.le

open Code Code.Iter
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Staff_Tabs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Staff
open Code Strip Loom Iter
variable {I : Type} (n : I→ℕ) {r : Regime I}
noncomputable abbrev Local (i:I) := Fin (n i)
noncomputable abbrev Across := Sigma (Local n)

variable (q : Realizes r n)
include q

noncomputable abbrev at_ : Across n → I := Sigma.fst
end Staff

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Place
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Code Adic Packed Net Earth IntegerMultiplication.Fourier Curtain Staff Loom
open Finset
variable (f g k m : ℕ)
noncomputable abbrev Ht := g*k+m
noncomputable abbrev Len := f* Ht g k m
noncomputable abbrev Pkg := Fin g × Fin k ⊕ Fin m
noncomputable abbrev Grind := Fin f × Pkg g k m
noncomputable abbrev knot : Pkg g k m ≃ Fin (Ht g k m) :=
  (finProdFinEquiv.sumCongr (.refl _)).trans finSumFinEquiv
noncomputable def packR : Grind f g k m ≃ Fin (Len f g k m) :=
  ((Equiv.refl _).prodCongr (knot ..)).trans finProdFinEquiv

theorem len_alt : g*(f*k)+f*m=Len f g k m := by unfold Len Ht; ring
noncomputable abbrev swapXY : Fin f × Fin g × Fin k ≃ Fin g × Fin f × Fin k :=
  (((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodComm _ _).prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc ..))
noncomputable abbrev tok : Fin f × Fin g × Fin k ≃ Fin (g*(f*k)) :=
  ((swapXY ..).trans ((Equiv.refl _).prodCongr finProdFinEquiv)).trans finProdFinEquiv
noncomputable def packC : Grind f g k m ≃ Fin (Len f g k m) :=
  (((Equiv.prodSumDistrib ..).trans ((tok ..).sumCongr finProdFinEquiv)).trans finSumFinEquiv).trans
    (finCongr (len_alt ..))

noncomputable def gather : Equiv.Perm (Fin (Len f g k m)) :=
  (packR ..).symm.trans (packC ..)
variable {f g k m}
theorem a (i : Fin f) (j : Fin g) (u:Fin k) :
    (packR f g k m (i,.inl (j,u))).val=i.val*Ht g k m+j.val*k+u.val := by
  change u.val+k*j.val+Ht g k m*i.val=_
  ring
theorem b (i : Fin f) (j : Fin g) (u:Fin k) :
    (packC f g k m (i,.inl (j,u))).val=j.val*(f*k)+i.val*k+u.val := by
  change u.val+k*i.val+(f*k)*j.val=_
  ring
theorem c (i : Fin f) (u:Fin m) :
    (packR f g k m (i,.inr u)).val=i.val*Ht g k m+g*k+u.val := by
  change g*k+u.val+Ht g k m*i.val=_
  ring
theorem d (i : Fin f) (u:Fin m) :
    (packC f g k m (i,.inr u)).val=g*(f*k)+i.val*m+u.val := by
  change g*(f*k)+(u.val+m*i.val)=_
  ring

variable (f g k m)
noncomputable def lR (n : ℕ) :=
  let c := n/Ht g k m
  let s := n%Ht g k m
  if s<  g*k then s/k*(f*k)+c*k+s%k else g*(f*k)+c*m+(s-g*k)
noncomputable def βR (n : ℕ) :=
  let s := n%(f*k)
  let c := n/(f*k)
  let y := n-g*(f*k)
  if n<  g*(f*k) then s/k*Ht g k m+c*k+s%k else y/m*Ht g k m+g*k+y%m
-- natural div mod
theorem euclid {a b c:ℕ} (h:b< c) :
    (a*c+b)/c=a ∧ (a*c+b)%c=b := by
  have u : c>0 := by omega
  rw [Nat.add_comm (a*_)]
  rw [Nat.mul_comm a]
  simp [Nat.add_mul_div_left .., Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h, u]

theorem am_ (i:Grind f g k m) :
    let R := packR f g k m
    let C := packC f g k m
    lR f g k m (R i).val = (C i).val := by
  rcases i with ⟨i,⟨j,u⟩|u⟩
  · dsimp only
    rw [a,b]
    have h := u.isLt
    have y : j.val*k+u.val <  g*k := by have e:= j.isLt; nlinarith
    unfold lR; rw [Nat.add_assoc (i.val*_)]
    have D := euclid (a:=i.val) (lt_of_lt_of_le y (Nat.le_add_right ..) : j.val*k+u.val <  Ht g k m)
    rw [D.1,D.2, ite_eq_left y,(euclid (a:=j.val) h).1,(euclid (a:=j.val) h).2]
  dsimp only
  rw [c,d]
  unfold lR; rw [Nat.add_assoc (i.val*_)]
  have h : g*k+u.val <  Ht g k m := by unfold Ht; have := u.isLt; omega
  rw [(euclid (a:=i.val) h).1]; dsimp only; rw [(euclid (a:=i.val) h).2,ite_eq_right (by omega),Nat.add_sub_cancel_left]
theorem bm_ (i:Grind f g k m) :
    let R := packR f g k m
    let C := packC f g k m
    βR f g k m (C i).val=(R i).val := by
  rcases i with ⟨i,⟨j,u⟩|u⟩
  · dsimp only
    rw [a,b,Nat.add_assoc (j.val*_)]
    unfold βR
    have e := u.isLt; have t := i.isLt
    have h : i.val*k+u.val< f*k := by nlinarith
    have z : j.val*(f*k)+(i.val*k+u.val)< g*(f*k) := by have z := Nat.mul_le_mul_right (f*k) j.isLt; nlinarith
    rw [(euclid (a:=j.val) h).2,(euclid (a:=j.val) h).1]; dsimp only; rw [(euclid (a:=i.val) e).1,(euclid (a:=i.val) e).2,ite_eq_left z]
  dsimp only; rw [c,d,Nat.add_assoc (g*_)]
  unfold βR
  rw [Nat.add_sub_cancel_left,ite_eq_right (by omega),(euclid (a:=i.val) u.isLt).1,(euclid (a:=i.val) u.isLt).2]

-- uniform selector π
theorem formula (i : Fin (Len f g k m)) :
    (gather _ _ _ _ i).val =
      lR f g k m i.val := by
  obtain ⟨j,rfl⟩ := (packR f g k m).surjective i
  have e := am_ f g k m j
  unfold gather; rw [Equiv.trans_apply,Equiv.symm_apply_apply]; exact e.symm
theorem formula' (i : Fin (Len f g k m)) :
    ((gather _ _ _ _).symm i).val=βR f g k m i.val := by
  obtain ⟨j,rfl⟩ := (packC f g k m).surjective i
  exact (show _= _ by unfold gather; rw [Equiv.symm_trans_apply,Equiv.symm_apply_apply]; exact (bm_ ..).symm)

-- lift to Regime.Has
variable {I:Type} {r : Strip.Regime I} {x y l t : I→ℕ}
variable (h : Realizes r x) (q : Realizes r y) (v : Realizes r l) (s : Realizes r t)
include h q v s

theorem realizes_n :
    Realizes r (fun i=>Len (x i) (y i) (l i) (t i)) := h.times ((q.times v).plus s)
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Swap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Code Strip Dims Adic Packed Net Earth IntegerMultiplication.Fourier Staff Loom Axon Curtain Phase
open Matrix Finset

noncomputable section
-- package parameters for effect
variable {I J W L : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
variable {r : Regime I} (p t : I→Tape) (N K e m w : I→ℕ)
variable {A : I→Type}
variable (U : I→ℕ)
variable (f g j y : I→ℕ) (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
noncomputable abbrev norm (i:I) := Len (f i) (g i) (j i) (y i)
noncomputable abbrev π (i:I) := gather (f i) (g i) (j i) (y i)
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Plain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Dims Loom Adic Code Net Earth Phase Packed Axon Staff
variable {I J W A : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
variable (p t : I→Tape)
  (f g j y w U : I→ℕ)
  {T:I→Type}
  {r:Regime I}
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
noncomputable section
include G J₁ Y

omit G J₁ Y
variable {k v n:ℕ}
theorem announce (i:Fin (Ht k v n)) (a : Fin k) (b:Fin v) (e:i=knot _ _ _ (.inl (a,b))) :
    i.val = a.val*v+b.val := by rw [e]; change b.val+v*a.val=_; ring
theorem decl (i:Fin (Ht k v n)) (a : Fin n) (e:i=knot _ _ _ (.inr a)) :
    i.val=k*v+a.val := by rw [e]; rfl
theorem exact_ (i : Fin (Ht k v n)) :
    i.val < k*v ↔ ∃ a b,i=knot k v n (.inl (a,b)) := by
  obtain ⟨x,rfl⟩ := (knot k v n).surjective i
  cases x with
  | inl x =>
    obtain ⟨q,c⟩ := x
    simp
    have := q.isLt; have := c.isLt; nlinarith
  | inr x=>
    rw [decl _ _ rfl]
    simp only [(knot k v n).apply_eq_iff_eq] <;> simp
theorem rare (i: Fin (Ht k v n)) (e : ¬i.val < k*v) :
    ∃ a,i=knot k v n (.inr a) := by
  obtain ⟨x,rfl⟩ := (knot k v n).surjective i
  rcases x with ⟨x,y⟩|y
  · exact (e ((exact_ _).2 ⟨_,_,rfl⟩)).elim
  simp

end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Frequency
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Dims Loom Adic Code Net Earth Phase Packed Axon Staff Bits
noncomputable section
variable {f k:ℕ}
noncomputable def refl : Equiv.Perm (Fin (f*k)) :=
  (finProdFinEquiv.symm.trans ((Equiv.refl (Fin f)).prodCongr (Fin.revPerm : Equiv.Perm (Fin k)))).trans finProdFinEquiv
noncomputable abbrev η (i:Fin f) (j:Fin k) := finProdFinEquiv (i,j)
theorem radiant (i : Fin f) (j : Fin k) : refl (η i j)=η i (Fin.rev j) := by
  simp only [refl,Equiv.trans_apply,η,Equiv.symm_apply_apply,Equiv.prodCongr_apply]
  rfl

theorem code_ (i : Fin (f*k)) :
    (refl i).val=(i.val/k)*k+(k-(i.val%k+1)) := by
  obtain ⟨⟨i,j⟩,h⟩ := Equiv.surjective (finProdFinEquiv (m:=f) (n:=k)) i
  subst h
  rw [radiant]
  have : k>0 := Nat.pos_of_ne_zero (fun t=> (let k₁ := j.isLt; by omega))
  change k-(j.val+1)+k*i.val= (j.val+k*i.val)/k*k+ (k-((j.val+k*i.val)%k+1))
  simp [Nat.add_mul_div_left j.val i.val this,Nat.div_eq_of_lt j.isLt,Nat.mod_eq_of_lt j.isLt]
  ring
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Base
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Eventually in the task input length = n.
All top arithmetic setup will use natural numbers as below. -/
namespace Param
open Filter Set Real Topology
noncomputable abbrev Large (q : ℕ → Prop) := ∀ᶠ n in atTop, q n

theorem beats (c k : ℕ) : Large fun n=> c*n^k ≤ 2^n := by
  have v := tendsto_pow_const_div_const_pow_of_one_lt k (r:=2) (by norm_num)
  have s (c : ℕ) := (v.const_mul (c:ℝ)).eventually (gt_mem_nhds (by norm_num : (c:ℝ)*0<1)) -- mul target c*0
  filter_upwards [s c] with n hn
--  dsimp only [mem_Iio] at hn
  have e : (c:ℝ)*(n:ℝ)^k < 2^n := by simpa only [one_mul] using ((div_lt_iff₀ (by positivity : (0:ℝ)<2^n)).mp (by rw [mul_div_assoc]; exact hn : (c:ℝ)*(n:ℝ)^k/(2:ℝ)^n<1))
  exact_mod_cast le_of_lt e

theorem clog_flees : Tendsto (Nat.clog 2) atTop atTop := by
  refine tendsto_atTop.2 fun n=>?_
  filter_upwards [eventually_gt_atTop ((2:ℕ)^n)] with x h
  have v := Nat.le_pow_clog (b:=2) (by decide) x
  by_contra! e
  have Q := Nat.pow_le_pow_right (by decide : 0 < 2) e.le
  omega

theorem limitAbove {f g : ℕ → ℕ} (h : ∀ n,f n≤ g n) (t : Tendsto f atTop atTop) :
    Tendsto g atTop atTop := by
  refine tendsto_atTop.2 fun b=>?_
  filter_upwards [t.eventually (eventually_ge_atTop b)] with i hh
  exact hh.trans (h i)

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Saves
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Two runtime scales budget, wall. Any polynomial in wall negligible vs n, and
any polynomial in budget negligible vs room. Even factorials of lanes slushed. -/
namespace Param
open Filter

theorem factor_b (d : ℕ) :
    Nat.factorial d ≤ 2^(d^2) := calc
  _ ≤ d^d := Nat.factorial_le_pow d
  _ ≤ (2^d)^d := Nat.pow_le_pow_left ((Nat.lt_pow_self (a:=2) (n:=d) (by decide)).le) d
  _ = _ := by rw [← pow_mul,pow_two]

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Costs
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Net Real
/- Normalize analytic costs against d^32sigma' with lots of slack. -/
noncomputable def alpha:ℝ := 1- (1:ℝ)/(2^120)
noncomputable section
theorem alpha_facts :
    Motif.sigma ≤alpha ∧ alpha≤1 ∧ alpha ≤ (1:ℝ)-(2:ℝ)⁻¹^(182:ℕ) :=
  by norm_num [Motif.sigma,alpha]
theorem apos : 0<alpha := Motif.sigma_range.1.trans_le alpha_facts.1
theorem sigma_step {a d : ℝ}
    (x : 1 ≤ d) (y : 0 ≤ a) (z : a ≤ 2*d) :
    a^Motif.sigma ≤ 2*d^Motif.sigma := by
  refine (Real.rpow_le_rpow y z Motif.sigma_range.1.le).trans ?_
  rw [Real.mul_rpow (by norm_num) (by linarith)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) Motif.sigma_range.2.le) (by positivity)

end
end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Space
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Filter Finset

theorem leak {I : Type} [DecidableEq I] (t s : I→ℤ) (D : ℤ)
    (E:Finset I) (v:2*(E.card:ℤ) ≤ D) (h₀:∀ i∈E,0≤t i)
    (h : ∀ i∈E, (D-2)*t i ≤ D*s i) :
    (D-2*E.card)*(∏ i∈E,t i) ≤ D*(∏ i∈E,s i) := by
  by_cases emp : E=∅
  · simp [emp]
  induction E using Finset.induction_on with
  | empty=>simp
  | @insert i E w ih=>
    have V : 2*((E.card:ℤ)+1)≤D := by
      rw [← Nat.cast_add_one]; simpa [card_insert_of_notMem w] using v
    have t0 : ∀ a∈E,0≤t a := fun a e=>h₀ a (mem_insert_of_mem e)
    have sx : ∀ a∈E,(D-2)*t a ≤ D*s a:= fun a e=>h a (mem_insert_of_mem e)
    have iH : (D-2*E.card)*(∏ i∈E,t i) ≤ D*(∏ i∈E,s i) := by
      by_cases z : E=∅
      · simp [z]
      exact ih (by linarith [V]) t0 sx z
    have G : (0:ℤ)≤E.card := by positivity
    have d₁ : 2≤D := by linarith
    have A : 0≤(∏ a∈E,t a) := Finset.prod_nonneg t0
    have x : 0≤t i := h₀ i (mem_insert_self ..)
    have y := h i (mem_insert_self ..)
    have z : 0 ≤ s i := by
      apply nonneg_of_mul_nonneg_right (le_trans (mul_nonneg (by linarith) x) y)
        (by linarith : 0 < D)
    rw [prod_insert w,prod_insert w, card_insert_of_notMem w,Nat.cast_add_one]
    have R := mul_le_mul y iH (by apply mul_nonneg (by linarith) A) (mul_nonneg (by omega) z)
    apply le_of_mul_le_mul_left (a:=D) _ (by linarith)
    calc
     D*((D-2*((E.card:ℤ)+1))*(t i* ∏ a∈E,t a)) ≤
        (D-2)*t i*((D-2*E.card)* ∏ a∈E,t a) := by
        have p : 0 ≤ (E.card:ℤ)*t i*(∏ a∈E,t a) := by positivity
        nlinarith
     _ ≤ _ := R.trans (le_of_eq (by ring))

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Season
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Scale
open IntegerMultiplication.Fourier Param Filter

namespace Season
variable {n:ℕ}

-- error conversion
theorem tiny (x:ℕ) :
    Real.exp (-(x:ℝ)) ≤ 1/(2:ℝ)^x := by
  have t:2≤ Real.exp 1:=by linarith [Real.add_one_le_exp 1]
  rw [Real.exp_neg]
  have e := pow_le_pow_left₀ (by positivity) t x
  rw [← Real.exp_nat_mul,mul_one] at e
  rw [one_div]
  exact inv_anti₀ (by positivity) e

end Season
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Estimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Strip Dims Loom Adic Code Net Earth Phase Packed Axon Staff Bits Hook
open Matrix Finset
noncomputable section
variable {n f k : ℕ}
  (p : ℕ)
  (q : Fin f→Word)
noncomputable def amps (f:ℕ) : ℝ := 2^f
theorem amps_v (f) : 1≤ amps f := one_le_pow₀ (by norm_num)

end
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Comp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Strip Dims Loom Adic Code Net Earth Phase Packed Axon Staff Bits Hook
open Matrix Finset
noncomputable section
variable {n f k : ℕ}
  (p : ℕ)
  (q : Fin f→Word)
variable (n)
noncomputable def raygain (f:ℕ) := (4*amps f)^n
end
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cap_Inverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cap
open Finset Nat
noncomputable def inverse (s x:ℕ) :=
  ∑ i:Fin s, if x*i.val % s=1 then i.val else 0
theorem inverse_use (s x : ℕ) (p : 2≤ s) (h: Nat.Coprime x s):
    inverse s x < s ∧
    x*inverse s x ≡ 1 [MOD s] := by
  obtain ⟨u,t,e⟩ := Nat.exists_mul_mod_eq_one_of_coprime h p
  have v:x*u ≡ 1 [MOD s]:= e.trans (Nat.mod_eq_of_lt p).symm
  have unique (i:Fin s) (p0:x*i.val%s=1): i.val=u := by
    have p1 : x*i.val≡1 [MOD s]:=p0.trans (Nat.mod_eq_of_lt p).symm
    have r: i.val≡u [MOD s]:=calc
      i.val ≡ (x*u)*i.val [MOD s] := (Eq.trans (show i.val%s=(1*i.val)%s by rw [one_mul]) (v.symm.mul_right i.val))
      _ = (x*i.val)*u := by ring
      _ ≡ u [MOD s] := by simpa only [one_mul] using p1.mul_right u
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt t] using r
  have b : inverse s x=u := by
    unfold inverse
    rw [sum_eq_single (⟨u,t⟩:Fin s)]
    · exact ite_eq_left e
    · intro i _ e
      apply ite_eq_right
      exact fun h=>e (Fin.ext (unique i h))
    simp
  rw [b]; exact ⟨t,v⟩

variable {d:ℕ}

theorem addmods {A:Type*} [DecidableEq A]{n} (E:Finset A) (x y:A→ℕ)
    (h:∀ i∈E,x i ≡ y i [MOD n]):
    ∑ i∈E,x i ≡ ∑ i∈E,y i [MOD n]:= by
  induction E using Finset.induction_on with
  | empty=> simp [Nat.ModEq]
  | insert i E e ih =>
    rw [sum_insert e,sum_insert e]
    exact (h i (mem_insert_self ..)).add (ih (fun i t=>h _ (mem_insert_of_mem t)))

end Cap

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cap_Convolve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cap
open Finset IntegerMultiplication.Fourier Nat
variable {d:ℕ}
  (q: Fin d→ℕ)
variable {M n:ℕ}

/-- evaluation by radix in the naturals. -/
noncomputable def score (t:ℕ) (x:Fin M→ℕ) : ℕ := ∑ i:Fin M, t^i.val*x i

end Cap

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Carry_Figure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Carry
open Code Bits Staff Strip

/- Closed header/setup language for polynomial time binary magnitudes with polynomial bit
length; can mint unary output on demand when the analysis validates its allowance. No random access.
-/
variable {I : Type} (r : Regime I)
namespace Figure
variable {r}
variable {a b : I→ℕ} (u:Figure r a) (v: Figure r b)
include u
include v
omit u v
include u v
theorem maximum : Figure r (fun i=>max (a i) (b i)) := by
  have t := v.variant u (u.compare_ v)
  simpa only [max_def_lt] using t -- max_def vs max_def lt
end Figure
end Carry

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_News
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- packet standards and pricing -/
namespace Brief
open Code Carry Bits Staff Param Strip Loom Filter

/- Header size measured in budget. Always the binary input length; all
other data in directory generated on the tapes. -/
variable {I:Type} (n:I→ℕ)

-- Resize to memory scale for table assembly
variable {n}
noncomputable def extend (r:Regime I) (g:I→ℕ) (v:Dom g r.scale) : Regime I :=
  ⟨g,r.header,r.gauge.sub v⟩

-- eventually can be turned into uniform monomial bound
section eventual
theorem constant (f d : ℕ→ℕ) (h:Large fun n=> f n ≤ d n)
    (z:∀ n,1≤d n) :
    ∃ C:ℕ, ∀ n,f n ≤ C*d n := by
  obtain ⟨k,e⟩ := Filter.eventually_atTop.mp h
  refine ⟨(∑ n∈Finset.range k,f n)+1,fun n=>?_⟩
  rcases lt_or_ge n k with g|g
  · have t:= Finset.single_le_sum (f:=f) (s:=Finset.range k) (fun i _=>Nat.zero_le (f i)) (Finset.mem_range.mpr g)
    exact le_trans t (le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (z _)))
  exact le_trans (e n g) (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))

-- Real budget inequalities given Large
theorem realConstant (f d : ℕ→ℝ) (h:Large fun n=> f n ≤ d n)
    (z:∀ n,1≤d n) :
    ∃ C:ℕ,∀ n, f n ≤ C*d n := by
  obtain ⟨k,e⟩ := Filter.eventually_atTop.mp h
  let C:= (∑ i∈Finset.range k,|f i|)+1
  obtain ⟨D,E⟩:= exists_nat_gt C
  refine ⟨D,fun n=>?_⟩
  have p:0 ≤ ∑ i∈Finset.range k,|f i| := Finset.sum_nonneg (fun i _=>abs_nonneg _)
  have u:1≤(D:ℝ) := by dsimp [C] at E <;> linarith
  rcases lt_or_ge n k with g|g
  · have t:=Finset.single_le_sum (f:=fun i=>|f i|) (s:=Finset.range k)
      (fun i _=> abs_nonneg _) (Finset.mem_range.mpr g)
    have t0 := le_abs_self (f n)
    have t1 : (D:ℝ)≤ D*(d n) := le_mul_of_one_le_right (Nat.cast_nonneg _) (z _)
    dsimp [C] at E <;> linarith
  exact le_trans (e _ g) (le_mul_of_one_le_left (by linarith [z n]) u)
end eventual

end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_Signed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Brief
open Code Carry Bits Grid Staff Strip

variable {I:Type} (r:Regime I)

namespace Signed
variable {r}

variable {x y:I→ℤ}
-- finite sum
variable {A:Type*} (n:ℕ)
theorem summing [AddCommMonoid A] (q:Fin n→A) :
    (List.ofFn q).sum=∑ j:Fin n,q j := by
  induction n with
  | zero=>simp
  | succ n ih=> rw [List.ofFn_succ,List.sum_cons,ih,Fin.sum_univ_succ]
theorem forming [CommMonoid A] (q:Fin n→A) :
    (List.ofFn q).prod=∏ j:Fin n,q j := by
  induction n with
  | zero=>simp
  | succ n ih=> rw [List.ofFn_succ,List.prod_cons,ih,Fin.prod_univ_succ]
end Signed
end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Walk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Garden
open Code Brief Grid Staff
open Finset
variable {n : ℕ}
noncomputable abbrev Notes n:=(Fin n→ℤ)×ℤ
structure Scene (n:ℕ) where
  square : Fin n→Fin n→ℤ
  ray : Fin n→ℤ
  end_ : ℤ

noncomputable def act (x:Scene n) (p:Notes n) : Notes n :=
  (fun i=> (x.ray i)*p.2+(∑ j : Fin n,x.square i j*p.1 j),
    x.end_*p.2)

noncomputable def trim (k:ℕ) (x:Notes n) : Prop :=
  (∀ i,(x.1 i).natAbs < 2^k) ∧ (x.2).natAbs < 2^k
end Garden

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Air
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Garden
open Code Brief Grid Staff Strip

variable {I:Type} (r:Regime I)
variable (n k m : I→ℕ) (h:Realizes r n)
noncomputable abbrev Local_ := Across n
noncomputable abbrev earth : Local_ n → I := Sigma.fst
noncomputable abbrev tick (x:Local_ n) := n x.1
noncomputable abbrev Wide := Across (tick n)
noncomputable abbrev casts {X : Type} (f:(i:I)→Fin (n i)→X) (x:Local_ n) : X:= f x.1 x.2
noncomputable abbrev scales {X : Type} (f:(i:I)→Fin (n i)→Fin (n i)→X) (x:Wide n) := f x.1.1 x.1.2 x.2
end Garden

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Flurry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Garden
open IntegerMultiplication.Fourier Code Brief Finset
noncomputable section
variable {s:ℕ} (t D:ℕ) [NeZero s]
noncomputable def preset (D s t:ℕ) := 2*D*(s+1)+t
noncomputable def solar (D s t l:ℕ):= 2*preset D s t+2*l+3
noncomputable def goal_ (D s t l k:ℕ):= solar D s t l*(k+2)+1

end
end Garden

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Star_Arc
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Star
noncomputable section
open Filter Finset Real
noncomputable abbrev drop_ (n:ℕ):ℝ := (1/2:ℝ)^n
theorem drop_p (n:ℕ) : 0 < drop_ n := pow_pos (by norm_num) _
theorem drop1 (n:ℕ) : drop_ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem drop_le {m n} (h:m≤n) : drop_ n≤drop_ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

noncomputable abbrev atan0 (x:ℝ) (i:ℕ) := (-1:ℝ)^i*x^(2*i+1) / ((2*i+1:ℕ):ℝ)
noncomputable def arc (x:ℝ) (n:ℕ):ℝ :=
  ∑ i:Fin n, atan0 x i.val

theorem circle {x:ℝ} (h : |x|≤1/2) (n:ℕ) :
    |arc x n-Real.arctan x| ≤ 2*drop_ n := by
  have P : ‖x‖<1 := by rw [Real.norm_eq_abs]; linarith
  let f := atan0 x
  have ht := Real.hasSum_arctan P
  change HasSum f _ at ht
  have eq : arc x n=∑ i∈Finset.range n, f i := Fin.sum_univ_eq_sum_range _ _
  rw [eq,← ht.tsum_eq, ← ht.summable.sum_add_tsum_nat_add n]
  rw [show (∑ i∈Finset.range n,f i) -(∑ i∈Finset.range n,f i + ∑' i:ℕ, f (i+n)) = -(∑' i:ℕ, f (i+n)) from by abel]
  -- parse check
  let r:ℝ := 1/2
  have hgeo : |r| < 1 := by unfold r; norm_num
  let g (i:ℕ):ℝ := r^(i+n)
  have G : Summable g := by
    unfold g; simp_rw [pow_add]
    exact (summable_geometric_of_abs_lt_one hgeo).mul_right _
  have R i : ‖f (i+n)‖ ≤ g i := by
    unfold f atan0 g
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_pow]
    simp only [abs_neg,abs_one,one_pow,one_mul]
    have z : (0:ℝ) < ((2*(i+n)+1:ℕ):ℝ) := by positivity
    rw [abs_of_pos z,div_le_iff₀ z]
    have a : |x|^(2*(i+n)+1) ≤ drop_ (i+n) :=
      (pow_le_pow_left₀ (abs_nonneg x) h _).trans (drop_le (by omega))
    exact a.trans (le_mul_of_one_le_right (drop_p _).le (by push_cast <;> nlinarith))
  have V : Summable (fun i:ℕ=> ‖f (i+n)‖) :=
    G.of_nonneg_of_le (fun i=>norm_nonneg _) R
  refine le_trans ?_ (V.tsum_mono G R |>.trans (le_of_eq (b:=2*drop_ n) ?_))
  · rw [abs_neg,← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm V
  unfold g; simp_rw [pow_add]
  rw [tsum_mul_right,tsum_geometric_of_abs_lt_one hgeo]
  unfold r; norm_num

theorem arc_cost (m:ℕ) (n:ℕ) (h:2≤ m) :
    |arc (m:ℝ)⁻¹ n-arctan (m:ℝ)⁻¹| ≤ 2*drop_ n :=
  circle (by
    have e : (2:ℝ)≤ m := by exact_mod_cast h
    rw [abs_of_nonneg (by positivity)]
    rw [one_div]
    exact inv_anti₀ (by norm_num) e) n

noncomputable def polestar (n:ℕ) :=
  4*(arc (2:ℝ)⁻¹ n+arc (3:ℝ)⁻¹ n)

theorem star_est (n):
    |polestar n - π| ≤ 16*drop_ n := by
  have A := arc_cost 2 n (by decide)
  have B := arc_cost 3 n (by decide)
  push_cast at A B
  unfold polestar
  rw [abs_le] at *
  obtain ⟨a,b⟩:= A
  obtain ⟨d,e⟩:= B
  constructor <;> linarith [Real.arctan_inv_2_add_arctan_inv_3]

theorem star_le {n} (x:4≤n) : |polestar n| ≤5 := by
  have z := drop_le x
  unfold drop_ at z
  norm_num1 at z
  have h : |polestar n| ≤ |polestar n -π|+|π| := by simpa using (abs_add_le (polestar n-π) π)
  rw [abs_of_pos Real.pi_pos] at h
  linarith [star_est n, Real.pi_lt_four]

end
end Star

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Star_Clock
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Star
open scoped BigOperators Real
open Complex Finset
noncomputable section
noncomputable def character (x:ℝ):ℂ := Complex.exp ((x:ℂ)*Complex.I)
theorem char_norm (x):‖character x‖=1 := by simp [character,Complex.norm_exp]
theorem char_add (x y):character (x+y)=character x*character y := by simp [character,add_mul, Complex.exp_add]
theorem char_pow (x) (k:ℕ) : character x ^ k=character (k*x) := by
  induction k with
  | zero=> simp [character]
  | succ k ih=> rw [pow_succ,Nat.cast_add_one,add_mul,char_add,one_mul,ih]
theorem angle_close {x y:ℝ} (h: |x-y|≤1) :
    ‖character x-character y‖ ≤ 2*|x-y| := by
  rw [show character x-character y=character y*(character (x-y)-1) from by rw [mul_sub,← char_add]; simp]
  have q : ‖(((x-y:ℝ):ℂ)*Complex.I)‖=|x-y| := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  rw [norm_mul,char_norm,one_mul,character]
  simpa only [q] using Complex.norm_exp_sub_one_le (x:=((x-y:ℝ):ℂ)*Complex.I) (by rw [q]; exact h)

noncomputable def emotor (x:ℝ) (n:ℕ):ℂ :=
  ∑ j:Fin n, ((x:ℂ)*Complex.I)^(j.val)/Nat.factorial j.val

theorem arch {x:ℝ} (h:|x|≤1/2) (n:ℕ) (p:0<n) :
    ‖emotor x n - character x‖ ≤ drop_ n * 2 := by
  let z := ((x:ℂ)*Complex.I)
  have v : ‖z‖=|x| := by simp [z,Complex.norm_real,Real.norm_eq_abs]
  have t := Complex.exp_bound (x:=z) (n:=n) (by rw [v]; linarith) p
  unfold emotor character
  let f (j:ℕ) := z^j / Nat.factorial j
  have q : (∑ j:Fin n,f j.val) = ∑ j∈Finset.range n,f j := Fin.sum_univ_eq_sum_range f n
  change ‖∑ j:Fin n,f j.val - Complex.exp z‖ ≤ _
  rw [q,norm_sub_rev]
  refine t.trans ?_
  have u : 1≤(Nat.factorial n:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have e : 1≤(n:ℝ) := by exact_mod_cast p
  rw [v]
  apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) h n) _ (by positivity) (by exact (drop_p _).le) -- x_?
  rw [← div_eq_mul_inv, div_le_iff₀ (by nlinarith : (0:ℝ)<Nat.factorial n*n)]
  push_cast
  nlinarith

noncomputable def inclination (n:ℕ) (x:ℝ) :=
  polestar n*x/16
/-- rational-valued (pair rational) polynomial approximant. -/
noncomputable def needle (n:ℕ) (x:ℝ) : ℂ :=
  (emotor (inclination n x) n)^32

theorem motor {n} (h:4≤n) {x:ℝ} (t:|x|≤1) :
    |inclination n x| ≤ 1/2 ∧
    |inclination n x - π*x/16| ≤ drop_ n := by
  unfold inclination
  rw [abs_div, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16), ← sub_div,← sub_mul,
    abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16)]
  have a := mul_le_mul (star_le h) t (abs_nonneg _) (by norm_num : (0:ℝ)≤5)
  have b := mul_le_mul (star_est n) t (abs_nonneg _) (mul_nonneg (by norm_num) (drop_p _).le)
  constructor <;> linarith
theorem gap {n} (h:4≤n) {x:ℝ} (t:|x|≤1) :
    let u := inclination n x
    let v := character (π*x/16)
    ‖emotor u n-v‖ ≤ 4*drop_ n ∧ ‖emotor u n‖ ≤ 2 := by
  obtain ⟨i,e⟩:= motor h t
  have p := arch i n (by omega)
  have w := angle_close (le_trans e (drop1 _))
  let u := inclination n x
  let v := character (π*x/16)
  let a := emotor u n
  let b := character u
  have R := norm_add_le (a-b) (b-v)
  rw [show (a-b)+(b-v)=a-v by ring] at R
  have q := drop_le (m:=2) (n:=n) (by omega)
  change drop_ n ≤ _ at q
  have Q : 4*drop_ n≤1 := le_trans (mul_le_mul_of_nonneg_left q (by norm_num)) (by norm_num [drop_])
  change ‖a-v‖ ≤ 4*drop_ n ∧ ‖a‖ ≤ _
  change ‖a-b‖≤_ at p
  change ‖b-v‖≤_ at w
  constructor
  · linarith
  have m := norm_add_le (a-b) b
  rw [sub_add_cancel] at m
  have y : ‖b‖=1 := char_norm _
  linarith

-- polynomial power Lipschitz over complex unit neighborhood
theorem tower {x y:ℂ} (h: ‖x‖ ≤2) (w: ‖y‖≤1) (k : ℕ) :
    ‖x^k-y^k‖ ≤ 2^k * ‖x-y‖ := by
  induction k with
  | zero=> simp
  | succ k ih=>
    rw [pow_succ x,pow_succ y,
      show x^k*x-y^k*y=x^k*(x-y)+(x^k-y^k)*y by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_pow]
    have q := pow_le_pow_left₀ (norm_nonneg _) h k
    rw [pow_succ]
    have b := mul_le_mul_of_nonneg_left w (norm_nonneg (x^k-y^k))
    have m := mul_le_mul_of_nonneg_right q (norm_nonneg (x-y))
    nlinarith

end
end Star

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Star_Disk
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Star
open scoped BigOperators Real
open Complex Finset IntegerMultiplication.Fourier
noncomputable section

noncomputable def throttle (x:ℝ) := max (-1:ℝ) (min x 1)
theorem throttle_bound (x) :
    |throttle x|≤1 := by
  apply abs_le.mpr
  exact ⟨le_sup_left,max_le (by norm_num) (min_le_right ..)⟩
theorem throttle_gap {y:ℝ} (h: |y|≤1) (x:ℝ) :
    |throttle x-y|≤ |x-y| := by
  obtain ⟨a,b⟩:=abs_le.mp h
  rcases lt_or_ge x (-1) with s|s
  · rw [throttle, min_eq_left (by linarith),max_eq_left s.le,
      abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    linarith
  rcases lt_or_ge 1 x with t|t
  · rw [throttle,min_eq_right t.le,max_eq_right (by linarith),abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  rw [throttle,min_eq_left t,max_eq_right s]

noncomputable def pin (n:ℕ) (x:ℝ) := throttle (needle n (x/2)).re

theorem reach {x y:ℝ} (p : |x|≤1) (h : |y|≤1) (n:ℕ) :
    |x^n-y^n| ≤ n*|x-y| := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ x,pow_succ y,
      show x^n*x-y^n*y=x^n*(x-y)+(x^n-y^n)*y by ring]
    calc
     _ ≤ |x^n*(x-y)| + |(x^n-y^n)*y| := abs_add_le _ _
     _ ≤ 1*|x-y| + (n*|x-y|)*1 := by
       have t : |x|^n≤1 := pow_le_one₀ (abs_nonneg _) p
       rw [abs_mul,abs_mul,abs_pow]; gcongr
     _ = _ := by push_cast <;> ring

noncomputable def sail (n:ℕ) (d:ℕ) (x:ℝ) := (pin n x)^(2*d)
theorem sail_bound (n d x): |sail n d x|≤1 := by
  rw [sail,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (throttle_bound _)
end
end Star

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Furrow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Garden
open Code Brief Carry Grid IntegerMultiplication.Fourier Staff Strip Finset

variable {I:Type} {r:Regime I}
variable {D s t l m:I→ℕ} [∀ i,NeZero (s i)]
variable (d:Realizes r D) (S:Realizes r s) (T:Realizes r t) (L: Realizes r l) (M:Realizes r m)
include S T d
include L

include M
theorem ruledWidth :
    Realizes r (fun i=> goal_ (D i) (s i) (t i) (l i) ((m i):ℕ)) :=
  let X:= (((Realizes.fix 2).times d).times (S.plus (.fix 1))).plus T
  let R:= (((Realizes.fix 2).times X).plus ((Realizes.fix 2).times L)).plus (.fix 3)
  (R.times (M.plus (.fix 2))).plus (.fix 1)

end Garden

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Burst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Garden
open Code Brief IntegerMultiplication.Star Carry Grid IntegerMultiplication.Fourier Staff Strip
open scoped BigOperators Real

variable {I:Type} {r:Regime I} {D s t l m F W:I→ℕ}
variable [∀ i,NeZero (s i)] [∀ i,NeZero (t i)]
variable (d:Realizes r D) (S:Realizes r s) (T:Realizes r t) (L:Realizes r l) (M:Realizes r m)
variable (F_:Realizes r F) (W0:Realizes r W)
include d S T M L

noncomputable def climate (y:Bool) (x:ℝ) (s:ℕ):ℂ :=
  bif y then ((x/(s:ℝ):ℝ):ℂ) else (x:ℂ)
end Garden

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Hoard
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Scale
open Param Net IntegerMultiplication.Fourier Staff IntegerMultiplication.Star
open Finset Real
variable {n:ℕ}

-- binary envelope arithmetic
noncomputable section

-- exp unit ≤4 library? search
theorem exp4 : Real.exp 1≤4 := by have h:=Real.exp_one_lt_d9; linarith

end
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Echo_Field
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Echo
open Cap IntegerMultiplication.Fourier Finset Scale Param
variable {d:ℕ}

theorem sourced {J:Type} [Fintype J] (f p: J→ ℂ) {u:ℝ} (hu:0≤u)
    (h:∀ i,‖p i‖≤1) (g:∀ i,‖f i-p i‖≤u) (t:∀ i,‖f i‖≤2) :
    ‖∏ i,f i -∏ i,p i‖≤ Fintype.card J*(2:ℝ)^Fintype.card J*u := by
  classical
  suffices z : ∀ s:Finset J,‖∏ i∈s,f i -∏ i∈s,p i‖ ≤ s.card*(2:ℝ)^s.card*u from z univ
  intro s
  induction s using Finset.induction_on with
  | empty=> simp
  | insert i s v ih=>
    rw [prod_insert v, prod_insert v,card_insert_of_notMem v]
    let a:=∏ i∈s,f i
    let b:=∏ i∈s,p i
    change ‖f i*a-p i*b‖ ≤ _
    rw [show _ - _=(f i-p i)*a+p i*(a-b) from by ring]
    let k:ℕ:=s.card
    have W : ‖a‖ ≤ 2^k := by
      unfold a; rw [norm_prod]
      calc
       _ ≤ ∏ _i∈s,(2:ℝ) := Finset.prod_le_prod (fun _ _=> norm_nonneg _) (fun i _=> t _)
       _ = _ := by simp [k]
    calc
     _ ≤ ‖(f i-p i)*a‖+‖p i*(a-b)‖ := norm_add_le _ _
     _ ≤ u*2^k+1*(k*2^k*u) := by simp only [norm_mul]; apply add_le_add (mul_le_mul (g i) W (norm_nonneg _) hu)
                                                 (mul_le_mul (h i) ih (norm_nonneg _) (by norm_num))
     _ ≤ _ := by push_cast
                 rw [pow_succ]
                 have Q : 0 ≤ (2:ℝ)^k*u := by positivity
                 have T : 0 ≤ (k:ℝ)*2^k*u := by positivity
                 unfold k at *; nlinarith

end Echo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cone_Brigade
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cone
open Echo Scale IntegerMultiplication.Fourier Finset Param Cap
variable (n:ℕ)
variable {n}

noncomputable abbrev Measure (d:ℕ): List (Fin d) := List.ofFn id
theorem measure_specs d:
    (Measure d).length=d ∧ (Measure d).Nodup ∧ ∀ i:Fin d,i∈Measure d := by
  rw [Measure,List.length_ofFn]
  exact ⟨rfl,List.nodup_ofFn.mpr Function.injective_id,fun i=> List.mem_ofFn.mpr ⟨i,rfl⟩⟩

end Cone

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Rafter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Echo Param Scale Strip Cap Loom
variable {d s:ℕ}
theorem moon (i j: Fin d)(h:i<j): j.rev< i.rev:=Fin.rev_lt_rev.mpr h

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Dye
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Strip Staff
variable (f k r:ℕ)
noncomputable def go (n:ℕ) :=
  if n < r then f*k+n else (f-1-(n-r)/k)*k+(n-r)%k
noncomputable def undo_ (n:ℕ):=
  if n < f*k then r+((f-1-n/k)*k+n%k) else n-f*k
theorem divv {a b c:ℕ} (e:a < c):
    (a+c*b)/c=b ∧ (a+c*b)%c=a := by
  have z:0 < c:=by omega
  rw [Nat.add_mul_div_left _ _ z,Nat.add_mul_mod_self_left]
  simp [Nat.div_eq_of_lt e,Nat.mod_eq_of_lt e]

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Shift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Cap Echo Finset
variable {n m:ℕ}

noncomputable def debt (n a:ℕ):=n - a%n

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Ensemble
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Cap Echo Strip
variable {d:ℕ}
noncomputable abbrev march : List (Fin d) := List.finRange d

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Birch_Shell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Birch
open Grid Bits Code Carry Cone
-- disk-round to nonnegative integer, natural bounds delivered with approximation powers
variable (w n:ℕ)
theorem rounded (x:ℕ)
    (p: |(x:ℝ)/(2:ℝ)^(w+1)-n| ≤ 1/2-1/4):
    (x+2^w)/2^(w+1) = n := by
  have h : (0:ℕ)<2^w := by positivity
  rw [abs_le] at p
  have h0 : (0:ℝ)<2^w := by positivity
  rw [pow_succ] at *
  have y: (n:ℝ) -1/4 ≤ x/((2:ℝ)^w*2) := by linarith [p.1]
  have z: (x:ℝ)/((2:ℝ)^w*2) ≤ n+1/4 := by linarith [p.2]
  rw [le_div_iff₀ (by positivity)] at y
  rw [div_le_iff₀ (by positivity)] at z
  have A : n*(2^w*2) ≤ x+2^w := by
    exact_mod_cast (show (n:ℝ)*(2^w*2) ≤ (x:ℝ)+2^w by nlinarith)
  have B : x+2^w < (n+1)*(2^w*2) := by
    exact_mod_cast (show (x:ℝ)+2^w< (n+1)*(2^w*2) by nlinarith)
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr B))
    ((Nat.le_div_iff_mul_le (by omega)).mpr A)
theorem empty (x:ℕ)
    (p: |-(x:ℝ)/(2:ℝ)^(w+1)-n| < 1/2):
    n=0 := by
  rw [abs_lt] at p
  have e : 0 ≤ (x:ℝ)/ (2:ℝ)^(w+1) := by positivity
  by_contra h
  have f : (1:ℝ)≤ n := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [neg_div] at p; linarith

end Birch

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_SM_Output
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Simulation with a fresh, absolutely addressed output tape. This allows us to combine
algorithms entirely in the stack model. -/

namespace SM
variable {A Q I : Type}

open TM (Tape)

noncomputable def preserve (a : A) : A × TM.Move := (a, .stay)
noncomputable def right (a : A) : A × TM.Move := (a, .right)

/-- `none` indexes the fresh output tape, `none` in the PC type means copying. -/
noncomputable def withOutput [DecidableEq I] (k : I) (m : TM.Rule (Option A) Q I) :
    TM.Rule (Option A) (Option Q) (Option I)
  | some q, a =>
    match m q (fun i => a (some i)) with
    | none => some (none, fun i => preserve (a i))
    | some (q', o) => some (some q', fun i => match i with
      | none => preserve (a i)
      | some j => o j)
  | none, a => (a (some k)).map fun v =>
    (none, fun i => match i with
    | none => right (some v)
    | some j => if j=k then right none else preserve (a i))

noncomputable def configOut (x : TM.Config (Option A) Q I) (Y : Tape (Option A)) :
    TM.Config (Option A) (Option Q) (Option I) :=
  ⟨some x.pc, fun i => match i with
    | none => Y
    | some j => x.tape j⟩

variable [DecidableEq I] {k : I} {m : TM.Rule (Option A) Q I}

theorem lift_one (x y : TM.Config (Option A) Q I)
    (h : TM.advance m x = some y) (Y : Tape (Option A)) :
    TM.advance (withOutput k m) (configOut x Y) = some (configOut y Y) := by
  rcases x with ⟨pc,tape⟩
  let a := fun i => (tape i).view 0
  cases hm : m pc a with
  | none =>
    simp [a] at hm -- does simp change?
    simp [TM.advance, hm] at h
  | some op =>
    rcases op with ⟨q,o⟩
    simp only [TM.advance, show (fun i => (tape i).view 0)=a from rfl, hm, Option.map_some, Option.some.injEq] at h
    subst y
    dsimp [TM.advance, configOut, withOutput]
    rw [hm]
    simp only [Option.map_some, Option.some.injEq, TM.Config.mk.injEq, true_and]
    funext i
    cases i with
    | none => exact Action.apply_stay _
    | some j => rfl

theorem lift_many {x y : TM.Config (Option A) Q I} {n}
    (h : Trace (TM.advance m) x n y) (Y : Tape (Option A)) :
    Trace (TM.advance (withOutput k m)) (configOut x Y) n (configOut y Y) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (lift_one _ _ h _) ih

/-- Streaming from a (some k) tape whose view is the stack display. The output tape
pos may start anywhere. The specification says precisely which symbols changed. -/
theorem drain {s : List A} {ts : Option I → Tape (Option A)}
    (he : (ts (some k)).view = display s) :
    ∃ ts',
      Trace (TM.advance (withOutput k m)) ⟨none, ts⟩ s.length ⟨none, ts'⟩ ∧
      TM.advance (withOutput k m) ⟨none, ts'⟩ = none ∧
      ∀ i, (ts' none).absolute i =
        if (ts none).pos ≤ i ∧ i < (ts none).pos + (s.length : ℤ)
        then display s (i-(ts none).pos) else (ts none).absolute i := by
  induction s generalizing ts with
  | nil =>
    refine ⟨ts, .nil _, ?_, ?_⟩
    · simp [TM.advance, withOutput, he, display_top]
    · intro i
      simp
  | cons x s ih =>
    have h0 : (ts (some k)).view 0 = some x := by rw [he, display_top]; rfl
    let ts₁ : Option I → Tape (Option A) := fun i => (ts i).apply
      (match i with
      | none => right (some x)
      | some j => if j=k then right none else preserve ((ts i).view 0))
    have hs : TM.advance (withOutput k m) ⟨none, ts⟩ = some ⟨none, ts₁⟩ := by
      simp only [TM.advance, withOutput, h0, Option.map_some]; rfl
    have hv : (ts₁ (some k)).view = display s := by
      funext i
      simp only [ts₁, ↓reduceIte, right, Tape.apply, TM.Move.shift, he, Action.pop_array]
    obtain ⟨ts', h₁, halt, hw⟩ := ih hv
    refine ⟨ts', ?_, halt, ?_⟩
    · simpa [Nat.add_comm] using Trace.cons hs h₁
    · intro i
      let p := (ts none).pos
      have hnext : (ts₁ none).pos = p+1 := rfl
      have hwrite : (ts₁ none).absolute i = if i=p then some x else (ts none).absolute i :=
        (ts none).absolute_apply _ _
      rw [hw i, hnext, hwrite]
      change (if p + 1 ≤ i ∧ i < p + 1 + (s.length : ℤ) then display s (i - (p+1))
        else if i = p then some x else (ts none).absolute i) =
        if p ≤ i ∧ i < p + (((x::s).length : ℕ) : ℤ) then display (x::s) (i-p) else _
      have hlen : (((x::s).length : ℕ) : ℤ)=s.length+1 := by simp
      by_cases h : p+1 ≤ i ∧ i < p+1+s.length
      · rw [ite_eq_left h, ite_eq_left (by omega)]
        have e : ∃ n : ℕ, i-(p+1)=(n:ℤ) :=
          ⟨(i-(p+1)).toNat, by omega⟩
        obtain ⟨n,hn⟩ := e
        rw [hn, show i-p=((n+1:ℕ):ℤ) by omega]
        rfl
      · rw [ite_eq_right h]
        by_cases hx : i=p
        · rw [ite_eq_left hx, ite_eq_left (by omega), hx, sub_self, display_top]
          rfl
        · rw [ite_eq_right hx, ite_eq_right (by omega)]


noncomputable def complete (k : I) (m : Rule A Q I) :
    TM.Rule (Option A) (Option (PC A Q I)) (Option I) :=
  withOutput k (toTM m)

theorem complete_run {n : ℕ} {i k : I} {s : List A} {q} {g : Rule A Q I} {x}
    (h : Trace (advance g) (origin q i s) n x) (hg : advance g x = none) :
    let load : Option I → Tape (Option A) := fun j => if j=some i
      then Tape.loaded none (s.map some) else Tape.loaded none []
    ∃ done,
      Trace (TM.advance (complete k g)) ⟨some (Sum.inl q), load⟩
        (2*n+1+(x.stack k).length) done ∧
      TM.advance (complete k g) done = none ∧
      TM.whole none ((x.stack k).map some) (done.tape none) := by
  let U : Tape (Option A) := Tape.loaded none []
  let B : I → Tape (Option A) := fun j => if j=i then Tape.loaded none (s.map some) else U
  have hb : faithful (origin q i s).stack B := by
    intro j
    dsimp [B, origin]
    split
    · exact display_loaded s
    · exact display_loaded []
  obtain ⟨T, he, ht⟩ := simulate h B hb
  have hh := simulate_halt hg he
  have hprefix := lift_many (k := k) ht U
  let W : Option I → Tape (Option A) := fun l => match l with
    | none => U
    | some j => T j
  have hp : Trace (TM.advance (complete k g))
      ⟨some (Sum.inl q), fun j => if j=some i then Tape.loaded none (s.map some) else U⟩
      (2*n) ⟨some (.inl x.pc), W⟩ := by
    have e : (configOut (TM.Config.mk (Sum.inl q : PC A Q I) B) U) =
        TM.Config.mk (some (Sum.inl q)) (fun j => if j=some i then Tape.loaded none (s.map some) else U) := by
      unfold configOut
      congr 1
      funext j
      cases j <;> simp [B]
    rw [← e]
    exact hprefix
  have hemit₁ : TM.advance (complete k g) ⟨some (.inl x.pc), W⟩ = some ⟨none, W⟩ := by
    have e₀ : toTM g (.inl x.pc) (fun i => (T i).view 0) = none := by
      change ((toTM g (.inl x.pc) (fun i => (T i).view 0)).map _) = none at hh
      cases e : toTM g (.inl x.pc) (fun i => (T i).view 0) <;> simp_all
    change (withOutput k (toTM g) _ (fun i => (W i).view 0)).map _ = _
    unfold withOutput
    simp only [show (fun i => (W (some i)).view 0) = (fun i => (T i).view 0) from rfl, e₀,
      Option.map_some, Option.some.injEq]
    simp [preserve, Action.apply_stay]
  obtain ⟨ts', hd, halt, hw⟩ := drain (ts := W) (m := toTM g) (k := k) (he k)
  refine ⟨⟨none, ts'⟩, Trace.trans (Trace.trans hp (Trace.single hemit₁)) hd, halt, ?_⟩
  funext j
  have heq := hw j
  have hz : (W none).pos = 0 := rfl
  rw [hz, zero_add, sub_zero] at heq
  change (ts' none).absolute j = (Tape.loaded none _).view (j-0)
  rw [sub_zero, heq, display_loaded]
  split
  · rfl
  · next hn =>
    change U.view (j-0) = display _ j
    rw [sub_zero, show U.view=display [] from display_loaded [], display_empty]
    cases j with
    | negSucc _ => rfl
    | ofNat b =>
      change none = (x.stack k)[b]?
      apply Eq.symm
      apply List.getElem?_eq_none
      change ¬ ((0:ℤ) ≤ (b:ℤ) ∧ (b:ℤ) < _) at hn
      omega
end SM

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Prog_Compile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

section
open Classical

omit [Fintype A] in
theorem ix_val (i) (h : i ∈ used U) : (ix U i).val = i := by simp [ix, h]

omit [Fintype A] in
theorem touched_mem (Γ c) (h : (Γ,c) ∈ U) : touched c ∈ used U := by
  simp only [used, List.mem_cons, List.mem_map]
  exact Or.inr ⟨(Γ,c), h, rfl⟩

end

-- Helpers for proofs of step rules.
omit [Fintype A] in
theorem next (q : Pc U) (q' : Pc U) (r : Reg A) (c : List (Ptr U))
    {g : SM.Rule (Sym U) (Pc U) (Ix U)}
    (h : g q (SM.tops (machine U q r c)) = some (q', fun _ => .skip)) :
    SM.advance g (machine U q r c) = some (machine U q' r c) := by
  unfold SM.advance
  change Option.map _ (g q _) = _
  rw [h]
  rfl

omit [Fintype A] in
theorem next_do (q q' : Pc U) (r r' : Reg A) (c c' : List (Ptr U))
    (i : Ix U) (a : SM.Action (Sym U))
    {g : SM.Rule (Sym U) (Pc U) (Ix U)}
    (h : g q (SM.tops (machine U q r c)) = some (q', update U i a))
    (hx : ∀ l, (update U i a l).perform ((machine U q r c).stack l) =
      (machine U q' r' c').stack l) :
    SM.advance g (machine U q r c) = some (machine U q' r' c') := by
  unfold SM.advance
  change Option.map _ (g q _) = _
  rw [h]
  simp only [Option.map_some, Option.some.injEq]
  change SM.Config.mk q' _ = SM.Config.mk q' _
  congr
  exact funext hx

omit [Fintype A] in
theorem ret_step (r : Reg A) (p : Ptr U) (c : List (Ptr U)) :
    SM.advance (compile U) (machine U none r (p::c)) = some (machine U (some p) r c) := by
  apply next_do U none (some p) r r (p::c) c none .pop
  · rfl
  · intro l
    cases l <;> simp [machine, update, SM.Action.perform]

theorem pc_good {Γ c} (h : Good U Γ c) :
    pc U Γ c = some ⟨_, h (sites_self c Γ)⟩ := by
  simp [pc, h (sites_self c Γ)]

set_option maxRecDepth 1024 in
theorem Run.compile_ok {Γ c r n s}
    (h : Run Γ c r n s) (hg : Good U Γ c) (ha : Above U Γ) (k : List (Ptr U)) :
    Trace (SM.advance (compile U))
      (machine U (pc U Γ c) r k) n (machine U none s k) := by
  classical
  induction h generalizing k with
  | @pass Γ r =>
    rw [pc_good U hg]
    exact Trace.single (next U _ _ _ _ rfl)
  | @push Γ i a r =>
    have hi := touched_mem U Γ (.push i a) (hg (sites_self _ _))
    change i ∈ used U at hi
    rw [pc_good U hg]
    apply Trace.single
    apply next_do U _ _ r (Function.update r i (a::r i)) k k (some (ix U i)) (.push (.inl a)) (g := compile U)
    · rfl
    · intro l
      cases l with
      | none => simp [machine, update, SM.Action.perform, Function.update_of_ne]
      | some j =>
        by_cases e : j=ix U i
        · subst j
          simp [machine, update, SM.Action.perform, ix_val U _ hi]
        · have e' : j.val ≠ i := fun hz => e (Subtype.ext (hz.trans (ix_val U _ hi).symm))
          simp [machine, update, SM.Action.perform, e, e', Function.update_of_ne]
  | @pop Γ i r =>
    have hi := touched_mem U Γ (.pop i) (hg (sites_self _ _))
    change i ∈ used U at hi
    rw [pc_good U hg]
    apply Trace.single
    apply next_do U _ _ _ _ _ _ (some (ix U i)) .pop (g := compile U)
    · rfl
    · intro l
      cases l with
      | none => simp [machine, update, SM.Action.perform, Function.update_of_ne]
      | some j =>
        by_cases e : j=ix U i
        · subst j
          cases h : r ((ix U i).val) <;>
            simp_all [machine, update, SM.Action.perform, ix_val U _ hi]
        · have e' : j.val ≠ i := fun hz => e (Subtype.ext (hz.trans (ix_val U _ hi).symm))
          simp [machine, update, SM.Action.perform, e, e', Function.update_of_ne]
  | @look Γ i f r n r' h ih =>
    have hh := hg (sites_self _ _)
    have hi := touched_mem U Γ (.look i f) hh
    change i ∈ used U at hi
    have hchild (o : Option A) : Good U Γ (f o) := by
      intro l hl
      apply hg
      rw [sites]
      simp only [List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨o, mem_options o, hl⟩
    refine Trace.cons (y := machine U (pc U Γ (f (r i).head?)) r k) ?_ (ih (hchild _) ha _)
    rw [pc_good U hg]
    apply next U
    have e := ix_val U i hi
    dsimp [compile, machine, SM.tops]
    cases hlist : r i <;> simp [e, hlist]
  | @join Γ c d r n₁ s n₂ t h₁ h₂ ih jh =>
    have hc : Good U Γ c := by
      intro l hl
      apply hg
      rw [sites]
      simp [hl]
    have hd : Good U Γ d := by
      intro l hl
      apply hg
      rw [sites]
      simp [hl]
    let p : Ptr U := ⟨(Γ,d), hd (sites_self _ _)⟩
    have ep : pc U Γ d = some p := pc_good U hd
    refine Trace.trans (Trace.trans (Trace.cons (y := machine U (pc U Γ c) r (p::k)) ?_
      (ih hc ha _)) (Trace.single (ret_step U s p k))) ?_
    · rw [pc_good U hg]
      apply next_do U _ _ _ _ k (p::k) none (.push (.inr p)) (g := compile U)
      · dsimp [compile, machine, SM.tops]
        rw [ep]
        rfl
      · intro l
        cases l <;> simp [machine, update, SM.Action.perform, Function.update_of_ne]
    · rw [← ep]
      exact jh hd ha k
  | @tie Γ c r n s h ih =>
    have hc : Good U (c::Γ) c := by
      intro l hl
      apply hg
      rw [sites]
      simp [hl]
    have he : Above U (c::Γ) := by
      intro i a ha'
      cases i with
      | zero =>
        have h : c=a := by simpa using ha'
        subst a
        exact hc
      | succ j =>
        simpa using ha j a (by simpa using ha')
    refine Trace.cons ?_ (ih hc he k)
    rw [pc_good U hg]
    exact next U _ _ _ _ rfl
  | @again Γ i c r n s eq h ih =>
    refine Trace.cons ?_ (ih (ha _ _ eq) ?_ k)
    · rw [pc_good U hg]
      apply next U
      simp [compile, eq]
    · intro j d e
      simp only [List.getElem?_drop] at e
      simpa [List.drop_drop, add_comm] using ha _ _ e


end Prog

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Interface
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

theorem raw_push (l) (a : Ltr) :
    Function.update (raw l) 0 (a::raw l 0)=raw (a::l) := by
  funext i
  by_cases h : i=0
  · subst_vars; simp [raw]
  · simp [raw, h]

theorem raw_pop (l) (a : Ltr) :
    Function.update (raw (a::l)) 0 (raw (a::l) 0).tail=raw l := by
  funext i; by_cases h : i=0
  · subst_vars; simp [raw]
  · simp [raw, h]

theorem Does.push (E a s) : Does (.push 0 a) E s (a::s) 1 := by unfold Does; rw [← raw_push]; exact .push

theorem Does.pop (E a s) : Does (.pop 0) E (a::s) s 1 := by unfold Does; rw [← raw_pop s a]; exact .pop

theorem Does.br (a : Ltr) (f : Option Ltr → Cmd) (E x t y)
    (h : Does (f (some a)) E x y t) :
    Does (.look 0 fun v => Prog.join (.pop 0) (f v)) E (a::x) y (1+(1+1+1+t)) := by
  apply Prog.Run.look (c := fun v => .join _ _)
  rw [show ((raw (a::x)) 0).head? = some a from rfl]
  exact Prog.Run.join (Does.pop ..) h

noncomputable def codeX : Cmd := inList (.join (.tie codeY) (.push 0 (.bit false))) (.pass)

theorem Ybase (E) : Does codeY (codeY::E) [] [.bit false] 5 := by
  have hpop : Does (.pop 0) (codeY::E) [] [] 1 := by
    have e : Function.update (raw []) 0 ((raw []) 0).tail=raw [] := by
      funext i
      cases i <;> simp [raw]
    simpa only [e] using (Prog.Run.pop (Γ:=codeY::E) (i:=0) (r:=raw []))
  change Does (.look 0 _) _ [] _ (1+(1+1+1+1))
  apply Prog.Run.look
  exact Prog.Run.join hpop (Does.push ..)

noncomputable def go : Cmd := Prog.join (.tie codeX) (.push 0 .node)

noncomputable abbrev Pair := List Bool × List Bool

end Interface

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_Launch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Brief
open Interface Strip Code Bits Param Carry
variable {I : Type}

/-- Count length logarithmic bits and put on header in normalized-linear time, regardless of whether n sufficiently large. -/
noncomputable abbrev measure (n:I→ℕ):I→ℝ := fun i=> (n i:ℝ)+1
theorem here (n:I→ℕ) (i:I) : 1 ≤ measure n i := by unfold measure; simp

end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Ordinal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Strip Dims Loom Cap Atoll
variable {A B C:Type}
theorem prod_get (l:List A)(q:List B)(i j:ℕ)(h:i<l.length)(v:j<q.length):
    (l.product q)[i*q.length+j]'(by rw [show (l.product q).length=l.length*q.length from List.length_product _ _]; nlinarith [Nat.mul_le_mul_right q.length h])=(l[i],q[j]) := by
  have aux (l : List A) (i : ℕ) (hi : i < l.length) :
      (l.product q)[i*q.length+j]? = some (l[i],q[j]) := by
    induction l generalizing i with
    | nil => simp at hi
    | cons a l ih =>
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add]
        change (q.map (fun y => (a,y)) ++ l.product q)[j]? = _
        rw [List.getElem?_append_left (by simpa using v)]
        simp [v]
      | succ i =>
        change (q.map (fun y => (a,y)) ++ l.product q)[(i+1)*q.length+j]? = _
        rw [List.getElem?_append_right (by simp only [List.length_map, Nat.succ_mul]; omega)]
        simp only [List.length_map, List.getElem_cons_succ]
        have heq : (i+1)*q.length+j-q.length = i*q.length+j := by rw [Nat.succ_mul]; omega
        rw [heq]
        exact ih i (Nat.lt_of_succ_lt_succ hi)
  have e := aux l i h
  rw [List.getElem?_eq_getElem (by rw [show (l.product q).length=l.length*q.length from List.length_product _ _]; nlinarith [Nat.mul_le_mul_right q.length h])] at e
  exact Option.some.inj e

end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Numbers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Strip Dims Adic Code Bits Axon Cap Loom Staff Brief Carry Echo
-- Trace exact binary labels general purpose
noncomputable abbrev ink (x:Fin 2) : Bool:=decide (x.val=1)
noncomputable abbrev recolor := List.map ink
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Reel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Strip Code Dims Cap Loom Staff Brief Carry Echo
open Atoll
variable {I J : Type}
  (n:I→ℕ)
  {r:Regime I}
variable (k i:ℕ)
theorem map_(v:Bool):
    (List.ofFn (id:Fin k→Fin k)).map (fun t=> if v then t else t.rev) =
      if v then march else march.reverse:=by
  cases v
  · simp only [Bool.false_eq_true, ↓reduceIte, List.map_ofFn]
    apply List.ext_getElem (by simp [march])
    intro i s h; simp [march,Fin.ext_iff,Fin.rev,Nat.sub_sub];omega
  simp [march,List.finRange]
variable {A:Type}
theorem fold_r (t : Fin k→A→A)(x)(v:Bool):
    (List.ofFn (id:Fin k→Fin k)).foldr (fun i a=>t (if v then i else i.rev) a) x =
      (if v then march else march.reverse).foldr t x :=by
  rw [←map_]
  rw [List.foldr_map] -- lemma?

end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Channel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dune
open Param Scale Strip Code Dims Cap Loom Staff Brief Carry Echo Atoll Wave
variable {X:Type}[Codec X]
noncomputable def collect (x: List X × X):X:= x.1.headD x.2
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Valve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Morse
open Net Strip Loom Adic Grid Axon Finset
open Code Bits Hook Matrix
variable {k w n:ℕ}
  (p:ℕ)
  (q:Bits.Word)
noncomputable abbrev oneE {X:Type} : X≃(Fin 1→X) where
  toFun x:=fun _=>x
  invFun x:=x 0
  left_inv _:=rfl
  right_inv x:=by ext i; change x 0=x i; congr; exact Subsingleton.elim _ _

noncomputable abbrev doubleBank {α:Type} (b:ℕ→α)(i:ℕ):=b (2*i)
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Canon
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Morse
open Net Strip Loom Adic Grid Axon Finset
open Code Bits Hook Matrix
variable {k w:ℕ}
  (p:ℕ)
  (q:Bits.Word)
noncomputable section
theorem stairN (k):layers (k+1)= (0:Fin (k+1)) :: (layers k).map Fin.succ := by
  unfold layers; rw [List.ofFn_succ,List.map_ofFn]; rfl

-- map to Halo.color via pixel
variable {h:ℕ}

open Param
theorem rev_s (i:Fin k): Fin.rev (i.succ)=(Fin.rev i).castSucc := by
  have := i.isLt
  exact Fin.ext (by change k+1-(i.val+1+1)=k-(i.val+1); omega)
end
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Pilot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Morse
open Net Strip Loom Adic Grid Axon Finset Code Earth
variable {X:Type} {k w:ℕ}
-- zip interleave
noncomputable abbrev duo (x:X×X) : List X:=[x.1,x.2]
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Opus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Morse
open Net Strip Loom Adic Grid Axon Finset Code Bits
noncomputable section
noncomputable def follow {X} (l:List X):List X:=l.tail
end
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Moira_Sheet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Moira
open Strip Code Param Scale Brief Carry
open Morse Axon Grid
variable {I:Type}{A:I→Type}
variable (n len wid:I→ℕ)
noncomputable abbrev midN (i:I):ℕ:= 2^len i
end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Rivulet_Order
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Rivulet
open IntegerMultiplication.Fourier Finset
variable {s t:ℕ}(f:Fin t→ Fin s)
noncomputable abbrev plate (i:ℕ):=List.finRange i
@[simp] theorem lengthPlate (i): (plate i).length=i:=List.length_finRange
@[simp] theorem every (i:Fin s):i∈plate s:=by simp [plate]
theorem increasing : (plate s).Pairwise ((·<·):Fin s→Fin s→Prop):= by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj v
  simp [plate]; exact v

noncomputable def many (i:Fin s):=List.count i (List.ofFn f)
noncomputable def flow:= (plate s).flatMap (fun i=> List.replicate (many f i) i)
theorem permutes :
    (flow f).Perm (List.ofFn f) := by
  apply List.perm_iff_count.mpr
  intro a
  -- h not used? flow not unfolded!
  suffices t : ∀ (l:List (Fin s)) (v:l.Nodup), List.count a
      (l.flatMap fun i=>List.replicate (many f i) i) = if a∈ l then many f a else 0 by
    simpa [flow,many] using t (plate s) (List.nodup_finRange s)
  intro l v
  induction l with
  | nil=>simp
  | cons i l ih=>
    obtain ⟨e,g⟩:=List.nodup_cons.mp v
    by_cases u:i=a
    · subst a; simp [ih g,e]
    have d:a≠i:=Ne.symm u
    simp [List.count_replicate, u,d,ih g]

theorem patterned : (flow f).Pairwise (·≤·) := by
  rw [flow,List.pairwise_flatMap]
  constructor
  · intro a _
    apply List.pairwise_replicate.mpr
    simp
  apply increasing.imp
  intro i j h x hx y hy
  have a:=List.mem_replicate.mp hx
  have d:=List.mem_replicate.mp hy
  simp_all

  exact h.le
theorem period (a:Monotone f): flow f=List.ofFn f := by
  apply List.Perm.eq_of_pairwise _ (patterned _) _ (permutes _)
  · intro a b _ _; exact Fin.le_antisymm
  have e : (plate t).map f=List.ofFn f:=by simp [plate,List.finRange,Function.comp_def]
  rw [← e,List.pairwise_map]; exact increasing.imp (fun {_ _} t=>a t.le)
variable [NeZero t] [NeZero s] (h:s≤t)
include h

omit h in
omit [NeZero t] [NeZero s] in
theorem eN (i:Fin s):
    many f i = ((plate t).filter (fun j=> f j == i)).length := by
  have v : List.ofFn f=(plate t).map f:= by simp [plate,List.finRange,Function.comp_def]
  unfold many; rw [List.count_eq_length_filter,v, List.filter_map] -- ?
  simp [Function.comp_def]
-- filter pairwise ordered
omit h in
omit [NeZero t] [NeZero s] in
theorem along (i:Fin s): ((plate t).filter (fun j=> f j == i)).Pairwise ((·<·):Fin t→Fin t→Prop) := by
  apply List.Pairwise.filter _ increasing

-- wrap split : own offset Fin.s. arithmetic lemma use Z.
end Rivulet

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Rivulet_Pass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Rivulet
open IntegerMultiplication.Fourier Strip Code
variable {s t:ℕ}[NeZero s][NeZero t] (h:s≤t)
variable {X:Type}[Codec X]
variable (u:X)
variable (g:Fin t→Fin s)

-- movement
variable (x:Fin t→X) (a:ℤ)
noncomputable abbrev cropped := fun v:Fin s=>x ⟨v.val,v.isLt.trans_le h⟩
end Rivulet

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Grove
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Moira Param Scale Strip Code
open Rivulet Grid Echo Cone Cap Brief Staff IntegerMultiplication.Fourier
open Finset
variable (L:ℕ)
noncomputable abbrev Radius:=2*L+1
noncomputable def shift (i:Fin (Radius L)):ℤ:=i.val-L
theorem opportunity : Function.Injective (shift L):=by
  intro i j h; apply Fin.ext
  unfold shift at h; omega
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Rank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Strip Code
open Code.Task
variable {I X Y : Type} {w : I→ℝ} {z : I→Tree}
variable {S T U V : I→Type}

theorem area {p g:I→ℕ} (a : ∀ i,1≤p i) (b : ∀ i,1≤g i) (k:ℕ)
    (h : ∃ D:ℕ,∀ i,(p i:ℝ)*g i ≤ (D:ℝ)*w i) :
    ∃ E:ℕ,∀ i, ((k:ℝ)*(p i:ℝ)+1)*(g i+1) ≤ (E:ℝ)*w i := by
  obtain ⟨D,t⟩ := h
  refine ⟨(k+1)*2*D,fun i=> ?_⟩
  have P : (1:ℝ)≤p i := by exact_mod_cast a i
  have t₁ : (1:ℝ)≤g i := by exact_mod_cast b i
  specialize t i
  calc
   _ ≤ ((k:ℝ)+1)*p i*((g i:ℝ)*2) := by gcongr <;> linarith
   _ = ((k:ℝ)+1)*2*((p i:ℝ)*g i) := by ring
   _ ≤ _ := by push_cast; rw [mul_assoc _ (D:ℝ)]; gcongr

end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Wisp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Strip Dims Loom Code
variable {I X : Type} (r : Regime I) (N:I→ℕ)
noncomputable abbrev single (_i:I) : ℕ := 1
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Edge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Code Strip Dims Adic Packed Net Earth Loom
noncomputable section
variable {k : ℕ}
noncomputable abbrev stride (i : Fin k) (j : Fin k) := j.val-i.val-1
end
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Flight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Code Strip Dims Adic Packed Net Earth Loom
noncomputable section
variable {I : Type} {r : Regime I}
variable (k w n : I→ℕ)
noncomputable abbrev Sig (k : ℕ) := Fin k×Fin k
noncomputable abbrev Plane (i:I) := Fin (n i)→Sig (k i)
end
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Crops
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Code Bits Dune Cap Finset
variable (p:ℕ)
noncomputable abbrev radix:= (2:ℕ)^p
end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Output
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Code Bits Cone Param Scale Birch Grid Strip Dune Staff Brief
variable {I:Type}
  (n:I→ℕ)
noncomputable abbrev Layer :ℕ:=14000

-- width 2*n ruler disp.
noncomputable abbrev OutPx (n:ℕ):=2*n
end Lea

end IntegerMultiplication
end Computability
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

/-- An eventual upper bound for each fixed positive excess exponent. -/
noncomputable def AllEpsilonBounds (T : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in atTop, (T n : ℝ) ≤ C * n * logScale n ^ ((1 : ℝ) / 2 + ε)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxCoprimeTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Testing a coprime box axis on the stack machine

Setup may write candidate axis lengths in unary: each is polynomial in the
address length. Subtractive Euclid then gives a polynomial-time test on a pair
of axes. Testing each previously chosen axis separately avoids expanding their
product in unary. The predicates `Easy` and `Poly` below quantify over actual
P192 stack programs that restore their scratch and parked data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxCoprimeTest

open IntegerMultiplication.Code

theorem and_fold (l : List Bool) (s : Bool) :
    l.foldl (· && ·) s = true ↔ s = true ∧ ∀ v ∈ l, v = true := by
  induction l generalizing s with
  | nil => simp
  | cons v l ih => simp [List.foldl_cons, ih, and_assoc]

end BoxCoprimeTest

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxShape
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The remainder axis of a densely occupied coprime box

A list of odd coprime moduli occupies the axes with a common padded width. The
address bits left over from division by that width form one fully occupied
power-of-two axis. Widths precede moduli in the resulting pairs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxShape

/-- Form the full-width axes and append the nonempty remainder axis. -/
noncomputable def axes (k l : ℕ) (a : List ℕ) : List (ℕ × ℕ) :=
  a.map (fun x => (l, x)) ++ if k % l = 0 then [] else [(k % l, 2 ^ (k % l))]

/-- Address widths, local padding, coprimality, and occupied volume. -/
structure Valid (k l : ℕ) (box : List (ℕ × ℕ)) : Prop where
  widthSum : (box.map Prod.fst).sum = k
  axisBounds : ∀ p ∈ box, 0 < p.1 ∧ p.1 ≤ l ∧ 2 ≤ p.2 ∧ p.2 ≤ 2 ^ p.1
  coprime : (box.map Prod.snd).Pairwise Nat.Coprime
  axisCount : box.length ≤ k / l + 1
  density : 2 ^ k ≤ 2 * (box.map Prod.snd).prod

end BoxShape

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxFin
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite cyclic and padded coordinates of a valid coprime box -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

variable (box : List (ℕ × ℕ))

/-- The axis order in the group used by the CRT transform. -/
noncomputable def modulus (i : Fin box.length) : ℕ := (box.get i).2

/-- Number of the unused addresses on this axis. -/
noncomputable def padding (i : Fin box.length) : ℕ := 2 ^ (box.get i).1 - modulus box i

variable {box} {k l : ℕ}

theorem modulus_neZero (hb : BoxShape.Valid k l box) (i : Fin box.length) :
    NeZero (modulus box i) := by
  have h := (hb.axisBounds _ (List.get_mem box i)).2.2.1
  exact ⟨Nat.ne_of_gt (by unfold modulus; omega)⟩

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxMaskStep
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A tape pass for one padded axis

For each valid outer coordinate copy the current inner mask. For each invalid
one emit an equally long block of false flags. The P192 stack task bounds the
work by a constant times the resulting rectangular volume, including all copies.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxMaskStep
open IntegerMultiplication Code Bits

noncomputable abbrev Input := (Tally × Tally) × List Bool

noncomputable def budget (p : Input) : ℕ := (p.1.1.length + p.1.2.length + 1) * (p.2.length+1)

noncomputable def applyAxis (p : Input) : List Bool :=
  (List.replicate p.1.1.length p.2).flatten ++ List.replicate (p.1.2.length * p.2.length) false

theorem repeat_false (a b : ℕ) :
    (List.replicate a (List.replicate b false)).flatten = List.replicate (a*b) false := by
  induction a with
  | zero => simp
  | succ a ih => rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_append_replicate, Nat.succ_mul, Nat.add_comm]

end BoxMaskStep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTIsomorphism
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scaled residues of mixed-radix addresses

Axis zero varies fastest. The scaled Chinese remainder isomorphism is additive, and its
coordinate of a mixed-radix rank is the original digit translated by a function of
strictly earlier digits. Composite, pairwise coprime radices are allowed.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRT

open Finset
variable {d : ℕ}

/-- Place value for the digit on axis `i`. -/
noncomputable def «prefix» (a : Fin d → ℕ) (i : Fin d) : ℕ := ∏ j ∈ Iio i, a j

/-- Mixed-radix rank. This is also defined for unbounded digits. -/
noncomputable def rank (a t : Fin d → ℕ) : ℕ := ∑ i, «prefix» a i * t i

variable (a : Fin d → ℕ) (h : Pairwise (fun i j => (a i).Coprime (a j)))

/-- Mathlib's tuple-to-address encoding orders axes by these very place values. -/
theorem rank_eq_finPiFinEquiv (t : ∀ i, Fin (a i)) :
    rank a (fun i => t i) = (finPiFinEquiv t : ℕ) := by
  rw [rank, finPiFinEquiv_apply]
  apply sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  exact prod_bij' (fun (j : Fin d) hj => (⟨j.val, show j < i from mem_Iio.mp hj⟩ : Fin i.val))
    (fun j _ => Fin.castLE i.isLt.le j)
    (fun _ _ => mem_univ _) (fun j _ => mem_Iio.mpr j.isLt)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxRank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Mixed-radix rank of a slowest-axis-first traversal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxRank

/-- Position of a tuple in lexicographic traversal, with the outermost axis first. -/
noncomputable def position : List ℕ → List ℕ → ℕ
  | _ :: axes, digit :: digits => digit * axes.prod + position axes digits
  | _, _ => 0

end BoxRank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxOrder
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The validity mask in tape order

The box directory lists the fastest axis first. The mask builder traverses the
axes in reverse, making a row of the faster axes for each valid digit and
inserting a row of zeros for each unused digit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxOrder

/-- A lexicographic scan accepts exactly the tuples whose every digit is valid. -/
noncomputable def expand : List (ℕ × ℕ) → List Bool
  | [] => [true]
  | (a, b) :: xs =>
    let row := expand xs
    (List.replicate a row).flatten ++ List.replicate (b * row.length) false

noncomputable def total (s : ℕ × ℕ) : ℕ := s.1 + s.2

@[simp] theorem length_expand (xs : List (ℕ × ℕ)) :
    (expand xs).length = (xs.map total).prod := by
  induction xs with
  | nil => simp [expand]
  | cons s xs ih =>
    rcases s with ⟨a,b⟩
    simp [expand, List.length_flatten, ih, total, add_mul]

@[simp] theorem count_expand (xs : List (ℕ × ℕ)) :
    (expand xs).count true = (xs.map Prod.fst).prod := by
  induction xs with
  | nil => simp [expand]
  | cons s xs ih => rcases s with ⟨a,b⟩; simp [expand, List.count_flatten, List.count_replicate, ih]

theorem split_rows {a d : ℕ} (h : d < a) (row tail : List Bool) :
    ∃ rest, (List.replicate a row).flatten ++ tail =
      (List.replicate d row).flatten ++ (row ++ rest) := by
  refine ⟨(List.replicate (a-d-1) row).flatten ++ tail, ?_⟩
  conv_lhs => rw [show a = d + ((a-d-1)+1) by omega, List.replicate_add, List.replicate_succ]
  simp

theorem in_row {pre row rest : List Bool} {i : ℕ} (hi : i < row.length) :
    (pre ++ (row ++ rest))[pre.length + i]? = row[i]? ∧
      ((pre ++ (row ++ rest)).take (pre.length + i)).count true =
        pre.count true + (row.take i).count true := by
  rw [List.getElem?_append_right (by omega : pre.length ≤ pre.length + i),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi,
    List.take_length_add_append, List.take_append_of_le_length hi.le, List.count_append]
  exact ⟨rfl, rfl⟩

/-- The true occurrence at a valid padded address has the dense mixed-radix position. -/
theorem valid_position {ds : List ℕ} {xs : List (ℕ × ℕ)}
    (hd : List.Forall₂ (fun d p => d < p.1) ds xs) :
    let i := BoxRank.position (xs.map total) ds
    i < (expand xs).length ∧ (expand xs)[i]? = some true ∧
      ((expand xs).take i).count true = BoxRank.position (xs.map Prod.fst) ds := by
  induction hd with
  | nil => simp [expand, BoxRank.position]
  | @cons d ax ds xs hd _ ih =>
    obtain ⟨a, b⟩ := ax
    obtain ⟨hi, hget, hcount⟩ := ih
    let row := expand xs
    let i := BoxRank.position (xs.map total) ds
    let pre := (List.replicate d row).flatten
    have hip : i < row.length := hi
    have hp : pre.length = d * (xs.map total).prod := by simp [pre, row, List.length_flatten]
    have hc : pre.count true = d * (xs.map Prod.fst).prod := by
      simp [pre, row, List.count_flatten]
    obtain ⟨rest, heq⟩ := split_rows hd row (List.replicate (b * row.length) false)
    change expand ((a, b) :: xs) = pre ++ (row ++ rest) at heq
    have hin := in_row (pre := pre) (rest := rest) hip
    simp only [List.map_cons, BoxRank.position, heq, ← hp]
    refine ⟨by simp only [List.length_append]; omega, hin.1.trans hget, ?_⟩
    rw [hin.2, hc]
    exact congrArg (_ + ·) hcount

/-- On all padded tuples, the mask accepts exactly those in the product of
the cyclic orders. In particular a bad digit on any axis gives a zero row. -/
theorem padded_position {ds : List ℕ} {xs : List (ℕ × ℕ)}
    (hd : List.Forall₂ (fun d p => d < total p) ds xs) :
    let i := BoxRank.position (xs.map total) ds
    i < (expand xs).length ∧ ((expand xs)[i]? = some true ↔
      List.Forall₂ (fun d p => d < p.1) ds xs) := by
  induction hd with
  | nil => simp [expand, BoxRank.position]
  | @cons d ax ds xs hd _ ih =>
    obtain ⟨a,b⟩ := ax
    let row := expand xs
    let i := BoxRank.position (xs.map total) ds
    have hi : i < row.length := ih.1
    have hd' : d + 1 ≤ a + b := hd
    have hbound : d * row.length + i < (a+b) * row.length := calc
      _ < (d+1) * row.length := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hd'
    change d * (xs.map total).prod + i < (expand ((a,b) :: xs)).length ∧ _
    rw [length_expand, List.map_cons, List.prod_cons]
    refine ⟨by simpa only [row, length_expand, total] using hbound, ?_⟩
    change (expand ((a,b) :: xs))[d * (xs.map total).prod + i]? = some true ↔ _
    rw [List.forall₂_cons]
    change _ ↔ d < a ∧ _
    have hlen : (xs.map total).prod = row.length := (length_expand _).symm
    rw [hlen]
    by_cases hvalid : d < a
    · obtain ⟨rest, heq⟩ := split_rows hvalid row (List.replicate (b * row.length) false)
      change expand ((a,b) :: xs) = _ at heq
      have hp : (List.replicate d row).flatten.length = d * row.length := by
        simp [List.length_flatten]
      rw [heq, ← hp, (in_row hi).1, and_iff_right hvalid]
      exact ih.2
    · have hge : a * row.length ≤ d * row.length + i :=
        (Nat.mul_le_mul_right _ (Nat.le_of_not_gt hvalid)).trans (Nat.le_add_right ..)
      have he : (List.replicate a row).flatten.length = a * row.length := by
        simp [List.length_flatten]
      change ((List.replicate a row).flatten ++ List.replicate (b*row.length) false)[_]? = _ ↔ _
      rw [List.getElem?_append_right (he.trans_le hge), he, List.getElem?_replicate]
      rw [Nat.add_mul] at hbound
      simp [hvalid, show d * row.length + i - a * row.length < b * row.length by omega]

end BoxOrder

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building the dense validity mask in linear output time

The table for a slower axis repeats the mask of the faster axes. Each nontrivial
axis at least doubles the size, so summing over all intermediate tables costs
a constant times the final mask. The input directory contains unary counts of
valid and invalid slots on each axis, slowest first.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxMask
open IntegerMultiplication Code BoxOrder

noncomputable abbrev Counts := ℕ × ℕ

noncomputable def encodeCounts (p : Counts) := (tally p.1, tally p.2)

noncomputable def header (xs : List Counts) := xs.map encodeCounts

noncomputable def legal (xs : List Counts) : Prop := ∀ p ∈ xs, 2 ≤ total p

noncomputable def stepCost (p : Counts) (xs : List Counts) : ℕ :=
  BoxMaskStep.budget (encodeCounts p, expand xs)

theorem step_cost_eq (p : Counts) (xs : List Counts) :
    stepCost p xs = (total p + 1) * ((expand xs).length + 1) := by
  simp [stepCost, BoxMaskStep.budget, encodeCounts, total]

theorem count_size (p : Counts) : size (encodeCounts p) = 2 * total p + 3 := by
  simp [encodeCounts, size_tally, total]
  omega

theorem positive {xs : List Counts} (h : legal xs) : 0 < (expand xs).length := by
  rw [length_expand]
  exact List.prod_pos (by simpa only [List.forall_mem_map] using fun p hp => lt_of_lt_of_le (by decide : 0 < 2) (h p hp))

theorem cost_fold (xs : List Counts) (h : legal xs) :
    Task.foldCost (fun p tail => stepCost p tail + size (encodeCounts p)) xs ≤ 20 * (expand xs).length := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    have hc : legal xs := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hp := h p List.mem_cons_self
    have ht := positive hc
    specialize ih hc
    rw [Task.foldCost, step_cost_eq, count_size]
    have he : (expand (p :: xs)).length = total p * (expand xs).length := by simp
    rw [he]
    nlinarith [Nat.mul_le_mul_right (expand xs).length hp,
      Nat.mul_le_mul_left (total p) (show 1 ≤ (expand xs).length from ht)]

theorem size_header (xs : List Counts) (h : legal xs) :
    size (header xs) ≤ 20 * (expand xs).length := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    have hc : legal xs := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hp := h p List.mem_cons_self
    have ht := positive hc
    specialize ih hc
    change size (encodeCounts p :: header xs) ≤ _
    rw [size_cons, count_size]
    have he : (expand (p :: xs)).length = total p * (expand xs).length := by simp
    rw [he]
    nlinarith [Nat.mul_le_mul_right (expand xs).length hp,
      Nat.mul_le_mul_left (total p) (show 1 ≤ (expand xs).length from ht)]

end BoxMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxMaskedRecords
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear scans between compact and padded record streams

A single validity bit accompanies each padded address. Extraction keeps the
records with a true bit in their original order. Placement consumes one compact
record per true bit and fills the false positions with a padding record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxMaskedRecords

open IntegerMultiplication IntegerMultiplication.Code

variable {A : Type}

/-- Records in valid positions, in tape order. -/
noncomputable def selected (xs : List (Bool × A)) : List A := (xs.filter Prod.fst).map Prod.snd

noncomputable def preferRecord (p : List A × List A) : List A :=
  bif p.2.isEmpty then p.1 else p.2

noncomputable def mergePads (p : List (List A) × List (List A)) : List A :=
  (lock preferRecord [] [] p).flatten

/-- Total encoded volume for a masked scan with `N` slots and record size at most `w`. -/
noncomputable def scanVolume (N w : ℕ) : ℕ := (N+1)*(w+1)

end BoxMaskedRecords

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxScale
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameters for the densely occupied coprime box

The address has `k` bits. Take axes of width `20 * ⌈log₂ k⌉` and use the remaining
bits for a final binary axis. The interval of length `span k / k ^ 2` below each
full axis ceiling eventually contains any prescribed constant times `(k+1)²` cells.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxScale

noncomputable def width (k : ℕ) : ℕ := 20 * Nat.clog 2 k

noncomputable def span (k : ℕ) : ℕ := 2 ^ width k

noncomputable def count (k : ℕ) : ℕ := k / width k

theorem width_pos {k : ℕ} (hk : 1 < k) : 0 < width k :=
  Nat.mul_pos (by decide) (Nat.clog_pos (by decide) hk)

theorem remainder_lt {k : ℕ} (hk : 1 < k) : k % width k < width k :=
  Nat.mod_lt _ (width_pos hk)

theorem span_eq (k : ℕ) : span k = (2 ^ Nat.clog 2 k) ^ 20 := by
  unfold span width
  rw [Nat.mul_comm, Nat.pow_mul]

theorem span_le {k : ℕ} (hk : 1 < k) : span k ≤ (2 * k) ^ 20 := by
  rw [span_eq]
  apply Nat.pow_le_pow_left
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hk
  have hpos := Nat.clog_pos (b := 2) (by decide) hk
  have he : Nat.clog 2 k = (Nat.clog 2 k).pred + 1 := by simp only [Nat.pred_eq_sub_one]; omega
  calc
    2 ^ Nat.clog 2 k = 2 ^ ((Nat.clog 2 k).pred + 1) := congrArg (2 ^ ·) he
    _ = 2 * 2 ^ (Nat.clog 2 k).pred := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ 2 * k := Nat.mul_le_mul_left _ h.le

end BoxScale

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBenes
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

/-- Input and output switches can separate the edges of a permutation into two lanes.
The Hall condition counts both edges at each port, so parallel edges cause no exception. -/
theorem exists_lane_controls {A : Type*} [Fintype A] (p : Equiv.Perm (Bool × A)) :
    ∃ l r : A → Bool, ∀ x : Bool × A, (x.1 ^^ l x.2) = ((p x).1 ^^ r (p x).2) := by
  classical
  let neigh (a : A) := (univ : Finset Bool).image fun b => (p (b,a)).2
  have hh (s : Finset A) : s.card ≤ (s.biUnion neigh).card := by
    have : (univ ×ˢ s : Finset (Bool × A)).card ≤ (univ ×ˢ (s.biUnion neigh) : Finset (Bool × A)).card :=
      card_le_card_of_injOn p (by
        rintro ⟨b,a⟩ hx
        apply mem_product.mpr
        exact ⟨mem_univ _, mem_biUnion.mpr ⟨a, (mem_product.mp hx).2, mem_image.mpr ⟨b, mem_univ _, rfl⟩⟩⟩)
        p.injective.injOn
    simpa using this
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' neigh).mp hh
  let g := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have pick (a : A) : ∃ b : Bool, (p (b,a)).2 = g a := by
    obtain ⟨b,_,hb⟩ := mem_image.mp (hm a)
    exact ⟨b,hb⟩
  choose l hl using pick
  let r (y : A) := (p (l (g.symm y),g.symm y)).1
  have matchPair (a : A) : p (l a,a) = (r (g a), g a) := by
    apply Prod.ext (by simp [r]) (hl a)
  refine ⟨l, r, ?_⟩
  rintro ⟨b,a⟩
  have test : b = l a ↔ (p (b,a)).1 = r (p (b,a)).2 := by
    constructor
    · rintro rfl
      rw [matchPair]
    · intro hb
      let y := (p (b,a)).2
      have he : p (b,a) = p (l (g.symm y),g.symm y) := by
        rw [matchPair, g.apply_symm_apply]
        exact Prod.ext hb rfl
      have h₁ : b = l (g.symm y) := congrArg Prod.fst (p.injective he)
      have h₂ : a = g.symm y := congrArg Prod.snd (p.injective he)
      rwa [← h₂] at h₁
  generalize h₁ : l a = c at *
  generalize h₂ : (p (b,a)).1 = z at *
  generalize h₃ : r (p (b,a)).2 = w at *
  cases b <;> cases c <;> cases z <;> cases w <;> simp_all

section Compile
variable {V : Type*} [DecidableEq V]

theorem lookup_rows {A B : Type*} (T : List (V × A)) (f : A → B) (v : V) :
    ((T.map fun p => (p.1,f p.2)).lookup v) = (T.lookup v).map f := by
  induction T with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    by_cases h : v = a
    · subst v; simp
    · have hb : (v == a) = false := by simpa using h
      simp [List.lookup_cons, hb, ih]

theorem label_join {t : Labels V} (full : ∀ v : V, v ∈ t.map Prod.fst)
    (e : Equation V) (v : V) :
    label (joinLabels e t) v = amend (label t e.left) (label t e.right) e.parity (label t v) := by
  simp only [label, joinLabels, lookup_rows]
  cases h : t.lookup v with
  | none => obtain ⟨row, hrow, hv⟩ := List.mem_map.mp (full v)
            have hn := List.lookup_eq_none_iff.mp h row hrow
            simp [hv] at hn
  | some _ => rfl

theorem complete_join (e : Equation V) (t : Labels V) :
    (joinLabels e t).map Prod.fst = t.map Prod.fst := by simp [joinLabels, List.map_map]

/-- Joined ports have the same component name. -/
theorem joined {t : Labels V} (ht : ∀ v : V, v ∈ t.map Prod.fst) (e : Equation V) :
    (label (joinLabels e t) e.left).1 = (label (joinLabels e t) e.right).1 := by
  simp only [label_join ht, amend, ite_true, if_true]
  split <;> rfl

theorem keep_join {t : Labels V} (ht : ∀ v : V, v ∈ t.map Prod.fst)
    (e : Equation V) {u v : V} (h : (label t u).1 = (label t v).1) :
    (label (joinLabels e t) u).1 = (label (joinLabels e t) v).1 := by
  simp only [label_join ht, amend, h]
  split <;> simp_all

theorem phase_shift_both (a b u v t : Bool) :
    (a ^^ u) = (b ^^ v) → (a ^^ t ^^ u) = (b ^^ t ^^ v) := by revert a b u v t; decide

theorem phase_join (a b l r u v x y p : Bool) :
    (a ^^ u) = (r ^^ y) → (l ^^ x) = (b ^^ v) → (x ^^ y) = p →
    (a ^^ (l ^^ r ^^ p) ^^ u) = (b ^^ v) := by revert a b l r u v x y p; decide

theorem phase_correct (a b u v p : Bool) :
    (a ^^ u) = (b ^^ v) → (u ^^ v) = p → (a ^^ b) = p := by revert a b u v p; decide

theorem coherent_join {t : Labels V} (ht : ∀ v : V, v ∈ t.map Prod.fst)
    (w : V → Bool) (hc : Coherent t w) (e : Equation V) (he : e.Valid w) :
    Coherent (joinLabels e t) w := by
  intro u v
  simp only [label_join ht, amend]
  by_cases hu : (label t u).1 = (label t e.right).1 <;>
    by_cases hv : (label t v).1 = (label t e.right).1 <;>
    simp only [hu, hv, ite_true, if_true, ite_false, if_false] <;> intro hh
  · have h := hc u v (hu.trans hv.symm)
    exact phase_shift_both _ _ _ _ _ h
  · have h₁ := hc u e.right hu
    have h₂ := hc e.left v hh
    unfold Equation.Valid at he
    exact phase_join _ _ _ _ _ _ _ _ _ h₁ h₂ he
  · have h₁ := hc v e.right hv
    have h₂ := hc u e.left hh
    unfold Equation.Valid at he
    exact (phase_join _ _ _ _ _ _ _ _ _ h₁ h₂.symm he).symm
  · exact hc u v hh

theorem compile_invariant (es : List (Equation V)) (w : V → Bool)
    (hw : ∀ e ∈ es, e.Valid w) (t : Labels V) (ht : ∀ v : V, v ∈ t.map Prod.fst)
    (hc : Coherent t w) :
    let t' := compileEquations es t
    Coherent t' w ∧ (∀ u v, Joined t u v → Joined t' u v) ∧
      ∀ e ∈ es, Joined t' e.left e.right := by
  induction es generalizing t with
  | nil => exact ⟨hc, fun _ _ h => h, by simp⟩
  | cons e es ih =>
    have hi := ih (fun f hf => hw _ (List.mem_cons_of_mem _ hf)) (joinLabels e t)
      (complete_join e t ▸ ht) (coherent_join ht w hc e (hw _ (by simp)))
    refine ⟨hi.1, fun u v h => hi.2.1 u v (keep_join ht e h), ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with h | h
    · subst f
      exact hi.2.1 _ _ (joined ht e)
    · exact hi.2.2 _ h

theorem label_initial (ports : List V) (v : V) :
    label (initialLabels ports) v = (v,false) := by
  induction ports with
  | nil => rfl
  | cons w tl ih =>
    by_cases h : v = w
    · subst v; simp [initialLabels,label]
    · have hb : (v == w) = false := by simpa using h
      simpa only [initialLabels,List.map_cons,label,List.lookup_cons,hb] using ih

theorem compile_correct (ports : List V) (hports : ∀ v, v ∈ ports) (es : List (Equation V))
    (w : V → Bool) (hw : ∀ e ∈ es, e.Valid w) :
    ∀ e ∈ es, e.Valid (fun v => (label (compileEquations es (initialLabels ports)) v).2) := by
  have ht : ∀ v : V, v ∈ (initialLabels ports).map Prod.fst := by simpa [initialLabels] using hports
  have hc : Coherent (initialLabels ports) w := by
    intro u v h
    simpa only [label_initial] using congrArg (fun z => false ^^ w z) (show u = v by simpa only [label_initial] using h)
  have hi := compile_invariant es w hw (initialLabels ports) ht hc
  intro e he
  have hc' := hi.1 e.left e.right (hi.2.2 _ he)
  have he' := hw _ he
  unfold Equation.Valid at *
  exact phase_correct _ _ _ _ _ hc' he'

end Compile

theorem lane_parity (a b c d : Bool) :
    ((b ^^ d) = (a ^^ c)) ↔ ((a ^^ b) = (c ^^ d)) := by revert a b c d; decide

theorem portTable_correct {A : Type*} [Fintype A] [DecidableEq A]
    (p : Equiv.Perm (Bool × A)) (ports : List (Bool × A)) (hports : ∀ v, v ∈ ports) :
    ∀ x : Bool × A, (x.1 ^^ (label (portTable p ports) (false,x.2)).2) =
      ((p x).1 ^^ (label (portTable p ports) (true,(p x).2)).2) := by
  obtain ⟨l,r,h⟩ := exists_lane_controls p
  let w (v : Bool × A) := if v.1 then r v.2 else l v.2
  have hw : ∀ e ∈ ports.map (portEquation p), e.Valid w := by
    intro _ he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    exact (lane_parity ..).mpr (h x)
  intro x
  exact (lane_parity ..).mp (compile_correct ports hports _ w hw _
    (List.mem_map.mpr ⟨x,hports x,rfl⟩))

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBudget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging control-table work to aligned payloads

A P192 `Breeze` may spend a polynomial in the descriptor scale at *each* record. We keep
the number of packed low bits variable through the proof of the program. After obtaining
its fixed polynomial degree, collapsing sufficiently many unchanged positions into the
payload pays for this work without increasing total stream volume.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Strip IntegerMultiplication.Code

/-- Number of trailing address positions sufficient to cover a degree-`D` polynomial. -/
noncomputable def payloadBits (D k : ℕ) : ℕ := D * Nat.clog 2 (k+1)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBatches
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Allocating address space for synchronized switch stages

A batch contains a bounded number of blocks even when every block has width one. This
leaves enough unused positions for two guarded chunks and an aligned payload. A single
division of the block number computes its batch index.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

/-- `j` is a fixed reciprocal free-space fraction and `g` bounds both the guard width
and the number of bits in any target block. -/
noncomputable def blocksPerBatch (k j g : ℕ) : ℕ := k / (8*j*g)

noncomputable def batchCount (d k j g : ℕ) : ℕ := d ⌈/⌉ blocksPerBatch k j g

theorem batch_count_le {d k j g : ℕ} (hj : 0 < j) (hg : 0 < g) (hd : d ≤ k)
    (hroom : 8*j*g ≤ k) :
    batchCount d k j g ≤ 16*j*g := by
  let t := 8*j*g
  have ht : 0 < t := by dsimp [t] <;> positivity
  have hq : 0 < k / t := Nat.div_pos hroom ht
  have hk := Nat.div_add_mod k t
  have hr := Nat.mod_lt k ht
  have hb : t ≤ t * (k/t) := Nat.le_mul_of_pos_right _ hq
  unfold batchCount blocksPerBatch
  apply (ceilDiv_le_iff_le_mul (by exact hq)).mpr
  calc
    d ≤ k := hd
    _ ≤ 2 * t * (k / t) := by rw [Nat.mul_assoc]; omega
    _ = _ := by dsimp [t] <;> ring

/-- Every target block is assigned a legal batch and a distinct local slot. -/
noncomputable def batchAddress {d k j g : ℕ} (hcap : 0 < blocksPerBatch k j g) :
    Fin d ↪ Fin (batchCount d k j g) × Fin (blocksPerBatch k j g) where
  toFun v := (⟨v.val / blocksPerBatch k j g, by
    apply (Nat.div_lt_iff_lt_mul hcap).2
    exact v.isLt.trans_le (by simpa [batchCount, Nat.mul_comm] using (le_smul_ceilDiv (b := d) hcap))⟩,
    ⟨v.val % blocksPerBatch k j g, Nat.mod_lt _ hcap⟩)
  inj' x y h := by
    apply Fin.ext
    have h₁ := congrArg (fun q : Fin (batchCount d k j g) × Fin (blocksPerBatch k j g) => q.1.val) h
    have h₂ := congrArg (fun q : Fin (batchCount d k j g) × Fin (blocksPerBatch k j g) => q.2.val) h
    change x.val / _ = y.val / _ at h₁
    change x.val % _ = y.val % _ at h₂
    calc
      x.val = (blocksPerBatch k j g) * (x.val / blocksPerBatch k j g) + x.val % blocksPerBatch k j g :=
        (Nat.div_add_mod ..).symm
      _ = (blocksPerBatch k j g) * (y.val / blocksPerBatch k j g) + y.val % blocksPerBatch k j g := by rw [h₁,h₂]
      _ = y.val := Nat.div_add_mod ..

/-- Each physical chunk also has a leading unused segment. -/
theorem batch_space_with_heads {k e b j g r : ℕ} (hj : 0 < j)
    (he : e + k / j ≤ k) (hb : b ≤ blocksPerBatch k j g) (hroom : 8*j*g ≤ k)
    (hr : r ≤ k / (4*j)) :
    e + b*g + (b+1)*g + (b+1)*g + r ≤ k := by
  have ha : b*(8*j*g) ≤ k := (Nat.mul_le_mul_right _ hb).trans (Nat.div_mul_le_self ..)
  have hx : r*(4*j) ≤ k := (Nat.mul_le_mul_right _ hr).trans (Nat.div_mul_le_self ..)
  have h : b*g + (b+1)*g + (b+1)*g + r ≤ k / j := by
    apply (Nat.le_div_iff_mul_le hj).2
    nlinarith only [ha, hroom, hx, Nat.zero_le k]
  omega

open Benes

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBenesSplit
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

/-- Put the logical table enumeration into switch-bit/tail coordinates. -/
theorem in_ports {d : ℕ} (p : Equiv.Perm (Word (d+1))) (t : RawTable)
    (h : RawRepresents p t) :
    let P := (consPort.trans p).trans consPort.symm
    ∃ zs : List (Bool × Word d), zs.Nodup ∧ (∀ z, z ∈ zs) ∧ t = zs.map (portGraph P) := by
  obtain ⟨ks,hk,ha,rfl⟩ := h
  refine ⟨ks.map consPort.symm, hk.map consPort.symm.injective, ?_, ?_⟩
  · intro z
    exact List.mem_map.mpr ⟨consPort z,ha _,consPort.symm_apply_apply z⟩
  · rw [List.map_map]
    apply List.map_congr_left
    intro v _
    change (List.ofFn v,List.ofFn (p v)) =
      ((consPort.symm v).1 :: List.ofFn (consPort.symm v).2,
        (consPort.symm (p (consPort (consPort.symm v)))).1 ::
          List.ofFn (consPort.symm (p (consPort (consPort.symm v)))).2)
    rw [Equiv.apply_symm_apply]
    exact Prod.ext List.ofFn_succ List.ofFn_succ

theorem bool_lanes {A : Type} [Finite A] (p : Equiv.Perm (Bool × A))
    (l r : A → Bool) (h : ∀ x, (x.1 ^^ l x.2) = ((p x).1 ^^ r (p x).2)) :
    ∃ q : Bool → Equiv.Perm A, ∀ x,
      p x = port r (x.1 ^^ l x.2, q (x.1 ^^ l x.2) x.2) := by
  let q (b : Bool) (x : A) := (p (b ^^ l x,x)).2
  have first (b : Bool) (x : A) : (p (b ^^ l x,x)).1 = (b ^^ r (q b x)) := by
    have hc := h (b ^^ l x,x)
    change ((b ^^ l x) ^^ l x) = ((p (b ^^ l x,x)).1 ^^ r (q b x)) at hc
    have hf := congrArg (· ^^ r (q b x)) hc
    simpa using hf.symm
  have qi (b : Bool) : Function.Injective (q b) := by
    intro x y hxy
    have he : p (b ^^ l x,x) = p (b ^^ l y,y) := by
      apply Prod.ext _ hxy
      rw [first, first, hxy]
    exact congrArg Prod.snd (p.injective he)
  refine ⟨fun b => Equiv.ofBijective (q b) ⟨qi b,Finite.surjective_of_injective (qi b)⟩,?_⟩
  rintro ⟨b,x⟩
  apply Prod.ext
  · simpa [port,q] using first (b ^^ l x) x
  · simp [port,q,Equiv.ofBijective_apply]

theorem selected_keys {A : Type*} (zs : List (Bool × A)) (hd : zs.Nodup)
    (ha : ∀ z, z ∈ zs) (c : A → Bool) (b : Bool) :
    let l := zs.filter fun z => decide ((z.1 ^^ c z.2) = b)
    (l.map Prod.snd).Nodup ∧ ∀ a, a ∈ l.map Prod.snd := by
  constructor
  · apply List.Nodup.map_on _ (hd.filter _)
    intro x hx y hy he
    have hx' := of_decide_eq_true (List.mem_filter.mp hx).2
    have hy' := of_decide_eq_true (List.mem_filter.mp hy).2
    rw [he] at hx'
    exact Prod.ext (by simpa using congrArg (· ^^ c y.2) (hx'.trans hy'.symm)) he
  · intro a
    refine List.mem_map.mpr ⟨(b ^^ c a,a),List.mem_filter.mpr ⟨ha _,?_⟩,rfl⟩
    simp

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBenesRun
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

theorem rawSetting_set (t : RawTable) (x : List Bool) (j : ℕ) (b : Bool) :
    rawSetting t j (x.set j b) = rawSetting t j x := by
  induction x generalizing t j with
  | nil => simp
  | cons a l ih => cases j <;> simp [rawSetting_cons_zero,rawSetting_cons_succ,ih]

theorem fold_succ (t : RawTable) (side b : Bool) (x : List Bool) (js : List ℕ) :
    (js.map Nat.succ).foldl (fun w j => applyRawStage t side j w) (b::x) =
      b :: js.foldl (fun w j => applyRawStage (childTable t b) side j w) x := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,List.foldl_cons,stage_succ,ih]

/-- Peeling the global ascending/descending schedule makes exactly one recursive
call on the selected lane. -/
theorem rawStages_cons (t : RawTable) (d : ℕ) (b : Bool) (x : List Bool) :
    rawStages t (d+1) (b::x) =
      let lane := b ^^ (label (rawLabels t) (false,x)).2
      let y := rawStages (childTable t lane) d x
      (lane ^^ (label (rawLabels t) (true,y)).2) :: y := by
  simp only [rawStages,runDepths,List.range_succ_eq_map (n:=d),List.reverse_cons,
    ← List.map_reverse,List.foldl_append,List.foldl_cons,List.foldl_nil,stage_zero,fold_succ]

theorem ofFn_stagePerm {d : ℕ} (t : RawTable) (side : Bool) (j : ℕ) (x : Word d) :
    List.ofFn (stagePerm t side j x) = applyRawStage t side j (List.ofFn x) :=
  ofFn_stageWord t side j x

theorem rawSetting_update {d : ℕ} (t : RawTable) (j : Fin d) (x : Word d) (b : Bool) :
    rawSetting t j (List.ofFn (Function.update x j b)) = rawSetting t j (List.ofFn x) := by
  rw [← rawSetting_set t (List.ofFn x) j b]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [List.getElem_set,Function.update_apply,Fin.ext_iff,eq_comm]

theorem stagePerm_selfInverse {d : ℕ} (t : RawTable) (side : Bool) (j : ℕ) :
    (stagePerm (d:=d) t side j).symm = stagePerm t side j := rfl

theorem stagePerm_past_end {d : ℕ} (t : RawTable) (side : Bool) {j : ℕ} (hj : d ≤ j)
    (x : Word d) : stagePerm t side j x = x := by
  apply List.ofFn_injective
  rw [ofFn_stagePerm]
  exact List.modify_eq_self (by simpa using hj)

theorem ofFn_foldPerm {d : ℕ} (t : RawTable) (l : List (Bool × ℕ)) (x : Word d) :
    List.ofFn (l.foldl (fun w a => stagePerm t a.1 a.2 w) x) =
      l.foldl (fun w a => applyRawStage t a.1 a.2 w) (List.ofFn x) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons,ih,ofFn_stagePerm]

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBenesParallel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneous execution of the compiled switches

Each full address retains an external control field. Its value selects a separate
table in each block. A physical stage permutes the packed records by sending each
record to the address obtained by applying the active local switch in every block.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes

open IntegerMultiplication IntegerMultiplication.Code

noncomputable abbrev PackedAddress (E : Type*) {B : Type*} (width : B → ℕ) :=
  E × ((b : B) → Word (width b))

noncomputable def controlledPerm {E B : Type*} {width : B → ℕ}
    (p : E → (b : B) → Equiv.Perm (Word (width b))) : Equiv.Perm (PackedAddress E width) where
  toFun x := (x.1, fun b => p x.1 b (x.2 b))
  invFun x := (x.1, fun b => (p x.1 b).symm (x.2 b))
  left_inv x := by simp
  right_inv x := by simp

/-- The element initially at `x` is written to `e x`. -/
noncomputable def scatter {D V : Type*} (e : Equiv.Perm D) : Equiv.Perm (D → V) :=
  e.arrowCongr (Equiv.refl _)

theorem controlled_fold {E B A : Type*} {w : B → ℕ}
    (p : A → E → (b : B) → Equiv.Perm (Word (w b))) (s : List A)
    (x : PackedAddress E w) :
    s.foldl (fun x a => controlledPerm (p a) x) x =
      (x.1, fun b => s.foldl (fun y a => p a x.1 b y) (x.2 b)) := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih => exact ih (controlledPerm (p a) x)

/-- One common half-stage of all compiled block tables. -/
noncomputable def packedStage {E B : Type*} (width : B → ℕ) (t : E → B → RawTable) (a : Bool × ℕ) :
    Equiv.Perm (PackedAddress E width) :=
  controlledPerm fun e b => stagePerm (d := width b) (t e b) a.1 a.2

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBenesRead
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

theorem read_labels (side : Bool) (l : Layer) (x : List Bool) :
    (label (asLabels side l) x).2 =
      let r := (l.lookup x).getD (false,false)
      if side then r.2 else r.1 := by
  induction l with
  | nil => cases side <;> rfl
  | cons r l ih =>
    obtain ⟨k,v⟩ := r
    by_cases hx : x = k
    · simp [asLabels,label,hx]
    · simpa only [label,asLabels,List.map_cons,List.lookup_cons,Bool.beq_eq_decide_eq,decide_eq_false hx]
        using ih

theorem represented_key {d : ℕ} {p : Equiv.Perm (Word d)} {t : RawTable}
    (h : RawRepresents p t) (x : Word d) : List.ofFn x ∈ t.map Prod.fst := by
  obtain ⟨ks,_,ha,rfl⟩ := h
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨x,ha _,rfl⟩,rfl⟩

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledRow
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

/-- Restrict a permutation that preserves the first coordinate to one prescribed row. -/
noncomputable def onRow (p : Equiv.Perm (A × B)) (h : ∀ x, (p x).1 = x.1) (c : A) : Equiv.Perm B where
  toFun yz := (p (c,yz)).2
  invFun yz := (p.symm (c,yz)).2
  left_inv yz := by
    change (p.symm (c, (p (c,yz)).2)).2 = yz
    rw [show (c, (p (c,yz)).2) = p (c,yz) from Prod.ext (h (c,yz)).symm rfl, Equiv.symm_apply_apply]
  right_inv yz := by
    have e := h (p.symm (c,yz))
    rw [Equiv.apply_symm_apply] at e
    change (p (c, (p.symm (c,yz)).2)).2 = yz
    rw [show (c, (p.symm (c,yz)).2) = p.symm (c,yz) from Prod.ext e rfl, Equiv.apply_symm_apply]

attribute [local irreducible] Packed.order

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledMask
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

noncomputable def maskDigit (b : Bool) : Fin 2 := if b then 1 else 0

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionPairs
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping disjoint transpositions by chunk pair

A transposition of bit positions determines an unordered pair of chunks.
The same pair may label both ends, so this grouping includes transpositions
internal to a single chunk.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

variable {α ι : Type*} [DecidableEq ι]
variable (u : Equiv.Perm α) (hu : Function.Involutive u)
variable (label : α → ι) (fixed : ∀ x, label (u x) = label x)

/-- Three consecutive equally sized position chunks, followed by at most two
individual positions. -/
noncomputable def threeChunksWithTail (k : ℕ) : Fin k ≃ ((Fin 3 × Fin (k / 3)) ⊕ Fin (k % 3)) :=
  (((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (show 3 * (k / 3) + k % 3 = k by omega))).symm

@[simp] theorem threeChunksWithTail_bulk (k : ℕ) (c : Fin 3) (p : Fin (k / 3)) :
    ((threeChunksWithTail k).symm (.inl (c,p))).val = p.val + k / 3 * c.val := rfl

@[simp] theorem threeChunksWithTail_tail (k : ℕ) (j : Fin (k % 3)) :
    ((threeChunksWithTail k).symm (.inr j)).val = 3 * (k / 3) + j.val := rfl

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionShort
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed positions in bounded matchings

For an involution on binary address positions, the smaller endpoints enumerate
the transpositions without repetition. Splitting those endpoints in half leaves
enough fixed positions in each factor to hold a short payload.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

variable {k : ℕ}

/-- Execute a list of individual position exchanges, with the head executed last. -/
noncomputable def positionExchanges {α : Type*} [DecidableEq α] : List (α × α) → Equiv.Perm α
  | [] => Equiv.refl _
  | (i,j)::tail => (positionExchanges tail).trans (Equiv.swap i j)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledResidues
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

noncomputable def residuePass {n : ℕ} (g : ℕ) (j : Fin n) :=
  if j.val + 2*g ≤ n then j.val % g else g+(n-1-j.val)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Controlled XOR on contiguous slices of a single binary address -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Packed IntegerMultiplication.Adic
open IntegerMultiplication.Code IntegerMultiplication.Loom IntegerMultiplication.Strip
open IntegerMultiplication.Strip.Dims

noncomputable section

/-- Absolute position of a source bit embedded in the high prefix. -/
noncomputable def flatPrefixPort (p h g s : ℕ) (j : Fin p) : Fin (p+h+g+h+s) :=
  ⟨s+h+g+h+j.val, by have := j.isLt; omega⟩

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveShortTape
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

noncomputable def filterWith {A B : Type} (pred : A × B → Bool) (z : A × List B) : List B :=
  z.2.filter fun b => pred (z.1,b)

end Controlled.ReserveShort

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledSizes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Guard width and free bits for a batch of controlled switches -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open Filter

/-- Enough high guard bits to pay for all keys in the stable exceptional sort. -/
noncomputable def guardWidth (k : ℕ) := 7 + 2 * Nat.clog 2 (k+1)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionBorrowRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # XOR of rows selected by partial position maps

A pair of inverse read tables describes a matching between two chunks. Three
directed XORs exchange all matched positions at once. Applying three such
exchanges to the smaller endpoints, their partners, and the smaller endpoints
again implements an involution inside one chunk and restores the borrowed row.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

variable {B : Type*}

/-- XOR each selected destination bit with its designated source bit. -/
noncomputable def xorFrom (read : B → Option B) (src dst : B → Bool) (i : B) : Bool :=
  match read i with
  | none => dst i
  | some j => xor (dst i) (src j)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionLayerTable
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

/-- Read one actual row of a full position word. -/
noncomputable def chunkWord {k : ℕ} (w : Fin k → Bool) (d : Fin 3) (j : Fin (k/3)) : Bool :=
  w ((threeChunksWithTail k).symm (.inl (d,j)))

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRoundAction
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

/-- Auxiliary chunk for the three diagonal pairs. -/
noncomputable def auxiliary (c : Fin 3) : Fin 3 := if c = 0 then 1 else 0

end Controlled.NativeRound

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramGather
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Moving the two named chunk rows to the physical instruction positions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication.Code

noncomputable def reindex {k : ℕ} (p : Equiv.Perm (Fin 3)) (w : Fin k → Bool) (x : Fin k) : Bool :=
  let e := threeChunksWithTail k
  match e x with
  | .inl (c,j) => w (e.symm (.inl (p c,j)))
  | .inr _ => w x

noncomputable def swapWord {k : ℕ} (q : Fin 3 × Fin 3) (w : Fin k → Bool) := reindex (Equiv.swap q.1 q.2) w

@[simp] theorem swapWord_bulk {k : ℕ} (q : Fin 3 × Fin 3) (w : Fin k → Bool)
    (c : Fin 3) (i : Fin (k/3)) :
    swapWord q w ((threeChunksWithTail k).symm (.inl (c,i))) =
      w ((threeChunksWithTail k).symm (.inl (Equiv.swap q.1 q.2 c,i))) := by
  simp only [swapWord,reindex,Equiv.apply_symm_apply]

@[simp] theorem swapWord_tail {k : ℕ} (q : Fin 3 × Fin 3) (w : Fin k → Bool) (i : Fin (k%3)) :
    swapWord q w ((threeChunksWithTail k).symm (.inr i)) = w ((threeChunksWithTail k).symm (.inr i)) := by
  simp only [swapWord,reindex,Equiv.apply_symm_apply]

/-- Put the source at the most significant chunk and the target in the middle. -/
noncomputable def gather (s d : Fin 3) : List (Fin 3 × Fin 3) :=
  (if s = 2 then [] else [(s,2)]) ++
    (let d' := Equiv.swap s 2 d; if d' = 1 then [] else [(d',1)])

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBatchIndices
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting a radix digit into a batch index and an independent row

Arrange a radix-`b` digit in groups of `W` consecutive values. Complete the last
partial group by repeating digit values cyclically from zero. After independent
row processing, the quotient and remainder select each genuine digit uniquely.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BatchRows

/-- Number of groups in a (possibly padded) row. -/
noncomputable def groups (b W : ℕ) : ℕ := b ⌈/⌉ W

variable {b W : ℕ}

theorem le_groups_volume (hW : 0 < W) : b ≤ W * groups b W :=
  (ceilDiv_le_iff_le_mul hW).mp le_rfl

/-- Each padded group has `W` positions; at most `W-1` positions are padding. -/
theorem groups_volume_lt (hW : 0 < W) : W * groups b W < b + W := by
  rw [groups, Nat.ceilDiv_eq_add_pred_div, Nat.mul_comm]
  have := Nat.div_mul_le_self (b + W - 1) W
  omega

/-- The genuine digit represented by the row and group. Values beyond the
last digit are copies of initial values in the alphabet. -/
noncomputable def select (hb : 0 < b) (u : Fin W) (g : Fin (groups b W)) : Fin b :=
  ⟨(g.val * W + u.val) % b, Nat.mod_lt _ hb⟩

noncomputable def row (hW : 0 < W) (i : Fin b) : Fin W := ⟨i.val % W, Nat.mod_lt _ hW⟩

noncomputable def group (hW : 0 < W) (i : Fin b) : Fin (groups b W) :=
  ⟨i.val / W, (Nat.div_lt_iff_lt_mul hW).mpr
    (i.isLt.trans_le (Nat.mul_comm _ _ ▸ le_groups_volume hW))⟩

end BatchRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSlots
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- The position in the final reserve to which a difference coordinate is moved. -/
noncomputable def lateReserve (hce : c + e = a) (i : Fin e) : Fin (a + m + a) :=
  ⟨a + m + i.val, by omega⟩

noncomputable def mainRank (a : ℕ) (j : Fin m) : Fin (a + m + a) := ⟨a + j.val, by omega⟩

end InterchangeSlots

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageLift
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Address maps acting on selected physical fields

P192 represents a complete two-wing address by a pair of functions.  An
invertible change on any selected fields extends uniquely to an address
permutation fixing all other fields, including occupied reserve fields.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeStageLift

open IntegerMultiplication.Port NearSquareRoot.InterchangeSlots

variable {I J R : Type}

variable {K : Type} [Semiring K] [AddCommMonoid R] [Module K R]

noncomputable def firstMain (a : ℕ) : Fin (a+2) := ⟨a, by omega⟩

noncomputable def secondMain (a : ℕ) : Fin (a+2) := ⟨a+1, by omega⟩

end InterchangeStageLift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeRectangle
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared label transfers for interchange

The rank part of a query uses selected *actual* rows and columns. This matters
for routing: only these rows and columns have the rectangle incidence bounds.
All the sums below use the same common address at both occurrences of a source.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange

open scoped BigOperators

variable {K L : Type*} [Field K] [Fintype L]


/-- A directed rectangle sends all its sources to all its destinations. -/
structure Rectangle (L : Type*) where
  sources : Finset L
  destinations : Finset L

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageLedger
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recursive calls for the shared sum-of-swaps stage

An endpoint conversion is prepared once per occupied label-rectangle incidence
and input row. Inside a query, each selected matrix row uses its singleton and
its incident destination rectangles; each selected column uses its singleton
and its incident source rectangles. The rectangle sizes themselves do not
multiply the number of paid conversions in a query.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.StageLedger

variable {L B S : Type*} [DecidableEq L] [Fintype B]

/-- Rectangles incident to one specified label on the given side. -/
noncomputable abbrev Incident (r : B → Rectangle L) (side : Bool) (v : L) :=
  {b : B // v ∈ if side then (r b).destinations else (r b).sources}

/-- Once-per-stage prepared source copies or destination accumulators. -/
noncomputable abbrev Endpoint (r : B → Rectangle L) (side : Bool) :=
  (v : L) × Incident r side v

/-- A selected matrix index contributes a singleton and one term per incident
rectangle. Row gathering uses the destination side; column distribution uses
the source side. -/
noncomputable abbrev RankTerm (r : B → Rectangle L) (side : Bool) (sel : S → L) :=
  (s : S) × Option (Incident r side (sel s))

open Filter

end Interchange.StageLedger

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageRoute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared rectangle routing for one sum of address changes

Reserve positions are prepared once per source incidence. The query-dependent sums
stay in their rectangle coordinates except for terms incident to selected basis rows
and columns. Destination contributions from every query accumulate before the reserve
positions are restored.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.StageRoute

open StageLedger

variable {L B Q H E K Addr : Type} [DecidableEq L] [Fintype B] [Fintype L]
  [Fintype H] [Fintype Q] [AddCommGroup E] [Field K] [Module K E]

/-- Endpoint coordinate diagrams. All maps go from native to common coordinates.
`C` takes local rectangle addresses to one fixed address order. -/
structure Layout (r : B → Rectangle L) (Q Addr : Type) where
  S : Q → L → Equiv.Perm Addr
  T : Q → L → Equiv.Perm Addr
  C : Q → B → Equiv.Perm Addr
  prepareSrc : Endpoint r false → Equiv.Perm Addr
  prepareDst : Endpoint r true → Equiv.Perm Addr
  localSrc : Q → Endpoint r false → Equiv.Perm Addr
  localDst : Q → Endpoint r true → Equiv.Perm Addr
  source_triangle : ∀ j e,
    (prepareSrc e).trans ((localSrc j e).trans (C j e.2)) = S j e.1
  target_triangle : ∀ j e,
    (prepareDst e).trans ((localDst j e).trans (C j e.2)) = T j e.1

/-- Finite catalog of address conversions in a stage. The selected row and column
types carry only their incidences, so no dense matrix-row routes are generated. -/
inductive Move (r : B → Rectangle L) (Q : Type) (I J : H → L)
  | idle
  | prepare (e : Endpoint r false)
  | restore (e : Endpoint r true)
  | align (j : Q) (e : Endpoint r false)
  | unalign (j : Q) (e : Endpoint r true)
  | gather (j : Q) (t : RankTerm r true I)
  | distribute (j : Q) (t : RankTerm r false J)

namespace Layout

variable {r : B → Rectangle L} {I J : H → L}

noncomputable def perm (g : Layout r Q Addr) : Move r Q I J → Equiv.Perm Addr
  | .idle => .refl _
  | .prepare e => g.prepareSrc e
  | .restore e => (g.prepareDst e).symm
  | .align j e => g.localSrc j e
  | .unalign j e => (g.localDst j e).symm
  | .gather j ⟨i, none⟩ => g.S j (I i)
  | .gather j ⟨_, some b⟩ => g.C j b
  | .distribute j ⟨i, none⟩ => (g.T j (J i)).symm
  | .distribute j ⟨_, some b⟩ => (g.C j b).symm

end Layout

end Interchange.StageRoute

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramPassAction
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

open IntegerMultiplication IntegerMultiplication.Code

variable {k n : ℕ}

noncomputable def port (n v : ℕ) : Option (Fin n) := if h : v < n then some ⟨v,h⟩ else none

/-- A bit selector for the gathered source and destination chunks. -/
noncomputable def gathered (read : Fin (k/3) → Option (Fin (k/3))) (w : Fin k → Bool) (x : Fin k) : Bool :=
  match threeChunksWithTail k x with
  | .inl (c,j) => if c = 1 then xorFrom read (chunkWord w 2) (chunkWord w 1) j else w x
  | .inr _ => w x

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Time and high-prefix capacity of a compiled position sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open Filter

noncomputable def positionRate (ρ : ℝ) (k : ℕ) : ℝ :=
  ((1 + Nat.clog 2 (k+1) : ℕ) : ℝ) * ((k+1:ℕ):ℝ)^ρ

noncomputable def positionFactor (ρ : ℝ) (k : ℕ) : ℕ := ⌈2 * positionRate ρ k⌉₊

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableCoefficients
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

namespace CRT

/-- The serialized radices are in the same order as the CRT coefficient formulas. -/
theorem take_ofFn_prod_prefix {d : ℕ} (a : Fin d → ℕ) (i : Fin d) :
    ((List.ofFn a).take i.val).prod = «prefix» a i := by
  have h : (List.ofFn a).take i.val = List.ofFn (fun j : Fin i.val => a (Fin.castLE i.isLt.le j)) := by
    apply List.ext_getElem
    · simp
    · intro k hk hk'
      simp only [List.getElem_take, List.getElem_ofFn]
      rfl
  rw [h, List.prod_ofFn, «prefix»]
  symm
  exact Finset.prod_bij' (fun (j : Fin d) hj => (⟨j.val, show j < i from Finset.mem_Iio.mp hj⟩ : Fin i.val))
    (fun j _ => Fin.castLE i.isLt.le j)
    (fun _ _ => Finset.mem_univ _) (fun j _ => Finset.mem_Iio.mpr j.isLt)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)


end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableField
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading one bounded CRT control field

The stack program reads bits most significant first and keeps the minimum of the
decoded prefix and the supplied unary modulus. Thus even a malformed long field
uses a tally bounded by the modulus after every bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication IntegerMultiplication.Code

/-- Read a field as a unary coordinate, using the cap itself for out-of-range values. -/
noncomputable def fieldDecode (p : Tally × List Bool) : Tally :=
  tally (min p.1.length (bitValue p.2))

@[simp] theorem fieldDecode_length (cap : Tally) (w : List Bool) :
    (fieldDecode (cap,w)).length = min cap.length (bitValue w) := by
  simp [fieldDecode]

noncomputable def nextField (s : (Tally × Tally) × Bool) : Tally × Tally :=
  let twice := s.1.2 ++ s.1.2
  (s.1.1, (cutLists (s.1.1, bif s.2 then () :: twice else twice)).1)

theorem nextField_poly : Poly nextField := by
  have h : Poly (fun s : (Tally × Tally) × Bool =>
      (s.1.1, bif s.2 then () :: (s.1.2 ++ s.1.2) else s.1.2 ++ s.1.2)) := by fun_prop
  have hc := (easy_cut (X := Unit) (Z := Tally × Tally) Easy.identity).fstCompose.poly
  exact Poly.pair (by fun_prop) (h.compose hc)

noncomputable def readField (w : List Bool) (c a : Tally) : Tally × Tally :=
  w.foldl (fun s b => nextField (s,b)) (c,a)

theorem readField_bound (w : List Bool) (c a : Tally) :
    (readField w c a).1 = c ∧ (readField w c a).2.length ≤ max c.length a.length := by
  induction w generalizing a with
  | nil => exact ⟨rfl, Nat.le_max_right ..⟩
  | cons b w ih =>
    change (readField w c _).1 = c ∧ (readField w c _).2.length ≤ _
    obtain ⟨hc,hl⟩ := ih (nextField ((c,a),b)).2
    have ht : (nextField ((c,a),b)).2.length ≤ c.length := by
      simp [nextField,cutLists]
    exact ⟨hc, hl.trans ((max_le (Nat.le_refl _) ht).trans (Nat.le_max_left ..))⟩

theorem readField_correct (w : List Bool) (c a : Tally) (n : ℕ)
    (ha : a.length = min c.length n) :
    (readField w c a).2.length = min c.length (w.foldl (fun v b => 2*v + b.toNat) n) := by
  induction w generalizing a n with
  | nil => exact ha
  | cons b w ih =>
    change (readField w c _).2.length = min c.length (w.foldl _ _)
    apply ih
    change (nextField ((c,a),b)).2.length = min c.length (2 * n + b.toNat)
    cases b <;> simp [nextField,cutLists,ha] <;> omega

/-- One fixed polynomial-time stack program handles every modulus and every
field width, including leading zeroes. -/
@[fun_prop] theorem fieldDecode_poly : Poly fieldDecode := by
  have fold := Poly.fold_left nextField_poly 2 1 (by
    rintro ⟨w,c,a⟩ l _
    obtain ⟨hc,ha⟩ := readField_bound l c a
    change size (readField l c a) ≤ _
    simp only [size_prod, size_tally, hc, pow_one]
    omega)
  have hinit : Poly (fun p : Tally × List Bool => (p.2, p.1, ([] : Tally))) := by fun_prop
  have hh := hinit.compose fold.sndCompose
  suffices e : fieldDecode = fun p : Tally × List Bool => (readField p.2 p.1 []).2 by
    rw [e]
    exact hh
  funext ⟨c,w⟩
  have h := readField_correct w c [] 0 (by simp)
  change List.replicate (min c.length (w.foldl _ 0)) () = (readField w c []).2
  rw [← h]
  exact (List.eq_replicate_length.mpr (by simp)).symm

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePadded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing padded axis sizes for the routing tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry
open IntegerMultiplication.Staff IntegerMultiplication.Strip

theorem occupied_le_padded (xs : List (ℕ × ℕ))
    (h : ∀ p ∈ xs, p.2 ≤ 2^p.1) :
    (xs.map Prod.snd).prod ≤ 2^(xs.map Prod.fst).sum := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (h q List.mem_cons_self) (ih (by intro p hp; exact h p (by simp [hp])))

/-- Occupancy of at least one half in the Cartesian product forces at least
half occupancy in each axis, since every other axis fits its own padding. -/
theorem axis_half_full {k l : ℕ} {box : List (ℕ × ℕ)} (hbox : BoxShape.Valid k l box)
    {p : ℕ × ℕ} (hp : p ∈ box) : 2^p.1 ≤ 2*p.2 := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem hp
  have hl := occupied_le_padded left (fun q hq => (hbox.axisBounds q (by simp [hq])).2.2.2)
  have hr := occupied_le_padded right (fun q hq => (hbox.axisBounds q (by simp [hq])).2.2.2)
  have dens := hbox.density
  rw [← hbox.widthSum] at dens
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, List.sum_append,
    List.sum_cons, pow_add] at dens
  let u := 2^(left.map Prod.fst).sum * 2^(right.map Prod.fst).sum
  have hu : 0 < u := by dsimp [u] <;> positivity
  apply Nat.le_of_mul_le_mul_left _ hu
  calc
    u * 2^p.1 = 2^(left.map Prod.fst).sum * (2^p.1 * 2^(right.map Prod.fst).sum) := by
      dsimp [u] <;> ring
    _ ≤ _ := dens
    _ ≤ 2 * (2^(left.map Prod.fst).sum * (p.2 * 2^(right.map Prod.fst).sum)) := by gcongr
    _ = u * (2*p.2) := by dsimp [u] <;> ring

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableWordEquiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interpreting padded unary indices as fixed-width Beneš words -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication IntegerMultiplication.Code

noncomputable def encodeWord (d : ℕ) (j : Fin (2 ^ d)) : Benes.Word d :=
  fun i => (Bits.phrase d j.val).reverse[i.val]'(by simp [Bits.phrase_length])

theorem encodeWord_ofFn (d : ℕ) (j : Fin (2 ^ d)) :
    List.ofFn (encodeWord d j) = (Bits.phrase d j.val).reverse := by
  apply List.ext_getElem
  · simp [Bits.phrase_length]
  · intro i hi hj
    simp only [List.getElem_ofFn]
    rfl

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ChirpIncrement
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reciprocal differences of a monotone quadratic phase

On each interval between successive integer frequencies the real part of
`(1 - exp (2πit))⁻¹` is constant and its imaginary part is decreasing.
These properties control the total variation in summation by parts.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section

namespace Chirp

open Real

noncomputable def phase (t : ℝ) : ℂ := Complex.exp ((2 * π * t : ℝ) * Complex.I)

noncomputable def weight (t : ℝ) : ℂ := (1 - phase t)⁻¹

theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_periodic : Function.Periodic phase 1 := by
  intro t
  unfold phase
  push_cast
  rw [show 2 * (π : ℂ) * ((t : ℂ) + 1) * Complex.I =
    2 * π * t * Complex.I + 2 * π * Complex.I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem norm_one_sub_phase {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖1 - phase t‖ = 2 * sin (π * t) := by
  have hs := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le ht.1)
    (show π * t ≤ π by simpa using mul_le_mul_of_nonneg_left ht.2 pi_pos.le)
  rw [norm_sub_rev, phase, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * π * t / 2 = π * t by ring, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem sin_angle_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < sin (π * t) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1)
    (by simpa using mul_lt_mul_of_pos_left ht.2 pi_pos)

theorem phase_ne_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : phase t ≠ 1 := by
  intro heq
  have h := norm_one_sub_phase ⟨ht.1.le, ht.2.le⟩
  rw [heq, sub_self, norm_zero] at h
  linarith [sin_angle_pos ht]

theorem weight_re {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : (weight t).re = 1 / 2 := by
  have hs := (sin_angle_pos ht).ne'
  rw [weight, Complex.inv_re, Complex.sub_re, Complex.one_re, Complex.normSq_eq_norm_sq,
    norm_one_sub_phase ⟨ht.1.le, ht.2.le⟩, phase, Complex.exp_ofReal_mul_I_re,
    mul_assoc 2 π t, cos_two_mul_eq_one_sub]
  field_simp
  ring

theorem weight_im {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (weight t).im = cos (π * t) / (2 * sin (π * t)) := by
  have hs := (sin_angle_pos ht).ne'
  rw [weight, Complex.inv_im, Complex.sub_im, Complex.one_im, Complex.normSq_eq_norm_sq,
    norm_one_sub_phase ⟨ht.1.le, ht.2.le⟩, phase, Complex.exp_ofReal_mul_I_im,
    mul_assoc 2 π t, sin_two_mul]
  field_simp
  ring

theorem weight_im_antitone : AntitoneOn (fun t => (weight t).im) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  change (weight y).im ≤ (weight x).im
  rw [weight_im hx, weight_im hy, div_le_div_iff₀ (mul_pos two_pos (sin_angle_pos hy))
    (mul_pos two_pos (sin_angle_pos hx))]
  have hdiff := sin_nonneg_of_nonneg_of_le_pi
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hxy pi_pos.le))
    (show π * y - π * x ≤ π by
      have h := mul_lt_mul_of_pos_left hy.2 pi_pos
      nlinarith [mul_nonneg pi_pos.le hx.1.le])
  rw [sin_sub] at hdiff
  linarith

/-- The quantitative denominator bound on a good interval of increments. -/
theorem norm_weight_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Icc δ (1-δ)) :
    ‖weight t‖ ≤ 1 / (4 * δ) := by
  have htl : 0 < t := lt_of_lt_of_le hδ ht.1
  have htu : t < 1 := lt_of_le_of_lt ht.2 (by linarith)
  have hs (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) : 2 * u ≤ sin (π * u) := by
    have h := mul_le_sin (mul_nonneg pi_pos.le hu)
      (show π * u ≤ π / 2 by linarith [mul_le_mul_of_nonneg_left hu' pi_pos.le])
    rwa [show 2 / π * (π * u) = 2 * u by field_simp] at h
  have hst : 2 * δ ≤ sin (π * t) := by
    by_cases h : t ≤ 1 / 2
    · linarith [hs t htl.le h, ht.1]
    · have hh := hs (1-t) (by linarith) (by linarith)
      rw [show π * (1-t) = π - π*t by ring, sin_pi_sub] at hh
      linarith [ht.2]
  rw [weight, norm_inv, norm_one_sub_phase ⟨htl.le, htu.le⟩, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

end Chirp

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ChirpPartition
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Splitting a quadratic chirp into consecutive nonstationary runs

A set of at most `2a` increments spaced by `1/a` meets at most three
integer strips of width one. Cutting each strip at distance `δ` from
the central integer costs at most `2aδ+1` exceptional summands.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Chirp
open Finset

/-- A consecutive range on which the increment avoids the integers can be
estimated by a single summation-by-parts bound. -/
theorem partition_sum_bound (a m : ℕ) (ha : 0 < a) (hm : m ≤ 2 * a)
    (β δ R : ℝ) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (u : ℕ → ℂ)
    (hu : ∀ i < m, ‖u i‖ ≤ 1)
    (run : ∀ (j : ℤ) (l r : ℕ), r ≤ m →
      (∀ i ∈ Ico l r, (j : ℝ) + δ ≤ β - (i : ℝ) / a ∧
        β - (i : ℝ) / a ≤ j + 1 - δ) → ‖∑ i ∈ Ico l r, u i‖ ≤ R) :
    ‖∑ i ∈ range m, u i‖ ≤ 3 * (2 * (a : ℝ) * δ + 1 + R) := by
  classical
  have apos : (0 : ℝ) < a := by exact_mod_cast ha
  let α (i : ℕ) := β - (i : ℝ) / a
  let label (i : ℕ) := ⌊α i + δ⌋
  let top := ⌊β + δ⌋
  let labels := Icc (top - 2) top
  have anti : Antitone α := by
    intro i k hik
    dsimp [α]
    gcongr
  have hb (i : ℕ) : (label i : ℝ) ≤ α i + δ ∧ α i + δ < label i + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have labels_mem : ∀ i ∈ range m, label i ∈ labels := by
    intro i hi
    have hir : (i : ℝ) < 2 * a := by exact_mod_cast (lt_of_lt_of_le (mem_range.mp hi) hm)
    have hid : (i : ℝ) / a < 2 := (div_lt_iff₀ apos).2 hir
    apply mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      dsimp [top, α]
      push_cast
      linarith [Int.floor_le (β + δ)]
    · apply Int.floor_le_floor
      dsimp [α]
      linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) i) apos.le]
  let fiber (j : ℤ) := (range m).filter (fun i => label i = j)
  have sum_fib : ∑ j ∈ labels, ∑ i ∈ fiber j, u i = ∑ i ∈ range m, u i :=
    sum_fiberwise_of_maps_to labels_mem u
  have one_fiber (j : ℤ) : ‖∑ i ∈ fiber j, u i‖ ≤ 2 * (a : ℝ) * δ + 1 + R := by
    let bad := (fiber j).filter (fun i => α i < j + δ)
    let good := (fiber j).filter (fun i => ¬ α i < j + δ)
    have hbad (i) (hi : i ∈ bad) : i < m ∧ (j : ℝ) - δ ≤ α i ∧ α i < j + δ := by
      obtain ⟨hi, hl⟩ := mem_filter.mp hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      exact ⟨mem_range.mp hi, by linarith [he ▸ (hb i).1], hl⟩
    have hcard : (bad.card : ℝ) ≤ 2 * a * δ + 1 := by
      by_cases hh : bad.Nonempty
      · let l := bad.min' hh
        let r := bad.max' hh
        have hl := hbad l (bad.min'_mem hh)
        have hr := hbad r (bad.max'_mem hh)
        have hsub : bad ⊆ Icc l r := fun i hi =>
          mem_Icc.mpr ⟨min'_le _ _ hi, le_max' _ _ hi⟩
        have hlr : l ≤ r := le_max' _ _ (bad.min'_mem hh)
        have hcard' := card_le_card hsub
        rw [Nat.card_Icc] at hcard'
        have hc : (bad.card : ℝ) ≤ (r : ℝ) + 1 - l := by
          apply (le_sub_iff_add_le).mpr
          exact_mod_cast (show bad.card + l ≤ r + 1 by omega)
        have hd : ((r : ℝ) - l) / a ≤ 2 * δ := by
          rw [sub_div]
          dsimp [α] at hl hr
          linarith
        linarith [(div_le_iff₀ apos).mp hd]
      · rw [not_nonempty_iff_eq_empty.mp hh]
        simp only [card_empty, Nat.cast_zero]
        positivity
    have badBound : ‖∑ i ∈ bad, u i‖ ≤ 2 * a * δ + 1 := by
      calc
        _ ≤ ∑ _i ∈ bad, (1 : ℝ) := norm_sum_le_of_le _ fun i hi => hu i (hbad i hi).1
        _ ≤ _ := by simpa using hcard
    have good_iff (i : ℕ) : i ∈ good ↔
        i < m ∧ (j : ℝ) + δ ≤ α i ∧ α i < j + 1 - δ := by
      simp only [good, fiber, mem_filter, mem_range, not_lt]
      constructor
      · rintro ⟨⟨hi, he⟩, h⟩
        exact ⟨hi, h, by linarith [he ▸ (hb i).2]⟩
      · rintro ⟨hi, h, h'⟩
        exact ⟨⟨hi, Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩⟩, h⟩
    have goodBound : ‖∑ i ∈ good, u i‖ ≤ R := by
      by_cases hh : good.Nonempty
      · let l := good.min' hh
        let r := good.max' hh
        have hl := (good_iff l).mp (good.min'_mem hh)
        have hr := (good_iff r).mp (good.max'_mem hh)
        have heq : good = Ico l (r + 1) := by
          ext i
          constructor
          · intro hi
            exact mem_Ico.mpr ⟨min'_le _ _ hi, Nat.lt_succ_of_le (le_max' _ _ hi)⟩
          · intro hi
            obtain ⟨hil, hir⟩ := mem_Ico.mp hi
            have hir' := Nat.le_of_lt_succ hir
            exact (good_iff i).mpr ⟨lt_of_le_of_lt hir' hr.1,
              hr.2.1.trans (anti hir'), lt_of_le_of_lt (anti hil) hl.2.2⟩
        rw [heq]
        apply run j l (r + 1) hr.1
        intro i hi
        obtain ⟨_, h, h'⟩ := (good_iff i).mp (heq ▸ hi)
        exact ⟨h, h'.le⟩
      · simpa [not_nonempty_iff_eq_empty.mp hh] using hR
    rw [← sum_filter_add_sum_filter_not (fiber j) (fun i => α i < j + δ)]
    exact (norm_add_le ..).trans (add_le_add badBound goodBound)
  rw [← sum_fib]
  calc
    _ ≤ ∑ _j ∈ labels, (2 * (a : ℝ) * δ + 1 + R) :=
      norm_sum_le_of_le _ fun j _ => one_fiber j
    _ = _ := by simp [labels, Int.card_Icc] <;> ring

end Chirp

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonRegisters
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A shared physical tape index set for register-bounded programs

A finite candidate can have arbitrarily many control locations. The number of its
physical tape heads is bounded by the data-register names used in its syntax plus a
return-address tape and a separate output tape.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonRegisters

open IntegerMultiplication IntegerMultiplication.Prog
variable {A : Type}

/-- Every data instruction refers to a register below the common cutoff. -/
noncomputable def Within (R : ℕ) : Prog A → Prop
  | .push i _ | .pop i => i < R
  | .look i f => i < R ∧ ∀ a, Within R (f a)
  | .join p q => Within R p ∧ Within R q
  | .tie p => Within R p
  | .pass | .again _ => True

end CommonRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CoprimeBox
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Deterministic construction of the coprime axes

Instead of testing for primes in short intervals, test gcd against twice the
product of the moduli already selected. These tests deterministically produce
odd, pairwise coprime axis lengths. The quadratic Jacobsthal bound guarantees a
successful test because the accumulated product has at most `k+1` prime divisors.
The search window is a polynomial in `k` and is specified independently of the
constant in the Jacobsthal theorem.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CoprimeBox

open BoxScale

/-- Search the closed interval `[lo,lo+h]` downwards. -/
noncomputable def search (lo acc : ℕ) : ℕ → ℕ
  | 0 => lo
  | h + 1 => if (lo + (h + 1)).Coprime acc then lo + (h + 1) else search lo acc h

theorem search_mem (lo acc h : ℕ) : lo ≤ search lo acc h ∧ search lo acc h ≤ lo + h := by
  induction h with
  | zero => simp [search]
  | succ h ih => simp only [search]; split <;> omega

noncomputable def window (k : ℕ) : ℕ := span k / k^2

/-- Add full-width axes one at a time. A gcd is taken with the product accumulated so far. -/
noncomputable def fullAxes (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 =>
    let as := fullAxes k m
    search (span k - window k) (2 * as.prod) (window k) :: as

@[simp] theorem length_fullAxes (k m : ℕ) : (fullAxes k m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [fullAxes, ih]

/-- Padded widths and actual cyclic orders, ready for the CRT reindexing. -/
noncomputable def box (k : ℕ) : List (ℕ × ℕ) :=
  BoxShape.axes k (width k) (fullAxes k (count k))

end CoprimeBox

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBitAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric action of an arbitrary physical bit permutation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open IntegerMultiplication

theorem value_bit (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (Bits.value w).testBit i = w[i] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    have h : Bits.value (b::w) = Nat.bit b (Bits.value w) := by
      cases b <;> simp [Nat.bit_val, Nat.add_comm]
    rw [h]
    cases i with
    | zero => simp
    | succ i => simpa only [Nat.testBit_bit_succ, List.getElem_cons_succ] using ih i (by simpa using hi)

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPadding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Zero padding for the synchronized product of cyclic-axis transforms.
The occupied coordinates on axis `i` are the left summand of `A i ⊕ B i`.
On its complement each local transform is the identity, as in the
exact-restoration construction in the integer multiplication algorithm. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPadding

open Finset Matrix

variable {ι R : Type*} {A : ι → Type*} (B : ι → Type*)

/-- The local operation on its occupied axis and its restored complement. -/
noncomputable def axisPadding {a b : Type*} [DecidableEq b] [Zero R] [One R]
    (U : Matrix a a R) : Matrix (a ⊕ b) (a ⊕ b) R :=
  fromBlocks U 0 0 1

/-- Matrix on the product of axes given by independent local matrices. -/
noncomputable def tensorMatrix [Fintype ι] [CommMonoid R] (U : ∀ i, Matrix (A i) (A i) R) :
    Matrix (∀ i, A i) (∀ i, A i) R :=
  Matrix.of fun x y ↦ ∏ i, U i (x i) (y i)

end SynchronizedPadding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedLayerTensor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Composition of simultaneous layers on disjoint address blocks

Each layer applies one local matrix per block. Multiplying the full layers in order
performs the local matrix product independently on each block.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPadding

open Matrix Finset

variable {ι R : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [CommSemiring R]

theorem tensorMatrix_mul (U V : ∀ i, Matrix (A i) (A i) R) :
    tensorMatrix (fun i ↦ U i * V i) = tensorMatrix U * tensorMatrix V := by
  ext x y
  simp only [tensorMatrix, of_apply, mul_apply]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

variable [∀ i, DecidableEq (A i)]

omit [DecidableEq ι] [∀ i, Fintype (A i)] in
@[simp] theorem tensorMatrix_one :
    tensorMatrix (R := R) (fun i ↦ (1 : Matrix (A i) (A i) R)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [tensorMatrix]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [one_apply_ne h]
    apply prod_eq_zero (mem_univ i)
    exact one_apply_ne hi


end SynchronizedPadding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedTensor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The synchronized padded transform realizes residue-box convolution

The individual cyclic matrices have normalization `1/√aᵢ`. Their tensor consequently has
normalization `1/√S`, where `S` counts the valid addresses. The conjugate transpose
of the padded tensor gives the correctly normalized negative-sign transform on valid inputs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ResidueFourier

open Matrix Finset SynchronizedPadding
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [∀ i, NeZero (a i)]

/-- The single cyclic axis transform, in the positive-sign convention. -/
noncomputable def axisMatrix (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun k j => (Real.sqrt n : ℂ)⁻¹ * ZMod.stdAddChar (j * k)

theorem star_stdAddChar {n : ℕ} [NeZero n] (t : ZMod n) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  simp only [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle t)).symm

theorem axisMatrix_unitary (n : ℕ) [NeZero n] : (axisMatrix n)ᴴ * axisMatrix n = 1 := by
  classical
  have hsq : (Real.sqrt n : ℂ)^2 = n := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ _)
  have hreal : star (Real.sqrt n : ℂ) = (Real.sqrt n : ℂ) := by simp
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, axisMatrix, Matrix.of_apply,
    star_mul', star_inv₀, hreal, star_stdAddChar, Matrix.one_apply]
  have rearrange (k : ZMod n) :
      (Real.sqrt n : ℂ)⁻¹ * ZMod.stdAddChar (-(i * k)) *
        ((Real.sqrt n : ℂ)⁻¹ * ZMod.stdAddChar (j * k)) =
      ((Real.sqrt n : ℂ)^2)⁻¹ * ZMod.stdAddChar ((j-i)*k) := by
    rw [sub_mul, sub_eq_neg_add, AddChar.map_add_eq_mul, pow_two, _root_.mul_inv_rev]
    ring
  simp_rw [rearrange]
  rw [← mul_sum]
  by_cases hij : i = j
  · subst j
    simp [hsq, NeZero.ne (n : ℂ)]
  · have hj : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    rw [show (∑ k : ZMod n, ZMod.stdAddChar ((j - i) * k)) = 0 from
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar _ hj)]
    simp [hij]

end
end ResidueFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRecovery
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovery on the padded product of cyclic axes

Instantiate the fixed-point error analysis with the exact padded residue-box transform.
On valid addresses, nearest-integer recovery then returns the integer cyclic convolution.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ResidueFourier

open SynchronizedPadding Matrix WithLp
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℕ) [∀ i, NeZero (a i)]

noncomputable abbrev PaddedBox := (i : ι) → ZMod (a i) ⊕ Fin (b i)

end
end ResidueFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lexicographic tape addresses for the padded residue tensor

Axis zero varies fastest. Encoding a valid coordinate places its residue before
the padded tail. The inverse extracts the coordinate's contiguous bit field by a
division and a reduction modulo the axis's power of two.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)]

omit [∀ i, NeZero (modulus box i)] in
theorem localSize (hb : BoxShape.Valid k l box) (i : Fin box.length) :
    modulus box i + padding box i = 2^(box.get i).1 :=
  Nat.add_sub_of_le (hb.axisBounds _ (List.get_mem box i)).2.2.2

/-- Valid symbols occupy the initial segment of the local axis. -/
noncomputable def field (i : Fin box.length) :
    ZMod (modulus box i) ⊕ Fin (padding box i) ≃ Fin (2^(box.get i).1) :=
  ((ZMod.finEquiv _).symm.toEquiv.sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (localSize hb i)))

omit [∀ i, NeZero (modulus box i)] in
theorem numRecords (hb : BoxShape.Valid k l box) : (∏ i : Fin box.length, 2^(box.get i).1) = 2^k := by
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact (Fin.sum_univ_fun_getElem box Prod.fst).trans hb.widthSum

/-- The actual scalar address of the padded product, from the first tape record. -/
noncomputable def recordIndex : ResidueFourier.PaddedBox (modulus box) (padding box) ≃ Fin (2^k) :=
  (Equiv.piCongrRight (field hb)).trans (finPiFinEquiv.trans (finCongr (numRecords hb)))

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedLayers
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Synchronized layers for independent address blocks

A round takes one pending operation from each local program. It reserves a
permutation, a phase diagonal, and a Walsh slot, so the round has the same
shape regardless of which of these operations each block needs next.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedLayers

inductive Kind where
  | permutation
  | diagonal
  | walsh
  deriving DecidableEq

variable {ι : Type*} {Op : ι → Type*}

/-- All non-idle blocks of a layer perform the same kind of operation. -/
structure Layer (Op : ι → Type*) (kind : ∀ i, Op i → Kind) where
  slot : Kind
  action : ∀ i, Option (Op i)
  compatible : ∀ i a, action i = some a → kind i a = slot

variable (kind : ∀ i, Op i → Kind)

noncomputable def slotAction (s : Kind) (i : ι) (a : Option (Op i)) : Option (Op i) :=
  a.bind fun x => if kind i x = s then some x else none

/-- A scheduled block either runs its head operation or idles for this slot. -/
noncomputable def slotLayer (s : Kind) (word : ∀ i, List (Op i)) : Layer Op kind where
  slot := s
  action i := slotAction kind s i (word i).head?
  compatible i a he := by
    generalize hh : (word i).head? = o at he
    cases o with
    | none => simp [slotAction] at he
    | some b =>
      dsimp [slotAction] at he
      split at he <;> simp_all

/-- Use three slots for each step of a longest local program. -/
noncomputable def schedule : ℕ → (∀ i, List (Op i)) → List (Layer Op kind)
  | 0, _ => []
  | n + 1, word =>
    slotLayer kind .permutation word :: slotLayer kind .diagonal word ::
    slotLayer kind .walsh word :: schedule n (fun i => (word i).tail)

@[simp] theorem schedule_length (n : ℕ) (word : ∀ i, List (Op i)) :
    (schedule kind n word).length = 3 * n := by
  induction n generalizing word with
  | zero => rfl
  | succ n ih => simp [schedule, ih, Nat.mul_succ]

/-- Removing idles recovers precisely the local input program, in its original order. -/
theorem schedule_filterMap (n : ℕ) (word : ∀ i, List (Op i)) (i : ι) :
    (schedule kind n word).filterMap (fun l => l.action i) = (word i).take n := by
  induction n generalizing word with
  | zero => rfl
  | succ n ih =>
    simp only [schedule, List.filterMap_cons, ih]
    cases he : word i with
    | nil => simp [slotLayer, slotAction, he]
    | cons a as =>
      cases hk : kind i a <;> simp [slotLayer, slotAction, he, hk]

end SynchronizedLayers

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPairBounds
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conditioning of the synchronized two-coordinate phase factors -/

namespace OAI
namespace Computability
namespace NearSquareRoot

/-- The first row of the Walsh rotation of the dilation pair has unit norm.
Both entries stay uniformly away from zero, including at a zero multiplier. -/
theorem synchronizedPair_bounds (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    let t := Real.sqrt (1 - ‖z‖ ^ 2)
    let h := (Real.sqrt 2)⁻¹
    let a := (h : ℂ) * (z + t)
    let b := (h : ℂ) * (t - star z)
    (1 / 5 : ℝ) ≤ ‖a‖ ∧ (1 / 5 : ℝ) ≤ ‖b‖ ∧ ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
  let t := Real.sqrt (1 - ‖z‖ ^ 2)
  let h := (Real.sqrt 2)⁻¹
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have hz₂ : ‖z‖ ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg z) hz]
  have ht₂ : t ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by linarith)
  have ht : 5 / 6 ≤ t := by nlinarith
  have hq : 0 < Real.sqrt 2 := by positivity
  have hq₂ := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hh : 2 / 3 ≤ h := by
    change 2 / 3 ≤ (Real.sqrt 2)⁻¹
    rw [← one_div, le_div_iff₀ hq]
    nlinarith
  have hh₀ : 0 ≤ h := by linarith
  have hh₂ : h ^ 2 = 1 / 2 := by
    dsimp [h]
    rw [inv_pow, hq₂, one_div]
  have hzplus : t - ‖z‖ ≤ ‖z + t‖ := by
    simpa only [Complex.norm_of_nonneg ht₀, norm_neg, sub_neg_eq_add, add_comm] using
      norm_sub_norm_le (t : ℂ) (-z)
  have hzminus : t - ‖z‖ ≤ ‖(t : ℂ) - star z‖ := by
    simpa only [Complex.norm_of_nonneg ht₀, Complex.star_def, Complex.norm_conj] using
      norm_sub_norm_le (t : ℂ) (star z)
  change 1 / 5 ≤ ‖(h : ℂ) * (z + t)‖ ∧ 1 / 5 ≤ ‖(h : ℂ) * (t - star z)‖ ∧
    ‖(h : ℂ) * (z + t)‖ ^ 2 + ‖(h : ℂ) * (t - star z)‖ ^ 2 = 1
  simp only [Complex.norm_mul, Complex.norm_of_nonneg hh₀]
  have lower {x : ℝ} (hx : t - ‖z‖ ≤ x) : 1 / 5 ≤ h * x := by
    have hx' : 1 / 3 ≤ x := by linarith
    nlinarith [mul_le_mul hh hx' (by norm_num) hh₀]
  refine ⟨lower hzplus, lower hzminus, ?_⟩
  rw [mul_pow, mul_pow, hh₂]
  have hzsq := Complex.sq_norm_sub_sq_re z
  rw [Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Synchronizing two-coordinate unitaries with Walsh rounds

These are the local pair layers in the synchronized short Fourier transform.
The three occurrences of the normalized Walsh matrix have identical positions
for every pair. The table data between them are diagonal phases.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPair

open ComplexConjugate

noncomputable section

noncomputable abbrev PairMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- Component of a normalized two-point Walsh transform. -/
noncomputable def w : ℝ := (Real.sqrt 2)⁻¹

noncomputable def walsh : PairMatrix := !![(w : ℂ), w; w, -(w : ℂ)]

noncomputable def pair (z : ℂ) : PairMatrix :=
  let t : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
  !![z, (t : ℂ); t, -conj z]

noncomputable def diag (a b : ℂ) : PairMatrix := !![a, 0; 0, b]

theorem w_sq : 2 * (w : ℂ) ^ 2 = 1 := by
  have h : 2 * w ^ 2 = 1 := by
    rw [w, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact_mod_cast h

theorem walsh_sq : walsh * walsh = 1 := by
  rw [walsh, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linear_combination w_sq

theorem mix (c s : ℂ) :
    walsh * diag (c + Complex.I * s) (c - Complex.I * s) * walsh =
      !![c, Complex.I * s; Complex.I * s, c] := by
  simp only [walsh, diag, Matrix.mul_fin_two, mul_zero, add_zero, zero_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first | linear_combination c * w_sq | linear_combination Complex.I * s * w_sq

theorem phase_norm (r s : ℝ) (hrs : r ^ 2 + s ^ 2 = 1) :
    ‖(r : ℂ) + Complex.I * (s : ℂ)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simpa [pow_two] using hrs

noncomputable def phase (a : ℂ) : ℂ := a / (‖a‖ : ℂ)

/-- The two outer, two middle, and two inner diagonal entries in the common
three-Walsh template. Each quotient normalizes one input to unit magnitude. -/
noncomputable def tableEntry (a b : ℂ) : Fin 6 → ℂ :=
  let r : ℂ := ‖a‖
  let s : ℂ := ‖b‖
  let u := phase a
  let v := phase b
  ![u, Complex.I * conj v, r + Complex.I * s, r - Complex.I * s, 1,
    -Complex.I * conj u * v]

theorem norm_phase {a : ℂ} (ha : 0 < ‖a‖) : ‖phase a‖ = 1 := by
  rw [phase, norm_div, Complex.norm_of_nonneg ha.le, div_self ha.ne']

theorem scale_phase (a : ℂ) (ha : 0 < ‖a‖) : (‖a‖ : ℂ) * phase a = a := by
  unfold phase
  field_simp [show (‖a‖ : ℂ) ≠ 0 by exact_mod_cast ha.ne']

theorem phase_cancel {a : ℂ} (ha : ‖a‖ = 1) : a * conj a = 1 := by
  rw [Complex.mul_conj', ha]
  norm_num

theorem factor_eq_table {a b : ℂ} (ha : 0 < ‖a‖) (hb : 0 < ‖b‖)
    (hs : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    let e := tableEntry a b
    (∀ i, ‖e i‖ = 1) ∧ !![a, b; -conj b, conj a] =
      diag (e 0) (e 1) * walsh * diag (e 2) (e 3) * walsh * diag (e 4) (e 5) := by
  let r : ℂ := ‖a‖
  let s : ℂ := ‖b‖
  let u := phase a
  let v := phase b
  have hu : ‖u‖ = 1 := norm_phase ha
  have hv : ‖v‖ = 1 := norm_phase hb
  have hra : r * u = a := scale_phase a ha
  have hsb : s * v = b := scale_phase b hb
  have h1 : u * conj u = 1 := phase_cancel hu
  have h2 : v * conj v = 1 := phase_cancel hv
  let I := Complex.I
  constructor
  · intro i
    fin_cases i
    · exact hu
    · change ‖I * conj v‖ = 1
      simp [I, hv]
    · exact phase_norm _ _ hs
    · change ‖r - I * s‖ = 1
      have h := phase_norm ‖a‖ (-‖b‖) (by simpa using hs)
      simpa [r, s, I, sub_eq_add_neg] using h
    · exact norm_one
    · change ‖-I * conj u * v‖ = 1
      simp [I, hu, hv]
  · change !![a, b; -conj b, conj a] = diag u (I * conj v) * walsh *
        diag (r + I * s) (r - I * s) * walsh * diag 1 (-I * conj u * v)
    rw [show diag u (I * conj v) * walsh * diag (r + I * s) (r - I * s) * walsh =
        diag u (I * conj v) * (walsh * diag (r + I * s) (r - I * s) * walsh) by
          simp only [Matrix.mul_assoc], mix]
    rw [← hra, ← hsb]
    simp only [map_mul, diag, Matrix.mul_fin_two, zero_mul, mul_zero, add_zero, zero_add,
      mul_one]
    have hr : conj r = r := Complex.conj_ofReal _
    have ht : conj s = s := Complex.conj_ofReal _
    rw [hr, ht]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [I] <;> ring_nf <;> try rw [Complex.I_sq]
    all_goals
      first | linear_combination s * v * h1 | linear_combination -(s * v) * h1 |
              linear_combination r * conj u * h2 | linear_combination -(r * conj u) * h2 | ring

theorem pair_formula (z : ℂ) :
    let t : ℂ := (Real.sqrt (1 - ‖z‖ ^ 2) : ℝ)
    let a := (w : ℂ) * (z + t)
    let b := (w : ℂ) * (t - conj z)
    walsh * pair z = diag 1 1 * !![a, b; -conj b, conj a] := by
  dsimp only
  simp only [pair, walsh, diag, Matrix.mul_fin_two, Complex.conj_ofReal, map_mul, map_sub,
    map_add, zero_mul, one_mul, add_zero, zero_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Applying the explicit phase tables and the three unconditional Walsh rounds
recovers the chirp dilation pair. -/
theorem pair_eq_table {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    let t : ℂ := (Real.sqrt (1 - ‖z‖ ^ 2) : ℝ)
    let a := (w : ℂ) * (z + t)
    let b := (w : ℂ) * (t - conj z)
    let e := tableEntry a b
    (∀ i, ‖e i‖ = 1) ∧ pair z =
      walsh * diag (e 0) (e 1) * walsh * diag (e 2) (e 3) * walsh * diag (e 4) (e 5) := by
  obtain ⟨ha, hb, hab⟩ := synchronizedPair_bounds z hz
  let t : ℂ := (Real.sqrt (1 - ‖z‖ ^ 2) : ℝ)
  let a := (w : ℂ) * (z + t)
  let b := (w : ℂ) * (t - conj z)
  obtain ⟨he, hQ⟩ := factor_eq_table (a := a) (b := b) (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 5) ha)
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 5) hb) hab
  refine ⟨he, ?_⟩
  have hf := pair_formula z
  change walsh * pair z = diag 1 1 * !![a, b; -conj b, conj a] at hf
  rw [show diag 1 1 = 1 from Matrix.one_fin_two.symm, Matrix.one_mul, hQ] at hf
  calc
    pair z = walsh * (walsh * pair z) := by rw [← Matrix.mul_assoc, walsh_sq, Matrix.one_mul]
    _ = _ := by rw [hf]; simp only [Matrix.mul_assoc, a, b, t]

end
end SynchronizedPair

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBlockSlots
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compile a short-transform layer to shared slot kinds

Fix one physical bit in every local address block. A matched layer routes its
pairs onto that bit, uses three unconditionally applied Walsh butterflies
separated by unit phase tables, and restores the incoming address order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open SynchronizedPair SynchronizedLayers Matrix

inductive Slot (A : Type) where
  | permutation (e : Equiv.Perm A)
  | phase (d : A → ℂ) (hd : ∀ i, ‖d i‖ = 1)
  | walsh

noncomputable def Slot.kind {A : Type} : Slot A → Kind
  | .permutation _ => .permutation
  | .phase _ _ => .diagonal
  | .walsh => .walsh

noncomputable section

variable {A S : Type} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

/-- Matrix of a local slot with a fixed designated bit. -/
noncomputable def Slot.matrix (address : A ≃ Fin 2 × S) : Slot A → Matrix A A ℂ
  | .permutation p => p.toPEquiv.toMatrix
  | .phase d _ => diagonal d
  | .walsh => (blockDiagonal (fun _ : S => SynchronizedPair.walsh)).submatrix address address

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBlocks
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The blocks of synchronized short transforms in the integer algorithm. Each
block consists of four consecutive axes, with up to three leftover axes added
to the last block. It has enough spectator fibers for borrowing. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedBlocks

open Finset

/-- All but the last block have four axes. -/
noncomputable def count {d : ℕ} (j : Fin (d / 4)) : ℕ :=
  if j.val + 1 = d / 4 then 4 + d % 4 else 4

theorem count_bounds {d : ℕ} (j : Fin (d / 4)) : 4 ≤ count j ∧ count j ≤ 7 := by
  unfold count
  split <;> omega

/-- Axis number in the original order. -/
noncomputable def axis {d : ℕ} (j : Fin (d / 4)) (i : Fin (count j)) : Fin d :=
  ⟨4 * j.val + i.val, by
    have hj := j.isLt
    have hi := i.isLt
    unfold count at hi
    split at hi <;> omega⟩

/-- Block containing a specified axis. -/
noncomputable def block {d : ℕ} (hd : 4 ≤ d) (a : Fin d) : Fin (d / 4) :=
  ⟨min (a.val / 4) (d / 4 - 1), by omega⟩

theorem block_axis {d : ℕ} (hd : 4 ≤ d) (j : Fin (d / 4)) (i : Fin (count j)) :
    block hd (axis j i) = j := by
  apply Fin.ext
  change min ((4 * j.val + i.val) / 4) (d / 4 - 1) = j.val
  have hj := j.isLt
  have hi := i.isLt
  unfold count at hi
  split at hi <;> omega

/-- The original axis order is a disjoint concatenation of the blocks. -/
noncomputable def coordinates {d : ℕ} (hd : 4 ≤ d) : (Σ j : Fin (d / 4), Fin (count j)) ≃ Fin d where
  toFun x := axis x.1 x.2
  invFun a := ⟨block hd a, ⟨a.val - 4 * (block hd a).val, by
    have ha := a.isLt
    by_cases h : (block hd a).val + 1 = d / 4
    · rw [count, ite_eq_left h]
      simp only [block] at *
      omega
    · rw [count, ite_eq_right h]
      simp only [block] at *
      omega⟩⟩
  left_inv := by
    rintro ⟨j,i⟩
    apply Sigma.ext (block_axis hd j i)
    apply (Fin.heq_ext_iff (congrArg count (block_axis hd j i))).mpr
    change (axis j i).val - 4 * (block hd (axis j i)).val = i.val
    rw [block_axis]
    simp [axis]
  right_inv a := by
    apply Fin.ext
    change 4 * (block hd a).val + (a.val - 4 * (block hd a).val) = a.val
    simp only [block]
    omega

/-- The width of a whole block stays within seven maximum axis widths. -/
theorem bitWidth_le {d L : ℕ} (w : Fin d → ℕ) (hw : ∀ i, w i ≤ L)
    (j : Fin (d / 4)) : ∑ i : Fin (count j), w (axis j i) ≤ 7 * L := by
  calc
    _ ≤ ∑ _i : Fin (count j), L := sum_le_sum fun i _ ↦ hw _
    _ = count j * L := by simp
    _ ≤ 7 * L := Nat.mul_le_mul_right _ (count_bounds j).2

end SynchronizedBlocks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical address layout of the synchronized blocks

The regrouping of axes is a definitional interpretation of consecutive fields
of one address. The designated Walsh bit is the high bit of the first axis of
each block in the natural order (occupied residues followed by padding).
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedBlocks

open Matrix Finset SynchronizedPadding

/-- All padded addresses of a single axis, with residue representatives first. -/
noncomputable abbrev Axis (a c : ℕ) := ZMod a ⊕ Fin c

/-- Local address type of the block of four to seven consecutive axes. -/
noncomputable abbrev BlockAddress {d : ℕ} (A : Fin d → Type) (j : Fin (d/4)) :=
  (i : Fin (count j)) → A (axis j i)

/-- Group the consecutive axes without changing the individual entries. -/
noncomputable def regroup {d : ℕ} (hd : 4 ≤ d) (A : Fin d → Type) :
    (∀ i, A i) ≃ ∀ j, BlockAddress A j :=
  ((Equiv.piCongrLeft A (coordinates hd)).symm).trans
    (Equiv.piCurry (fun j i => A (axis j i)))

@[simp] theorem regroup_apply {d : ℕ} (hd : 4 ≤ d) (A : Fin d → Type) (x : ∀ i, A i)
    (j : Fin (d/4)) (i : Fin (count j)) :
    regroup hd A x j i = x (axis j i) := rfl

/-- The first axis of a block exists even when the last block has extra axes. -/
noncomputable def firstAxis {d : ℕ} (j : Fin (d / 4)) : Fin (count j) := ⟨0, by have := (count_bounds j).1; omega⟩

/-- Low bits of the first axis and all other axes are spectators to the
fixed Walsh bit. -/
noncomputable abbrev Spectator {d : ℕ} (A : Fin d → Type) (w : Fin d → ℕ) (j : Fin (d/4)) :=
  Fin (2 ^ (w (axis j (firstAxis j)) - 1)) ×
    ((i : {i : Fin (count j) // i ≠ firstAxis j}) → A (axis j i))

/-- Reading the most significant bit from the physical interval of an axis. -/
noncomputable def splitAxis {a c w : ℕ} [NeZero a] (hw : 0 < w) (ha : a+c = 2^w) :
    Axis a c ≃ Fin 2 × Fin (2 ^ (w-1)) :=
  let p : a + c = 2 * 2^(w-1) := by
    rw [ha, ← Nat.pow_succ']
    congr 1
    omega
  ((Equiv.sumCongr (ZMod.finEquiv a).symm.toEquiv (Equiv.refl (Fin c))).trans
    finSumFinEquiv).trans ((finCongr p).trans finProdFinEquiv.symm)

/-- The fixed bit used by the layer compiler on each block of the padded box. -/
noncomputable def bitLayout {d : ℕ} (a c w : Fin d → ℕ) [∀ i, NeZero (a i)]
    (hw : ∀ i, 0 < w i) (ha : ∀ i, a i + c i = 2 ^ w i)
    (j : Fin (d/4)) :
    BlockAddress (fun i => Axis (a i) (c i)) j ≃
      Fin 2 × Spectator (fun i => Axis (a i) (c i)) w j :=
  let i := firstAxis j
  let axisBit := splitAxis (hw (axis j i)) (ha (axis j i))
  (Equiv.piSplitAt i (fun t => Axis (a (axis j t)) (c (axis j t)))).trans
    ((Equiv.prodCongr axisBit (Equiv.refl _)).trans (Equiv.prodAssoc ..))

end SynchronizedBlocks

namespace ShortFourier

open Matrix SynchronizedBlocks

noncomputable section

variable {d : ℕ} {A : Fin d → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable {S : Fin (d/4) → Type} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]

noncomputable abbrev BoxAxis (box : List (ℕ × ℕ)) (i : Fin box.length) := Axis (BoxFin.modulus box i) (BoxFin.padding box i)

noncomputable def boxBits {k L : ℕ} {box : List (ℕ × ℕ)} (h : BoxShape.Valid k L box)
    [∀ i, NeZero (BoxFin.modulus box i)] (j : Fin (box.length/4)) :
    BlockAddress (BoxAxis box) j ≃ Fin 2 × Spectator (BoxAxis box) (fun i => (box.get i).1) j :=
  bitLayout (BoxFin.modulus box) (BoxFin.padding box) (fun i => (box.get i).1) (fun i => (h.axisBounds _ (List.get_mem box i)).1)
    (fun i => Nat.add_sub_of_le (h.axisBounds _ (List.get_mem box i)).2.2.2) j

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionBlockPhaseRank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Padded phase table addresses in synchronized block order

Grouping consecutive tape fields leaves the rank of a record unchanged. The
low-numbered blocks occupy the least significant positions, and the fields
inside each block have the same order as the corresponding original axes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedBlocks
open Finset

theorem axis_lt_of_lt {d : ℕ} {b j : Fin (d/4)} (h : b < j)
    (t : Fin (count b)) (i : Fin (count j)) : axis b t < axis j i := by
  have hbj : b.val < j.val := h
  have ht := t.isLt
  have hlast := j.isLt
  change 4*b.val + t.val < 4*j.val + i.val
  unfold count at ht
  split at ht <;> omega

theorem prefix_ite {d : ℕ} (r : Fin d → ℕ) (i : Fin d) :
    CRT.«prefix» r i = ∏ t, if t < i then r t else 1 := by
  unfold CRT.«prefix»
  simpa only [mem_Iio] using (prod_ite_mem_eq (Iio i) r).symm

/-- Splitting the preceding axes at the beginning of the current block
factors the place value into the block and local place values. -/
theorem prefix_axis {d : ℕ} (hd : 4 ≤ d) (r : Fin d → ℕ)
    (j : Fin (d/4)) (i : Fin (count j)) :
    CRT.«prefix» r (axis j i) =
      CRT.«prefix» (fun b => ∏ t, r (axis b t)) j * CRT.«prefix» (fun t => r (axis j t)) i := by
  classical
  rw [prefix_ite, ← (coordinates hd).prod_comp, Fintype.prod_sigma]
  rw [prefix_ite (fun b => ∏ t, r (axis b t)) j]
  let digit := CRT.«prefix» (fun t => r (axis j t)) i
  change (∏ b, ∏ t, if axis b t < axis j i then r (axis b t) else 1) =
    (∏ b, if b < j then ∏ t, r (axis b t) else 1) * digit
  have singled : digit = ∏ b : Fin (d/4), if j = b then digit else 1 :=
    (Fintype.prod_ite_eq j (fun _ => digit)).symm
  conv_rhs => rw [singled, ← prod_mul_distrib]
  apply prod_congr rfl
  intro b _
  rcases lt_trichotomy b j with h | rfl | h
  · rw [ite_eq_left h, ite_eq_right (ne_of_gt h), mul_one]
    exact prod_congr rfl fun t _ => ite_eq_left (axis_lt_of_lt h t i)
  · simp only [lt_irrefl, ↓reduceIte, one_mul]
    rw [show digit = ∏ t, if t < i then r (axis b t) else 1 from prefix_ite _ _]
    apply prod_congr rfl
    intro t _
    have same : axis b t < axis b i ↔ t < i := by
      change 4*b.val + t.val < 4*b.val + i.val ↔ t.val < i.val
      omega
    by_cases h : t < i <;> simp [h, same]
  · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_right (ne_of_lt h), mul_one]
    apply prod_eq_one
    intro t _
    exact ite_eq_right (not_lt.mpr (axis_lt_of_lt h i t).le)

/-- The mixed-radix rank on fields agrees with first ranking each block and
then ranking the resulting tuple of blocks. -/
theorem rank_axis {d : ℕ} (hd : 4 ≤ d) (r digits : Fin d → ℕ) :
    CRT.rank r digits = CRT.rank (fun j : Fin (d/4) => ∏ i, r (axis j i))
      (fun j => CRT.rank (fun i => r (axis j i)) (fun i => digits (axis j i))) := by
  unfold CRT.rank
  rw [← (coordinates hd).sum_comp, Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  change CRT.«prefix» r (axis j i) * digits (axis j i) = _
  rw [prefix_axis hd, Nat.mul_assoc]

end SynchronizedBlocks

namespace BoxFin
open Finset SynchronizedBlocks

variable (box : List (ℕ × ℕ))

/-- Number of consecutive physical addresses in a block, counting the
entire padded range of every local field. -/
noncomputable def blockRadix (j : Fin (box.length/4)) : ℕ := ∏ i, 2^(box.get (axis j i)).1

variable {box} {k l : ℕ} (hb : BoxShape.Valid k l box)

variable [∀ i, NeZero (modulus box i)]

/-- Local block rank, with low-numbered axes varying fastest. -/
noncomputable def blockAddressRank (j : Fin (box.length/4)) :
    BlockAddress (fun i => ZMod (modulus box i) ⊕ Fin (padding box i)) j ≃ Fin (blockRadix box j) :=
  (Equiv.piCongrRight (fun i => field hb (axis j i))).trans finPiFinEquiv

/-- Computing a physical address using block ranks gives the exact tape
index, including when any component lies in the padded tail. -/
theorem recordIndex_blockRank (hd : 4 ≤ box.length)
    (x : ResidueFourier.PaddedBox (modulus box) (padding box)) :
    (recordIndex hb x).val = CRT.rank (blockRadix box)
      (fun j => (blockAddressRank hb j (regroup hd _ x j)).val) := by
  let r (i : Fin box.length) := 2^(box.get i).1
  let digits (i : Fin box.length) := field hb i (x i)
  change (finPiFinEquiv digits).val = _
  rw [← CRT.rank_eq_finPiFinEquiv r, rank_axis hd]
  apply congrArg (CRT.rank (blockRadix box))
  funext j
  exact CRT.rank_eq_finPiFinEquiv (fun i => r (axis j i)) (fun i => digits (axis j i))

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedChirp
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Periodic chirps for exact restoration of a short Fourier transform -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open ComplexConjugate

noncomputable section

/-- Phase measured in turns. -/
noncomputable def phase (x : ℝ) : ℂ := Complex.exp (x * (2 * (Real.pi : ℂ) * Complex.I))

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

theorem phase_sub (x y : ℝ) : phase (x - y) = phase x / phase y := by
  simp [phase, sub_mul, Complex.exp_sub]

theorem phase_int (t : ℤ) : phase (t : ℝ) = 1 := by
  simp [phase, Complex.exp_int_mul_two_pi_mul_I]

theorem phase_conj (x : ℝ) : conj (phase x) = (phase x)⁻¹ := by
  rw [phase, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  norm_num
  left
  exact map_ofNat _ 2

/-- The linear correction is required at odd transform lengths. -/
noncomputable def chirpAngle (a : ℕ) (t : ℤ) : ℝ :=
  ((t : ℝ)^2 + (a % 2 : ℕ) * t) / (2 * a)

noncomputable def chirp (a : ℕ) (t : ℤ) : ℂ := phase (chirpAngle a t)

/-- Translating by the transform length changes the angle by an integer. -/
theorem chirp_periodic {a : ℕ} (ha : 0 < a) : Function.Periodic (chirp a) (a : ℤ) := by
  intro t
  let q := (a + 1) / 2
  have he : (2 : ℕ) * q = a + a % 2 := by dsimp [q]; omega
  have hr : (2 : ℝ) * (q : ℝ) = (a : ℝ) + (a % 2 : ℕ) := by
    exact_mod_cast he
  have hangle : chirpAngle a (t + a) =
      chirpAngle a t + ((t + (q : ℤ) : ℤ) : ℝ) := by
    unfold chirpAngle
    push_cast
    field_simp
    nlinarith [congrArg (fun x : ℝ => x * a) hr]
  rw [chirp, hangle, phase_add, phase_int, mul_one, chirp]

theorem chirp_emod {a : ℕ} (ha : 0 < a) (t : ℤ) : chirp a (t % a) = chirp a t := by
  simpa [Int.emod_def, mul_comm] using (chirp_periodic ha).sub_int_mul_eq (x := t) (t / a)

/-- Canceling three chirps gives the unnormalized Fourier entry. -/
theorem chirp_quotient (a : ℕ) (j h : ℤ) :
    chirp a j * chirp a (-h) / chirp a (j - h) = phase ((j : ℝ) * h / a) := by
  simp only [chirp, ← phase_add, ← phase_sub]
  congr 1
  unfold chirpAngle
  push_cast
  by_cases ha : a = 0
  · simp [ha]
  · field_simp
    ring

/-- Unitary Fourier matrix with positive exponential. -/
noncomputable def normalizedFourier (a : ℕ) : Matrix (Fin a) (Fin a) ℂ :=
  fun j h => (Real.sqrt a : ℂ)⁻¹ * phase ((j.val : ℝ) * h.val / a)

/-- A circulant on the short fiber, indexed by cyclic differences. -/
noncomputable def chirpCirculant (a : ℕ) : Matrix (Fin a) (Fin a) ℂ :=
  fun j h => (Real.sqrt a : ℂ)⁻¹ * conj (chirp a (((j.val : ℤ) - (h.val : ℤ)) % a))

/-- The circulant and the two outer phase diagonals factor the entire short Fourier matrix. -/
theorem normalizedFourier_factorization {a : ℕ} (ha : 0 < a) :
    normalizedFourier a =
      Matrix.diagonal (fun j : Fin a => chirp a j.val) * chirpCirculant a *
        Matrix.diagonal (fun h : Fin a => chirp a (-(h.val : ℤ))) := by
  ext j h
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [normalizedFourier, chirpCirculant]
  rw [chirp_emod ha]
  change _ = chirp a _ * (_ * conj (phase _)) * chirp a _
  rw [phase_conj]
  have he := chirp_quotient a j.val h.val
  push_cast at he
  rw [← he]
  simp only [chirp, div_eq_mul_inv]
  ring

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedCirculant
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral phase diagonal for restoring a short transform

The chirp circulant is diagonal in the same positive-sign Fourier coordinates
as the short transform. All entries of its spectral diagonal are unit phases.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open ComplexConjugate Matrix Finset

noncomputable section

variable {a : ℕ} [NeZero a]

noncomputable def finChar (a : ℕ) [NeZero a] (x : Fin a) : ℂ :=
  ZMod.stdAddChar (ZMod.finEquiv a x)

theorem finChar_add (x y : Fin a) :
    finChar a (x+y) = finChar a x * finChar a y := by
  simp [finChar, AddChar.map_add_eq_mul]

theorem finEquiv_val (j : Fin a) : ZMod.finEquiv a j = (j.val : ZMod a) := by
  rw [← ZMod.natCast_zmod_val (ZMod.finEquiv a j)]
  apply congrArg
  cases a with
  | zero => exact Fin.elim0 j
  | succ a => rfl

/-- The chirp factorization uses the same axis operator as the padded tensor. -/
theorem normalizedFourier_axisMatrix :
    normalizedFourier a = (ResidueFourier.axisMatrix a).submatrix (ZMod.finEquiv a) (ZMod.finEquiv a) := by
  ext j h
  simp only [ResidueFourier.axisMatrix, Matrix.submatrix_apply, Matrix.of_apply, finEquiv_val]
  rw [show (h.val : ZMod a) * (j.val : ZMod a) = ((h.val * j.val : ℤ) : ZMod a) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  unfold normalizedFourier phase
  push_cast
  congr 2
  ring

theorem fourier_char_entry (j h : Fin a) :
    normalizedFourier a j h = (Real.sqrt a : ℂ)⁻¹ * finChar a (j*h) := by
  rw [normalizedFourier_axisMatrix]
  simp [ResidueFourier.axisMatrix, finChar, mul_comm]

/-- Unitarity of the normalized positive-sign short transform, on its actual fiber. -/
theorem normalizedFourier_unitary : normalizedFourier a ∈ unitary (Matrix (Fin a) (Fin a) ℂ) := by
  let e := (ZMod.finEquiv a).toEquiv
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, normalizedFourier_axisMatrix,
    Matrix.conjTranspose_submatrix]
  change (_ : Matrix (ZMod a) (ZMod a) ℂ).submatrix e e * (_ : Matrix (ZMod a) (ZMod a) ℂ).submatrix e e = 1
  rw [Matrix.submatrix_mul_equiv _ _ _ e _, ResidueFourier.axisMatrix_unitary, Matrix.submatrix_one_equiv]

/-- Kernel of the circulant acting on one occupied fiber. -/
noncomputable def chirpKernel (a : ℕ) (t : Fin a) : ℂ := (Real.sqrt a : ℂ)⁻¹ * conj (chirp a t.val)

theorem chirpCirculant_eq : chirpCirculant a = circulant (chirpKernel a) := by
  ext j h
  simp only [chirpCirculant, circulant_apply, chirpKernel, Fin.intCast_val_sub_eq_sub_add_ite,
    chirp_emod (NeZero.pos a)]
  split_ifs <;> simp [chirp_periodic (NeZero.pos a) _]

/-- Positive-sign Fourier character of a product of two residue indices, in turns. -/
theorem finChar_mul_phase (j t : Fin a) : finChar a (j * t) = phase ((j.val : ℝ) * t.val / a) := by
  have eq := fourier_char_entry j t
  change (Real.sqrt a : ℂ)⁻¹ * phase _ = _ at eq
  exact mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos a)))) eq.symm

/-- Diagonal eigenvalue of a circular difference kernel at a given frequency. -/
noncomputable def circulantSpectrum (v : Fin a → ℂ) (j : Fin a) : ℂ :=
  ∑ t, v t * phase ((j.val : ℝ) * t.val / a)

/-- Fourier transformation of an arbitrary circulant with kernel `v` is pointwise
multiplication by the unnormalized positive-sign transform of the kernel. -/
theorem fourier_intertwines_circulant (v : Fin a → ℂ) :
    normalizedFourier a * circulant v = diagonal (circulantSpectrum v) * normalizedFourier a := by
  ext j h
  rw [Matrix.diagonal_mul, Matrix.mul_apply, fourier_char_entry]
  simp only [fourier_char_entry, circulant_apply, circulantSpectrum, ← finChar_mul_phase, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight h) _ _ fun z => ?_
  simp only [Equiv.subRight_apply]
  rw [show finChar a (j*z) = finChar a (j*(z-h)) * finChar a (j*h) by
    rw [← finChar_add, ← mul_add, sub_add_cancel]]
  ring

/-- Conjugation by the forward transform diagonalizes any cyclic difference kernel. -/
theorem circulant_spectral_diagonal (v : Fin a → ℂ) :
    normalizedFourier a * circulant v * (normalizedFourier a)ᴴ = diagonal (circulantSpectrum v) := by
  rw [fourier_intertwines_circulant, mul_assoc, ← Matrix.star_eq_conjTranspose,
    normalizedFourier_unitary.2, mul_one]

/-- Phase table used between the two restored circuits. -/
noncomputable def chirpSpectrum (a : ℕ) [NeZero a] := circulantSpectrum (chirpKernel a)

/-- `D₂ = U C U*`, including the explicit finite sum for the diagonal. -/
theorem chirp_spectral_diagonal :
    normalizedFourier a * chirpCirculant a * (normalizedFourier a)ᴴ = diagonal (chirpSpectrum a) := by
  rw [chirpCirculant_eq, circulant_spectral_diagonal]
  rfl

omit [NeZero a] in
theorem chirp_diag_unitary (f : Fin a → ℤ) :
    diagonal (fun j => chirp a (f j)) ∈ unitary (Matrix (Fin a) (Fin a) ℂ) := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  apply congrArg
  funext j
  change chirp a (f j) * conj (chirp a (f j)) = 1
  unfold chirp
  rw [phase_conj]
  exact mul_inv_cancel₀ (Complex.exp_ne_zero _)

theorem chirpCirculant_unitary : chirpCirculant a ∈ unitary (Matrix (Fin a) (Fin a) ℂ) := by
  let D₁ := Matrix.diagonal (fun j : Fin a => chirp a j.val)
  let D₃ := Matrix.diagonal (fun h : Fin a => chirp a (-(h.val : ℤ)))
  have h₁ : D₁ ∈ unitary _ := chirp_diag_unitary _
  have h₃ : D₃ ∈ unitary _ := chirp_diag_unitary _
  have eq : normalizedFourier a = D₁ * chirpCirculant a * D₃ := normalizedFourier_factorization (NeZero.pos a)
  have inv : star D₁ * normalizedFourier a * star D₃ = chirpCirculant a := by
    rw [eq, ← mul_assoc, ← mul_assoc, h₁.1, one_mul, mul_assoc, h₃.2, mul_one]
  rw [← inv]
  exact (unitary _).mul_mem ((unitary _).mul_mem (Unitary.star_mem h₁) normalizedFourier_unitary) (Unitary.star_mem h₃)

/-- The spectral table is phase-only, including for even axis lengths. -/
theorem chirpSpectrum_norm (j : Fin a) : ‖chirpSpectrum a j‖ = 1 := by
  have h : diagonal (chirpSpectrum a) ∈ unitary (Matrix (Fin a) (Fin a) ℂ) := by
    rw [← chirp_spectral_diagonal, ← Matrix.star_eq_conjTranspose]
    exact (unitary _).mul_mem ((unitary _).mul_mem normalizedFourier_unitary chirpCirculant_unitary)
      (Unitary.star_mem normalizedFourier_unitary)
  have eq := h.2
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at eq
  have val := congrArg (fun M : Matrix (Fin a) (Fin a) ℂ => M j j) eq
  simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.one_apply_eq,
    Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow] at val
  have hs : ‖chirpSpectrum a j‖^2 = (1 : ℝ) := by exact_mod_cast val
  nlinarith [norm_nonneg (chirpSpectrum a j)]

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBorrowing
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Borrowed coordinates for synchronized short Fourier transforms

Number the fibers through one short axis in tape order. A batch is a
consecutive interval of at most one eighth of the fibers. The formulas below
give disjoint locations for all primary and borrowed coordinates, including
for a short final batch. They operate on indices and require no search.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedBorrowing

/-- The first fiber of batch `j`, clipped for empty trailing batches. -/
noncomputable def first (b : ℕ) (j : Fin 15) : ℕ := min b (j.val * (b / 8))

/-- The fiber count of batch `j`. -/
noncomputable def size (b : ℕ) (j : Fin 15) : ℕ := min (b / 8) (b - first b j)

theorem batchFits (b : ℕ) (j : Fin 15) : first b j + size b j ≤ b := by
  have := min_le_left b (j.val * (b / 8))
  unfold size first at *
  omega

/-- The primary coordinates of the `v` active fibers. -/
noncomputable def activeFiber {start v b : ℕ} (h : start + v ≤ b) : Fin v ↪ Fin b where
  toFun i := ⟨start + i.val, by have := i.isLt; omega⟩
  inj' _ _ he := Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega)

/-- Enumerate inactive fibers in order, skipping the active interval. -/
noncomputable def inactiveFiber {start v b : ℕ} (h : start + v ≤ b) : Fin (b - v) ↪ Fin b where
  toFun i := ⟨if i.val < start then i.val else i.val + v, by have := i.isLt; split <;> omega⟩
  inj' i j he := by
    have e := congrArg Fin.val he
    dsimp at e
    apply Fin.ext
    split at e <;> split at e <;> omega

theorem active_ne_inactive {start v b : ℕ} (h : start + v ≤ b) (i : Fin v) (j : Fin (b-v)) :
    activeFiber h i ≠ inactiveFiber h j := by
  intro e
  have he := congrArg Fin.val e
  have hi := i.isLt
  change start + i.val = (if j.val < start then j.val else j.val + v) at he
  split at he <;> omega

theorem borrowedCapacity {v b a r : ℕ} (hv : v ≤ b / 8) (hr : 2*r ≤ 8*a) :
    v * (2*r - a) ≤ (b - v) * a := by
  calc
    v * (2*r-a) ≤ v * (7*a) := Nat.mul_le_mul_left v (by omega)
    _ = (7*v)*a := by ring
    _ ≤ (b-v)*a := Nat.mul_le_mul_right a (by omega)

/-- All borrowed slots fit into distinct physical coordinates in inactive fibers. -/
noncomputable def borrowedCells {start v b a r : ℕ} (h : start + v ≤ b) (hv : v ≤ b / 8) (hr : 2*r ≤ 8*a) :
    Fin v × Fin (2*r-a) ↪ Fin b × Fin a :=
  finProdFinEquiv.toEmbedding |>.trans (Fin.castLEEmb (borrowedCapacity hv hr))
    |>.trans finProdFinEquiv.symm.toEmbedding
    |>.trans ((inactiveFiber h).prodMap (.refl _))

/-- Borrowed coordinates in a batch are disjoint from every active fiber's
primary coordinates. The embeddings also prevent collisions between two borrows. -/
theorem borrowedCells_not_active {start v b a r : ℕ} (h : start + v ≤ b)
    (hv : v ≤ b / 8) (hr : 2*r ≤ 8*a) (i : Fin v) (x : Fin v × Fin (2*r-a)) :
    activeFiber h i ≠ (borrowedCells h hv hr x).1 :=
  active_ne_inactive h i _

/-- Assemble the original `a` cells and the `2*r-a` borrowed cells into
a disjoint workspace for each active fiber, leaving every primary cell in place. -/
noncomputable def placement {start v b a r : ℕ} (h : start + v ≤ b) (hv : v ≤ b / 8) (hr : 2*r ≤ 8*a) :
    Fin v × (Fin a ⊕ Fin (2*r-a)) ↪ Fin b × Fin a where
  toFun x := match x.2 with
    | .inl t => (activeFiber h x.1, t)
    | .inr t => borrowedCells h hv hr (x.1, t)
  inj' := by
    rintro ⟨i, x | x⟩ ⟨j, y | y⟩ e
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      exact Prod.ext ((activeFiber h).injective e₁) (congrArg Sum.inl e₂)
    · exact (borrowedCells_not_active h hv hr i (j, y) (congrArg Prod.fst e)).elim
    · exact (borrowedCells_not_active h hv hr j (i, x) (congrArg Prod.fst e.symm)).elim
    · have hxy := (borrowedCells h hv hr).injective e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj hxy
      exact Prod.ext e₁ (congrArg Sum.inr e₂)

/-- The physical allocation for any one of the fifteen scheduled batches. -/
noncomputable def batchPlacement {a r : ℕ} (b : ℕ) (j : Fin 15) (hr : 2*r ≤ 8*a) :
    Fin (size b j) × (Fin a ⊕ Fin (2*r-a)) ↪ Fin b × Fin a :=
  placement (batchFits b j) (min_le_left _ _) hr

end SynchronizedBorrowing

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedDilation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dilation of the short chirp convolution

Take a forward Fourier transform in the first half of the ambient array,
apply one two-coordinate dilation per frequency, then undo that transform.
Its compression to the first half is precisely the scaled circulant.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix ComplexConjugate
open scoped Matrix
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def dilationOffDiagonal (z : ℂ) : ℂ := Real.sqrt (1 - ‖z‖ ^ 2)

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedChirpBound
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cancellation on a nonstationary run of a quadratic chirp

After scaling the phase by one full turn, the reciprocals of successive
phase differences lie on one vertical line. Their imaginary parts increase
along each run, so summation by parts costs just four endpoint moduli.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Chirp

open Finset

theorem weightedDiff (u w : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ range (n + 1), (u i - u (i + 1)) * w i =
      u 0 * w 0 - u (n + 1) * w n +
      ∑ i ∈ range n, u (i + 1) * (w (i + 1) - w i) := by
  induction n with
  | zero => simp [sub_mul]
  | succ n ih =>
    rw [sum_range_succ _ (n+1), ih, sum_range_succ _ n]
    ring

/-- The bounded-variation estimate used on each closed arc avoiding phase one.
The difference equation is required up to the last term, so the estimate
charges both boundary terms of the finite sum. -/
theorem norm_sum_run_le {u w : ℕ → ℂ} {n : ℕ} {B : ℝ}
    (hu : ∀ i ≤ n+1, ‖u i‖ = 1)
    (hdiff : ∀ i ≤ n, u i = (u i - u (i+1)) * w i)
    (hre : ∀ i < n, (w (i+1)).re = (w i).re)
    (him : ∀ i < n, (w i).im ≤ (w (i+1)).im)
    (h₀ : ‖w 0‖ ≤ B) (hn : ‖w n‖ ≤ B) :
    ‖∑ i ∈ range (n+1), u i‖ ≤ 4 * B := by
  have sum_eq : (∑ i ∈ range (n+1), u i) =
      ∑ i ∈ range (n+1), (u i - u (i+1)) * w i :=
    sum_congr rfl fun i hi => hdiff i (by simpa using hi)
  have variation : ∀ i ∈ range n,
      ‖u (i+1) * (w (i+1) - w i)‖ = (w (i+1)).im - (w i).im := by
    intro i hi
    have hi' := mem_range.mp hi
    rw [norm_mul, hu _ (by omega), one_mul,
      ← Complex.abs_im_eq_norm.mpr (by simp [hre _ hi'] : (w (i+1) - w i).re = 0),
      Complex.sub_im, abs_of_nonneg (sub_nonneg.mpr (him i hi'))]
  have he : (w n).im ≤ B := (Complex.im_le_norm _).trans hn
  have hs : -(w 0).im ≤ B := (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans h₀)
  rw [sum_eq, weightedDiff]
  calc
    _ ≤ ‖u 0 * w 0 - u (n+1) * w n‖ + ‖∑ i ∈ range n, u (i+1) * (w (i+1) - w i)‖ := norm_add_le ..
    _ ≤ (‖u 0 * w 0‖ + ‖u (n+1) * w n‖) + ∑ i ∈ range n, ‖u (i+1) * (w (i+1) - w i)‖ :=
      add_le_add (norm_sub_le ..) (norm_sum_le ..)
    _ = ‖w 0‖ + ‖w n‖ + ((w n).im - (w 0).im) := by
      rw [norm_mul, norm_mul, hu _ (by omega), hu _ (by omega), one_mul, one_mul,
        sum_congr rfl variation, sum_range_sub (fun i => (w i).im)]
    _ ≤ _ := by linarith

/-- A good frequency arc contributes at most `1/δ`, independently of its length. -/
theorem norm_sum_on_arc {a : ℕ} (ha : 0 < a) {β δ : ℝ} (hδ : 0 < δ)
    (u : ℕ → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (hsucc : ∀ i, u (i+1) = u i * phase (β - (i : ℝ)/a))
    (j : ℤ) (l r : ℕ)
    (harc : ∀ i ∈ Ico l r, (j : ℝ)+δ ≤ β - (i : ℝ)/a ∧ β - (i : ℝ)/a ≤ j+1-δ) :
    ‖∑ i ∈ Ico l r, u i‖ ≤ 1/δ := by
  let t (i : ℕ) : ℝ := β - ((l+i : ℕ) : ℝ) / a - j
  rw [sum_Ico_eq_sum_range]
  generalize hn : r - l = m
  cases m with
  | zero => simp [one_div, hδ.le]
  | succ n =>
    have ht (i : ℕ) (hi : i ≤ n) : t i ∈ Set.Icc δ (1 - δ) := by
      obtain ⟨hli, hri⟩ := harc (l+i) (mem_Ico.mpr ⟨by omega, by omega⟩)
      dsimp [t]
      constructor <;> linarith
    have ht' (i : ℕ) (hi : i ≤ n) : t i ∈ Set.Ioo (0 : ℝ) 1 := by
      obtain ⟨hli,hri⟩ := ht i hi
      exact ⟨by linarith, by linarith⟩
    have hstep (i : ℕ) : u (l+(i+1)) = u (l+i) * phase (t i) := by
      rw [← Nat.add_assoc, hsucc]
      have hp := phase_periodic.sub_int_mul_eq (x := β - ((l+i : ℕ) : ℝ)/a) j
      rw [mul_one] at hp
      rw [hp]
    have hB := norm_sum_run_le (n := n) (u := fun i => u (l+i)) (w := fun i => weight (t i))
      (B := 1/(4*δ)) (fun i _ => hu _) (fun i hi => by
        rw [hstep, ← mul_one_sub, weight]
        field_simp [sub_ne_zero.mpr (phase_ne_one (ht' i hi)).symm])
      (fun i hi => by
        rw [weight_re (ht' _ (by omega)), weight_re (ht' _ (by omega))])
      (fun i hi => by
        apply weight_im_antitone (ht' _ (by omega)) (ht' _ (by omega))
        dsimp [t]
        push_cast
        have ha' : (0 : ℝ) < a := by exact_mod_cast ha
        have h := div_le_div_of_nonneg_right (show (l : ℝ) + i ≤ l + (i+1 : ℝ) by linarith) ha'.le
        linarith)
      (norm_weight_le hδ (ht 0 (by omega))) (norm_weight_le hδ (ht n le_rfl))
    exact hB.trans (by field_simp; rfl)

/-- Sample `exp(2πi(-h²/(2a)+b h))` at consecutive points `h = s+i`. -/
noncomputable def quadraticSamples (a : ℕ) (b s : ℝ) (i : ℕ) : ℂ :=
  phase (-((s+i)^2)/(2*a) + b*(s+i))

theorem quadraticSamples_succ (a : ℕ) (ha : 0 < a) (b s : ℝ) (i : ℕ) :
    quadraticSamples a b s (i+1) = quadraticSamples a b s i *
      phase ((b-(s+1/2)/a) - (i : ℝ)/a) := by
  unfold quadraticSamples
  rw [← phase_add]
  congr 1
  push_cast
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp
  ring

/-- Uniform incomplete quadratic exponential-sum estimate, for arbitrary real
linear frequency and any interval of at most `2a` consecutive samples. -/
theorem quadraticSamples_bound {a m : ℕ} (ha : 0 < a) (hm : m ≤ 2*a) (b s : ℝ) :
    ‖∑ i ∈ range m, quadraticSamples a b s i‖ ≤ 40 * Real.sqrt a := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  let δ := 1/(4 * Real.sqrt a)
  have hδ : 0 < δ := by dsimp [δ] <;> positivity
  have hu (i : ℕ) : ‖quadraticSamples a b s i‖ = 1 := phase_norm _
  have H := partition_sum_bound a m ha hm (b-(s+1/2)/a) δ (1/δ) hδ.le
    (by positivity) (quadraticSamples a b s) (fun i _ => (hu i).le)
    (fun j l r _ => norm_sum_on_arc ha hδ _ hu (quadraticSamples_succ a ha b s) j l r)
  have hs : 1 ≤ Real.sqrt a := (Real.one_le_sqrt.mpr ha')
  have hs' : Real.sqrt a ≠ 0 := by linarith
  have he : (a : ℝ) = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt (by positivity)).symm
  apply H.trans
  dsimp [δ]
  calc
    _ = 3 * (Real.sqrt a / 2 + 1 + 4 * Real.sqrt a) := by
      field_simp [hs']
      nlinarith [he]
    _ ≤ _ := by linarith

/-- The normalized Bluestein multiplier of the zero-extended chirp, evaluated
at a real frequency in turns per grid point. The paper uses `b = ξ/r`. -/
noncomputable def bluesteinMultiplier (a : ℕ) (b : ℝ) : ℂ :=
  (Real.sqrt a : ℂ)⁻¹ * ∑ h ∈ Ioo (-(a : ℤ)) (a : ℤ),
    phase (-((h : ℝ)^2)/(2*a) + b*h)

/-- All frequencies of the zero-extended chirp are uniformly bounded, including
the nonintegral frequencies of a larger padded Fourier transform. -/
theorem bluesteinMultiplier_bound {a : ℕ} (ha : 0 < a) (b : ℝ) :
    ‖bluesteinMultiplier a b‖ ≤ 40 := by
  have hsum : (∑ i ∈ range (2*a-1), quadraticSamples a b (1-(a : ℝ)) i) =
      ∑ h ∈ Ioo (-(a : ℤ)) (a : ℤ), phase (-((h : ℝ)^2)/(2*a) + b*h) := by
    refine sum_bij (fun i _ => (i : ℤ) + 1 - a) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_range] at hi
      simp only [mem_Ioo]
      omega
    · intro i _ j _ hij
      omega
    · intro h hh
      simp only [mem_Ioo] at hh
      refine ⟨(h + a - 1).toNat, mem_range.mpr (by omega), by omega⟩
    · intro i _
      unfold quadraticSamples
      push_cast
      ring_nf
  have H := quadraticSamples_bound ha (show 2 * a - 1 ≤ 2*a by omega) b (1 - (a : ℝ))
  have hs : 0 < Real.sqrt a := by positivity
  rw [bluesteinMultiplier, ← hsum, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs, inv_mul_eq_div, div_le_iff₀ hs]
  exact H

/-- With `64` amplification rounds, all scalar dilations in the restored
transform lie in the disk of radius `1/2`. -/
theorem scaledMultiplier_lt_half {a : ℕ} (ha : 0 < a) (b : ℝ) :
    ‖bluesteinMultiplier a b * (Real.sin (Real.pi / (4*64+2)) : ℂ)‖ < 1/2 := by
  let θ : ℝ := Real.pi / (4*64+2)
  have hθ : 0 ≤ θ := by dsimp [θ] <;> positivity
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ (by
    dsimp [θ] <;> linarith [Real.pi_pos])
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  calc
    _ ≤ 40 * θ := mul_le_mul (bluesteinMultiplier_bound ha b) (Real.sin_le hθ) hs (by norm_num)
    _ < _ := by dsimp [θ] <;> linarith [Real.pi_lt_d2]

end Chirp

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPaddedChirp
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The first Bluestein compression

The long circulant is the zero extension of the short quadratic chirp. If
`2a - 1 ≤ r`, no two signed differences of occupied coordinates collide.
The compression to the first `a` coordinates, between the two chirp phase
diagonals, gives the exact positive-sign normalized Fourier matrix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix Finset
open scoped Matrix

noncomputable section

/-- Positive quadratic phases at both ends of the compression. -/
noncomputable def bluesteinDiagonal (a : ℕ) : Matrix (Fin a) (Fin a) ℂ :=
  diagonal (fun i => phase ((i.val : ℝ)^2 / (2*a)))

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedShortTransform
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A short Fourier transform on borrowed coordinates

The circuit below uses the explicit bounded chirp multipliers on the padded
length, a two-coordinate unitary per frequency, and exactly 64 reflection
rounds. Its matrix is the desired normalized transform on the occupied
coordinates, extended by identity on all the borrowed coordinates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix
open scoped Matrix

noncomputable section

/-- The dilation uses the same angle for every length and frequency. -/
noncomputable def calibratedMultiplier (a r : ℕ) (ξ : Fin r) : ℂ :=
  Real.sin (Real.pi / 258) • Chirp.bluesteinMultiplier a ((ξ.val : ℝ) / r)

theorem calibratedMultiplier_lt_half {a r : ℕ} (ha : 0 < a) (ξ : Fin r) :
    ‖calibratedMultiplier a r ξ‖ < 1 / 2 := by
  rw [calibratedMultiplier, Complex.real_smul, mul_comm]
  convert Chirp.scaledMultiplier_lt_half ha ((ξ.val : ℝ) / r) using 1
  all_goals try with_reducible_and_instances rfl
  norm_num

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAuxiliaryLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Layout of a restored Fourier batch

Bluestein's dilation has two halves of length `r`. The batch placement uses a
primary fiber of size `a` and a separate list of borrowed slots. Both layouts
assign the same underlying flat indices to the occupied coordinates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedBorrowing
noncomputable section

/-- Relabel the two Fourier halves as one list of active and borrowed slots. -/
noncomputable def auxiliaryLayout {a r : ℕ} (har : a ≤ r) :
    Fin r ⊕ Fin r ≃ Fin a ⊕ Fin (2*r-a) :=
  finSumFinEquiv.trans ((finCongr (by omega)).trans finSumFinEquiv.symm)

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPlacedWord
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual matrix words for a batch of restored short transforms. Each primitive
factor executes on all its placements, with the identity on every unused cell.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedPair SynchronizedPadding SynchronizedBorrowing

noncomputable section

variable {A J P : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
    [Fintype P] [DecidableEq P]

noncomputable abbrev Spare {D : Type} (e : D ↪ P) := {p : P // p ∉ Set.range e}

noncomputable def fill {D : Type} (e : D ↪ P) : D ⊕ Spare e ≃ P := by
  classical
  exact ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)

omit [Fintype P] [DecidableEq P] in
theorem fill_inl {D : Type} (e : D ↪ P) (t : D) : fill e (.inl t) = e t := rfl
omit [Fintype P] [DecidableEq P] in
theorem fill_inr {D : Type} (e : D ↪ P) (t : Spare e) : fill e (.inr t) = t.val := rfl

/-- Matrix action of parallel copies at any disjoint placement. -/
noncomputable def placeHom (e : A × J ↪ P) : Matrix A A ℂ →* Matrix P P ℂ := by
  classical
  let F (M : Matrix A A ℂ) : Matrix (A × J) (A × J) ℂ := blockDiagonal fun _ ↦ M
  refine
    { toFun := fun M ↦ (axisPadding (b := Spare e) (F M)).submatrix (fill e).symm (fill e).symm
      map_one' := ?_
      map_mul' := ?_ }
  · have h : F 1 = 1 := blockDiagonal_one
    simp only [h, axisPadding, fromBlocks_one, submatrix_one_equiv]
  · intro M N
    have h := blockDiagonal_mul (fun _ : J ↦ M) (fun _ : J ↦ N)
    simp only [F, h, submatrix_mul_equiv, axisPadding, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add]

omit [DecidableEq A] in
theorem copies_apply (M : Matrix A A ℂ) (x : A × J → ℂ) (p : A × J) :
    (blockDiagonal (fun _ : J ↦ M) *ᵥ x) p = (M *ᵥ fun a ↦ x (a,p.2)) p.1 := by
  classical
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply,
    ite_mul, Finset.sum_ite_eq]

theorem placeHom_mulVec (M : Matrix A A ℂ) (e : A × J ↪ P) (x : P → ℂ) :
    placeHom e M *ᵥ x = Function.extend e (fun p ↦ (M *ᵥ fun t ↦ x (e (t,p.2))) p.1) x := by
  classical
  change (axisPadding (b := Spare e) (blockDiagonal fun _ : J ↦ M)).submatrix
      (fill e).symm (fill e).symm *ᵥ x = _
  rw [submatrix_mulVec_equiv, axisPadding, fromBlocks_mulVec]
  funext p
  obtain ⟨p | u, rfl⟩ := (fill e).surjective p
  · simp only [Function.comp_apply, Equiv.symm_apply_apply]
    simp [Function.comp_def, fill_inl, copies_apply, e.injective.extend_apply]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply]
    simp [Function.comp_def, fill_inr, Function.extend_apply' _ _ _ u.property]

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedFiberWord
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A bounded primitive word for an axis fiber pass in a full padded block.
The placement acts only in primary coordinates of the physical axis, even
when the short restored circuit temporarily needs more coordinates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedBorrowing SynchronizedPadding

noncomputable section

variable {a b c r : ℕ}

noncomputable abbrev Cell (a b c : ℕ) := Fin b × (Fin a ⊕ Fin c)
noncomputable abbrev Local (a r : ℕ) := Fin a ⊕ Fin (2*r-a)

noncomputable def primary (a b c : ℕ) : Fin b × Fin a ↪ Cell a b c :=
  (Function.Embedding.refl _).prodMap (Function.Embedding.inl)

/-- Source and spectator coordinates embedded in the primary cells of a padded axis. -/
noncomputable def batchCells (hr : 2*r ≤ 8*a) (j : Fin 15) :
    Local a r × Fin (size b j) ↪ Cell a b c :=
  (Equiv.prodComm ..).toEmbedding.trans ((batchPlacement b j hr).trans (primary a b c))

/-- The batched copies of one local matrix on a full padded physical block. -/
noncomputable def batchMatrix (hr : 2*r ≤ 8*a) (j : Fin 15) (M : Matrix (Local a r) (Local a r) ℂ) :
    Matrix (Cell a b c) (Cell a b c) ℂ :=
  placeHom (batchCells hr j) M

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAxisProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Successive transforms of the individual axes of one small block. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix Finset SynchronizedPadding ResidueFourier

noncomputable section

variable {m : ℕ} {A : Fin m → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

variable (a c : Fin m → ℕ) [∀ i, NeZero (a i)]

noncomputable abbrev BlockAxis (j : Fin m) := ZMod (a j) ⊕ Fin (c j)
noncomputable abbrev Spectators (j : Fin m) := ∀ s : {i // i ≠ j}, BlockAxis a c s.val

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAxisLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relocating each physical batch to explicit spectator-fiber numbers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open Matrix Finset SynchronizedPadding ResidueFourier

noncomputable section

variable {m : ℕ} (a c : Fin m → ℕ) [∀ i, NeZero (a i)]

/-- The physical address of a chosen axis and the number assigned to its spectator tuple. -/
noncomputable def axisLayout (spectator : ∀ j, Spectators a c j ≃ Fin (Fintype.card (Spectators a c j)))
    (j : Fin m) :
    (∀ i, BlockAxis a c i) ≃ Fin (Fintype.card (Spectators a c j)) × (Fin (a j) ⊕ Fin (c j)) :=
  (Equiv.piSplitAt j _).trans ((Equiv.prodComm ..).trans
    ((spectator j).prodCongr ((ZMod.finEquiv (a j)).symm.sumCongr (Equiv.refl _))))

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPlacementAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric addressing of the fifteen borrowing batches

The flat local address ranges through both Fourier halves. Primary positions
occupy the active interval; the remaining local positions enumerate physical
cells in row-major order, skipping that interval.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedBorrowing

/-- Raw physical rank of one occupied local cell. -/
noncomputable def physicalRank (start v a r i flat : ℕ) : ℕ :=
  if flat < a then (start + i) * a + flat else
    let z := i * (2*r-a) + (flat-a)
    if z < start*a then z else z+v*a

/-- Invert the placement, returning the local fiber and both-halves address.
Unused physical cells have no local address. -/
noncomputable def lookupRank (start v a r phys : ℕ) : Option (ℕ × ℕ) :=
  if start*a ≤ phys ∧ phys < (start+v)*a then some (phys/a-start,phys%a) else
    let z := if phys < start*a then phys else phys-v*a
    let c := 2*r-a
    if z < v*c then some (z/c,a+z%c) else none

theorem placement_rank {start v b a r : ℕ} (h : start+v ≤ b) (hv : v ≤ b/8)
    (hr : 2*r ≤ 8*a) (i : Fin v) (t : Fin a ⊕ Fin (2*r-a)) :
    (finProdFinEquiv (placement h hv hr (i,t))).val =
      physicalRank start v a r i.val (finSumFinEquiv t).val := by
  cases t with
  | inl t =>
    change t.val + a * (start+i.val) = physicalRank start v a r i.val t.val
    simp [physicalRank, t.isLt, Nat.add_comm, Nat.mul_comm]
  | inr t =>
    have ha : 0 < a := by have := t.isLt; omega
    let z := t.val + (2*r-a)*i.val
    change z%a + a*(if z/a < start then z/a else z/a+v) = physicalRank start v a r i.val (a+t.val)
    have hz : i.val*(2*r-a)+((a+t.val)-a) = z := by simp [z, Nat.add_comm, Nat.mul_comm]
    have ht : ¬ a+t.val < a := by omega
    simp only [physicalRank, ite_eq_right ht, hz]
    have hcmp : z/a < start ↔ z < start*a := Nat.div_lt_iff_lt_mul ha
    have hrem := Nat.div_add_mod z a
    by_cases H : z < start*a <;> simp [H, hcmp, Nat.mul_add, Nat.mul_comm v a] <;> omega

theorem batchPlacement_rank {a r : ℕ} (b : ℕ) (j : Fin 15) (hr : 2*r ≤ 8*a)
    (har : a ≤ r) (i : Fin (size b j)) (x : Fin r ⊕ Fin r) :
    (finProdFinEquiv (batchPlacement b j hr (i, ShortFourier.auxiliaryLayout har x))).val =
      physicalRank (first b j) (size b j) a r i.val (finSumFinEquiv x).val := by
  exact (placement_rank (batchFits b j) (show size b j ≤ b/8 from min_le_left _ _) hr i
    (ShortFourier.auxiliaryLayout har x)).trans (by simp [ShortFourier.auxiliaryLayout])

theorem grouped_div {i t n : ℕ} (ht : t < n) : (i*n+t)/n = i := by
  rw [Nat.mul_comm i n, Nat.mul_add_div (Nat.zero_lt_of_lt ht), Nat.div_eq_of_lt ht, Nat.add_zero]

theorem grouped_mod {i t n : ℕ} (ht : t < n) : (i*n+t)%n = t := by
  simp [Nat.add_comm (i*n), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

theorem grouped_lt {i t v n : ℕ} (hi : i < v) (ht : t < n) : i*n+t < v*n := by
  calc
    i*n+t < (i+1)*n := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ v*n := Nat.mul_le_mul_right n hi

theorem lookup_physicalRank {start v a r i flat : ℕ} (_ha : 0 < a) (har : a ≤ r)
    (hi : i < v) (hf : flat < 2*r) :
    lookupRank start v a r (physicalRank start v a r i flat) = some (i,flat) := by
  by_cases h : flat < a
  · have h₀ : start*a ≤ (start+i)*a+flat := by rw [Nat.add_mul]; omega
    have h₁ := grouped_lt (show start+i < start+v by omega) h
    simp [physicalRank, h, lookupRank, h₀, h₁, grouped_div h, grouped_mod h]
  · let c := 2*r-a
    let z := i*c+(flat-a)
    have h₀ : flat-a < c := by dsimp [c]; omega
    have h₁ : z < v*c := grouped_lt hi h₀
    have hd : z/c = i := grouped_div h₀
    have hm : z%c = flat-a := grouped_mod h₀
    have hflat : a+(flat-a) = flat := by omega
    rw [physicalRank, ite_eq_right h]
    change lookupRank start v a r (if z < start*a then z else z+v*a) = _
    by_cases he : z < start*a
    · simp [he, lookupRank, Nat.not_le.mpr he, ← show c = 2*r-a from rfl, h₁, hd, hm, hflat]
    · have H : (start+v)*a ≤ z+v*a := by rw [Nat.add_mul]; omega
      have H' : ¬ z+v*a < start*a := by omega
      simp [he, lookupRank, Nat.not_lt.mpr H, H', ← show c = 2*r-a from rfl, h₁, hd, hm, hflat]

/-- Every successful physical query is in bounds and reproduces this address. -/
theorem physical_lookupRank {start v a r i flat phys : ℕ} (ha : 0 < a) (har : a ≤ r)
    (h : lookupRank start v a r phys = some (i,flat)) :
    i < v ∧ flat < 2*r ∧ physicalRank start v a r i flat = phys := by
  by_cases hactive : start*a ≤ phys ∧ phys < (start+v)*a
  · simp only [lookupRank, hactive] at h
    obtain ⟨rfl, rfl⟩ := h
    have h₀ : start ≤ phys/a := (Nat.le_div_iff_mul_le ha).mpr hactive.1
    have h₁ : phys/a < start+v := (Nat.div_lt_iff_lt_mul ha).mpr hactive.2
    have hm := Nat.mod_lt phys ha
    have he : start + (phys/a-start) = phys/a := by omega
    refine ⟨by omega, by omega, ?_⟩
    simpa [physicalRank, hm, he, Nat.mul_comm] using Nat.div_add_mod phys a
  · let z := if phys < start*a then phys else phys-v*a
    let c := 2*r-a
    have hc : 0 < c := by dsimp [c]; omega
    change (if _ then _ else _) = _ at h
    rw [ite_eq_right hactive] at h
    change (if z<v*c then some (z/c,a+z%c) else none) = some (i,flat) at h
    split at h
    next hbound =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have hi : z/c < v := (Nat.div_lt_iff_lt_mul hc).mpr hbound
      have hm := Nat.mod_lt z hc
      have hflat : a+z%c < 2*r := by dsimp [c] at *; omega
      refine ⟨hi,hflat,?_⟩
      have hnot : ¬ a+z%c < a := by omega
      simp only [physicalRank, ite_eq_right hnot, Nat.add_sub_cancel_left]
      change (if z/c*c+z%c < start*a then z/c*c+z%c else z/c*c+z%c+v*a) = phys
      rw [Nat.div_add_mod']
      by_cases he : phys < start*a
      · simp [z,he]
      · have hafter : (start+v)*a ≤ phys := by omega
        rw [Nat.add_mul] at hafter
        have hcmp : ¬ phys-v*a < start*a := by omega
        simp [z, he, hcmp]
        omega
    next => simp at h

theorem lookupRank_iff {start v a r i flat phys : ℕ} (ha : 0 < a) (har : a ≤ r) :
    lookupRank start v a r phys = some (i,flat) ↔
      i < v ∧ flat < 2*r ∧ physicalRank start v a r i flat = phys := by
  refine ⟨physical_lookupRank ha har, ?_⟩
  rintro ⟨hi,hf,rfl⟩
  exact lookup_physicalRank ha har hi hf

end SynchronizedBorrowing

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPlacedTables
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tables on physical cells of a borrowing batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedBorrowing
noncomputable section
variable {a b c r : ℕ}

/-- Include the allocated coordinates in the full padded physical block. -/
noncomputable def fullBatchCells (hr : 2*r ≤ 8*a) (j : Fin 15) :
    (Fin a ⊕ Fin (2*r-a)) × Fin (size b j) ↪ Fin b × (Fin a ⊕ Fin c) :=
  (Equiv.prodComm ..).toEmbedding.trans ((batchPlacement b j hr).trans
    ((Function.Embedding.refl _).prodMap Function.Embedding.inl))

/-- Rank within the physical axis includes padding at the end of each row. -/
noncomputable def cellLookup (r : ℕ) (j : Fin 15) (p : Fin b × (Fin a ⊕ Fin c)) : Option (ℕ × ℕ) :=
  let col := (finSumFinEquiv p.2).val
  if col < a then lookupRank (first b j) (size b j) a r (p.1.val*a+col) else none

theorem cellLookup_placed (ha : 0 < a) (har : a ≤ r) (hr : 2*r ≤ 8*a) (j : Fin 15)
    (q : (Fin a ⊕ Fin (2*r-a)) × Fin (size b j)) :
    cellLookup r j (fullBatchCells (c := c) hr j q) = some (q.2.val,(finSumFinEquiv q.1).val) := by
  let t := batchPlacement b j hr (q.2,q.1)
  change (if (finSumFinEquiv (.inl t.2 : Fin a ⊕ Fin c)).val < a then
    lookupRank (first b j) (size b j) a r (t.1.val*a+(finSumFinEquiv (.inl t.2 : Fin a ⊕ Fin c)).val)
      else none) = _
  change (if t.2.val < a then lookupRank (first b j) (size b j) a r (t.1.val*a+t.2.val) else none) = _
  simp only [t.2.isLt, ite_true, if_true]
  have hval : t.1.val*a+t.2.val = (finProdFinEquiv t).val := by change _ = t.2.val+a*t.1.val; ring
  have hflat := (finSumFinEquiv q.1).isLt
  rw [hval]
  exact (congrArg (lookupRank (first b j) (size b j) a r) (placement_rank (batchFits b j)
    (show size b j ≤ b/8 from min_le_left _ _) hr q.2 q.1)).trans
      (lookup_physicalRank ha har q.2.isLt (by omega))

theorem cellLookup_eq_none_iff (ha : 0 < a) (har : a ≤ r) (hr : 2*r ≤ 8*a) (j : Fin 15)
    (p : Fin b × (Fin a ⊕ Fin c)) :
    cellLookup r j p = none ↔ p ∉ Set.range (fullBatchCells hr j) := by
  constructor
  · rintro hn ⟨q,rfl⟩
    rw [cellLookup_placed ha har] at hn
    contradiction
  · intro hn
    by_contra h
    obtain ⟨⟨i,u⟩,hu⟩ := Option.ne_none_iff_exists'.mp h
    rcases p with ⟨row,col|pad⟩
    · have hq : lookupRank (first b j) (size b j) a r (row.val*a+col.val) = some (i,u) := by
        simpa [cellLookup, col.isLt] using hu
      obtain ⟨hi,hf,hval⟩ := (lookupRank_iff ha har).mp hq
      let t : Fin a ⊕ Fin (2*r-a) := finSumFinEquiv.symm ⟨u,by omega⟩
      let q : (Fin a ⊕ Fin (2*r-a)) × Fin (size b j) := (t,⟨i,hi⟩)
      apply hn
      refine ⟨q,?_⟩
      have hit : batchPlacement b j hr (q.2,q.1) = (row,col) := by
        apply finProdFinEquiv.injective
        apply Fin.ext
        calc
          _ = physicalRank (first b j) (size b j) a r q.2.val (finSumFinEquiv q.1).val :=
            placement_rank (batchFits b j) (show size b j ≤ b/8 from min_le_left _ _) hr q.2 q.1
          _ = physicalRank (first b j) (size b j) a r i u := by simp [q,t]
          _ = _ := hval.trans (by change row.val*a+col.val = col.val+a*row.val; ring)
      exact congrArg (fun q : Fin b × Fin a => (q.1,Sum.inl q.2)) hit
    · simp [cellLookup] at hu

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridSplitRank
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Removing an axis field from a packed block address

Number spectator fibers by deleting the selected field of the padded mixed-radix
address. The column is the field itself. Both projections are divisions and
reductions on the original block rank.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FieldSplit
open Finset

/-- Number of assignments of the coordinates above the selected field. -/
noncomputable def upper {n : ℕ} (r : Fin n → ℕ) (j : Fin n) := ∏ i ∈ Ioi j, r i

theorem fullRadix {n : ℕ} (r : Fin n → ℕ) (j : Fin n) :
    (∏ i, r i) = upper r j * r j * CRT.«prefix» r j := by
  have split : univ = insert j (Ioi j ∪ Iio j) := by
    ext t
    simp only [mem_univ, mem_insert, mem_union, mem_Ioi, mem_Iio, true_iff]
    exact (lt_trichotomy t j).elim (fun h => Or.inr (Or.inr h))
      (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have disj : Disjoint (Ioi j) (Iio j) :=
    disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge (mem_Ioi.mp h₁).le) (mem_Iio.mp h₂)
  rw [split, prod_insert (by simp), prod_union disj]
  unfold upper CRT.«prefix»
  ac_rfl

theorem prefix_fin {n : ℕ} (r : Fin n → ℕ) (j : Fin n) :
    CRT.«prefix» r j = ∏ t : Fin j.val, r (Fin.castLE j.isLt.le t) := by
  unfold CRT.«prefix»
  exact prod_bij' (fun t ht => (⟨t.val, show t < j from mem_Iio.mp ht⟩ : Fin j.val))
    (fun t _ => Fin.castLE j.isLt.le t)
    (fun _ _ => mem_univ _) (fun t _ => mem_Iio.mpr t.isLt)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Remove a middle field from a number with lower, middle and upper radices
`p,m,h`. The first component retains the original order of all other bits. -/
noncomputable def split (p m h : ℕ) : Fin (h*m*p) ≃ Fin (h*p) × Fin m :=
  finProdFinEquiv.symm.trans <|
    (finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin p))).trans <|
    (Equiv.prodAssoc (Fin h) (Fin m) (Fin p)).trans <|
    ((Equiv.refl (Fin h)).prodCongr (Equiv.prodComm _ _)).trans <|
    (Equiv.prodAssoc (Fin h) (Fin p) (Fin m)).symm.trans
      (finProdFinEquiv.prodCongr (Equiv.refl _))

/-- Executable projections of a block rank. -/
noncomputable def row (p m q : ℕ) := q%p + p*(q/(p*m))
noncomputable def col (p m q : ℕ) := q/p%m

theorem split_snd {p m h : ℕ} (q : Fin (h*m*p)) :
    ((split p m h q).2).val = col p m q.val := rfl

theorem split_fst {p m h : ℕ} (q : Fin (h*m*p)) :
    ((split p m h q).1).val = row p m q.val := by
  change q.val%p+p*(q.val/p/m) = _
  rw [Nat.div_div_eq_div_mul]
  rfl

theorem split_inv {p m h : ℕ} (s : Fin (h*p)) (t : Fin m) :
    ((split p m h).symm (s,t)).val = s.val%p + p*(t.val + m*(s.val/p)) := rfl

/-- Splice a padded column back into the original block field. -/
noncomputable def join (p m fiber slot : ℕ) : ℕ := fiber%p + p*(slot + m*(fiber/p))

theorem join_projections {p m h : ℕ} (q : Fin (h*m*p)) :
    join p m (row p m q.val) (col p m q.val) = q.val := by
  rw [← split_fst q, ← split_snd q]
  exact (split_inv (split p m h q).1 (split p m h q).2).symm.trans
    (congrArg Fin.val ((split p m h).symm_apply_apply q))

theorem column_eq {n : ℕ} (r : Fin n → ℕ) (j : Fin n) (x : ∀ i, Fin (r i)) :
    col (CRT.«prefix» r j) (r j) (finPiFinEquiv x).val = (x j).val := by
  rw [prefix_fin]
  exact congrArg Fin.val (congrFun (finPiFinEquiv.symm_apply_apply x) j)

theorem rank_change {n : ℕ} (r : Fin n → ℕ) (j : Fin n)
    (x y : ∀ i, Fin (r i)) (same : ∀ i, i ≠ j → x i = y i) :
    (finPiFinEquiv x).val + CRT.«prefix» r j * (y j).val =
      (finPiFinEquiv y).val + CRT.«prefix» r j * (x j).val := by
  rw [← CRT.rank_eq_finPiFinEquiv r x, ← CRT.rank_eq_finPiFinEquiv r y, CRT.rank, CRT.rank]
  rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add (f := fun i => CRT.«prefix» r i * (y i).val) _ (mem_univ j)]
  have e : (∑ i ∈ univ.erase j, CRT.«prefix» r i * (x i).val) =
      ∑ i ∈ univ.erase j, CRT.«prefix» r i * (y i).val :=
    sum_congr rfl fun i hi => by rw [same i (ne_of_mem_erase hi)]
  rw [e]
  ac_rfl

noncomputable def packing {n : ℕ} (r : Fin n → ℕ) (j : Fin n) :
    (∀ i, Fin (r i)) ≃ Fin (upper r j * CRT.«prefix» r j) × Fin (r j) :=
  finPiFinEquiv.trans ((finCongr (fullRadix r j)).trans (split ..))

theorem packing_snd {n : ℕ} (r : Fin n → ℕ) (j : Fin n) (x : ∀ i, Fin (r i)) :
    (packing r j x).2 = x j := Fin.ext (column_eq r j x)

theorem packing_indep {n : ℕ} (r : Fin n → ℕ) (j : Fin n)
    (x y : ∀ i, Fin (r i)) (same : ∀ i, i ≠ j → x i = y i) :
    (packing r j x).1 = (packing r j y).1 := by
  let z := packing r j x
  let w := packing r j y
  have inv (a : ∀ i, Fin (r i)) :
      (finPiFinEquiv a).val =
        (packing r j a).1.val % CRT.«prefix» r j + CRT.«prefix» r j *
        ((a j).val + r j * ((packing r j a).1.val / CRT.«prefix» r j)) := by
    have h := split_inv (packing r j a).1 (packing r j a).2
    rw [Prod.mk.eta] at h
    change ((split _ _ _).symm (split _ _ _ _)).val = _ at h
    rw [Equiv.symm_apply_apply, packing_snd] at h
    exact h
  have eq := rank_change r j x y same
  rw [inv x, inv y] at eq
  let p := CRT.«prefix» r j
  let m := r j
  change z.1.val%p + p*((x j).val + m*(z.1.val/p)) + p*(y j).val =
    w.1.val%p + p*((y j).val + m*(w.1.val/p)) + p*(x j).val at eq
  have eql : z.1.val%p + (p*m)*(z.1.val/p) = w.1.val%p + (p*m)*(w.1.val/p) := by
    nlinarith only [eq]
  have pp : 0 < p := prod_pos fun i _ => (x i).pos
  have pm : 0 < m := (x j).pos
  have zu := Nat.mod_lt z.1.val pp
  have wu := Nat.mod_lt w.1.val pp
  have pmge : p ≤ p*m := Nat.le_mul_of_pos_right _ pm
  have low := congrArg (· % (p*m)) eql
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (zu.trans_le pmge),
    Nat.mod_eq_of_lt (wu.trans_le pmge)] at low
  have high : z.1.val / p = w.1.val / p := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pp pm) (by omega)
  apply Fin.ext
  change z.1.val = w.1.val
  rw [← Nat.mod_add_div z.1.val p, low, high, Nat.mod_add_div]

noncomputable abbrev Remaining {n : ℕ} (r : Fin n → ℕ) (j : Fin n) := (s : {i // i ≠ j}) → Fin (r s.val)

noncomputable def layoutDigits {n : ℕ} (r : Fin n → ℕ) (j : Fin n) :
    Fin (r j) × Remaining r j ≃ Fin (upper r j * CRT.«prefix» r j) × Fin (r j) :=
  (Equiv.piSplitAt j _).symm.trans (packing r j)

theorem layoutDigits_snd {n : ℕ} (r : Fin n → ℕ) (j : Fin n) (u : Fin (r j) × Remaining r j) :
    (layoutDigits r j u).2 = u.1 := by
  let e := Equiv.piSplitAt j (fun i => Fin (r i))
  change (packing r j (e.symm u)).2 = u.1
  exact (packing_snd r j (e.symm u)).trans (congrArg Prod.fst (e.apply_symm_apply u))

/-- Rank the remaining digits by fixing the removed field to `z`. Removing
the field recovers the same rank regardless of its value. -/
noncomputable def spectatorRank {n : ℕ} (r : Fin n → ℕ) (j : Fin n) (z : Fin (r j)) :
    Remaining r j ≃ Fin (upper r j * CRT.«prefix» r j) where
  toFun s := (layoutDigits r j (z,s)).1
  invFun t := ((layoutDigits r j).symm (t,z)).2
  left_inv s := by
    have pair : ((layoutDigits r j (z,s)).1,z) = layoutDigits r j (z,s) :=
      Prod.ext rfl (layoutDigits_snd r j (z,s)).symm
    change ((layoutDigits r j).symm ((layoutDigits r j (z,s)).1,z)).2 = s
    rw [pair, Equiv.symm_apply_apply]
  right_inv t := by
    let u := (layoutDigits r j).symm (t,z)
    have eval : layoutDigits r j u = (t,z) := Equiv.apply_symm_apply ..
    have fix : z = u.1 := (congrArg Prod.snd eval).symm.trans (layoutDigits_snd r j u)
    change (layoutDigits r j (z,u.2)).1 = t
    rw [fix]
    exact congrArg Prod.fst eval

theorem spectatorRank_val {n : ℕ} (r : Fin n → ℕ) (j : Fin n) (z : Fin (r j))
    (x : ∀ i, Fin (r i)) :
    (spectatorRank r j z (fun t => x t.val)).val =
      row (CRT.«prefix» r j) (r j) (finPiFinEquiv x).val := by
  let y := (Equiv.piSplitAt j (fun i => Fin (r i))).symm (z, fun t => x t.val)
  change (packing r j y).1.val = _
  rw [packing_indep r j y x (fun i hi => by simp [y, Equiv.piSplitAt_symm_apply, hi])]
  exact split_fst _

/-- An explicit spectator ordering for the synchronized block. CNumbering the
local fields by their supplied ranks fixes this equivalence completely. -/
noncomputable def orderedSpectators {n : ℕ} {A : Fin n → Type} [∀ i, Fintype (A i)]
    (r : Fin n → ℕ) (e : ∀ i, A i ≃ Fin (r i)) (j : Fin n) (z : Fin (r j)) :
    ((s : {i // i ≠ j}) → A s.val) ≃ Fin (Fintype.card ((s : {i // i ≠ j}) → A s.val)) :=
  let equiv := (Equiv.piCongrRight (fun s : {i // i ≠ j} => e s.val)).trans (spectatorRank r j z)
  equiv.trans (finCongr (by simpa using (Fintype.card_congr equiv).symm))

theorem orderedSpectators_val {n : ℕ} {A : Fin n → Type} [∀ i, Fintype (A i)]
    (r : Fin n → ℕ) (e : ∀ i, A i ≃ Fin (r i)) (j : Fin n) (z : Fin (r j)) (x : ∀ i,A i) :
    (orderedSpectators r e j z (fun s => x s.val)).val =
      row (CRT.«prefix» r j) (r j) (finPiFinEquiv (fun i => e i (x i))).val :=
  spectatorRank_val r j z (fun i => e i (x i))

end FieldSplit

namespace FieldSplit
open IntegerMultiplication Code Strip Staff

theorem prefix_take {n : ℕ} (r : Fin n → ℕ) (j : Fin n) :
    CRT.«prefix» r j = ((List.ofFn r).take j.val).prod := (CRT.take_ofFn_prod_prefix r j).symm

end FieldSplit

namespace BoxFin
open SynchronizedBlocks ShortFourier BatchWord

variable {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)]

/-- The local powers of two, ordered from least to most significant. -/
noncomputable def blockFieldRadix (box : List (ℕ × ℕ)) (b : Fin (box.length/4)) (i : Fin (count b)) : ℕ :=
  2^(box.get (axis b i)).1

/-- Explicit spectator-fiber numbering for the `BatchWord.axisLayout` of
any selected coordinate in a synchronized block. -/
noncomputable def blockSpectators (b : Fin (box.length/4)) (t : Fin (count b)) :
    Spectators (fun i => modulus box (axis b i)) (fun i => padding box (axis b i)) t ≃
      Fin (Fintype.card (Spectators (fun i => modulus box (axis b i)) (fun i => padding box (axis b i)) t)) :=
  FieldSplit.orderedSpectators (blockFieldRadix box b) (fun i => field hb (axis b i)) t
    ⟨0,Nat.two_pow_pos _⟩

/-- Deleting the selected bit field is exactly the row read by the borrowed
batch lookup. Retaining that field gives its padded column. -/
theorem blockAxisLayout_fields (b : Fin (box.length/4)) (t : Fin (count b))
    (x : BlockAddress (BoxAxis box) b) :
    let d := blockFieldRadix box b
    let q := (blockAddressRank hb b x).val
    let addr := axisLayout (fun i => modulus box (axis b i)) (fun i => padding box (axis b i))
      (blockSpectators hb b) t x
    addr.1.val = FieldSplit.row (CRT.«prefix» d t) (d t) q ∧
      (finSumFinEquiv addr.2).val = FieldSplit.col (CRT.«prefix» d t) (d t) q := by
  let d := blockFieldRadix box b
  let e (i : Fin (count b)) := field hb (axis b i)
  exact ⟨FieldSplit.orderedSpectators_val d e t ⟨0,Nat.two_pow_pos _⟩ x,
    (FieldSplit.column_eq d t (fun i => e i (x i))).symm⟩

/-- Inserting a row and column in the selected physical field recovers the
original tape position. This is the inverse map for relabeling a block by an
explicit permutation of its spectator and axis addresses. -/
theorem blockAxisLayout_inverse (b : Fin (box.length/4)) (t : Fin (count b))
    (u : Fin (Fintype.card (Spectators (fun i => modulus box (axis b i))
      (fun i => padding box (axis b i)) t)) × (Fin (modulus box (axis b t)) ⊕ Fin (padding box (axis b t)))) :
    let d := blockFieldRadix box b
    let e := axisLayout (fun i => modulus box (axis b i)) (fun i => padding box (axis b i))
      (blockSpectators hb b) t
    (blockAddressRank hb b (e.symm u)).val =
      FieldSplit.join (CRT.«prefix» d t) (d t) u.1.val (finSumFinEquiv u.2).val := by
  let d := blockFieldRadix box b
  let e := axisLayout (fun i => modulus box (axis b i)) (fun i => padding box (axis b i))
    (blockSpectators hb b) t
  let q := blockAddressRank hb b (e.symm u)
  have h := blockAxisLayout_fields hb b t (e.symm u)
  change (e (e.symm u)).1.val = FieldSplit.row _ _ q.val ∧
    (finSumFinEquiv (e (e.symm u)).2).val = FieldSplit.col _ _ q.val at h
  rw [Equiv.apply_symm_apply] at h
  change q.val = FieldSplit.join (CRT.«prefix» d t) (d t) u.1.val (finSumFinEquiv u.2).val
  rw [h.1,h.2]
  exact (FieldSplit.join_projections ((finCongr (FieldSplit.fullRadix d t)) q)).symm

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBlockCardinality
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical size of a block measured in borrowing-batch coordinates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open SynchronizedBlocks ShortFourier
variable {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box)
  [∀ i, NeZero (modulus box i)]

include hb

/-- Each block rank represents exactly one padded multidimensional address. -/
theorem card_blockAddress (j : Fin (box.length/4)) :
    Fintype.card (BlockAddress (BoxAxis box) j) = blockRadix box j := by
  simpa using Fintype.card_congr (blockAddressRank hb j)

/-- The row-major rectangular work tape used when one axis is active
contains the entire physical block, including unused cells. -/
theorem spectator_mul_axis (j : Fin (box.length/4)) (i : Fin (count j)) :
    Fintype.card (Spectators (fun t => modulus box (axis j t)) (fun t => padding box (axis j t)) i) *
      (modulus box (axis j i) + padding box (axis j i)) = blockRadix box j := by
  let a := fun t => modulus box (axis j t)
  let c := fun t => padding box (axis j t)
  let x := Equiv.piSplitAt i (BlockAxis a c)
  have he : Fintype.card (BlockAddress (BoxAxis box) j) =
      (a i+c i)*Fintype.card (Spectators a c i) := by
    simpa [BlockAxis, Spectators, a, c] using Fintype.card_congr x
  exact (Nat.mul_comm ..).trans (he.symm.trans (card_blockAddress hb j))

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedNumberedBits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed Walsh bit and the rank of its spectators

Removing the high bit of the first field in a local block leaves the low bits of
that field followed by all other fields, in their original order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open ShortFourier SynchronizedBlocks
variable {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box)
  [∀ i, NeZero (modulus box i)]

/-- Number of lower positions of the first block field. -/
noncomputable def lowRadix (j : Fin (box.length/4)) : ℕ := 2^((box.get (axis j (firstAxis j))).1-1)

include hb in
omit [∀ i, NeZero (modulus box i)] in
theorem firstRadix_eq (j : Fin (box.length/4)) :
    blockFieldRadix box j (firstAxis j) = lowRadix (box := box) j * 2 := by
  unfold blockFieldRadix lowRadix
  have hw := (hb.axisBounds _ (List.get_mem box (axis j (firstAxis j)))).1
  rw [← Nat.pow_succ]
  congr 1
  omega

/-- The rank of all remaining bits of the block after discarding its fixed Walsh bit. -/
noncomputable def numberedSpectator (j : Fin (box.length/4)) :
    Spectator (BoxAxis box) (fun i => (box.get i).1) j ≃
        Fin (Fintype.card (BlockAddress (BoxAxis box) j)/2) :=
  (Equiv.prodComm ..).trans (((blockSpectators hb j (firstAxis j)).prodCongr (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (by
      have h := Fintype.card_congr (boxBits hb j)
      simp only [Fintype.card_prod,Fintype.card_fin] at h
      change _ * _ = Fintype.card (BlockAddress (BoxAxis box) j)/2
      rw [h,Nat.mul_div_cancel_left _ (by decide)]
      exact Nat.mul_comm ..))))

/-- The earlier fixed-bit layout, including its executable spectator numbering. -/
noncomputable def numberedBits (j : Fin (box.length/4)) :
    BlockAddress (BoxAxis box) j ≃ Fin 2 × Fin (Fintype.card (BlockAddress (BoxAxis box) j)/2) :=
  (boxBits hb j).trans ((Equiv.refl (Fin 2)).prodCongr (numberedSpectator hb j))

theorem numberedBits_fields (j : Fin (box.length/4)) (x : BlockAddress (BoxAxis box) j) :
    let p := lowRadix (box := box) j
    let q := (blockAddressRank hb j x).val
    (numberedBits hb j x).1.val = FieldSplit.col p 2 q ∧
    (numberedBits hb j x).2.val = FieldSplit.row p 2 q := by
  let f := firstAxis j
  let radix := blockFieldRadix box j
  let p := lowRadix (box := box) j
  let q := (blockAddressRank hb j x).val
  let dig := (field hb (axis j f) (x f)).val
  let spectators := ((boxBits hb j x).2.2)
  let row := (blockSpectators hb j f spectators).val
  have h := blockAxisLayout_fields hb j f x
  have hfirst : CRT.«prefix» radix f = 1 := by
    unfold CRT.«prefix»
    have he : Finset.Iio f = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have := Finset.mem_Iio.mp hi
      exact (Nat.not_lt_zero i.val) this
    rw [he,Finset.prod_empty]
  have hr : radix f = p*2 := firstRadix_eq hb j
  change row = FieldSplit.row (CRT.«prefix» radix f) (radix f) q ∧
    dig = FieldSplit.col (CRT.«prefix» radix f) (radix f) q at h
  rw [hfirst,hr] at h
  simp only [FieldSplit.row,FieldSplit.col,Nat.mod_one,Nat.one_mul,Nat.zero_add,Nat.div_one] at h
  change dig/p = q/p%2 ∧ dig%p+p*row = q%p+p*(q/(p*2))
  rw [h.1,h.2,Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self]
  exact ⟨rfl,rfl⟩

/-- Insertion of the designated bit from its numeric spectator rank. -/
theorem numberedBits_invert (j : Fin (box.length/4))
    (b : Fin 2) (s : Fin (Fintype.card (BlockAddress (BoxAxis box) j)/2)) :
    let p := lowRadix (box := box) j
    (blockAddressRank hb j ((numberedBits hb j).symm (b,s))).val =
      s.val%p + p*(b.val+2*(s.val/p)) := by
  let p := lowRadix (box := box) j
  let q := (blockAddressRank hb j ((numberedBits hb j).symm (b,s))).val
  have h := numberedBits_fields hb j ((numberedBits hb j).symm (b,s))
  simp only [Equiv.apply_symm_apply,FieldSplit.col,FieldSplit.row] at h
  change b.val = q/p%2 ∧ s.val = q%p+p*(q/(p*2)) at h
  have hp : 0 < p := Nat.two_pow_pos _
  have hl := Nat.mod_lt q hp
  have hdiv : s.val/p = q/(p*2) := by
    rw [h.2,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hl,Nat.zero_add]
  have hmod : s.val%p = q%p := by rw [h.2]; simp
  change q = _
  rw [hdiv,hmod,h.1,← Nat.div_div_eq_div_mul]
  rw [Nat.mod_add_div, Nat.mod_add_div]

variable (j : Fin (box.length/4))

/-- Exact binary width of one original contiguous block of addresses. -/
noncomputable def physicalWidth : ℕ := ∑ i : Fin (count j), (box.get (axis j i)).1

noncomputable def blockBitRank : BlockAddress (BoxAxis box) j ≃ Fin (2^physicalWidth (box := box) j) :=
  (blockAddressRank hb j).trans (finCongr (by rw [blockRadix,Finset.prod_pow_eq_pow_sum];rfl))

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPackedPorts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absolute address-bit location of every physical Beneš port -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open IntegerMultiplication SynchronizedBlocks ShortFourier

variable {box : List (ℕ × ℕ)} {k L : ℕ} (hb : BoxShape.Valid k L box)
  [∀ i, NeZero (modulus box i)] (hd : 4 ≤ box.length)

/-- Number of address bits in all preceding physical blocks. -/
noncomputable def blockOffset (j : Fin (box.length/4)) : ℕ :=
  ∑ i : Fin j.val, physicalWidth (box := box) (Fin.castLE j.isLt.le i)

omit [∀ i, NeZero (modulus box i)] in
theorem radix_is_pow (j : Fin (box.length/4)) :
    blockRadix box j = 2^physicalWidth (box := box) j := by
  rw [blockRadix, Finset.prod_pow_eq_pow_sum]
  rfl

/-- The rank of one block consists exactly of its bit interval in the flat tape address. -/
theorem packedRank_extract (t : Fin (2^k)) (j : Fin (box.length/4)) :
    ((blockAddressRank hb j) ((regroup hd _ ((recordIndex hb).symm t)) j)).val =
      t.val / 2^(blockOffset (box := box) j) % 2^physicalWidth (box := box) j := by
  let x := (recordIndex hb).symm t
  let y := fun j => blockAddressRank hb j (regroup hd _ x j)
  have h := recordIndex_blockRank hb hd x
  change (recordIndex hb x).val = CRT.rank (blockRadix box) (fun b => (y b).val) at h
  rw [CRT.rank_eq_finPiFinEquiv] at h
  rw [show recordIndex hb x = t from (recordIndex hb).apply_symm_apply t] at h
  have he := congrArg Fin.val (congrFun (finPiFinEquiv.symm_apply_apply y) j)
  change (finPiFinEquiv y).val / (∏ i : Fin j.val, blockRadix box (Fin.castLE j.isLt.le i)) %
    blockRadix box j = (y j).val at he
  simp only [←h,radix_is_pow,Finset.prod_pow_eq_pow_sum] at he
  exact he.symm

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FourierBatchDirectory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Little-endian physical positions of active MSF block-switch ports -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.FieldDirectory
open IntegerMultiplication Code

/-- Bit position in a little-endian record address. Blocks are listed with
the fastest first, while each local word is addressed in MSF order. -/
noncomputable def position {d : ℕ} (w : Fin d → ℕ) (b : Fin d) (i : Fin (w b)) :=
  (∑ u : Fin b.val, w (Fin.castLE b.isLt.le u)) + (w b - 1 - i.val)

end Benes.FieldDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAffineMask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary arithmetic for affine routing masks

A class specifies the two high carries of a congruence. Its low residue and
the other side's high carry determine a candidate address by ordinary exact
division, both forward and backward. The control program is fixed for all
radices, coefficients, field widths, directions, and carry pairs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAffineMask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
  IntegerMultiplication.Carry

/-- The coefficients of a row are the slope, the coefficient of the control
field, and the constant offset. -/
noncomputable abbrev Row (α : Type) := α × α × α
noncomputable abbrev Geometry (α : Type) := α × Row α × Row α
noncomputable abbrev Class (α : Type) := α × α
noncomputable abbrev Header (α : Type) := Geometry α × Class α

noncomputable def offset (r : Row ℕ) (c : ℕ) := r.2.1*c+r.2.2
noncomputable def stamp (r : Row ℕ) (c x : ℕ) := r.1*x+offset r c

end InterchangeAffineMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterWitness
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Register bounds for concrete command witnesses

The P192 `Task` and the bounded-space variant both assert the existence of a
command. `Checked` records, for the same command, a bound on the registers it
uses; Lean checks the bound at every introduced command, including all the
branches of each inspection.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterWitness
open IntegerMultiplication Code CommonRegisters

@[simp] theorem splitRoot_within {R i} {f : Bool → Cmd} {p : Cmd} :
    Within R (splitRoot i f p) ↔ i < R ∧ Within R (f false) ∧ Within R (f true) ∧ Within R p := by
  simp only [splitRoot, Within]
  constructor
  · rintro ⟨hi,h⟩
    exact ⟨hi,(h (some (.bit false))).2,(h (some (.bit true))).2,(h (some .node)).2⟩
  · rintro ⟨hi,hf,ht,hp⟩
    refine ⟨hi, fun a => ⟨hi, ?_⟩⟩
    rcases a with _|(_|_|_) <;> try trivial
    next b => cases b <;> assumption

@[simp] theorem prepare_within {R i} (x : Tree) :
    Within R (Task.prepare i x) ↔ i < R := by
  induction x with
  | atom => rfl
  | fork x y hx hy => simp [Task.prepare, Within, hx, hy, pack]

end RegisterWitness

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineBudget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Per-record budget of a binary address mask -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace AffineAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
  IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims

/-- A fixed polynomial in the complete serialized mask descriptor. -/
noncomputable def localPrice (d h : ℕ) := 40*(h+8)+(8*(h+8))^d

end AffineAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHaloTypes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Five-axis descriptors for binary-to-radix interchange -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BinaryHalo
open IntegerMultiplication Code

/-- `D` is the binary field range and `E` is the common allocated range. -/
structure Shape where
  P : ℕ
  D : ℕ
  G : ℕ
  E : ℕ
  B : ℕ

structure Good (s : Shape) : Prop where
  hP : 0 < s.P
  hD : 0 < s.D
  hG : 0 < s.G
  hB : 0 < s.B
  hDE : s.D ≤ s.E

noncomputable def Shape.axes (s : Shape) : List (ℕ × ℕ) :=
  [(s.P,0),(s.D,s.E-s.D),(s.G,0),(s.D,s.E-s.D),(s.B,0)]

noncomputable def Shape.mask (s : Shape) := BoxOrder.expand s.axes

noncomputable def Shape.volume (s : Shape) := s.P * s.E * s.G * s.E * s.B

noncomputable def Shape.denseVolume (s : Shape) := s.P * s.D * s.G * s.D * s.B

@[simp] theorem mask_length (s : Shape) (hd : s.D ≤ s.E) : s.mask.length = s.volume := by
  simp [Shape.mask, Shape.axes, Shape.volume, BoxOrder.total, Nat.add_sub_of_le hd, Nat.mul_assoc]

@[simp] theorem mask_count (s : Shape) : s.mask.count true = s.denseVolume := by
  simp [Shape.mask, Shape.axes, Shape.denseVolume, Nat.mul_assoc]

end BinaryHalo

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHaloMask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unary header to the padded five-axis validity mask in linear time -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BinaryHalo
open IntegerMultiplication Code

/-- Singleton, fully occupied axes contribute no flags to the traversal. -/
noncomputable def trim (xs : List (ℕ × ℕ)) := xs.filter (fun p => decide (2 ≤ BoxOrder.total p))

theorem trim_expand (xs : List (ℕ × ℕ)) (h : ∀ p ∈ xs, 0 < p.1) :
    BoxOrder.expand (trim xs) = BoxOrder.expand xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have hp := h p List.mem_cons_self
    have hx := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨a,b⟩ := p
    by_cases hab : 2 ≤ a+b
    · simpa [trim, BoxOrder.total, hab, BoxOrder.expand] using
        congrArg (fun row : List Bool => (List.replicate a row).flatten ++ List.replicate (b*row.length) false) hx
    · have ha : a = 1 := by change 0 < a at hp; omega
      have hb : b = 0 := by omega
      subst a; subst b
      simpa [trim, BoxOrder.expand, BoxOrder.total] using hx

theorem axis_pos {s : Shape} (g : Good s) : ∀ p ∈ s.axes, 0 < p.1 := by
  intro p hp
  simp only [Shape.axes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> first | exact g.hP | exact g.hD | exact g.hG | exact g.hB

end BinaryHalo

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHaloOrdinals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lexicographic addresses for padding the two interchangeable fields -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BinaryHalo

open BoxMaskedRecords

noncomputable abbrev Addr (s : Shape) (w : ℕ) := Fin s.P × Fin w × Fin s.G × Fin w × Fin s.B

noncomputable def rank (s : Shape) (w : ℕ) : Addr s w ≃ Fin (s.P*w*s.G*w*s.B) :=
  let join {p q r : ℕ} {X : Type} (f : X ≃ Fin r) : Fin p × (Fin q × X) ≃ Fin (p*(q*r)) :=
    ((Equiv.refl _).prodCongr (((Equiv.refl _).prodCongr f).trans finProdFinEquiv)).trans finProdFinEquiv
  (join (join (Equiv.refl (Fin s.B)))).trans (finCongr (by ac_rfl))

noncomputable def digits {s : Shape} {w : ℕ} (x : Addr s w) : List ℕ :=
  [x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2]

theorem rank_val (s : Shape) (w : ℕ) (x : Addr s w) : (rank s w x).val =
    BoxRank.position [s.P,w,s.G,w,s.B] (digits x) := by
  simp [rank, digits, BoxRank.position, finProdFinEquiv, Equiv.trans_apply]
  ring

noncomputable def swap {s : Shape} {w : ℕ} (x : Addr s w) : Addr s w :=
  (x.1, x.2.2.2.1, x.2.2.1, x.2.1, x.2.2.2.2)

noncomputable def embed {s : Shape} (h : s.D ≤ s.E) (x : Addr s s.D) : Addr s s.E :=
  (x.1, x.2.1.castLE h, x.2.2.1, x.2.2.2.1.castLE h, x.2.2.2.2)

noncomputable def stream {s : Shape} {w : ℕ} {A : Type} (f : Addr s w → A) := List.ofFn (f ∘ (rank s w).symm)

noncomputable def occupied {s : Shape} (x : Addr s s.E) : Prop := x.2.1.val < s.D ∧ x.2.2.2.1.val < s.D

noncomputable instance instDecidableOccupied {s : Shape} (x : Addr s s.E) : Decidable (occupied x) := inferInstanceAs (Decidable (_ ∧ _))

noncomputable def restrict {s : Shape} (x : Addr s s.E) (hx : occupied x) : Addr s s.D :=
  (x.1, ⟨x.2.1.val,hx.1⟩, x.2.2.1, ⟨x.2.2.2.1.val,hx.2⟩, x.2.2.2.2)

noncomputable def padded {s : Shape} {A : Type} (pad : A) (f : Addr s s.D → A) (x : Addr s s.E) : A :=
  if hx : occupied x then f (restrict x hx) else pad

theorem physical_axes (s : Shape) (h : s.D ≤ s.E) : s.axes.map BoxOrder.total = [s.P,s.E,s.G,s.E,s.B] := by
  simp [Shape.axes, BoxOrder.total, Nat.add_sub_of_le h]

theorem dense_axes (s : Shape) : s.axes.map Prod.fst = [s.P,s.D,s.G,s.D,s.B] := rfl

theorem digits_lt (s : Shape) (h : s.D ≤ s.E) (x : Addr s s.E) :
    List.Forall₂ (fun d p => d < BoxOrder.total p) (digits x) s.axes := by
  simp [digits, Shape.axes, List.forall₂_cons, BoxOrder.total, Nat.add_sub_of_le h]

theorem digits_valid (s : Shape) (x : Addr s s.E) :
    List.Forall₂ (fun d p => d < p.1) (digits x) s.axes ↔ occupied x := by
  simp [digits, Shape.axes, List.forall₂_cons, occupied]

theorem mask_at (s : Shape) (h : s.D ≤ s.E) (x : Addr s s.E) :
    s.mask[(rank s s.E x).val]? = some true ↔ occupied x := by
  have H := (BoxOrder.padded_position (digits_lt s h x)).2
  rw [physical_axes s h, ←rank_val] at H
  exact H.trans (digits_valid s x)

theorem ordinal_at (s : Shape) (h : s.D ≤ s.E) (x : Addr s s.E) (hx : occupied x) :
    (s.mask.take (rank s s.E x).val).count true = (rank s s.D (restrict x hx)).val := by
  have H := (BoxOrder.valid_position ((digits_valid s x).mpr hx)).2.2
  rw [physical_axes s h, ←rank_val, dense_axes] at H
  exact H.trans (rank_val s s.D (restrict x hx)).symm

theorem stream_get {s : Shape} {w : ℕ} {A : Type} (f : Addr s w → A) (x : Addr s w) :
    (stream f)[(rank s w x).val]? = some (f x) := by simp [stream]

open IntegerMultiplication.Strip

end BinaryHalo

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHaloPhysical
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical extension and cropping in compatible mixed-radix tape orders -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BinaryHalo
open IntegerMultiplication Code Strip CommonRegisters BoxMaskedRecords

/-- Extend binary-order data to the larger physical order, filling every hole with the supplied record. -/
noncomputable def extend {I J A : Type} {s : Shape} (d : Addr s s.D ≃ I) (p : Addr s s.E ≃ J)
    (fill : A) (f : I → A) : J → A := padded fill (f ∘ d) ∘ p.symm

/-- Any common property of the filling and occupied records holds throughout the padded bank. -/
theorem extend_prop {I J A : Type} {s : Shape} (d : Addr s s.D ≃ I) (p : Addr s s.E ≃ J)
    {fill : A} {f : I → A} (Q : A → Prop) (hfill : Q fill) (hf : ∀ x, Q (f x)) (y : J) :
    Q (extend d p fill f y) := by
  unfold extend padded
  dsimp only [Function.comp_apply]
  split <;> first | exact hf _ | exact hfill

open IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic IntegerMultiplication.Loom

end BinaryHalo

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelNormalization
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Normalizing the binary query kernel

Each pass on an axis is a tensor of the actual normalized two-point Walsh
matrix. Its power of two is dyadic at every even child width. The product
of the normalizations of the endpoint calls supplies the whole common
kernel normalization, including after splitting the axes between endpoints. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelNormalization

open OAI.LinearAlgebra.FiniteFourier SynchronizedPair Matrix Finset
noncomputable section

theorem binaryRoot : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)

noncomputable def character (z : ZMod 2) : ℂ := digitPhase binaryRoot z

noncomputable def axis {f : ℕ} (x y : Fin f → ZMod 2) : ℂ :=
  ∏ c, walsh (x c) (y c)

theorem walsh_character (x y : ZMod 2) : walsh x y = (w : ℂ) * character (x*y) := by
  fin_cases x <;> fin_cases y
  · change (w : ℂ) = (w : ℂ) * (-1)^0; simp
  · change (w : ℂ) = (w : ℂ) * (-1)^0; simp
  · change (w : ℂ) = (w : ℂ) * (-1)^0; simp
  · change -(w : ℂ) = (w : ℂ) * (-1)^1; simp

theorem axis_character {f : ℕ} (x y : Fin f → ZMod 2) :
    axis x y = (w : ℂ)^f * character (∑ c, x c*y c) := by
  simp [axis, walsh_character, character, digitPhase_sum, prod_mul_distrib]

theorem normalization_pair : (w : ℂ)^2 = (2 : ℂ)⁻¹ := by
  rw [w, Complex.ofReal_inv, inv_pow]
  congr 1
  norm_cast
  exact Real.sq_sqrt (by norm_num)

/-- All phases left outside the Walsh axis calls have modulus one and are
implemented by an optional sign change. -/
theorem character_sign (z : ZMod 2) : character z = 1 ∨ character z = -1 := by
  fin_cases z
  · left; change (-1 : ℂ)^0 = 1; simp
  · right; change (-1 : ℂ)^1 = -1; simp

end
end KernelNormalization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelColumn
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling binary column changes to XOR passes

A single program handles every number of columns and every choice of a bit inside a
slot. One instruction adds its source axis into its destination simultaneously in
all columns. The synthesis search depends only on the finite matrix. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelColumn

noncomputable abbrev Word (A : ℕ) := List (Fin A × Fin A)

end KernelColumn

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPass
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary normalized stream templates at even child widths

A column letter contains two bits of each fixed axis, so a child call on one axis
uses an even number of bits. A program has a fixed number of input and output rows.
Its finite instructions describe particular stream operations and record the number
of calls on individual rows. All address widths use the same instructions. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open Matrix Finset

/-- Signed integer numerator and binary fractional width. -/
noncomputable abbrev Coefficient := ℤ × ℕ

noncomputable def value (x : Coefficient) : ℚ := (x.1 : ℚ) / 2^x.2

noncomputable abbrev Column (A : ℕ) := Fin A → Fin 2 → ZMod 2
noncomputable abbrev Addr (A h : ℕ) := Fin h → Column A
noncomputable abbrev RowMatrix (A h I O : ℕ) := Matrix (Fin O × Addr A h) (Fin I × Addr A h) ℚ

/-- Primitive plans on a single work row, row combinations, and assembly of work banks. -/
inductive Plan (A : ℕ) : ℕ → ℕ → Type
  | mix {i o} (coeff : Fin o → Fin i → Coefficient) : Plan A i o
  | xor (g : Fin A × Fin A) : Plan A 1 1
  | scale (q : ℕ) (test : Column A → Fin q → ZMod 2)
      (table : (Fin q → ZMod 2) → Coefficient) : Plan A 1 1
  | child (axis : Fin A) : Plan A 1 1
  | seq {i j o} (p : Plan A j o) (q : Plan A i j) : Plan A i o
  | parallel {i j o u} (p : Plan A i o) (q : Plan A j u) : Plan A (i+j) (o+u)

namespace Plan
variable {A i o : ℕ}

noncomputable def calls {A i o : ℕ} : Plan A i o → ℕ
  | .mix _ | .xor _ | .scale _ _ _ => 0
  | .child _ => 1
  | .seq p q => calls p + calls q
  | .parallel p q => calls p + calls q

end Plan

noncomputable def xorColumn {A : ℕ} (g : Fin A × Fin A) (x : Column A) : Column A :=
  fun a j => if g.1 ≠ g.2 ∧ a = g.1 then x a j + x g.2 j else x a j

/-- The entry of two normalized binary Walsh factors is always +1/2 or -1/2. -/
noncomputable def pairEntry (x y : Fin 2 → ZMod 2) : ℚ :=
  if x 0 * y 0 + x 1 * y 1 = 0 then 1/2 else -(1/2)

noncomputable def childEntry {A : ℕ} (a : Fin A) (y x : Column A) : ℚ :=
  if ∀ b ≠ a, x b = y b then pairEntry (y a) (x a) else 0

/-- Append two row banks without connecting them. -/
noncomputable def directSum {i j o u : ℕ} {X : Type} (M : Matrix (Fin o × X) (Fin i × X) ℚ)
    (N : Matrix (Fin u × X) (Fin j × X) ℚ) :
    Matrix (Fin (o+u) × X) (Fin (i+j) × X) ℚ :=
  fun ⟨a,y⟩ ⟨b,x⟩ =>
    Fin.addCases (fun l => Fin.addCases (fun k => M (l,y) (k,x)) (fun _ => 0) b)
      (fun r => Fin.addCases (fun _ => 0) (fun k => N (r,y) (k,x)) b) a

noncomputable def Plan.eval {A i o : ℕ} (h : ℕ) : Plan A i o → RowMatrix A h i o
  | .mix coeff => fun ⟨b,y⟩ ⟨a,x⟩ => if x = y then value (coeff b a) else 0
  | .xor g => fun ⟨_,y⟩ ⟨_,x⟩ => if y = xorColumn g ∘ x then 1 else 0
  | .scale _ test t => fun ⟨_,y⟩ ⟨_,x⟩ =>
      if x = y then value (t (∑ c, test (x c))) else 0
  | .child a => fun ⟨_,y⟩ ⟨_,x⟩ => ∏ c, childEntry a (y c) (x c)
  | .seq p q => p.eval h * q.eval h
  | .parallel p q => directSum (p.eval h) (q.eval h)

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassAxes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def identity : Plan A 1 1 := .mix fun _ _ => (1,0)

noncomputable def fullConversion (axes : List (Fin A)) : Plan A 1 1 :=
  axes.foldr (fun a rest => .seq (.child a) rest) identity

theorem calls_fullConversion (axes : List (Fin A)) :
    (fullConversion axes).calls = axes.length := by
  induction axes with
  | nil => rfl
  | cons a tail ih =>
    change 1 + (fullConversion tail).calls = tail.length + 1
    omega

/-- Remove the singleton row-bank index. This preserves matrix multiplication. -/
noncomputable def oneRow {h : ℕ} (M : RowMatrix A h 1 1) : Matrix (Addr A h) (Addr A h) ℚ :=
  fun y x => M (0,y) (0,x)

theorem oneRow_mul {h : ℕ} (M N : RowMatrix A h 1 1) :
    oneRow (M * N) = oneRow M * oneRow N := by
  ext y x
  simp [oneRow, Matrix.mul_apply, Fintype.sum_prod_type]

noncomputable abbrev bitPair := Fin 2 → ZMod 2

/-- Rational two-bit kernel agrees with the numerical transform used in the
synchronized stage decomposition. -/
theorem pairEntry_complex (y x : bitPair) :
    (pairEntry y x : ℂ) = KernelNormalization.axis y x := by
  rw [KernelNormalization.axis_character, KernelNormalization.normalization_pair]
  rw [Fin.sum_univ_two]
  by_cases hz : y 0 * x 0 + y 1 * x 1 = 0
  · simp [pairEntry, hz, KernelNormalization.character]
  · have hz' : y 0 * x 0 + y 1 * x 1 = 1 := by
      have hbit : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
      exact (hbit _).resolve_left hz
    simp [pairEntry, hz', KernelNormalization.character, OAI.LinearAlgebra.FiniteFourier.digitPhase_apply,
      show (1 : ZMod 2).val = 1 from rfl]

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMonomial
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From operations on one address column to a single fixed stream program

A binary reindexing on all columns is implemented by the XOR word for the single
column matrix. A product of fixed signs over the columns is a one-bit selector.
The lift of a product of ordinary column matrices is the product of their lifts,
including on the empty address. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open Finset Matrix SynchronizedPadding

noncomputable abbrev Bits (A : ℕ) := Fin A → ZMod 2
noncomputable abbrev Local (A : ℕ) := Matrix (Bits A) (Bits A) ℂ
variable {A : ℕ}

/-- Expose both bits of each pair as separate column letters. -/
noncomputable def expose (h : ℕ) : Addr A h ≃ (Fin h × Fin 2 → Bits A) where
  toFun u t a := u t.1 a t.2
  invFun v i a j := v (i,j) a
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def lift (h : ℕ) (M : Local A) : Matrix (Addr A h) (Addr A h) ℂ :=
  (tensorMatrix fun _ : Fin h × Fin 2 => M).submatrix (expose h) (expose h)

theorem lift_mul (h : ℕ) (M N : Local A) : lift h (M*N) = lift h M * lift h N := by
  rw [lift, tensorMatrix_mul]
  exact (Matrix.submatrix_mul_equiv _ _ _ (expose h) _).symm

@[simp] theorem lift_one (h : ℕ) : lift h (1 : Local A) = 1 := by
  simp [lift, Matrix.submatrix_one_equiv]

/-- A single program implements all paired-column widths. -/
noncomputable def Implements (p : Plan A 1 1) (M : Local A) : Prop :=
  ∀ h, (oneRow (p.eval h)).map (algebraMap ℚ ℂ) = lift h M

theorem Implements.seq {p q : Plan A 1 1} {M N : Local A} (hp : Implements p M)
    (hq : Implements q N) : Implements (p.seq q) (M*N) := by
  intro h
  change (oneRow (p.eval h * q.eval h)).map _ = _
  rw [oneRow_mul, Matrix.map_mul, hp h, hq h, lift_mul]

/-- Matrix of a forward reindexing, with output address first. -/
noncomputable def pushAddress (u : Bits A → Bits A) : Local A := fun y x => if y = u x then 1 else 0

theorem pushAddress_comp (g f : Bits A → Bits A) :
    pushAddress (g ∘ f) = pushAddress g * pushAddress f := by
  ext y x
  simp [pushAddress, Matrix.mul_apply]

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelBinaryQueries
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The binary quadratic queries on a single physical column

There are `m` distinguished and `u` auxiliary coordinates in each half. The
physical order is the first half followed by the second, with distinguished
coordinates preceding auxiliary coordinates. Only one distinguished pair and
all the auxiliary pairs occur in a query's exponent.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BinaryQuery

open OAI.LinearAlgebra.FiniteFourier KernelPass KernelNormalization Matrix Finset
noncomputable section

noncomputable abbrev Arity (m u : ℕ) := (m+u)+(m+u)
noncomputable abbrev Index (m u : ℕ) := Fin 1 × (Fin m ⊕ Fin u)
noncomputable abbrev Paired (m u : ℕ) := PrimeSpectrumDigits (Index m u) 2

noncomputable def indexEquiv (m u : ℕ) : Index m u ≃ Fin (m+u) :=
  (Equiv.uniqueProd _ _).trans finSumFinEquiv

noncomputable def halves (m u : ℕ) : Bits (Arity m u) ≃ Paired m u :=
  let half : Bits (m+u) ≃ (Index m u → ZMod 2) :=
    Equiv.arrowCongr (indexEquiv m u).symm (Equiv.refl _)
  (Fin.appendEquiv (m+u) (m+u)).symm.trans (half.prodCongr half)

noncomputable def exponent {m u : ℕ} (j : Fin m) (ω : Paired m u) : ZMod 2 :=
  primeQueryExponent (Function.curry ω.1) (Function.curry ω.2) j

noncomputable def localize {m u : ℕ} : Module.End ℂ (Paired m u → ℂ) ≃ₐ[ℂ] Local (Arity m u) :=
  LinearMap.toMatrixAlgEquiv'.trans (Matrix.reindexAlgEquiv ℂ ℂ (halves m u).symm)

theorem localize_apply {m u : ℕ} (T : Module.End ℂ (Paired m u → ℂ)) (y x : Bits (Arity m u)) :
    localize T y x = T.toMatrix' (halves m u y) (halves m u x) := rfl

/-- Ordinary column matrix of one quadratic Fourier multiplier. -/
noncomputable def query {m u : ℕ} (j : Fin m) : Local (Arity m u) :=
  localize (primeSpectrumQuery binaryRoot (exponent j))

/-- The ordinary normalized positive-sign Walsh matrix on the `2d` bits. -/
noncomputable def walshColumn (n : ℕ) : Local n := fun y x => KernelNormalization.axis y x

/-- The spectral coordinates of the physical column give the ordinary dot
product of the original consecutive binary addresses. -/
theorem dot_halves {m u : ℕ} (x y : Bits (Arity m u)) :
    primeSpectrumPair (halves m u x) (halves m u y) = ∑ a, x a * y a := by
  rw [primeSpectrumPair, sum_add_distrib, Fin.sum_univ_add]
  let d := m+u
  exact congrArg₂ (·+·)
    ((indexEquiv m u).sum_comp (fun i : Fin d => x (Fin.castAdd d i) * y (Fin.castAdd d i)))
    ((indexEquiv m u).sum_comp (fun i : Fin d => x (Fin.natAdd d i) * y (Fin.natAdd d i)))

/-- The normalized column Walsh transform is a scalar multiple of the
archived two-tuple positive spectrum in the physical indexing. -/
theorem walsh_spectrum (m u : ℕ) :
    walshColumn (Arity m u) = (SynchronizedPair.w : ℂ) ^ Arity m u •
      localize (primeSpectrumEquiv (ι:=Index m u) binaryRoot).toLinearMap := by
  ext y x
  rw [Matrix.smul_apply, localize_apply, LinearMap.toMatrix'_apply]
  change KernelNormalization.axis y x = _ * primeSpectrumEquiv binaryRoot (Pi.single _ (1 : ℂ)) _
  rw [axis_character, primeSpectrumEquiv_apply]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, if_true]
  rw [primeSpectrumPair_comm, dot_halves]
  rfl

/-- In normalized Fourier coordinates query `j` reads just its distinguished
frequency and the common auxiliary coordinates. -/
theorem diagonalizes {m u : ℕ} (j : Fin m) :
    walshColumn (Arity m u) * query (u:=u) j =
      Matrix.diagonal (fun ω => character (exponent j (halves m u ω))) * walshColumn (Arity m u) := by
  let S := (primeSpectrumEquiv (ι:=Index m u) binaryRoot).toLinearMap
  let v (ω : Paired m u) := character (exponent j ω)
  have eq : S * primeSpectrumQuery binaryRoot (exponent j) = LinearMap.mulLeft ℂ v * S := by
    ext z ω
    exact primeSpectrumEquiv_query binaryRoot (exponent j) _ ω
  have diag : localize (LinearMap.mulLeft ℂ v) = Matrix.diagonal (fun ω => v (halves m u ω)) := by
    ext y x
    rw [localize_apply, LinearMap.toMatrix'_apply]
    change v _ * (Pi.single (halves m u x) 1 : Paired m u → ℂ) (halves m u y) = _
    by_cases e : y = x
    · subst x; simp
    · simp [e]
  rw [walsh_spectrum, Matrix.smul_mul, Matrix.mul_smul]
  apply congrArg (_ • ·)
  change localize S * localize _ = _ * localize S
  rw [← map_mul, eq, map_mul, diag]

end
end BinaryQuery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact execution of finite stream row banks

An input to a plan is an indexed bank of streams. Routing, forking and
combining banks preserve independent address coordinates. Only child
transforms contribute to the call count.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass

open Matrix Finset

namespace Plan

/-- Routing, including copies and forgetting obsolete rows, is a fixed mix. -/
noncomputable def route {A i o : ℕ} (r : Fin o → Fin i) : Plan A i o :=
  .mix fun b a => if a = r b then (1,0) else (0,0)

@[simp] theorem calls_route {A i o : ℕ} (r : Fin o → Fin i) :
    (route (A := A) r).calls = 0 := rfl

/-- Execute both programs on independent copies of the same input. -/
noncomputable def fork {A i o u : ℕ} (p : Plan A i o) (q : Plan A i u) : Plan A i (o+u) :=
  (p.parallel q).seq (route (Fin.append id id))

@[simp] theorem calls_fork {A i o u : ℕ} (p : Plan A i o) (q : Plan A i u) :
    (p.fork q).calls = p.calls + q.calls := by simp [fork, calls]

/-- Apply one plan successively, without recomputing any intermediate bank. -/
noncomputable def iterate {A i : ℕ} (p : Plan A i i) : ℕ → Plan A i i
  | 0 => route id
  | n+1 => p.seq (p.iterate n)

@[simp] theorem calls_iterate {A i : ℕ} (p : Plan A i i) (n : ℕ) :
    (p.iterate n).calls = n*p.calls := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate, calls, ih, Nat.succ_mul, Nat.add_comm]

end Plan
end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMatrixTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite row matrices selected by the frequency signature

All entries of a fixed rectangular table can be applied at each streamed
address. The selector uses only the xor-sum of fixed per-column queries.
Conversions to and from the frequency domain charge each basis row once.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.Plan

open Matrix Finset

variable {A h i o m n : ℕ}

/-- Execute a finite family of single-output plans on copies of the input bank. -/
noncomputable def collect : (n : ℕ) → (Fin n → Plan A i 1) → Plan A i n
  | 0, _ => .mix (fun j => Fin.elim0 j)
  | n+1, p => (collect n (fun j => p j.castSucc)).fork (p (Fin.last n))

@[simp] theorem calls_collect (p : Fin n → Plan A i 1) :
    (collect n p).calls = ∑ j, (p j).calls := by
  induction n with
  | zero => simp [collect, calls]
  | succ n ih => rw [collect, calls_fork, ih, Fin.sum_univ_castSucc]

/-- Apply an independent one-row plan to each row. -/
noncomputable def perRow (p : Fin n → Plan A 1 1) : Plan A n n :=
  collect n fun j => (p j).seq (route (fun _ => j))

@[simp] theorem calls_perRow (p : Fin n → Plan A 1 1) :
    (perRow p).calls = ∑ j, (p j).calls := by
  simp [perRow, calls]

/-- Apply the selected rectangular matrix to the rows at each address. -/
noncomputable def matrixTable (test : Column A → Fin m → ZMod 2)
    (c : (Fin m → ZMod 2) → Fin o → Fin i → Coefficient) : Plan A i o :=
  collect o fun b => (Plan.mix (fun _ _ => (1,0))).seq
    (collect i fun a => (scale m test (fun k => c k b a)).seq (route fun _ => a))

@[simp] theorem calls_matrixTable (test : Column A → Fin m → ZMod 2)
    (c : (Fin m → ZMod 2) → Fin o → Fin i → Coefficient) :
    (matrixTable test c).calls = 0 := by simp [matrixTable, calls]

/-- Change each row between the stream and frequency bases. -/
noncomputable def convertBank (A n : ℕ) : Plan A n n := perRow fun _ => fullConversion (List.finRange A)

@[simp] theorem calls_convertBank (A n : ℕ) : (convertBank A n).calls = n*A := by
  simp [convertBank, calls_fullConversion]

/-- One forward and one backward conversion on the check rows. -/
noncomputable def spectralTable (test : Column A → Fin m → ZMod 2)
    (c : (Fin m → ZMod 2) → Fin o → Fin i → Coefficient) : Plan A i o :=
  (convertBank A o).seq ((matrixTable test c).seq (convertBank A i))

@[simp] theorem calls_spectralTable (test : Column A → Fin m → ZMod 2)
    (c : (Fin m → ZMod 2) → Fin o → Fin i → Coefficient) :
    (spectralTable test c).calls = o*A+i*A := by simp [spectralTable, calls]

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassFrequency
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def pairWalsh : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℚ := pairEntry

noncomputable def columnWalsh (A : ℕ) : Matrix (Column A) (Column A) ℚ :=
  tensorMatrix fun _ : Fin A => pairWalsh

noncomputable def walshMatrix (A h : ℕ) : Matrix (Addr A h) (Addr A h) ℚ :=
  tensorMatrix fun _ : Fin h => columnWalsh A

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelBinaryQuerySigns
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal sign passes and exchange of the two binary halves -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BinaryQuery
open OAI.LinearAlgebra.FiniteFourier KernelPass KernelNormalization Matrix Finset SynchronizedPadding
noncomputable section

variable {m u : ℕ}

noncomputable def splitLinear (m u : ℕ) : Bits (Arity m u) ≃ₗ[ZMod 2] Paired m u where
  __ := halves m u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def swapHalves (m u : ℕ) : Bits (Arity m u) ≃ₗ[ZMod 2] Bits (Arity m u) :=
  (splitLinear m u).trans ((LinearEquiv.prodComm _ _ _).trans (splitLinear m u).symm)

@[simp] theorem halves_swap (x : Bits (Arity m u)) :
    halves m u (swapHalves m u x) = ((halves m u x).2, (halves m u x).1) :=
  (splitLinear m u).apply_symm_apply _

@[simp] theorem swap_twice (x : Bits (Arity m u)) : swapHalves m u (swapHalves m u x) = x := by
  apply (halves m u).injective
  simp

noncomputable def phaseBit (x : Bits (Arity m u)) : ZMod 2 :=
  -(∑ a, (halves m u x).1 a * (halves m u x).2 a)

noncomputable def chirp (m u : ℕ) : Local (Arity m u) := diagonal (character ∘ phaseBit)

@[simp] theorem chirp_sq (m u : ℕ) : chirp m u * chirp m u = 1 := by
  rw [chirp, diagonal_mul_diagonal]
  ext y x
  by_cases e : y = x
  · subst x
    rcases character_sign (phaseBit y) with h | h <;> simp [h]
  · simp [e]

@[simp] theorem swap_sq (m u : ℕ) :
    pushAddress (swapHalves m u) * pushAddress (swapHalves m u) = 1 := by
  rw [← pushAddress_comp]
  ext y x
  simp [pushAddress, Matrix.one_apply]

end
end BinaryQuery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassFactors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def letterAt (c : Column A) (j : Fin 2) : Bits A := fun a => c a j

noncomputable def signPass (φ : Bits A → ZMod 2) : Plan A 1 1 :=
  .scale 1 (fun c _ => φ (letterAt c 0) + φ (letterAt c 1))
    (fun s => if s 0 = 0 then (1,0) else (-1,0))

theorem character_if (z : ZMod 2) :
    character z = (if z = 0 then (1 : ℂ) else -1) := by
  fin_cases z
  · rfl
  · change (-1 : ℂ)^1 = if (1 : ZMod 2) = 0 then 1 else -1
    norm_num

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelBinaryQueryLift
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary query products on packed column pairs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BinaryQuery
open OAI.LinearAlgebra.FiniteFourier KernelPass KernelNormalization Matrix Finset SynchronizedPadding
noncomputable section

/-- Pairing the physical digit columns turns the tensor of the ordinary
normalized one-column transforms into the rational matrix of the fixed pass. -/
theorem lift_walsh (A h : ℕ) :
    lift h (walshColumn A) = (Plan.walshMatrix A h).map (algebraMap ℚ ℂ) := by
  ext y x
  change (∏ t : Fin h × Fin 2, ∏ a : Fin A, SynchronizedPair.walsh (y t.1 a t.2) (x t.1 a t.2)) =
    algebraMap ℚ ℂ (∏ i : Fin h, ∏ a : Fin A, pairEntry (y i a) (x i a))
  rw [Fintype.prod_prod_type, map_prod]
  apply prod_congr rfl
  intro i _
  rw [prod_comm, map_prod]
  apply prod_congr rfl
  intro j _
  exact (pairEntry_complex (y i j) (x i j)).symm

end
end BinaryQuery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PermutationLayoutCompile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending disjoint position constraints to forward and inverse layout tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PermutationLayout
open IntegerMultiplication.Code

/-- Postcompose the current permutation with the transposition that imposes `z`. -/
noncomputable def impose {k : ℕ} (p : Equiv.Perm (Fin k)) (z : Fin k × Fin k) : Equiv.Perm (Fin k) :=
  p.trans (Equiv.swap (p z.1) z.2)

theorem impose_symm {k : ℕ} (p : Equiv.Perm (Fin k)) (z : Fin k × Fin k) :
    (impose p z).symm = p.symm.trans (Equiv.swap (p.symm z.2) z.1) := by
  ext x
  by_cases hx : x = z.2
  · subst x
    simp [impose]
  by_cases hy : x = p z.1
  · subst x
    simp [impose]
  have h1 : p.symm x ≠ p.symm z.2 := p.symm.injective.ne hx
  have h2 : p.symm x ≠ z.1 := by intro h; exact hy (p.symm_apply_eq.mp h)
  simp [impose,Equiv.swap_apply_of_ne_of_ne hy hx,Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem preserves {k : ℕ} (l : List (Fin k × Fin k)) (p : Equiv.Perm (Fin k)) (x : Fin k)
    (dst : x ∉ l.map Prod.fst) (src : p x ∉ l.map Prod.snd) : l.foldl impose p x = p x := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at dst src
    have step : impose p a x = p x := Equiv.swap_apply_of_ne_of_ne (p.injective.ne dst.1) src.1
    rw [List.foldl_cons,ih (impose p a) dst.2 (step ▸ src.2),step]

theorem hits {k : ℕ} (l : List (Fin k × Fin k)) (p : Equiv.Perm (Fin k))
    (hd : (l.map Prod.fst).Nodup) (hs : (l.map Prod.snd).Nodup) :
    ∀ z ∈ l, l.foldl impose p z.1 = z.2 := by
  induction l generalizing p with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons,List.nodup_cons] at hd hs
    intro z hz
    rcases List.mem_cons.mp hz with eq | mem
    · subst z
      have fixed : impose p d d.1 = d.2 := Equiv.swap_apply_left _ _
      exact (preserves l (impose p d) d.1 hd.1 (fixed ▸ hs.1)).trans fixed
    · exact ih (impose p d) hd.2 hs.2 z mem

end Controlled.PermutationLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PermutationLayoutSlots
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prescribing the controls and sparse targets of a prepared switch stage

A prepared address, written most significant segment first, has the form
`high, prefix, Y, Z, low`. Both sparse chunks have `(b+1)*G` bits, including the final padding group. Target `q`
is at offset `(b-1-q)*G` in Y because the physical queue reads the
groups in reverse order. All positions in this module are little endian.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PermutationLayout
open IntegerMultiplication IntegerMultiplication.Code

noncomputable def targetOffset (b G low q : ℕ) := low+(b+1)*G+(b-1-q)*G
noncomputable def controlOffset (b G low j : ℕ) := low+2*((b+1)*G)+j

/-- Addresses in the prepared word, in target metadata order. -/
noncomputable def targetPos {k b c G low : ℕ} (pos : 0<G) (fit : low+2*((b+1)*G)+c ≤ k)
    (q : Fin b) : Fin k :=
  ⟨targetOffset b G low q.val, by
    have h := Nat.mul_lt_mul_of_pos_right (show b-1-q.val < b+1 by omega) pos
    dsimp [targetOffset]
    omega⟩

noncomputable def controlPos {k b c G low : ℕ} (fit : low+2*((b+1)*G)+c ≤ k) (j : Fin c) : Fin k :=
  ⟨controlOffset b G low j.val, by dsimp [controlOffset]; omega⟩

variable {k b c G low : ℕ}

theorem targetPos_injective (pos : 0<G) (fit : low+2*((b+1)*G)+c ≤ k) :
    Function.Injective (targetPos pos fit : Fin b → Fin k) := by
  intro x y e
  have h := congrArg Fin.val e
  change low+(b+1)*G+(b-1-x.val)*G = low+(b+1)*G+(b-1-y.val)*G at h
  have e' : (b-1-x.val)*G = (b-1-y.val)*G := Nat.add_left_cancel h
  rw [Nat.mul_left_inj pos.ne'] at e'
  apply Fin.ext
  omega

theorem controlPos_injective (fit : low+2*((b+1)*G)+c ≤ k) :
    Function.Injective (controlPos fit : Fin c → Fin k) := by
  intro x y e
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

theorem positions_disjoint (pos : 0<G) (fit : low+2*((b+1)*G)+c ≤ k) (x : Fin b) (y : Fin c) :
    targetPos pos fit x ≠ controlPos fit y := by
  intro eq
  have e := congrArg Fin.val eq
  change low+(b+1)*G+(b-1-x.val)*G = low+2*((b+1)*G)+y.val at e
  have := Nat.mul_lt_mul_of_pos_right (show b-1-x.val < b+1 by omega) pos
  omega

noncomputable def pairs (targets : Fin b → Fin k) (controls : Fin c → Fin k)
    (pos : 0<G) (fit : low+2*((b+1)*G)+c ≤ k) : List (Fin k × Fin k) :=
  (List.ofFn fun q => (targetPos pos fit q,targets q)) ++
  (List.ofFn fun j => (controlPos fit j,controls j))

theorem dest_nodup (targets : Fin b → Fin k) (controls : Fin c → Fin k)
    (pos : 0<G) (fit : low+2*((b+1)*G)+c ≤ k) :
    ((pairs targets controls pos fit).map Prod.fst).Nodup := by
  simp only [pairs, List.map_append,List.map_ofFn,Function.comp_def,List.nodup_append,
    List.nodup_ofFn, List.mem_ofFn]
  refine ⟨targetPos_injective pos fit,controlPos_injective fit,?_⟩
  intro a ha v hv
  obtain ⟨q,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hv
  exact positions_disjoint pos fit q j

theorem src_nodup {targets : Fin b → Fin k} {controls : Fin c → Fin k}
    (ht : Function.Injective targets) (hc : Function.Injective controls)
    (hd : ∀ q j, targets q ≠ controls j) (pos : 0<G) (fit : low+2*((b+1)*G)+c ≤ k) :
    ((pairs targets controls pos fit).map Prod.snd).Nodup := by
  simp only [pairs, List.map_append,List.map_ofFn,Function.comp_def,List.nodup_append,
    List.nodup_ofFn, List.mem_ofFn]
  refine ⟨ht,hc,?_⟩
  intro a ha v hv
  obtain ⟨q,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hv
  exact hd q j

end Controlled.PermutationLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PermutationLayoutDirectory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Actual forward, inverse, and prefix lookup tables for a physical batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PermutationLayout
open IntegerMultiplication IntegerMultiplication.Code

variable {k b c G low : ℕ} {targets : Fin b → Fin k} {controls : Fin c → Fin k}

noncomputable def offset (p : Equiv.Perm (Fin k)) (G low b : ℕ) (j : Fin k) :=
  (p.symm j).val - (low+2*((b+1)*G))

end Controlled.PermutationLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PermutationLayoutMask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical bit positions of a prepared sparse switch stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PermutationLayout

open IntegerMultiplication IntegerMultiplication.Packed IntegerMultiplication.Adic
open IntegerMultiplication.Code IntegerMultiplication.Loom IntegerMultiplication.Strip
open IntegerMultiplication.Strip.Dims

noncomputable section

variable {p b G low c : ℕ}

theorem offset_rev (q : Fin b) :
    targetOffset b G low q.val = low+(b+1)*G+q.rev.val*G := by
  have eq : b-1-q.val = q.rev.val := by simp [Fin.rev]; omega
  rw [targetOffset,eq]

end
end Controlled.PermutationLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetShape
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical block widths used by the synchronized permutation schedule

The blocks partition the original padded axis fields once the box has at least four
axes. Bounds refer to every bit of a grouped address, including padding. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open SynchronizedBlocks

variable {k L : ℕ} {box : List (ℕ × ℕ)}

/-- Four to seven axis fields contribute to each grouped physical address. -/
theorem physicalWidth_le_seven (hb : BoxShape.Valid k L box) (j : Fin (box.length / 4)) :
    physicalWidth (box := box) j ≤ 7 * L :=
  bitWidth_le (fun i => (box.get i).1)
    (fun i => (hb.axisBounds _ (List.get_mem box i)).2.1) j

/-- Grouping preserves the total number of address bits. -/
theorem sum_physicalWidth (hb : BoxShape.Valid k L box) (hd : 4 ≤ box.length) :
    ∑ j : Fin (box.length / 4), physicalWidth (box := box) j = k := by
  let w (i : Fin box.length) := (box.get i).1
  calc
    _ = ∑ p : Σ j : Fin (box.length/4), Fin (count j), w (axis p.1 p.2) :=
      (Fintype.sum_sigma fun p : Σ j : Fin (box.length/4), Fin (count j) => w (axis p.1 p.2)).symm
    _ = ∑ i : Fin box.length, w i := (coordinates hd).sum_comp w
    _ = k := (Fin.sum_univ_fun_getElem box Prod.fst).trans hb.widthSum

theorem blockCount_le (hb : BoxShape.Valid k L box) : box.length / 4 ≤ k := by
  have := hb.axisCount
  have := Nat.div_le_self k L
  omega

/-- The concrete box has axis fields of twenty binary logarithms and at most seven
fields per block. -/
theorem physicalWidth_log (hb : BoxShape.Valid k (BoxScale.width k) box)
    (j : Fin (box.length / 4)) : physicalWidth (box := box) j ≤ 140 * Nat.clog 2 k := by
  simpa [BoxScale.width, ← Nat.mul_assoc] using physicalWidth_le_seven hb j

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedScheduleProgram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed-tape generator for synchronized slot descriptors

The output explicitly records one optional instruction per physical address block.
Each round emits its permutation, diagonal, and selected-bit Walsh instruction rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedLayers.ScheduleProgram

open IntegerMultiplication IntegerMultiplication.Code

variable {X : Type}

noncomputable def kindCode : Kind → Bool × Bool
  | .permutation => (false, false)
  | .diagonal => (false, true)
  | .walsh => (true, false)

noncomputable def mask (kind : X → Kind) (s : Kind) (x : X) : Option X :=
  if kind x = s then some x else none

noncomputable abbrev Row (X : Type) := (Bool × Bool) × List (Option X)

end SynchronizedLayers.ScheduleProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchSlots
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical opcode expansion of a borrowed-batch Walsh instruction

Microinstructions 1 through 8 route the active pairs, alternate the three
fixed-bit Walsh operations with three diagonal tables, and undo the route.
A directly placed phase or permutation has microinstruction number zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication IntegerMultiplication.Code SynchronizedLayers
open SynchronizedLayers.ScheduleProgram

/-- Each physical instruction has exactly one synchronized slot type. -/
noncomputable def microKind (n : ℕ) : Kind :=
  if n = 1 ∨ n = 8 then .permutation
  else if n = 2 ∨ n = 4 ∨ n = 6 then .walsh else .diagonal

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBorrowedPhases
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Phase and reflection layers on the borrowed workspace

The short fiber occupies the first `a` cells of the first half of the
workspace. Both reflection signs and all three outer chirp diagonals are
full phase tables, with explicit entries on every borrowed cell.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix Finset
open scoped Matrix

/-- Local array table obtained from the active fiber and one constant for all
borrowed cells, in the original coordinate order. -/
noncomputable def fiberEntries {a r : ℕ} (d : Fin a → ℂ) (z : ℂ) : Fin r ⊕ Fin r → ℂ
  | Sum.inl j => if hj : j.val < a then d ⟨j.val, hj⟩ else z
  | Sum.inr _ => z

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedDilationPairs
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Three synchronized Walsh rounds for a dilation layer

In a pair of equally sized halves, the first coordinate of a product address
selects the half and the second coordinate labels a frequency. In this layout
the dilation is block diagonal over frequencies and all of its Walsh layers
are the same unconditional Walsh on the half bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedPair

variable {ι : Type*}

/-- The two borrowed halves become the two values of one designated address bit. -/
noncomputable def dilationAddress : ι ⊕ ι ≃ Fin 2 × ι where
  toFun := Sum.elim (fun i => (0, i)) (fun i => (1, i))
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv s := by cases s <;> simp
  right_inv p := by rcases p with ⟨b, i⟩; fin_cases b <;> simp

variable [DecidableEq ι]

noncomputable def twoPhase (u v : ℂ) (b : Fin 2) : ℂ := if b = 0 then u else v

theorem table_norm (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (b : Fin 2) :
    ‖twoPhase u v b‖ = 1 := by unfold twoPhase; split <;> assumption

variable [Fintype ι]

/-- Explicit local formula for the six entries at a frequency. -/
noncomputable def dilationTable (z : ℂ) : Fin 6 → ℂ :=
  let t := dilationOffDiagonal z
  tableEntry ((w : ℂ) * (z + t)) ((w : ℂ) * (t - star z))

/-- Two entries in the six-element table give one phase on each half. -/
noncomputable def dilationPhase (z : ι → ℂ) (a b : Fin 6) (address : Fin 2 × ι) : ℂ :=
  twoPhase (dilationTable (z address.2) a) (dilationTable (z address.2) b) address.1

omit [Fintype ι] [DecidableEq ι] in
theorem dilationPhase_norm (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1 / 2)
    (a b : Fin 6) (address : Fin 2 × ι) : ‖dilationPhase z a b address‖ = 1 := by
  let h := (pair_eq_table (hz address.2)).1
  exact table_norm _ _ (h a) (h b) _

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedShortAxis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform finite-layer bound for an arbitrary short axis -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

/-- No-collision padding for the first chirp, selected solely by the occupied size. -/
noncomputable def paddedLog (a : ℕ) : ℕ := Nat.clog 2 (2*a-1)

theorem paddedLog_covers (a : ℕ) : 2*a-1 ≤ 2 ^ paddedLog a :=
  Nat.le_pow_clog (by decide) _

theorem doubled_pad_lt {a : ℕ} (ha : 0 < a) : 2 * 2 ^ paddedLog a < 8*a := by
  by_cases h : a = 1
  · subst a
    decide
  have hx : 1 < 2*a-1 := by omega
  have hpos := Nat.clog_pos (b := 2) (by decide) hx
  have hp := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hx
  change 0 < paddedLog a at hpos
  change 2 ^ (paddedLog a).pred < 2*a-1 at hp
  rw [← Nat.succ_pred_eq_of_pos hpos, pow_succ]
  omega

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedScheduleSemantics
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Semantics of serialized synchronized stages

For local words of different lengths, a row records an idle exactly at the
coordinates where the corresponding abstract layer has no operation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedLayers.ScheduleProgram

open IntegerMultiplication IntegerMultiplication.Code

variable {X : Type} {n : ℕ} (kind : X → Kind)

/-- The tag and optional operations, in physical block order. -/
noncomputable def serialize (s : Layer (fun _ : Fin n => X) (fun _ => kind)) :=
  (kindCode s.slot, List.ofFn s.action)

/-- Read one optional block operation from an encoded layer. -/
noncomputable def readBlock (r : (Bool × Bool) × List (Option X)) (i : ℕ) : Option X :=
  r.2[i]?.join

@[simp] theorem readBlock_serialize (s : Layer (fun _ : Fin n => X) (fun _ => kind))
    (i : Fin n) : readBlock (serialize kind s) i.val = s.action i := by
  simp [readBlock, serialize, i.isLt]

end SynchronizedLayers.ScheduleProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxPlan
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The synchronized opcode tape of the computed coprime box

The fixed machine receives one direction bit and a unary width. It computes
the coprime axes, borrows the prescribed fibers in fifteen batches per axis,
lowers each conditional Walsh to its eight microinstructions, and interleaves
the resulting words. In the adjoint direction the descriptors are read in
reverse order and each one carries the adjoint bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Staff IntegerMultiplication.Strip
open SynchronizedLayers.ScheduleProgram SynchronizedBlocks

/-- The computed maximum local depth after physical lowering. -/
noncomputable def boxDepth (k : ℕ) : ℕ := 8 * (7 * (15 * (18 * (1032 * (BoxScale.width k + 1) + 1549))))

/-- Tag all rows with direction and reverse them for the adjoint transform. -/
noncomputable def orientRows {X : Type} (p : Bool × List X) : List (Bool × X) :=
  polyPush id (p.1, bif p.1 then p.2.reverse else p.2)

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionOuterChirp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time setup for the three outer chirp diagonals

A short Fourier axis uses a positive quadratic phase at both ends of its
padded convolution. Restoring the borrowed coordinates uses the two
parity-corrected phases. Each entire row is generated in coordinate order,
including signed angle reduction and fixed-point rounding.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ChirpTable

open IntegerMultiplication Code Strip Staff Carry Brief Grid

inductive OuterChirp where
  | bluestein
  | periodic
  | reflected

/-- The exact diagonal entry consumed by the corresponding local circuit. -/
noncomputable def OuterChirp.entry (kind : OuterChirp) {a : ℕ} (j : Fin a) : ℂ :=
  match kind with
  | .bluestein => ShortFourier.bluesteinDiagonal a j j
  | .periodic => ShortFourier.chirp a (j.val : ℤ)
  | .reflected => ShortFourier.chirp a (-(j.val : ℤ))

end ChirpTable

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

open SynchronizedPair Complex

noncomputable section

/-- The six diagonal entries of the three-Walsh factorization of the identity. -/
noncomputable def identityTable : Fin 6 → ℂ :=
  ![1, -I, (1 + I) * w, (1 - I) * w, 1, -I]

theorem twice_w_sq : 2 * w ^ 2 = 1 := by
  rw [w, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem identityTable_norm (i : Fin 6) : ‖identityTable i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  fin_cases i <;> simp [identityTable, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [twice_w_sq]

theorem identityTable_word : (1 : PairMatrix) =
    walsh * diag (identityTable 0) (identityTable 1) * walsh *
      diag (identityTable 2) (identityTable 3) * walsh *
      diag (identityTable 4) (identityTable 5) := by
  have h : 2 * (w : ℂ) ^ 2 = 1 := by exact_mod_cast twice_w_sq
  have hw : (w : ℂ) ^ 4 = 1 / 4 := by
    linear_combination (2 * (w : ℂ)^2 + 1) / 4 * h
  rw [Matrix.one_fin_two]
  simp only [identityTable, walsh, diag, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp <;> ring_nf <;> (first | (simp [Complex.I_sq, hw]; all_goals first | (norm_num [Complex.I_sq, hw]; done) | rfl | decide) | (norm_num [Complex.I_sq, hw]; done) | norm_num [Complex.I_sq, hw])

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAxisSemantics
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Semantics of the encoded short-axis instructions

Decoding each record emitted by `AxisWord.restored` gives the calibrated chirp
dilation, reflections, and phase diagonals on the actual doubled address space.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Axon
open Matrix
open scoped Matrix
noncomputable section

variable {a k : ℕ} [NeZero a]
noncomputable abbrev Ambient (k : ℕ) := Fin (2^k) ⊕ Fin (2^k)

end
end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRadixAddress
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical binary addresses of the normalized radix program

The stage index counts address bits from the most significant end.
The twiddle numerator is either zero or the low suffix of the rank.
The two inputs to an aligned butterfly have ranks differing by one XOR mask.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open IntegerMultiplication Axon SynchronizedPair

variable {k : ℕ}

/-- Cyclic phase numerator at this specific physical address. -/
noncomputable def twiddleNumerator (i : Fin k) (r : Fin (2 ^ k)) : ℕ :=
  if r.val.testBit i.rev.val then r.val % 2 ^ i.rev.val else 0

/-- Toggle the distinguished bit of a physical address. -/
noncomputable def partnerRank (i : Fin k) (r : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨r.val ^^^ 2 ^ i.rev.val,
    Nat.xor_lt_two_pow r.isLt (Nat.pow_lt_pow_right (by decide) i.rev.isLt)⟩

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedHalfTables
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit phase and Walsh matrices in the doubled physical layout -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix
open scoped Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Each of the three phase stages looks up one of two explicit entries
according to the half selector. -/
noncomputable def physicalDilationPhase (z : ι → ℂ) (i j : Fin 6) : ι ⊕ ι → ℂ :=
  dilationPhase z i j ∘ dilationAddress

omit [Fintype ι] [DecidableEq ι] in
theorem physicalDilationPhase_norm (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1/2)
    (i j : Fin 6) (x : ι ⊕ ι) : ‖physicalDilationPhase z i j x‖ = 1 :=
  dilationPhase_norm z hz i j _

end
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedSlotTable
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficients actually addressed by the expanded short-axis word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open IntegerMultiplication Matrix ChirpTable
open scoped Matrix
noncomputable section
variable {a k : ℕ} [NeZero a]

/-- Lookup for an internal address bit; a nonexistent bit is idle. -/
noncomputable def bitPhase (arg : ℕ) (f : Fin k → Ambient k → ℂ) (x : Ambient k) : ℂ :=
  if h : arg < k then f ⟨arg,h⟩ x else 1

theorem fiberEntry_norm {r a : ℕ} {d : Fin a → ℂ} {v : ℂ} (hd : ∀ x, ‖d x‖ = 1)
    (hv : ‖v‖ = 1) (x : Fin r ⊕ Fin r) : ‖fiberEntries d v x‖ = 1 := by
  cases x with
  | inl j => by_cases h : j.val < a <;> simp [fiberEntries, h, hd, hv]
  | inr j => simpa [fiberEntries] using hv

theorem bitPhase_norm (arg : ℕ) (f : Fin k → Ambient k → ℂ)
    (hf : ∀ i j, ‖f i j‖ = 1) (x : Ambient k) : ‖bitPhase arg f x‖ = 1 := by
  by_cases h : arg < k <;> simp [bitPhase, h, hf]

end
end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRoutingTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Completing a list of active pairs into a physical routing table

For a local address block, enumerate the two endpoints of each active pair and
then enumerate every remaining address in its original order. Adjacent positions
in the resulting permutation pair all idle cells. No search for a matching is
needed. The same table read backwards by lookup inverts the routing.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.RoutingTable

variable {A : Type} [DecidableEq A]

noncomputable def endpoints (pairs : List (A × A)) : List A :=
  pairs.flatMap (fun p => [p.1,p.2])

noncomputable def complete (cells : List A) (pairs : List (A × A)) : List A :=
  endpoints pairs ++ cells.filter (fun x => x ∉ endpoints pairs)

theorem complete_perm (cells : List A) (pairs : List (A × A))
    (hu : cells.Nodup) (hp : (endpoints pairs).Nodup) (hm : ∀ x ∈ endpoints pairs, x ∈ cells) :
    (complete cells pairs).Perm cells := by
  have hn : (complete cells pairs).Nodup := by
    rw [complete, List.nodup_append]
    exact ⟨hp,hu.filter _, by simp; grind⟩
  apply (List.perm_ext_iff_of_nodup hn hu).mpr
  intro x
  simp only [complete,List.mem_append,List.mem_filter,decide_eq_true_eq]
  by_cases h : x ∈ endpoints pairs <;> grind

omit [DecidableEq A] in
@[simp] theorem length_endpoints (pairs : List (A × A)) : (endpoints pairs).length = 2*pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    change (p.1 :: p.2 :: endpoints ps).length = 2*(ps.length+1)
    simp only [List.length_cons]
    omega

omit [DecidableEq A] in
theorem endpoints_get (pairs : List (A × A)) (i : Fin pairs.length) (b : Fin 2) :
    (endpoints pairs)[2*i.val+b.val]? = some (if b=0 then pairs[i].1 else pairs[i].2) := by
  induction pairs with
  | nil => exact i.elim0
  | cons a t ih =>
    cases i using Fin.cases with
    | zero => fin_cases b <;> rfl
    | succ i =>
      have hi : 2*i.succ.val+b.val = (2*i.val+b.val)+2 := by simp; omega
      rw [hi]
      exact ih i

theorem complete_active (cells : List A) (pairs : List (A × A)) (i : Fin pairs.length) (b : Fin 2) :
    (complete cells pairs)[2*i.val+b.val]? = some (if b=0 then pairs[i].1 else pairs[i].2) := by
  have hi := i.isLt
  have hb := b.isLt
  rw [complete,List.getElem?_append_left (by rw [length_endpoints]; omega)]
  exact endpoints_get pairs i b

/-- Read the completed table in the forward direction, invert by its unique row index. -/
noncomputable def routing {n : ℕ} (pairs : List (Fin n × Fin n)) (hp : (endpoints pairs).Nodup) : Equiv.Perm (Fin n) :=
  let table := complete (List.finRange n) pairs
  have he := complete_perm (List.finRange n) pairs (List.nodup_finRange _) hp (by simp)
  have hl : table.length = n := he.length_eq.trans List.length_finRange
  { toFun j := table[j.val]'(by rw [hl]; exact j.isLt)
    invFun a := ⟨table.idxOf a, by
      exact (List.idxOf_lt_length_iff.mpr (he.mem_iff.mpr (List.mem_finRange a))).trans_eq hl⟩
    left_inv j := Fin.ext (by
      have hn : table.Nodup := he.nodup_iff.mpr (List.nodup_finRange _)
      exact hn.idxOf_getElem _ _)
    right_inv _ := List.getElem_idxOf _ }

theorem routing_reads {n : ℕ} (pairs : List (Fin n × Fin n)) (hp : (endpoints pairs).Nodup)
    (j : Fin n) : (complete (List.finRange n) pairs)[j.val]? = some (routing pairs hp j) :=
  List.getElem?_eq_getElem _

/-- Consecutive positions in the completed routing table make a full oriented matching. -/
noncomputable def matching {n : ℕ} (he : Even n) (pairs : List (Fin n × Fin n)) (hp : (endpoints pairs).Nodup) :
    Fin 2 × Fin (n/2) ≃ Fin n :=
  (Equiv.prodComm ..).trans (finProdFinEquiv.trans ((finCongr (by obtain ⟨m,hm⟩ := he; omega)).trans (routing pairs hp)))

theorem matching_active {n : ℕ} (he : Even n) (pairs : List (Fin n × Fin n))
    (hp : (endpoints pairs).Nodup) (i : Fin pairs.length) (b : Fin 2) :
    ∃ hi : i.val < n/2,
      matching he pairs hp (b,⟨i.val,hi⟩) = (if b=0 then pairs[i].1 else pairs[i].2) := by
  have perm := complete_perm (List.finRange n) pairs (List.nodup_finRange _) hp (by simp)
  have hn := perm.length_eq
  rw [complete,List.length_append,length_endpoints,List.length_finRange] at hn
  have hi := i.isLt
  have hb := b.isLt
  have hi' : i.val < n/2 := by omega
  refine ⟨hi',?_⟩
  let j : Fin n := ⟨b.val+2*i.val,by omega⟩
  change routing pairs hp j = _
  apply Option.some.inj
  rw [← routing_reads pairs hp j]
  simpa only [j,Nat.add_comm b.val] using complete_active (List.finRange n) pairs i b

end ShortFourier.RoutingTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRoutingEmbedding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Completing the active pairs specified by an injective address placement -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.RoutingTable

/-- Active endpoint rows of a batch in the supplied spectator enumeration. -/
noncomputable def activePairs {m n : ℕ} (e : Fin 2 × Fin m ↪ Fin n) : List (Fin n × Fin n) :=
  List.ofFn (fun i => (e (0,i),e (1,i)))

noncomputable def interleaved {m : ℕ} : Fin (m*2) ≃ Fin 2 × Fin m :=
  finProdFinEquiv.symm.trans (Equiv.prodComm ..)

theorem activePairs_nodup {m n : ℕ} (e : Fin 2 × Fin m ↪ Fin n) :
    (endpoints (activePairs e)).Nodup := by
  have ht : endpoints (activePairs e) = List.ofFn (fun j : Fin (m*2) => e (interleaved j)) := by
    apply List.ext_getElem?; intro j
    by_cases hj : j < m*2
    · let r : Fin (m*2) := ⟨j,hj⟩
      obtain ⟨⟨b,i⟩,hr⟩ := interleaved.symm.surjective r
      have he : 2*i.val+b.val = j := by
        simpa [interleaved,finProdFinEquiv,Nat.add_comm] using congrArg Fin.val hr
      let i' : Fin (activePairs e).length := ⟨i.val,by simp [activePairs]⟩
      have hp := endpoints_get (activePairs e) i' b
      change (endpoints (activePairs e))[2*i.val+b.val]? = _ at hp
      rw [he] at hp
      rw [hp,List.getElem?_eq_getElem (by simpa using hj), List.getElem_ofFn]
      change _ = some (e (interleaved r))
      rw [← hr, Equiv.apply_symm_apply]
      fin_cases b <;> simp [activePairs,i']
    · rw [List.getElem?_eq_none (by simp [activePairs,Nat.mul_comm];omega),
        List.getElem?_eq_none (by simp;omega)]
  rw [ht,List.nodup_ofFn]
  exact e.injective.comp interleaved.injective

theorem pairAt {m n : ℕ} (e : Fin 2 × Fin m ↪ Fin n) (he : Even n) (b : Fin 2) (i : Fin m) :
    ∃ hi : i.val < n/2,
      matching he (activePairs e) (activePairs_nodup e) (b,⟨i.val,hi⟩) = e (b,i) := by
  let i' : Fin (activePairs e).length := ⟨i.val,by simp [activePairs]⟩
  obtain ⟨hi,h⟩ := matching_active he (activePairs e) (activePairs_nodup e) i' b
  refine ⟨hi,?_⟩
  rw [show (⟨i.val,hi⟩ : Fin (n/2)) = ⟨i'.val,hi⟩ from rfl,h]
  fin_cases b <;> simp [activePairs,i']

end ShortFourier.RoutingTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchMatching
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Active half-Walsh pairs on the physical padded borrowing block -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.RoutingTable

open SynchronizedBorrowing

variable {a b c r : ℕ}

/-- Serialize the fiber coordinate first and the padded column coordinate second. -/
noncomputable def rowMajor : Fin b × (Fin a ⊕ Fin c) ≃ Fin (b*(a+c)) :=
  (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv).trans finProdFinEquiv

/-- Map both members of every active half-Walsh pair to their allocated physical cells. -/
noncomputable def batchEndpoints (hr : 2*r ≤ 8*a) (har : a ≤ r) (j : Fin 15) :
    Fin 2 × Fin (size b j*r) ↪ Fin (b*(a+c)) where
  toFun p :=
    let q : Fin (size b j) × Fin r := finProdFinEquiv.symm p.2
    let cell := batchPlacement b j hr (q.1,auxiliaryLayout har (dilationAddress.symm (p.1,q.2)))
    rowMajor (cell.1, Sum.inl cell.2)
  inj' := by
    rintro ⟨u,s⟩ ⟨v,t⟩ he
    obtain ⟨⟨i,x⟩,rfl⟩ := finProdFinEquiv.surjective s
    obtain ⟨⟨i',y⟩,rfl⟩ := finProdFinEquiv.surjective t
    simp only [Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq,Sum.inl.injEq] at he
    obtain ⟨hi,hbit⟩ := Prod.mk.inj ((batchPlacement b j hr).injective (Prod.ext he.1 he.2))
    obtain ⟨hb,ht⟩ := Prod.mk.inj (dilationAddress.symm.injective ((auxiliaryLayout har).injective hbit))
    subst_vars
    rfl

/-- One arithmetic query per endpoint. The final row stride includes the padded columns. -/
noncomputable def endpointValue (start v a c r side row col : ℕ) : ℕ :=
  let raw := physicalRank start v a r row (side*r+col)
  raw%a + (a+c)*(raw/a)

theorem batchEndpoints_val (hr : 2*r ≤ 8*a) (har : a ≤ r) (j : Fin 15)
    (u : Fin 2) (i : Fin (size b j)) (x : Fin r) :
    (batchEndpoints (c := c) hr har j (u,finProdFinEquiv (i,x))).val =
      endpointValue (first b j) (size b j) a c r u.val i.val x.val := by
  let t := dilationAddress.symm (u,x)
  let cell := batchPlacement b j hr (i,auxiliaryLayout har t)
  have h := batchPlacement_rank b j hr har i t
  change cell.2.val+a*cell.1.val = _ at h
  have ht : (finSumFinEquiv t).val = u.val*r+x.val := by
    fin_cases u <;> simp [t,dilationAddress,Nat.add_comm]
  rw [ht] at h
  have hm : (cell.2.val+a*cell.1.val)%a = cell.2.val := by simp [Nat.mod_eq_of_lt cell.2.isLt]
  have hd : (cell.2.val+a*cell.1.val)/a = cell.1.val := by
    rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt cell.2.isLt),Nat.div_eq_of_lt cell.2.isLt,Nat.zero_add]
  let place (p : Fin (size b j) × Fin r) :=
    let t' := batchPlacement b j hr (p.1,auxiliaryLayout har (dilationAddress.symm (u,p.2)))
    rowMajor (c := c) (t'.1, Sum.inl t'.2)
  change (place (finProdFinEquiv.symm (finProdFinEquiv (i,x)))).val = _
  rw [Equiv.symm_apply_apply]
  change cell.2.val+(a+c)*cell.1.val = _
  rw [endpointValue,← h,hm,hd]

end ShortFourier.RoutingTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedFixedSemantics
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

noncomputable def orient {A : Type} (s : Slot A) (b : Bool) : Slot A :=
  if b then
    match s with
    | .permutation p => .permutation p.symm
    | .walsh => .walsh
    | .phase d h => .phase (fun i => star (d i)) (fun i => by simpa using h i)
  else s

end
end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPlacedMatching
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Placed butterflies on a completed physical matching

A complete routing table agrees with the placed butterflies on every active
pair. On the remaining pairs the placed operator fixes both cells.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedPair
open scoped Matrix

variable {X C J A S : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

omit [DecidableEq A] in
theorem paired_mulVec (f : A ≃ Fin 2 × S) (M : S → PairMatrix)
    (x : A → ℂ) (b : Fin 2) (s : S) :
    ((blockDiagonal M).submatrix f f *ᵥ x) (f.symm (b,s)) =
      (M s *ᵥ (fun bit => x (f.symm (bit,s)))) b := by
  rw [submatrix_mulVec_equiv]
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul, Finset.sum_ite_eq]

/-- A placement of a fixed-bit Walsh is exactly the completed matching of
Walsh gates on its labelled pairs and identity gates on all other pairs.
The match and its action are supplied by the physical routing table. -/
theorem placeWalsh_matching (f : X ≃ Fin 2 × C) (e : X × J ↪ A) (matching : Fin 2 × S ≃ A)
    (label : C × J → S) (active : S → Bool) (hs : ∀ s, active s = true ↔ s ∈ Set.range label)
    (hmatch : ∀ bit c j, matching (bit,label (c,j)) = e (f.symm (bit,c),j)) :
    placeHom e (Slot.matrix f .walsh) =
      (blockDiagonal (fun s => if active s then walsh else 1)).submatrix matching.symm matching.symm := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  funext y
  obtain ⟨⟨b,s⟩, rfl⟩ := matching.surjective y
  have hout := paired_mulVec matching.symm (fun s => if active s then walsh else 1) x b s
  simp only [Equiv.symm_symm] at hout
  rw [hout]
  by_cases on : active s = true
  · obtain ⟨⟨c,j⟩, rfl⟩ := (hs s).1 on
    rw [ite_eq_left on, hmatch, placeHom_mulVec, e.injective.extend_apply]
    change (((blockDiagonal (fun _ : C => walsh)).submatrix f f) *ᵥ _) (f.symm (b,c)) = _
    rw [paired_mulVec]
    simp only [hmatch]
  · have idle : matching (b,s) ∉ Set.range e := by
      rintro ⟨⟨u,j⟩, he⟩
      obtain ⟨⟨bit,c⟩, rfl⟩ := f.symm.surjective u
      have hpair := matching.injective ((hmatch bit c j).trans he)
      exact on ((hs s).2 ⟨(c,j), congrArg Prod.snd hpair⟩)
    rw [ite_eq_right on, Matrix.one_mulVec, placeHom_mulVec, Function.extend_apply' _ _ _ idle]

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRoutedWalsh
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.SynchronizedLayers.ScheduleProgram.readBlock_serialize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit routing of active and idle Walsh pairs

A completed matching labels every physical cell by a bit and a pair number.
The eight slots below apply a Walsh butterfly on each active pair and the
identity on every idle pair. The three intervening phase tables use only
eighth roots of unity.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.RoutedWalsh

open Matrix SynchronizedLayers SynchronizedPair

noncomputable section

variable {A S : Type}

/-- Diagonal entry used at physical bit and pair address in each of the three rounds. -/
noncomputable def table (active : S → Bool) (j : Fin 3) (x : Fin 2 × S) : ℂ :=
  if active x.2 then 1 else identityTable ⟨2 * j.val + x.1.val, by omega⟩

theorem table_norm (active : S → Bool) (j : Fin 3) (x : Fin 2 × S) :
    ‖table active j x‖ = 1 := by
  unfold table
  split <;> simp [identityTable_norm]

theorem pair_diagonal (active : S → Bool) (j : Fin 3) (s : S) :
    diagonal (fun b => table active j (b,s)) =
      SynchronizedPair.diag (table active j (0,s)) (table active j (1,s)) := by
  ext b c
  fin_cases b <;> fin_cases c <;> simp [SynchronizedPair.diag]

theorem pair_product (active : S → Bool) (s : S) :
    (if active s then walsh else 1) =
      walsh * diagonal (fun b => table active 0 (b,s)) *
        walsh * diagonal (fun b => table active 1 (b,s)) *
        walsh * diagonal (fun b => table active 2 (b,s)) := by
  by_cases h : active s = true
  · simp [h, table, walsh_sq]
  · have hp (j : Fin 3) :
        diagonal (fun b => table active j (b,s)) =
          SynchronizedPair.diag (identityTable ⟨2 * j.val, by omega⟩)
            (identityTable ⟨2 * j.val + 1, by omega⟩) := by
      rw [pair_diagonal]
      simp [table, h]
    simp only [h, hp]
    exact identityTable_word

theorem layered [Fintype S] [DecidableEq S] (active : S → Bool) :
    let H := blockDiagonal fun _ : S => walsh
    blockDiagonal (fun s => if active s then walsh else 1) =
      H * diagonal (table active 0) * H * diagonal (table active 1) * H * diagonal (table active 2) := by
  dsimp only
  have h (j : Fin 3) : diagonal (table active j) =
      blockDiagonal (fun s => diagonal (fun b => table active j (b,s))) :=
    (blockDiagonal_diagonal (fun s (b : Fin 2) => table active j (b,s))).symm
  simp only [h, ← blockDiagonal_mul]
  exact congrArg blockDiagonal (funext (pair_product active))

/-- Eight physical slots, written in matrix multiplication order. -/
noncomputable def code (bits : A ≃ Fin 2 × S) (matching : Fin 2 × S ≃ A) (active : S → Bool) : List (Slot A) :=
  let route := matching.symm.trans bits.symm
  let D (j : Fin 3) : Slot A := .phase (table active j ∘ bits) (fun x => table_norm active j (bits x))
  [.permutation route, .walsh, D 0, .walsh, D 1, .walsh, D 2, .permutation route.symm]

@[simp] theorem code_kinds (bits : A ≃ Fin 2 × S) (matching : Fin 2 × S ≃ A) (active : S → Bool) :
    (code bits matching active).map Slot.kind =
      [.permutation,.walsh,.diagonal,.walsh,.diagonal,.walsh,.diagonal,.permutation] := rfl

@[simp] theorem code_length (bits : A ≃ Fin 2 × S) (matching : Fin 2 × S ≃ A) (active : S → Bool) :
    (code bits matching active).length = 8 := rfl

theorem code_prod [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    (bits : A ≃ Fin 2 × S) (matching : Fin 2 × S ≃ A) (active : S → Bool) :
    ((code bits matching active).map (Slot.matrix bits)).prod =
      (blockDiagonal (fun s => if active s then walsh else 1)).submatrix matching.symm matching.symm := by
  let M := blockDiagonal (fun s => if active s then walsh else 1)
  let H := blockDiagonal (fun _ : S => walsh)
  let route := matching.symm.trans bits.symm
  let E := reindexRingEquiv ℂ bits.symm
  have hD (j : Fin 3) : E (diagonal (table active j)) = diagonal (table active j ∘ bits) := by
    ext x y
    change diagonal (table active j) (bits x) (bits y) = _
    simp [diagonal_apply]
  have he : E M = E H * diagonal (table active 0 ∘ bits) *
      E H * diagonal (table active 1 ∘ bits) * E H * diagonal (table active 2 ∘ bits) := by
    have h := congrArg E (layered active)
    simpa only [map_mul, hD] using h
  have hc : route.toPEquiv.toMatrix * E M * route.symm.toPEquiv.toMatrix =
      M.submatrix matching.symm matching.symm := by
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext x y
    change M (bits (route x)) (bits (route y)) = _
    simp [route]
  rw [he] at hc
  simpa [code, Slot.matrix, route, E, H, M, Matrix.mul_assoc] using hc

end

end ShortFourier.RoutedWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPlacedRoutes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Eight-slot lowering of a placed batch butterfly

The routing table begins with the two endpoints of every placed pair, in the
given enumeration. Its suffix pairs up all remaining cells in physical order.
The corresponding eight-slot word acts by all the placed butterflies at once.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.RoutedWalsh

variable {X J C A : Type} {m n : ℕ}
  (f : X ≃ Fin 2 × C) (e : X × J ↪ A) (rank : A ≃ Fin n) (labels : C × J ≃ Fin m)

/-- Physical endpoint at a given bit and active-pair number. -/
noncomputable def endpoints : Fin 2 × Fin m ↪ Fin n where
  toFun p := rank (e (f.symm (p.1, (labels.symm p.2).1), (labels.symm p.2).2))
  inj' := by
    rintro ⟨b,q⟩ ⟨b',q'⟩ h
    have hp := e.injective (rank.injective h)
    have hb := f.symm.injective (congrArg Prod.fst hp)
    have hbit : b = b' := congrArg (fun x : Fin 2 × C => x.1) hb
    have hc : (labels.symm q).1 = (labels.symm q').1 := congrArg (fun x : Fin 2 × C => x.2) hb
    have hj : (labels.symm q).2 = (labels.symm q').2 := congrArg (fun x : X × J => x.2) hp
    exact Prod.ext hbit (labels.symm.injective (Prod.ext hc hj))

include f e rank labels in
theorem enough_pairs : m ≤ n / 2 := by
  have hc := Fintype.card_le_of_embedding (endpoints f e rank labels)
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  omega

/-- The label of an active pair in the completed table of all physical pairs. -/
noncomputable def pairNumber (q : C × J) : Fin (n / 2) :=
  Fin.castLE (enough_pairs f e rank labels) (labels q)

/-- The complete matching used by the endpoint-list routing program. -/
noncomputable def routeMatching (he : Even n) : Fin 2 × Fin (n / 2) ≃ A :=
  let E := endpoints f e rank labels
  (RoutingTable.matching he (RoutingTable.activePairs E) (RoutingTable.activePairs_nodup E)).trans rank.symm

theorem routeMatching_active (he : Even n) (bit : Fin 2) (c : C) (j : J) :
    routeMatching f e rank labels he (bit, pairNumber f e rank labels (c,j)) =
      e (f.symm (bit,c),j) := by
  let E := endpoints f e rank labels
  obtain ⟨hi,h⟩ := RoutingTable.pairAt E he bit (labels (c,j))
  change rank.symm (RoutingTable.matching he (RoutingTable.activePairs E) (RoutingTable.activePairs_nodup E)
    (bit, ⟨(labels (c,j)).val,hi⟩)) = _
  rw [h]
  change rank.symm (rank (e (f.symm (bit,(labels.symm (labels (c,j))).1),
    (labels.symm (labels (c,j))).2))) = _
  simp

/-- The active part of the completed matching occupies precisely its numeric prefix. -/
theorem active_iff_range (s : Fin (n / 2)) :
    decide (s.val < m) = true ↔ s ∈ Set.range (pairNumber f e rank labels) := by
  rw [decide_eq_true_eq]
  constructor
  · intro hs
    exact ⟨labels.symm ⟨s.val, hs⟩, Fin.ext (by simp [pairNumber])⟩
  · rintro ⟨q,rfl⟩
    exact (labels q).isLt

/-- The route, three fixed-bit Walsh/phase rounds, and return route. -/
noncomputable def routingCode (bits : A ≃ Fin 2 × Fin (n / 2))
    (f : X ≃ Fin 2 × C) (e : X × J ↪ A) (rank : A ≃ Fin n) (labels : C × J ≃ Fin m)
    (he : Even n) : List (Slot A) :=
  code bits (routeMatching f e rank labels he) (fun s => decide (s.val < m))

@[simp] theorem routingCode_length (bits : A ≃ Fin 2 × Fin (n / 2)) (he : Even n) :
    (routingCode bits f e rank labels he).length = 8 := rfl

/-- The actual placement matrix, with the identity on every unused cell, is the
product of the explicit eight slots computed from its endpoint table. -/
theorem routingCode_prod [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
    (bits : A ≃ Fin 2 × Fin (n / 2))
    (f : X ≃ Fin 2 × C) (e : X × J ↪ A) (rank : A ≃ Fin n) (labels : C × J ≃ Fin m)
    (he : Even n) :
    ((routingCode bits f e rank labels he).map (Slot.matrix bits)).prod =
      placeHom e (Slot.matrix f .walsh) := by
  rw [routingCode, code_prod]
  exact (placeWalsh_matching f e (routeMatching f e rank labels he) (pairNumber f e rank labels)
    (fun s => decide (s.val < m)) (active_iff_range f e rank labels)
    (routeMatching_active f e rank labels he)).symm

end ShortFourier.RoutedWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPlacementRelabel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relabelling a parallel placement at its two boundaries -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix

variable {X Y J A P : Type}

/-- The local and physical address equivalences compose directly with an injective placement. -/
noncomputable def placementRelabel (f : X ≃ Y) (g : A ≃ P) (e : Y × J ↪ P) : X × J ↪ A :=
  ((f.prodCongr (Equiv.refl J)).toEmbedding.trans e).trans g.symm.toEmbedding

theorem placementRelabel_apply (f : X ≃ Y) (g : A ≃ P) (e : Y × J ↪ P) (x : X) (j : J) :
    placementRelabel f g e (x,j) = g.symm (e (f x,j)) := rfl

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]

/-- Conjugating the source and the target of a placed gate simply relabels its embedding. -/
theorem placeHom_relabel (f : X ≃ Y) (g : A ≃ P) (e : Y × J ↪ P) (U : Matrix X X ℂ) :
    (placeHom e (U.submatrix f.symm f.symm)).submatrix g g = placeHom (placementRelabel f g e) U := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  funext y
  rw [submatrix_mulVec_equiv]
  change ((placeHom e (U.submatrix f.symm f.symm)) *ᵥ (x ∘ g.symm)) (g y) =
      (placeHom (placementRelabel f g e) U *ᵥ x) y
  by_cases h : g y ∈ Set.range e
  · obtain ⟨⟨p,j⟩, hp⟩ := h
    obtain ⟨u,rfl⟩ := f.surjective p
    have hy : y = placementRelabel f g e (u,j) := g.injective (by simpa [placementRelabel_apply] using hp.symm)
    rw [hy, placeHom_mulVec U, (placementRelabel f g e).injective.extend_apply, placementRelabel_apply,
      g.apply_symm_apply, placeHom_mulVec, e.injective.extend_apply, submatrix_mulVec_equiv]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.symm_symm, placementRelabel_apply]
    rfl
  · have h' : y ∉ Set.range (placementRelabel f g e) := by
      rintro ⟨⟨p,j⟩, rfl⟩
      exact h ⟨(f p,j), by simp [placementRelabel_apply]⟩
    rw [placeHom_mulVec, Function.extend_apply' _ _ _ h, placeHom_mulVec, Function.extend_apply' _ _ _ h']
    simp

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchPlacement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical endpoints for a typed block instruction

The routing prefix uses the spectator fiber as its major index and the
within-half column as its minor index. Its endpoint numbers are precisely
the borrowing algorithm's padded row-major addresses.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open Matrix SynchronizedBorrowing AxisWord
noncomputable section

variable {m : ℕ} (a c k : Fin m → ℕ) [∀ i, NeZero (a i)]
  (spectator : ∀ i, Spectators a c i ≃ Fin (Fintype.card (Spectators a c i)))
  (har : ∀ i, a i ≤ 2 ^ k i) (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * a i)

noncomputable abbrev Address := ∀ i, BlockAxis a c i
noncomputable abbrev fiberCount (i : Fin m) := Fintype.card (Spectators a c i)

/-- Rank in the axis-specific order used for constructing a borrowing batch. -/
noncomputable def axisRank (i : Fin m) : Address a c ≃ Fin (fiberCount a c i * (a i + c i)) :=
  (axisLayout a c spectator i).trans RoutingTable.rowMajor

include spectator in
theorem axisRank_card (i : Fin m) : fiberCount a c i * (a i + c i) = Fintype.card (Address a c) := by
  simpa using (Fintype.card_congr (axisRank a c spectator i)).symm

/-- All axes of this block have the same set of physical addresses. -/
noncomputable def blockRank (i : Fin m) : Address a c ≃ Fin (Fintype.card (Address a c)) :=
  (axisRank a c spectator i).trans (finCongr (axisRank_card a c spectator i))

/-- Within a batch first enumerate spectator fibers, then the column within a half. -/
noncomputable def pairLabels (i : Fin m) (b : Fin 15) :
    (Fin (2 ^ k i) × Fin (size (fiberCount a c i) b)) ≃ Fin (size (fiberCount a c i) b * 2 ^ k i) :=
  (Equiv.prodComm ..).trans finProdFinEquiv

/-- Embedding used by all opcodes of this batch, in the block's actual address type. -/
noncomputable def batchEmbedding (i : Fin m) (b : Fin 15) :
    Ambient (k i) × Fin (size (fiberCount a c i) b) ↪ Address a c :=
  placementRelabel (auxiliaryLayout (har i)) (axisLayout a c spectator i) (batchCells (hborrow i) b)

/-- The full matching table emitted by the numeric endpoint program starts
with exactly the endpoints used to lower the placed Walsh opcode. -/
theorem endpoints_apply (i : Fin m) (b : Fin 15) (u : Fin 2)
    (j : Fin (size (fiberCount a c i) b)) (v : Fin (2 ^ k i)) :
    (RoutedWalsh.endpoints dilationAddress (batchEmbedding a c k spectator har hborrow i b)
      (blockRank a c spectator i) (pairLabels a c k i b) (u,finProdFinEquiv (j,v))).val =
      RoutingTable.endpointValue (first (fiberCount a c i) b) (size (fiberCount a c i) b)
        (a i) (c i) (2 ^ k i) u.val j.val v.val := by
  rw [← RoutingTable.batchEndpoints_val (hborrow i) (har i) b u j v]
  simp [RoutedWalsh.endpoints, blockRank, axisRank, placementRelabel_apply, pairLabels,
    batchEmbedding, RoutingTable.batchEndpoints, batchCells]
  rfl

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPlacedSlots
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Placed permutation and phase slots

Each occupied cell uses the permutation or phase of its local coordinate. Every
cell outside the placement stays fixed, with phase one.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix

variable {X J A : Type} [Fintype X] [Fintype J] [DecidableEq A]

/-- Apply the same permutation in each placed fiber. -/
noncomputable def placedSlotPermutation (e : X × J ↪ A) (p : Equiv.Perm X) : Equiv.Perm A :=
  Equiv.Perm.viaFintypeEmbedding (p.prodCongr (Equiv.refl J)) e

@[simp] theorem placedSlotPermutation_apply (e : X × J ↪ A) (p : Equiv.Perm X) (x : X) (j : J) :
    placedSlotPermutation e p (e (x, j)) = e (p x, j) := by
  exact Equiv.Perm.viaFintypeEmbedding_apply_image (p.prodCongr (Equiv.refl J)) e (x, j)

theorem placedSlotPermutation_outside (e : X × J ↪ A) (p : Equiv.Perm X) {u : A}
    (hu : u ∉ Set.range e) : placedSlotPermutation e p u = u :=
  Equiv.Perm.viaFintypeEmbedding_apply_notMem_range (p.prodCongr (Equiv.refl J)) e hu

/-- Read the local phase at the unique preimage, with unit phase on spare cells. -/
noncomputable def placedSlotPhase (e : X × J ↪ A) (d : X → ℂ) (u : A) : ℂ :=
  if h : u ∈ Set.range e then d (e.toEquivRange.symm ⟨u, h⟩).1 else 1

@[simp] theorem placedSlotPhase_apply (e : X × J ↪ A) (d : X → ℂ) (x : X) (j : J) :
    placedSlotPhase e d (e (x, j)) = d x := by
  simp [placedSlotPhase]

theorem placedSlotPhase_outside (e : X × J ↪ A) (d : X → ℂ) {u : A} (hu : u ∉ Set.range e) :
    placedSlotPhase e d u = 1 := by simp [placedSlotPhase, hu]

theorem placedSlotPhase_norm (e : X × J ↪ A) (d : X → ℂ) (hd : ∀ x, ‖d x‖ = 1) (u : A) :
    ‖placedSlotPhase e d u‖ = 1 := by
  by_cases hu : u ∈ Set.range e
  · obtain ⟨⟨x, j⟩, rfl⟩ := hu
    simp [hd]
  · simp [placedSlotPhase_outside _ _ hu]

variable [Fintype A] [DecidableEq X] [DecidableEq J] {S : Type} [DecidableEq S]

/-- The physical permutation slot acts as the placed permutation matrix. -/
theorem placedSlotPermutation_matrix (e : X × J ↪ A) (bits : A ≃ Fin 2 × S) (p : Equiv.Perm X) :
    Slot.matrix bits (.permutation (placedSlotPermutation e p)) = placeHom e p.toPEquiv.toMatrix := by
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  funext u
  change ((placedSlotPermutation e p).toPEquiv.toMatrix *ᵥ z) u = _
  rw [PEquiv.toMatrix_toPEquiv_mulVec, placeHom_mulVec]
  change z (placedSlotPermutation e p u) = _
  by_cases hu : u ∈ Set.range e
  · obtain ⟨⟨x, j⟩, rfl⟩ := hu
    rw [e.injective.extend_apply, placedSlotPermutation_apply, PEquiv.toMatrix_toPEquiv_mulVec]
    rfl
  · rw [Function.extend_apply' _ _ _ hu, placedSlotPermutation_outside _ _ hu]

/-- The physical phase slot acts as the placed diagonal matrix. -/
theorem placedSlotPhase_matrix (e : X × J ↪ A) (bits : A ≃ Fin 2 × S) (d : X → ℂ)
    (hd : ∀ x, ‖d x‖ = 1) :
    Slot.matrix bits (.phase (placedSlotPhase e d) (placedSlotPhase_norm e d hd)) =
      placeHom e (diagonal d) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  funext u
  change (diagonal (placedSlotPhase e d) *ᵥ z) u = _
  rw [mulVec_diagonal, placeHom_mulVec]
  by_cases hu : u ∈ Set.range e
  · obtain ⟨⟨x, j⟩, rfl⟩ := hu
    rw [e.injective.extend_apply, placedSlotPhase_apply, mulVec_diagonal]
  · rw [Function.extend_apply' _ _ _ hu, placedSlotPhase_outside _ _ hu, one_mul]

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchDecode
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

noncomputable def direct {X J A : Type} [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J] [DecidableEq A]
    (e : X × J ↪ A) : Slot X → Slot A
  | .permutation p => .permutation (placedSlotPermutation e p)
  | .phase d h => .phase (placedSlotPhase e d) (placedSlotPhase_norm e d h)
  | .walsh => .walsh

theorem direct_matrix {X J A S C : Type} [Fintype X] [Fintype J] [Fintype A]
    [DecidableEq X] [DecidableEq J] [DecidableEq A] [DecidableEq S] [DecidableEq C]
    (e : X × J ↪ A) (bits : A ≃ Fin 2 × S) (f : X ≃ Fin 2 × C) (s : Slot X) (hs : s ≠ .walsh) :
    (direct e s).matrix bits = placeHom e (s.matrix f) := by
  cases s with
  | permutation p => exact placedSlotPermutation_matrix e bits p
  | phase d h => exact placedSlotPhase_matrix e bits d h
  | walsh => exact (hs rfl).elim

variable {m : ℕ} (a c k : Fin m → ℕ) [∀ i, NeZero (a i)]
  (spectator : ∀ i, Spectators a c i ≃ Fin (Fintype.card (Spectators a c i)))
  (har : ∀ i, a i ≤ 2 ^ k i) (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * a i)
  (bits : Address a c ≃ Fin 2 × Fin (Fintype.card (Address a c)/2)) (he : Even (Fintype.card (Address a c)))

/-- Slots of a routed batch butterfly in the opcode generator's order. -/
noncomputable def walshSlots (i : Fin m) (b : Fin 15) : List (Slot (Address a c)) :=
  RoutedWalsh.routingCode bits dilationAddress (batchEmbedding a c k spectator har hborrow i b)
    (blockRank a c spectator i) (pairLabels a c k i b) he

/-- Full physical matching induced by the completed endpoint table. -/
noncomputable def completeMatching (i : Fin m) (b : Fin 15) : Fin 2 × Fin (Fintype.card (Address a c)/2) ≃ Address a c :=
  RoutedWalsh.routeMatching dilationAddress (batchEmbedding a c k spectator har hborrow i b)
    (blockRank a c spectator i) (pairLabels a c k i b) he

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPlacedPermutation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Address tables for permutation slots in a borrowing batch

A physical row and column determine the local fiber and temporary rank on an
occupied cell. After permuting that rank, quotient and remainder convert the
new primary-cell address back to its physical coordinates. All padding and
unused cells keep their original address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open Matrix SynchronizedBorrowing
variable {a b c r : ℕ}

/-- Raw source coordinates read by one permutation slot. -/
noncomputable def placedPermTarget (start v a r : ℕ) (f : ℕ → ℕ) (row col : ℕ) : ℕ × ℕ :=
  if col < a then
    match lookupRank start v a r (row*a+col) with
    | none => (row,col)
    | some (i,t) =>
      let x := physicalRank start v a r i (f t)
      (x/a,x%a)
  else (row,col)

/-- The physical row index and the padded column index. -/
noncomputable def cellCoordinates (p : Fin b × (Fin a ⊕ Fin c)) : ℕ × ℕ :=
  (p.1.val,(finSumFinEquiv p.2).val)

theorem placedPermTarget_lookup (j : Fin 15) (f : ℕ → ℕ)
    (p : Fin b × (Fin a ⊕ Fin c)) :
    placedPermTarget (first b j) (size b j) a r f (cellCoordinates p).1 (cellCoordinates p).2 =
      match cellLookup r j p with
      | none => cellCoordinates p
      | some (i,t) =>
        let x := physicalRank (first b j) (size b j) a r i (f t)
        (x/a,x%a) := by
  unfold placedPermTarget cellLookup cellCoordinates
  by_cases h : (finSumFinEquiv p.2).val < a <;> simp [h]

theorem fullBatchCells_coordinates (hr : 2*r ≤ 8*a) (j : Fin 15)
    (q : (Fin a ⊕ Fin (2*r-a)) × Fin (size b j)) :
    let x := physicalRank (first b j) (size b j) a r q.2.val (finSumFinEquiv q.1).val
    cellCoordinates (fullBatchCells (c := c) hr j q) = (x/a,x%a) := by
  let t := batchPlacement b j hr (q.2,q.1)
  have h : t.2.val + a * t.1.val = _ :=
    placement_rank (batchFits b j) (show size b j ≤ b/8 from min_le_left _ _) hr q.2 q.1
  have ha := Nat.zero_lt_of_lt t.2.isLt
  change (t.1.val, t.2.val) = (_, _)
  rw [← h]
  simp [Nat.add_mul_div_left, ha, Nat.div_eq_of_lt t.2.isLt, Nat.mod_eq_of_lt t.2.isLt]

/-- Copies of the local permutation on occupied fibers, extended by the
identity on every other physical cell. -/
noncomputable def placedPermutation (hr : 2*r ≤ 8*a) (j : Fin 15)
    (e : Equiv.Perm (Fin a ⊕ Fin (2*r-a))) : Equiv.Perm (Fin b × (Fin a ⊕ Fin c)) :=
  Equiv.Perm.viaFintypeEmbedding (e.prodCongr (Equiv.refl _)) (fullBatchCells hr j)

/-- The raw query enumerates the source coordinate of the placed permutation. -/
theorem placedPermutation_coordinates (ha : 0 < a) (har : a ≤ r) (hr : 2*r ≤ 8*a)
    (j : Fin 15) (e : Equiv.Perm (Fin a ⊕ Fin (2*r-a))) (f : ℕ → ℕ)
    (hf : ∀ t, f (finSumFinEquiv t).val = (finSumFinEquiv (e t)).val)
    (p : Fin b × (Fin a ⊕ Fin c)) :
    cellCoordinates (placedPermutation hr j e p) =
      placedPermTarget (first b j) (size b j) a r f (cellCoordinates p).1 (cellCoordinates p).2 := by
  rw [placedPermTarget_lookup]
  by_cases hp : p ∈ Set.range (fullBatchCells hr j)
  · obtain ⟨q,rfl⟩ := hp
    rw [cellLookup_placed ha har, placedPermutation, Equiv.Perm.viaFintypeEmbedding_apply_image]
    rcases q with ⟨t,i⟩
    simpa only [hf, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply] using
      fullBatchCells_coordinates (c := c) hr j (e t,i)
  · rw [(cellLookup_eq_none_iff ha har hr j p).mpr hp, placedPermutation,
      Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hp]

/-- A row of the batch matrix reads the permuted physical cell. -/
theorem placedPermutation_mulVec (hr : 2*r ≤ 8*a) (j : Fin 15)
    (e : Equiv.Perm (Fin a ⊕ Fin (2*r-a))) (x : Fin b × (Fin a ⊕ Fin c) → ℂ)
    (p : Fin b × (Fin a ⊕ Fin c)) :
    (batchMatrix hr j e.toPEquiv.toMatrix *ᵥ x) p = x (placedPermutation hr j e p) := by
  change (placeHom (fullBatchCells hr j) _ *ᵥ x) p = _
  rw [placeHom_mulVec]
  by_cases hp : p ∈ Set.range (fullBatchCells hr j)
  · obtain ⟨q,rfl⟩ := hp
    rw [(fullBatchCells hr j).injective.extend_apply, placedPermutation,
      Equiv.Perm.viaFintypeEmbedding_apply_image]
    rcases q with ⟨t,i⟩
    simp [mulVec, dotProduct, PEquiv.toMatrix_apply]
  · rw [Function.extend_apply' _ _ _ hp, placedPermutation,
      Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hp]

theorem placedPermutation_matrix (hr : 2*r ≤ 8*a) (j : Fin 15)
    (e : Equiv.Perm (Fin a ⊕ Fin (2*r-a))) :
    batchMatrix (b := b) (c := c) hr j e.toPEquiv.toMatrix =
      (placedPermutation hr j e).toPEquiv.toMatrix := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  funext p
  rw [placedPermutation_mulVec]
  simp [mulVec, dotProduct, PEquiv.toMatrix_apply]

/-- Transport the two-half permutation into the active/borrowed indexing. -/
noncomputable def borrowedPermutation (har : a ≤ r) (e : Equiv.Perm (Fin r ⊕ Fin r)) :
    Equiv.Perm (Fin a ⊕ Fin (2*r-a)) :=
  (auxiliaryLayout har).permCongr e

theorem borrowedPermutation_rank (har : a ≤ r) (e : Equiv.Perm (Fin r ⊕ Fin r)) (f : ℕ → ℕ)
    (hf : ∀ t, f (finSumFinEquiv t).val = (finSumFinEquiv (e t)).val)
    (t : Fin a ⊕ Fin (2*r-a)) :
    f (finSumFinEquiv t).val = (finSumFinEquiv (borrowedPermutation har e t)).val := by
  obtain ⟨t,rfl⟩ := (auxiliaryLayout har).surjective t
  simpa [borrowedPermutation, Equiv.permCongr_apply, auxiliaryLayout] using hf t

theorem borrowedPermutation_matrix (har : a ≤ r) (e : Equiv.Perm (Fin r ⊕ Fin r)) :
    (e.toPEquiv.toMatrix (α := ℂ)).submatrix (auxiliaryLayout har).symm (auxiliaryLayout har).symm =
      (borrowedPermutation har e).toPEquiv.toMatrix := by
  ext x y
  simp only [submatrix_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff,
    borrowedPermutation, Equiv.permCongr_apply, Equiv.eq_symm_apply]

theorem placedHalfPermutation_matrix (har : a ≤ r) (hr : 2*r ≤ 8*a) (j : Fin 15)
    (e : Equiv.Perm (Fin r ⊕ Fin r)) :
    batchMatrix (b := b) (c := c) hr j
      (e.toPEquiv.toMatrix.submatrix (auxiliaryLayout har).symm (auxiliaryLayout har).symm) =
      (placedPermutation hr j (borrowedPermutation har e)).toPEquiv.toMatrix := by
  rw [borrowedPermutation_matrix, placedPermutation_matrix]

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBlockPermutationQuery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical source ranks for the block permutation slots

A permutation instruction uses the current axis as its column and the spectator
tuple as its row. The arithmetic query acts on flat row-major ranks in that
layout, including active fibers, borrowed workspace and padding.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open Matrix IntegerMultiplication Code Strip Staff SynchronizedBorrowing AxisWord

/-- Split out the selected axis field, apply its placed address query, and
reinsert the resulting field into the original packed address. -/
noncomputable def packedTarget (low stride start v a r : ℕ) (f : ℕ → ℕ) (index : ℕ) : ℕ :=
  let dest := placedPermTarget start v a r f (FieldSplit.row low stride index) (FieldSplit.col low stride index)
  FieldSplit.join low stride dest.1 dest.2

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRoutingProgram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial tape programs for both local pair routing tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.RoutingTable

open IntegerMultiplication IntegerMultiplication.Code

section Generic
variable {A : Type} [Codec A] [DecidableEq A] [Inhabited A]

noncomputable def hits (p : A × A) : List Bool := if p.1 = p.2 then [true] else []

noncomputable def idleRow (p : List A × A) : List A := if p.2 ∈ p.1 then [] else [p.2]

end Generic

theorem map_endpoints {A B : Type} (f : A → B) (ps : List (A × A)) :
    endpoints (ps.map (Prod.map f f)) = (endpoints ps).map f := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (fun l => f p.1 :: f p.2 :: l) ih

theorem map_complete {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B}
    (hf : Function.Injective f) (cells : List A) (ps : List (A × A)) :
    complete (cells.map f) (ps.map (Prod.map f f)) = (complete cells ps).map f := by
  unfold complete
  rw [map_endpoints, List.map_append]
  congr 1
  induction cells with
  | nil => rfl
  | cons a cells ih =>
    have hm : (f a ∈ (endpoints ps).map f) ↔ a ∈ endpoints ps := by
      simp [hf.eq_iff]
    simp only [List.map_cons,List.filter_cons]
    by_cases ha : a ∈ endpoints ps
    · rw [ite_eq_right (by simpa using hm.mpr ha),ite_eq_right (by simpa using ha),ih]
    · rw [ite_eq_left (by simpa using mt hm.mp ha),ite_eq_left (by simpa using ha),List.map_cons,ih]

end ShortFourier.RoutingTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchRouteRead
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numeric rows for the decoded outward and return block permutations -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication.Code SynchronizedBorrowing AxisWord
noncomputable section

variable {m : ℕ} (a c k : Fin m → ℕ) [∀ i, NeZero (a i)]
  (spectator : ∀ i, Spectators a c i ≃ Fin (Fintype.card (Spectators a c i)))
  (har : ∀ i, a i ≤ 2 ^ k i) (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * a i)
  (he : Even (Fintype.card (Address a c)))

/-- Packed position in the completed table, with the side as the low bit. -/
noncomputable def interleave {n : ℕ} (hn : Even n) : Fin 2 × Fin (n/2) ≃ Fin n :=
  (Equiv.prodComm ..).trans (finProdFinEquiv.trans (finCongr (by obtain ⟨t, ht⟩ := hn; omega)))

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPhysicalRouting
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Translating a completed borrowing route to original block address order

The two sides of an active/idle routing table have different layouts. One side
interleaves the bit and pair number. The other side is the axis-peeled borrowing
address. Each source/destination pair is translated to the original physical
block address before the tape compiler reads it.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open SynchronizedBlocks ShortFourier IntegerMultiplication IntegerMultiplication.Code

variable {k L : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k L box)
  [∀ i, NeZero (modulus box i)] (j : Fin (box.length/4))

noncomputable abbrev blockModulus (i : Fin (count j)) := modulus box (axis j i)
noncomputable abbrev blockPadding (i : Fin (count j)) := padding box (axis j i)

include hb in
omit [∀ i, NeZero (modulus box i)] in
theorem radix_width (i : Fin (count j)) : blockFieldRadix box j i = blockModulus j i + blockPadding j i :=
  (Nat.add_sub_of_le (hb.axisBounds _ (List.get_mem box (axis j i))).2.2.2).symm

/-- Undo row-major peeling in the generated raw table. -/
theorem physicalRank_unpeel (i : Fin (count j)) (x : BlockAddress (BoxAxis box) j) :
    let p := CRT.«prefix» (blockFieldRadix box j) i
    let m := blockFieldRadix box j i
    let raw := (BatchWord.blockRank (blockModulus j) (blockPadding j) (blockSpectators hb j) i x).val
    FieldSplit.join p m (raw/m) (raw%m) = (blockAddressRank hb j x).val := by
  let addr := BatchWord.axisLayout (blockModulus j) (blockPadding j) (blockSpectators hb j) i
  let m := blockModulus j i + blockPadding j i
  let u := addr x
  let col := (finSumFinEquiv u.2).val
  have hc : col < m := (finSumFinEquiv u.2).isLt
  have hm : 0 < m := Nat.zero_lt_of_lt hc
  have hi := blockAxisLayout_inverse hb j i (addr x)
  change (blockAddressRank hb j (addr.symm (addr x))).val =
    FieldSplit.join _ (blockFieldRadix box j i) u.1.val col at hi
  rw [Equiv.symm_apply_apply] at hi
  dsimp only
  rw [radix_width hb j i] at hi ⊢
  change FieldSplit.join _ m ((col+m*u.1.val)/m) ((col+m*u.1.val)%m) = _
  rw [Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt hc,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
  exact hi.symm

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBlockPermutationTable
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Complete permutation tables for direct block opcodes

The table builder enumerates every packed address of one small block. It
returns the graph in the most-significant-bit-first format consumed by the
Beneš compiler. The extent and the number of addresses are supplied in unary.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication Code Strip Staff Carry AxisWord

theorem rounded_radius (r : ℕ) : 2 ^ Nat.clog 2 r ≤ 2 * (r + 1) := by
  by_cases h : 1 < r
  · have hp := Nat.pow_pred_clog_lt_self (b := 2) (by decide) h
    have hn := Nat.clog_pos (b := 2) (by decide) h
    calc
      _ = 2 ^ (Nat.clog 2 r).pred * 2 := by
        rw [← pow_succ]
        exact congrArg (fun t : ℕ => 2^t) (Nat.succ_pred_eq_of_pos hn).symm
      _ ≤ _ := by omega
  · interval_cases r <;> decide

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridInstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing a given synchronized phase gate on its physical block -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff BoxFin SynchronizedBlocks SynchronizedBorrowing
open ShortFourier ShortFourier.BatchWord ShortFourier.AxisWord

variable {k l : ℕ} {b : List (ℕ × ℕ)}

/-- The number of spectator rows can be computed by division of the two
padded sizes read from the header. -/
theorem blockSpectatorQuotient (hb : BoxShape.Valid k l b) [∀ i, NeZero (BoxFin.modulus b i)]
    (j : Fin (b.length/4)) (t : Fin (count j)) :
    Fintype.card (Spectators (fun u => BoxFin.modulus b (axis j u)) (fun u => padding b (axis j u)) t) =
      blockRadix b j / blockFieldRadix b j t := by
  have hr : BoxFin.modulus b (axis j t) + padding b (axis j t) = blockFieldRadix b j t :=
    Nat.add_sub_of_le (hb.axisBounds _ (List.get_mem b (axis j t))).2.2.2
  rw [← spectator_mul_axis hb j t, hr]
  exact (Nat.mul_div_cancel _ (Nat.two_pow_pos _)).symm

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationDirectoryOffsets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical bit positions of the emitted permutation headers

Directory order follows increasing significance of the packed physical blocks.
Within one Beneš word, port zero is the block's most significant bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.FieldDirectory

/-- All local most-significant-first ports enumerate the global least-significant-first
bit positions bijectively, for any family of widths with the specified total. -/
noncomputable def finitePort {d k : ℕ} (w : Fin d → ℕ) (total : ∑ j, w j = k) :
    ((j : Fin d) × Fin (w j)) ≃ Fin k :=
  (Equiv.sigmaCongrRight (fun _ => Fin.revPerm)).trans (finSigmaFinEquiv.trans (finCongr total))

@[simp] theorem finitePort_val {d k : ℕ} (w : Fin d → ℕ) (total : ∑ j, w j = k)
    (j : Fin d) (i : Fin (w j)) : (finitePort w total ⟨j,i⟩).val = position w j i := by
  change (finSigmaFinEquiv (⟨j,i.rev⟩ : (u : Fin d) × Fin (w u))).val = _
  rw [finSigmaFinEquiv_apply]
  change (∑ u : Fin j.val, w (Fin.castLE j.isLt.le u)) + i.rev.val = _
  unfold position
  apply congrArg (_ + ·)
  rw [Fin.val_rev]
  omega

end Benes.FieldDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PermutationLayoutPorts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Field-port coordinates in the physical binary address -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin
open IntegerMultiplication IntegerMultiplication.Adic

variable {box : List (ℕ × ℕ)} {k L : ℕ} (hb : BoxShape.Valid k L box) (hd : 4 ≤ box.length)

/-- The local Beneš field ports cover the complete tape address, with MSB order
inside a field and increasing bit offsets between fields. -/
noncomputable def packedPort : (Σ j : Fin (box.length/4), Fin (physicalWidth (box := box) j)) ≃ Fin k :=
  Benes.FieldDirectory.finitePort _ (sum_physicalWidth hb hd)

theorem packedPort_val (j : Fin (box.length/4)) (r : Fin (physicalWidth (box := box) j)) :
    (packedPort hb hd ⟨j,r⟩).val =
      blockOffset (box := box) j + (physicalWidth (box := box) j-1-r.val) :=
  Benes.FieldDirectory.finitePort_val _ _ j r

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridTask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tape cost of signed complex fixed-point multiplication

The physical short-word multiplier takes positive equal-width MSF inputs.
The P192 grid routines use LSF sign-and-magnitude words. Include the
padding, reversal, redundant output digits, sign handling and fixed-point
shifts in the cost of the record operation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GridTask
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

/-- Quasilinear tape allowance for a record containing `w` symbols. -/
noncomputable def recordCost (w : ℕ) := (w + 1) * (Nat.clog 2 (w + 1) + 1)

/-- A scan of a whole record fits in the multiplication clock. -/
theorem width_le_recordCost (w : ℕ) : w + 1 ≤ recordCost w :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- A constant-factor change of record width costs a constant-factor change in time. -/
theorem recordCost_scale (C : ℕ) :
    ∃ D : ℕ, ∀ w s : ℕ, s ≤ C * (w + 1) → recordCost s ≤ D * recordCost w := by
  refine ⟨(C + 1) * (Nat.clog 2 (C + 1) + 1), fun w s h => ?_⟩
  have hlen : s + 1 ≤ (C + 1) * (w + 1) := by rw [Nat.add_mul]; omega
  have hlog : Nat.clog 2 (s + 1) ≤ Nat.clog 2 (C + 1) + Nat.clog 2 (w + 1) := by
    rw [Nat.clog_le_iff_le_pow (by decide), pow_add]
    exact hlen.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
      (Nat.le_pow_clog (by decide) _))
  have hb : Nat.clog 2 (s + 1) + 1 ≤ (Nat.clog 2 (C + 1) + 1) *
      (Nat.clog 2 (w + 1) + 1) := by
    rw [Nat.add_mul, Nat.mul_add]; omega
  simpa only [recordCost, Nat.mul_mul_mul_comm] using Nat.mul_le_mul hlen hb

end GridTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxRow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Decoding the individual physical coordinates and rows of a computed box -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication.Code Matrix SynchronizedBlocks SynchronizedLayers.ScheduleProgram
  SynchronizedPadding ResidueFourier

noncomputable section

noncomputable abbrev axisMod (b : List (ℕ × ℕ)) (j : Fin (b.length/4)) := fun i => BoxFin.modulus b (axis j i)
noncomputable abbrev axisPad (b : List (ℕ × ℕ)) (j : Fin (b.length/4)) := fun i => BoxFin.padding b (axis j i)
noncomputable abbrev expAt (b : List (ℕ × ℕ)) (j : Fin (b.length/4)) := fun i => paddedLog (axisMod b j i)

/-- The local conventions for numbering spectator fibers and the non-Walsh address bits. -/
structure BoxLayout (b : List (ℕ × ℕ)) [∀ i, NeZero (BoxFin.modulus b i)] where
  spectator : ∀ j i, Spectators (axisMod b j) (axisPad b j) i ≃
    Fin (Fintype.card (Spectators (axisMod b j) (axisPad b j) i))
  bits : ∀ j, BlockAddress (BoxAxis b) j ≃ Fin 2 × Fin (Fintype.card (BlockAddress (BoxAxis b) j)/2)

theorem active_bound (a : ℕ) [NeZero a] : a ≤ 2^paddedLog a := by
  have := paddedLog_covers a
  have := NeZero.pos a
  omega

theorem even_card {A : Type} [Fintype A] (e : A ≃ Fin 2 × Fin (Fintype.card A / 2)) :
    Even (Fintype.card A) := by
  have h := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact ⟨_,h.trans (Nat.two_mul _)⟩

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxPhysicalLayout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical bit and spectator numbering for the emitted box opcodes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

variable {k L : ℕ} {b : List (ℕ × ℕ)} [∀ i, NeZero (BoxFin.modulus b i)]

/-- All fields use the rank read by the physical tape routines. -/
noncomputable def physicalLayout (h : BoxShape.Valid k L b) : BoxLayout b :=
  ⟨BoxFin.blockSpectators h, BoxFin.numberedBits h⟩

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Space and stage count for the global block-permutation slots

There are no external controls in a synchronized Fourier permutation slot.
Each batch budgets the actual other bits of its blocks, two guard chunks with
one leading spacer each, and disjoint high and low reserves for row headers
and packed payloads. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget

open Filter Controlled

/-- Seven physical axes of width at most twenty ceiling logarithms fit in this many
bits. The same integer also dominates the required guard width. -/
noncomputable def width (k : ℕ) := 140 * (1 + Nat.clog 2 (k+1))

noncomputable def capacity (k : ℕ) := blocksPerBatch k 1 (width k)

noncomputable def batches (d k : ℕ) := batchCount d k 1 (width k)

/-- The blocks assigned to a single division-based batch. -/
noncomputable def members {d : ℕ} (k a : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i => i.val / capacity k = a

noncomputable def controlBits {d : ℕ} (w : Fin d → ℕ) (k a : ℕ) : ℕ :=
  ∑ i ∈ members k a, (w i-1)

theorem guard_le_width (k : ℕ) : guardWidth k ≤ width k := by
  unfold guardWidth width
  omega

theorem members_card {d k : ℕ} (ha : 0 < capacity k) (a : ℕ) :
    (members (d := d) k a).card ≤ capacity k := by
  let address := batchAddress (d := d) (j := 1) (g := width k) ha
  have inject : Set.InjOn (fun i : Fin d => (address i).2) ↑(members (d := d) k a) := by
    intro i hi j hj h
    have left (v : Fin d) (hv : v ∈ members k a) : (address v).1.val = a := (Finset.mem_filter.mp hv).2
    apply address.injective
    exact Prod.ext (Fin.ext ((left i hi).trans (left j hj).symm)) h
  simpa only [capacity,Finset.card_univ,Fintype.card_fin] using
    Finset.card_le_card_of_injOn (fun i : Fin d => (address i).2)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _) inject

theorem controlBits_le {d k : ℕ} (w : Fin d → ℕ) (bound : ∀ i, w i ≤ width k) (a : ℕ) :
    controlBits w k a ≤ (members (d := d) k a).card * width k := by
  calc
    _ ≤ ∑ _i ∈ members (d := d) k a, width k :=
      Finset.sum_le_sum fun i _ => (Nat.sub_le ..).trans (bound i)
    _ = _ := by simp

theorem capacity_pos {k : ℕ} (room : 8*width k ≤ k) : 0 < capacity k := by
  apply Nat.div_pos _ (by unfold width; positivity)
  simpa only [Nat.mul_one] using room

/-- This bound applies to the full uncompressed address, including the padding
in an uneven final batch. Each active block contributes its non-target bits. -/
theorem batch_fits {d k low high : ℕ} (w : Fin d → ℕ) (hw : ∀ i, w i ≤ width k)
    (room : 8*width k ≤ k) (res : low+high ≤ k/4) (a : ℕ) :
    let b := (members (d := d) k a).card
    high + controlBits w k a + (b+1)*guardWidth k + (b+1)*guardWidth k + low ≤ k := by
  let b := (members (d := d) k a).card
  have n := members_card (d := d) (capacity_pos room) a
  have h := batch_space_with_heads (j := 1) (g := width k) (e := 0) (r := low+high)
    (b := b) (by decide) (by simp) n (by simpa using room) (by simpa using res)
  have controls := controlBits_le w hw a
  have chunks := Nat.mul_le_mul_left (b+1) (guard_le_width k)
  dsimp only
  change high + controlBits w k a + (b+1)*guardWidth k + (b+1)*guardWidth k + low ≤ k
  change controlBits w k a ≤ b * width k at controls
  omega

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetBox
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Eventual batch layouts for the coprime Fourier box -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget

open Filter Controlled

/-- A subset of the batch may finish its network early. Removing these switches
can only decrease the control and guard space required. -/
theorem selected_fits {d k low high : ℕ} (w : Fin d → ℕ) (hw : ∀ i, w i ≤ width k)
    (room : 8*width k ≤ k) (res : low+high ≤ k/4) (a : ℕ) (selected : Finset (Fin d))
    (sub : selected ⊆ members k a) :
    let b := selected.card
    high + (∑ i ∈ selected, (w i-1)) + (b+1)*guardWidth k + (b+1)*guardWidth k + low ≤ k := by
  have sum : (∑ i ∈ selected, (w i-1)) ≤ controlBits w k a :=
    Finset.sum_le_sum_of_subset sub
  have size := Nat.mul_le_mul_right (guardWidth k) (Nat.succ_le_succ (Finset.card_le_card sub))
  simp only [Nat.succ_eq_add_one] at size
  have fit := batch_fits w hw room res a
  dsimp only at fit ⊢
  omega

/-- Concrete quantitative premises shared by every permutation opcode and its
inverse at this transform size. -/
structure BoxPasses (k lowDegree highDegree : ℕ) : Prop where
  valid : BoxShape.Valid k (BoxScale.width k) (CoprimeBox.box k)
  fits : 8*width k ≤ k
  reserves : payloadBits lowDegree k + payloadBits highDegree k ≤ k/4

namespace BoxPasses
variable {k lo hi : ℕ} (budget : BoxPasses k lo hi)
include budget

theorem width_bound (j : Fin ((CoprimeBox.box k).length / 4)) :
    BoxFin.physicalWidth (box := CoprimeBox.box k) j ≤ width k :=
  (BoxFin.physicalWidth_log budget.valid j).trans (Nat.mul_le_mul_left 140
    ((Nat.clog_monotone 2 (Nat.le_succ k)).trans (Nat.le_add_left ..)))

end BoxPasses
end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationActiveIDs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Enumerating active blocks in each physical Beneš half-stage

Block numbers preserve directory order. Division by the charged capacity assigns
a block to its batch, and the local field width determines whether it has a target
bit at this stage.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.FieldDirectory

open IntegerMultiplication Code Staff Strip Carry
open SynchronizedPermutationBudget (capacity members batches)
open ShortFourier.BatchWord

/-- Typed enumeration of exactly the indices executed by the designated batch. -/
noncomputable def activeBlocks {d : ℕ} (k β step : ℕ) (w : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).filter fun i => decide (i.val / capacity k = β) && decide (step < w i)

theorem mem_activeBlocks {d : ℕ} (k β step : ℕ) (w : Fin d → ℕ) (i : Fin d) :
    i ∈ activeBlocks k β step w ↔ i.val / capacity k = β ∧ step < w i := by
  simp [activeBlocks]

theorem activeBlocks_nodup {d : ℕ} (k β step : ℕ) (w : Fin d → ℕ) :
    (activeBlocks k β step w).Nodup := (List.nodup_finRange d).filter _

theorem collect {X Y : Type} (l : List X) (f : X → Y) (p : X → Bool) :
    ((l.map fun x => (f x,p x)).filter Prod.snd).map Prod.fst = (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h,ih]

/-- Enumerate the selected blocks by `Fin b`, as required by the batch header and the target layout. -/
noncomputable def selectBlock {d : ℕ} (k β step : ℕ) (w : Fin d → ℕ) :
    Fin (activeBlocks k β step w).length ↪ Fin d :=
  ⟨(activeBlocks k β step w).get, List.nodup_iff_injective_getElem.mp (activeBlocks_nodup ..)⟩

theorem selectBlock_range {d : ℕ} (k β step : ℕ) (w : Fin d → ℕ) (i : Fin d) :
    (∃ t, selectBlock k β step w t = i) ↔ i.val / capacity k = β ∧ step < w i := by
  rw [← mem_activeBlocks]
  exact List.mem_iff_get.symm

theorem selectBlock_live {d : ℕ} (k β step : ℕ) (w : Fin d → ℕ)
    (t : Fin (activeBlocks k β step w).length) :
    (selectBlock k β step w t).val / capacity k = β ∧ step < w (selectBlock k β step w t) :=
  (selectBlock_range ..).mp ⟨t,rfl⟩

theorem selectBlock_subset {d : ℕ} (k β step : ℕ) (w : Fin d → ℕ) :
    Finset.univ.image (selectBlock k β step w) ⊆ members k β := by
  intro i hi
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(selectBlock_live k β step w t).1⟩

/-- The typed target and control banks of the actual active-ID enumeration
fit the two physical reserves and both guard chunks. -/
theorem activeLayout_le {d k low high : ℕ} (w : Fin d → ℕ)
    (hw : ∀ i, w i ≤ SynchronizedPermutationBudget.width k)
    (room : 8*SynchronizedPermutationBudget.width k ≤ k) (res : low+high ≤ k/4) (β step : ℕ) :
    let b := (activeBlocks k β step w).length
    let c := ∑ i, (w (selectBlock k β step w i)-1)
    high + c + (b+1)*Controlled.guardWidth k + (b+1)*Controlled.guardWidth k + low ≤ k := by
  let f := selectBlock k β step w
  have bound := SynchronizedPermutationBudget.selected_fits w hw room res β _ (selectBlock_subset k β step w)
  simpa only [Finset.sum_image f.injective.injOn, Finset.card_image_of_injective _ f.injective,
    Finset.card_univ, Fintype.card_fin, f] using bound

end Benes.FieldDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationActivePorts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical target and control ports emitted for an active batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.FieldDirectory
open IntegerMultiplication Code
variable {d b k : ℕ} (w : Fin d → ℕ) (total : ∑ u, w u = k) (sel : Fin b → Fin d) (j : ℕ)

noncomputable def rest (u : Fin d) := (List.finRange (w u)).eraseIdx j

theorem mem_rest (u : Fin d) (r : Fin (w u)) : r ∈ rest w j u ↔ r.val ≠ j := by
  rw [rest,List.mem_eraseIdx_iff_getElem]
  constructor
  · rintro ⟨i,hi,hne,e⟩
    have hv : i = r.val := by simpa using congrArg Fin.val e
    exact hv ▸ hne
  · exact fun h => ⟨r.val,by simp,h,Fin.ext (by simp)⟩

noncomputable def remaining := (List.ofFn sel).sigma (rest w j)

noncomputable def controlCount := (remaining w sel j).length

noncomputable def controlBank (i : Fin (controlCount w sel j)) : Fin k :=
  finitePort w total ((remaining w sel j).get i)

noncomputable def targetBank (wide : ∀ q, j < w (sel q)) (q : Fin b) : Fin k :=
  finitePort w total ⟨sel q,⟨j,wide q⟩⟩

theorem targetBank_injective (hsel : Function.Injective sel) (wide : ∀ q, j < w (sel q)) :
    Function.Injective (targetBank w total sel j wide) := by
  intro x y h
  exact hsel (congrArg Sigma.fst ((finitePort w total).injective h))

theorem controlBank_injective (hsel : Function.Injective sel) :
    Function.Injective (controlBank w total sel j) := by
  apply (finitePort w total).injective.comp
  apply List.nodup_iff_injective_get.mp
  apply List.Nodup.sigma
  · exact List.nodup_ofFn.mpr hsel
  · intro u
    exact (List.eraseIdx_sublist _ _).nodup (List.nodup_finRange _)

theorem target_ne_control (wide : ∀ q, j < w (sel q)) (q : Fin b) (i : Fin (controlCount w sel j)) :
    targetBank w total sel j wide q ≠ controlBank w total sel j i := by
  intro e
  have h := (finitePort w total).injective e
  have hm := (remaining w sel j).get_mem i
  rw [← h] at hm
  exact (mem_rest w j _ _).mp (List.mem_sigma.mp hm).2 rfl

theorem covered (q : Fin b) (r : Fin (w (sel q))) (hne : r.val ≠ j) :
    ∃ i, controlBank w total sel j i = finitePort w total ⟨sel q,r⟩ := by
  have hm : ⟨sel q,r⟩ ∈ remaining w sel j :=
    List.mem_sigma.mpr ⟨List.mem_ofFn.mpr ⟨q,rfl⟩,(mem_rest w j _ _).mpr hne⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i,congrArg (finitePort w total) hi⟩

theorem controlCount_eq (wide : ∀ q, j < w (sel q)) :
    controlCount w sel j = ∑ q, (w (sel q)-1) := by
  simp only [controlCount,remaining,List.sigma,List.length_flatMap,List.length_map,List.map_ofFn,
    Function.comp_apply,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro q _
  rw [rest,List.length_eraseIdx_of_lt (by simpa using wide q),List.length_finRange]

end Benes.FieldDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRowMembership
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Provenance and kind of each nonidle scheduled instruction -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedLayers.ScheduleProgram

theorem kindCode_injective : Function.Injective kindCode := by
  intro a b
  cases a <;> cases b <;> decide

end SynchronizedLayers.ScheduleProgram

namespace ShortFourier.BatchWord

open IntegerMultiplication.Code SynchronizedLayers SynchronizedLayers.ScheduleProgram SynchronizedBlocks

theorem orient_mem {X : Type} {dir : Bool} {w : List X} {r : Bool × X}
    (hr : r ∈ orientRows (dir,w)) : r.1 = dir ∧ r.2 ∈ w := by
  cases dir
  · change r ∈ w.map (fun x => (false,x)) at hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact ⟨rfl,hu⟩
  · change r ∈ w.reverse.map (fun x => (true,x)) at hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact ⟨rfl,List.mem_reverse.mp hu⟩

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationDirectoryCorrect
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the computed per-row permutation directory -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord.PermDirectory

open IntegerMultiplication.Code AxisWord SynchronizedBlocks SynchronizedBorrowing SynchronizedLayers.ScheduleProgram BoxFin

variable {K L : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid K L box)
  [∀ i, NeZero (modulus box i)] (j : Fin (box.length/4))

/-- The table scatters to the inverse of the source read by a forward matrix.
Taking the matrix adjoint reverses that convention. -/
noncomputable def push {A : Type} (dir : Bool) (p : Equiv.Perm A) := bif dir then p else p.symm

end ShortFourier.BatchWord.PermDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBatchSemantics
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Batching the physical switches in a packed Beneš stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes

variable {E B V : Type*}

/-- A batch executes its assigned blocks and parks all other block fields. -/
noncomputable def batchStage (which : B → ℕ) (w : B → ℕ) (t : E → B → RawTable)
    (a : Bool × ℕ) (n : ℕ) : Equiv.Perm (PackedAddress E w) :=
  controlledPerm fun e b =>
    if which b = n then stagePerm (t e b) a.1 a.2 else Equiv.refl _

/-- The prefix of the batch list executes exactly the blocks numbered below its length. -/
theorem batchStage_prefix (which : B → ℕ) (w : B → ℕ) (t : E → B → RawTable)
    (a : Bool × ℕ) (n : ℕ) (v : PackedAddress E w → V) :
    (List.range n).foldl (fun arr s => scatter (batchStage which w t a s) arr) v =
      scatter (controlledPerm fun e b =>
        if which b < n then stagePerm (d := w b) (t e b) a.1 a.2 else Equiv.refl _) v := by
  induction n with
  | zero =>
    funext y
    change v y = v (_,_)
    congr 1
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih]
    funext y
    change v (_,_) = v (_,_)
    congr 1
    apply Prod.ext
    · rfl
    funext b
    by_cases h : which b < n
    · have hne : which b ≠ n := by omega
      have hs : which b < n+1 := by omega
      simp [batchStage,controlledPerm,h,hne,hs]
    · by_cases he : which b = n
      · simp [batchStage,controlledPerm,he]
      · have hs : ¬ which b < n+1 := by omega
        simp [batchStage,controlledPerm,h,he,hs]

/-- The complete batch list acts as the original simultaneous switch on the data array. -/
theorem batchStage_run (which : B → ℕ) (w : B → ℕ) (t : E → B → RawTable)
    (a : Bool × ℕ) (batches : ℕ) (hw : ∀ b, which b < batches)
    (v : PackedAddress E w → V) :
    (List.range batches).foldl (fun arr s => scatter (batchStage which w t a s) arr) v =
      scatter (packedStage w t a) v := by
  rw [batchStage_prefix]
  simp [hw,packedStage]

/-- Chronological sequence of stage/batch pairs used by the physical directory. -/
noncomputable def batchOrder (D batches : ℕ) : List ((Bool × ℕ) × ℕ) :=
  (executionOrder D).flatMap fun a => (List.range batches).map (a,·)

@[simp] theorem batchOrder_length (D batches : ℕ) :
    (batchOrder D batches).length = 2*D*batches := by
  have count (L : List (Bool × ℕ)) :
      (L.flatMap fun a => (List.range batches).map (a,·)).length = L.length*batches := by
    induction L with
    | nil => simp
    | cons a L ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simpa only [batchOrder,executionOrder_length] using count (executionOrder D)

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBatchBits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The literal bit action of one batched switch layer -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes

variable {E B : Type*} (which : B → ℕ) (w : B → ℕ) (t : E → B → RawTable)
  (a : Bool × ℕ) (batch : ℕ)

theorem batchStage_bit (x : PackedAddress E w) (b : B) (n : Fin (w b)) :
    (batchStage which w t a batch x).2 b n =
      let c := rawSetting (t x.1 b) a.2 (List.ofFn (x.2 b))
      if which b = batch ∧ a.2 = n.val then x.2 b n ^^ (if a.1 then c.2 else c.1)
      else x.2 b n := by
  by_cases h : which b = batch <;> simp [batchStage, controlledPerm, h, stagePerm_apply]

theorem batchStage_selfInverse : (batchStage which w t a batch).symm = batchStage which w t a batch := by
  apply Equiv.ext
  intro x
  apply Prod.ext
  · rfl
  funext b
  by_cases h : which b = batch <;> simp [batchStage, controlledPerm, h, stagePerm_selfInverse]

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationActual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native bit-address realization of the actual Fourier permutation row directory -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader
open IntegerMultiplication Code Adic Controlled Controlled.PermutationLayout BoxFin
open ShortFourier.BatchWord SynchronizedPermutationBudget
open SynchronizedLayers SynchronizedLayers.ScheduleProgram

noncomputable abbrev W (k : ℕ) := physicalWidth (box := CoprimeBox.box k)
noncomputable def live (k β j : ℕ) := (FieldDirectory.activeBlocks k β j (W k)).length
noncomputable def highBits (D k β j : ℕ) := k-(2*((live k β j+1)*guardWidth k)+payloadBits D k)

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetRate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The guard, row clock, and physical volume of a synchronized permutation batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget

open IntegerMultiplication Packed Controlled

/-- An integral clock for twice the interchange rate on a window of at most `k` bits. -/
noncomputable def rowFactor (k : ℕ) (ρ : ℝ) : ℕ := ⌈2*((k:ℝ)+1)^ρ⌉₊

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepDirectory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Permutation of the generated Fourier row in physical tape order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord.PermDirectory

open Matrix IntegerMultiplication.Code SynchronizedBlocks SynchronizedPadding SynchronizedLayers
open SynchronizedLayers.ScheduleProgram BoxFin
open scoped Matrix

noncomputable section

variable {k L : ℕ} (h : BoxShape.Valid k L (CoprimeBox.box k))
  [∀ i, NeZero (modulus (CoprimeBox.box k) i)]

noncomputable def slotPermutation {A : Type} : Slot A → Equiv.Perm A
  | .permutation p => p
  | _ => Equiv.refl _

end
end ShortFourier.BatchWord.PermDirectory

end NearSquareRoot
end Computability
end OAI
end


