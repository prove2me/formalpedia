-- Prove2me | Definitions.hex_1e.hex_49.Def_OAIQ684N007
-- name    : OAIQ684N007
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:24:51.195489+00:00
-- url     : https://prove2.me/theorems/1e49e5d8-b70f-5d24-beef-3d3b39cd3712
-- title:
--   Definitions bundle OAIQ684N007 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1056 declarations of OpenAI's Lean: 445 definitions, 11 inductive types or structures, 1 instance and 599 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Dune.fullF`, `OAI.Computability.IntegerMultiplication.Dune.gather_`, `OAI.Computability.IntegerMultiplication.Dune.release_`, `OAI.Computability.IntegerMultiplication.Dune.smother`, `OAI.Computability.IntegerMultiplication.Garden.Lines`, `OAI.Computability.IntegerMultiplication.Garden.Shield`, `OAI.Computability.IntegerMultiplication.Garden.baseline`, `OAI.Computability.IntegerMultiplication.Garden.begins`, `OAI.Computability.IntegerMultiplication.Garden.bends_`, `OAI.Computability.IntegerMultiplication.Garden.blocks`, `OAI.Computability.IntegerMultiplication.Garden.first`, `OAI.Computability.IntegerMultiplication.Garden.frame`, `OAI.Computability.IntegerMultiplication.Garden.jewel`, `OAI.Computability.IntegerMultiplication.Garden.left`, `OAI.Computability.IntegerMultiplication.Garden.shown`, `OAI.Computability.IntegerMultiplication.Garden.value_`, `OAI.Computability.IntegerMultiplication.Halo.gallery`, `OAI.Computability.IntegerMultiplication.Halo.senior`, `OAI.Computability.IntegerMultiplication.Inputs`, `OAI.Computability.IntegerMultiplication.Lea.budgetK`, `OAI.Computability.IntegerMultiplication.Lea.goalB`, `OAI.Computability.IntegerMultiplication.Lea.raw`, `OAI.Computability.IntegerMultiplication.Lea.wx`, `OAI.Computability.IntegerMultiplication.Net.Shuttle.FPclock`, `OAI.Computability.IntegerMultiplication.Net.Shuttle.adapt`, `OAI.Computability.IntegerMultiplication.Net.Shuttle.addressPhase`, `OAI.Computability.IntegerMultiplication.Net.Shuttle.rayQ`, `OAI.Computability.IntegerMultiplication.Net.Shuttle.witness`, `OAI.Computability.IntegerMultiplication.Net.Triple.binary`, `OAI.Computability.IntegerMultiplication.Net.Triple.phase`, `OAI.Computability.IntegerMultiplication.Net.Walsh.standing`, `OAI.Computability.IntegerMultiplication.Param.reward`, `OAI.Computability.IntegerMultiplication.Scale.Chart`, `OAI.Computability.IntegerMultiplication.Scale.Dossier`, `OAI.Computability.IntegerMultiplication.Scale.RoomLine.G`, `OAI.Computability.IntegerMultiplication.Scale.RoomLine.φ`, `OAI.Computability.IntegerMultiplication.Scale.hub`, `OAI.Computability.IntegerMultiplication.Scale.ord`, `OAI.Computability.IntegerMultiplication.Scale.pos_`, `OAI.Computability.IntegerMultiplication.Star.Satisfactory` and 416 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `FiniteFourier_PrimeCommonKernel`, `FiniteFourier_PrimeCommonQuery`, `FiniteFourier_PrimeCommonSplit`, `FiniteFourier_PrimeQuery`, `FiniteFourier_PrimeQueryProduct`, `FiniteFourier_PrimeQueryTuple`, `FiniteFourier_PrimeRectangleTransfer`, `FiniteFourier_PrimeSpectrumEquiv`, `FiniteFourier_PrimeSpectrumQueries`, `IntegerMultiplication_Dune_Channel`, `IntegerMultiplication_Dune_Lace`, `IntegerMultiplication_Dune_Mask`, `IntegerMultiplication_Foundation`, `IntegerMultiplication_Garden_Flurry`, `IntegerMultiplication_Garden_Germ`, `IntegerMultiplication_Garden_Hay`, `IntegerMultiplication_Garden_Walk`, `IntegerMultiplication_Halo_Group`, `IntegerMultiplication_Halo_Minor`, `IntegerMultiplication_Halo_Prism`, `IntegerMultiplication_Interface`, `IntegerMultiplication_Lea_Assembly`, `IntegerMultiplication_Lea_Output`, `IntegerMultiplication_Lea_Pose`, `IntegerMultiplication_Lea_Ruler`, `IntegerMultiplication_Net_Local`, `IntegerMultiplication_Net_Pins`, `IntegerMultiplication_Net_Reward`, `IntegerMultiplication_Net_Second`, `IntegerMultiplication_Net_Stamp`, `IntegerMultiplication_Net_Tensor`, `IntegerMultiplication_Net_Triple`, `IntegerMultiplication_Net_Weight`, `IntegerMultiplication_Param_Costs`, `IntegerMultiplication_Param_Progression`, `IntegerMultiplication_Param_Shape`, `IntegerMultiplication_Param_Spacing`, `IntegerMultiplication_Partial`, `IntegerMultiplication_Scale_Deeds`, `IntegerMultiplication_Scale_Newsroom`, `IntegerMultiplication_Scale_Season`, `IntegerMultiplication_Scale_Stars`, `IntegerMultiplication_Staff_Nat`, `IntegerMultiplication_Star_Clock`, `IntegerMultiplication_Star_Disk`, `IntegerMultiplication_Star_Stroke`, `IntegerMultiplication_Wave_Chart`, `IntegerMultiplication_Wave_Circle`, `IntegerMultiplication_Wave_Liner`, `IntegerMultiplication_Wave_Local`, `IntegerMultiplication_Wave_Numbers`, `IntegerMultiplication_Wave_Ordinal`, `IntegerMultiplication_Wave_Reel`, `IntegerMultiplication_Wave_Terminal`, `IntegerMultiplication_Wave_Ticket`, `NearSquareRoot_BoxCoprimeTest`, `NearSquareRoot_BoxMaskStep`, `NearSquareRoot_BoxMaskedRecords`, `NearSquareRoot_BoxParameterTask`, `NearSquareRoot_BoxProgram`, `NearSquareRoot_BoxScanTask`, `NearSquareRoot_CRTControlledBenes`, `NearSquareRoot_CRTControlledBenesCompiler`, `NearSquareRoot_CRTControlledBenesMask`, `NearSquareRoot_CRTControlledBenesParallel`, `NearSquareRoot_CRTControlledBenesPrefix`, `NearSquareRoot_CRTControlledBenesRead`, `NearSquareRoot_CRTControlledBenesRun`, `NearSquareRoot_CRTControlledBenesSplit`, `NearSquareRoot_CRTControlledFlat`, `NearSquareRoot_CRTControlledFlatNumber`, `NearSquareRoot_CRTControlledFlatSwaps`, `NearSquareRoot_CRTControlledPrefixStage`, `NearSquareRoot_CRTControlledReserveCompiler`, `NearSquareRoot_CRTControlledReserveConjugate`, `NearSquareRoot_CRTControlledReserveMiddle`, `NearSquareRoot_CRTControlledReserveMoves`, `NearSquareRoot_CRTControlledReserveShort`, `NearSquareRoot_CRTControlledReserveShortTape`, `NearSquareRoot_CRTControlledReserveSmall`, `NearSquareRoot_CRTControlledReserveSmallTape`, `NearSquareRoot_CRTControlledWord`, `NearSquareRoot_CRTControlledWordSlots`, `NearSquareRoot_CRTIsomorphism`, `NearSquareRoot_CRTPositionChunkView`, `NearSquareRoot_CRTPositionCompilation`, `NearSquareRoot_CRTPositionDescriptor`, `NearSquareRoot_CRTPositionLayerTable`, `NearSquareRoot_CRTPositionNativeOp`, `NearSquareRoot_CRTPositionPreparation`, `NearSquareRoot_CRTPositionProgram`, `NearSquareRoot_CRTPositionProgramGates`, `NearSquareRoot_CRTPositionProgramGather`, `NearSquareRoot_CRTPositionProgramLift`, `NearSquareRoot_CRTPositionProgramNative`, `NearSquareRoot_CRTPositionProgramPassAction`, `NearSquareRoot_CRTPositionProgramPasses`, `NearSquareRoot_CRTPositionProgramStream`, `NearSquareRoot_CRTPositionReadRows`, `NearSquareRoot_CRTPositionTailTable`, `NearSquareRoot_CRTRouting`, `NearSquareRoot_CRTTableArithmetic`, `NearSquareRoot_CRTTableBatch`, `NearSquareRoot_CRTTableCoefficients`, `NearSquareRoot_CRTTableElimination`, `NearSquareRoot_CRTTableInput`, `NearSquareRoot_CRTTableInputRows`, `NearSquareRoot_CRTTablePadded`, `NearSquareRoot_CRTTableRotation`, `NearSquareRoot_CRTTableWordEquiv`, `NearSquareRoot_CRTTableWordRows`, `NearSquareRoot_FixedLayerTickets`, `NearSquareRoot_FourierBatchDirectory`, `NearSquareRoot_InterchangeBatchFrame`, `NearSquareRoot_InterchangeBatchRows`, `NearSquareRoot_InterchangeROMAddress`, `NearSquareRoot_InterchangeROMAddressAffine`, `NearSquareRoot_InterchangeROMAddressAffineClass`, `NearSquareRoot_InterchangeROMAddressAffineNative`, `NearSquareRoot_InterchangeROMAddressAffineProject`, `NearSquareRoot_InterchangeROMAddressBank`, `NearSquareRoot_InterchangeROMAddressLanes`, `NearSquareRoot_InterchangeROMAddressMirrorHeader`, `NearSquareRoot_InterchangeROMAffineClasses`, `NearSquareRoot_InterchangeROMAffineLag`, `NearSquareRoot_InterchangeROMAffineMask`, `NearSquareRoot_InterchangeROMBinaryHalo`, `NearSquareRoot_InterchangeROMBinaryHaloMask`, `NearSquareRoot_InterchangeROMBinaryHaloOrdinals`, `NearSquareRoot_InterchangeROMBinaryHaloTypes`, `NearSquareRoot_InterchangeROMColorBatch`, `NearSquareRoot_InterchangeROMColorLabels`, `NearSquareRoot_InterchangeROMLagEquation`, `NearSquareRoot_InterchangeSlots`, `NearSquareRoot_InterchangeSpectralMask`, `NearSquareRoot_InterchangeSpectralRequest`, `NearSquareRoot_InterchangeSpectralRuns`, `NearSquareRoot_InterchangeStageLift`, `NearSquareRoot_KernelBinaryQueries`, `NearSquareRoot_KernelBinaryQueryChart`, `NearSquareRoot_KernelBinaryQueryLift`, `NearSquareRoot_KernelBinaryQueryRational`, `NearSquareRoot_KernelBinaryQuerySigns`, `NearSquareRoot_KernelBinaryQueryTransfer`, `NearSquareRoot_KernelColumn`, `NearSquareRoot_KernelNormalization`, `NearSquareRoot_KernelPassChargedChart`, `NearSquareRoot_KernelPassFactors`, `NearSquareRoot_KernelPassFrequency`, `NearSquareRoot_KernelPassMonomial`, `NearSquareRoot_KernelPassRational`, `NearSquareRoot_PermutationLayoutCompile`, `NearSquareRoot_PermutationLayoutConjugate`, `NearSquareRoot_PermutationLayoutDirectory`, `NearSquareRoot_PermutationLayoutHeader`, `NearSquareRoot_PermutationLayoutMask`, `NearSquareRoot_PermutationLayoutPorts`, `NearSquareRoot_PrecisionGrid`, `NearSquareRoot_PrecisionGridDigits`, `NearSquareRoot_PrecisionGridLocalRulers`, `NearSquareRoot_PrecisionGridSplitRank`, `NearSquareRoot_PrecisionPreparedPhase`, `NearSquareRoot_PrecisionSlotSchedule`, `NearSquareRoot_SynchronizedAxisProgram`, `NearSquareRoot_SynchronizedAxisWord`, `NearSquareRoot_SynchronizedBatchRouteRead`, `NearSquareRoot_SynchronizedBatchRoutingProgram`, `NearSquareRoot_SynchronizedBatchSlots`, `NearSquareRoot_SynchronizedBatchWord`, `NearSquareRoot_SynchronizedBlockPermutationQuery`, `NearSquareRoot_SynchronizedBlockPermutationTable`, `NearSquareRoot_SynchronizedBoxBatchProgram`, `NearSquareRoot_SynchronizedBoxPlan`, `NearSquareRoot_SynchronizedBoxPlanDepth`, `NearSquareRoot_SynchronizedBoxPlanProgram`, `NearSquareRoot_SynchronizedFixedWord`, `NearSquareRoot_SynchronizedHalfAddressTape`, `NearSquareRoot_SynchronizedLayerTensor`, `NearSquareRoot_SynchronizedLowerProgram`, `NearSquareRoot_SynchronizedLowerWord`, `NearSquareRoot_SynchronizedPackedPermutation`, `NearSquareRoot_SynchronizedPackedPorts`, `NearSquareRoot_SynchronizedPermutationActiveIDs`, `NearSquareRoot_SynchronizedPermutationActual`, `NearSquareRoot_SynchronizedPermutationActualPull`, `NearSquareRoot_SynchronizedPermutationBatchHeader`, `NearSquareRoot_SynchronizedPermutationCases`, `NearSquareRoot_SynchronizedPermutationDirectory`, `NearSquareRoot_SynchronizedPermutationDirectoryHeaders`, `NearSquareRoot_SynchronizedPermutationPrepare`, `NearSquareRoot_SynchronizedPermutationPrepared`, `NearSquareRoot_SynchronizedPermutationQuery`, `NearSquareRoot_SynchronizedPermutationSweepGeometry`, `NearSquareRoot_SynchronizedPermutationTargetTape`, `NearSquareRoot_SynchronizedPhysicalFiber`, `NearSquareRoot_SynchronizedPhysicalRouting`, `NearSquareRoot_SynchronizedPlacedPermutationTape`, `NearSquareRoot_SynchronizedPlacementTape`, `NearSquareRoot_SynchronizedRadixAddress`, `NearSquareRoot_SynchronizedRadixAddressTape`, `NearSquareRoot_SynchronizedRoutingBenes`, `NearSquareRoot_SynchronizedRoutingProgram`, `NearSquareRoot_SynchronizedRowMembership`, `NearSquareRoot_SynchronizedScheduleProgram`, `NearSquareRoot_SynchronizedScheduleSemantics`.
--
--   **Imports.** It imports the published bundles `Def_OAIIntMulTapeModel`, `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002`, `Def_OAIQ684E003`, `Def_OAIQ684E004`, `Def_OAIQ684E006`, `Def_OAIQ684E007`, `Def_OAIQ684E008` and `Def_OAIQ684E010`; the bundles `OAIQ684N000`, `OAIQ684N001` and `OAIQ684N002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N012`, `OAIQ684N013`, `OAIQ684N014` and `OAIQ684N016`; the statements `OAI_Computability_NearSquareRoot_PhaseTable_scaleByImaginary_error_q684` and `OAI_Computability_NearSquareRoot_ResidueFourier_scale_le_capacity_q684`; the proofs of `OAI_Computability_NearSquareRoot_FixedLayer_transferRow_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_idleWalsh_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_scaleByImaginary_error_q684` and `OAI_Computability_NearSquareRoot_ResidueFourier_scale_le_capacity_q684`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory at commit 3344da5

import Batteries.Tactic.OpenPrivate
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
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.MvPolynomial.Basic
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
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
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
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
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
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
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
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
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
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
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
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004
import Definitions.hex_4d.hex_a3.Def_OAIQ684E006
import Definitions.hex_67.hex_ad.Def_OAIQ684E007
import Definitions.hex_78.hex_47.Def_OAIQ684E008
import Definitions.hex_bb.hex_ed.Def_OAIQ684E010
import Definitions.hex_cb.hex_08.Def_OAIQ684N000
import Definitions.hex_41.hex_4d.Def_OAIQ684N001
import Definitions.hex_de.hex_6f.Def_OAIQ684N002

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeQuery
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

/-- Summing a frequency digit produces a Kronecker delta at zero. -/
theorem digitPhase_orthogonality (hζ : IsPrimitiveRoot ζ ℓ) [h : PrimeSpectrumOrthogonal hζ]
    (b : ZMod ℓ) :
    ∑ z : ZMod ℓ, digitPhase hζ (z * b) = if b = 0 then (ℓ : K) else 0 :=
  h.sum_eq b

/-- The unnormalized sum, including for the manuscript's cyclotomic coefficient ring. -/
theorem sum_quadratic_query_phase (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (a : (ZMod ℓ)ˣ)
    (x y s t : ZMod ℓ) :
    (∑ X : ZMod ℓ, ∑ Z : ZMod ℓ,
      digitPhase hζ ((x - s) * X + (y - t) * Z + (a : ZMod ℓ) * X * Z)) =
        digitPhase hζ ((x - s) * ((a⁻¹ : (ZMod ℓ)ˣ) * (t - y))) * (ℓ : K) := by
  let freq : ZMod ℓ := (a⁻¹ : (ZMod ℓ)ˣ) * (t - y)
  have inner (X : ZMod ℓ) :
      (∑ Z : ZMod ℓ, digitPhase hζ ((x - s) * X + (y - t) * Z + (a : ZMod ℓ) * X * Z)) =
        if X = freq then digitPhase hζ ((x - s) * X) * (ℓ : K) else 0 := by
    have phase (Z : ZMod ℓ) :
        (x - s) * X + (y - t) * Z + (a : ZMod ℓ) * X * Z =
          (x - s) * X + Z * ((a : ZMod ℓ) * X - (t - y)) := by ring
    simp_rw [phase, AddChar.map_add_eq_mul]
    rw [← Finset.mul_sum, digitPhase_orthogonality]
    have heq : (a : ZMod ℓ) * X - (t - y) = 0 ↔ X = freq := by
      rw [sub_eq_zero, eq_comm, ← a.inv_mul_eq_iff_eq_mul, eq_comm]
    by_cases hX : X = freq
    · rw [ite_eq_left hX, ite_eq_left (heq.mpr hX)]
    · rw [ite_eq_right hX, ite_eq_right (heq.not.mpr hX), mul_zero]
  simp_rw [inner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true, freq]

end Coefficients

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeQueryTuple
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

variable [Invertible (ℓ : K)]

/-- The ordinary kernel of the quadratic frequency multiplier, in paired digit coordinates. -/
noncomputable def primeTupleKernelRing (hζ : IsPrimitiveRoot ζ ℓ) (x y s t : ι → ZMod ℓ) : K :=
  (⅟ (ℓ : K)) ^ (2 * Fintype.card ι) *
    ∑ X : ι → ZMod ℓ, ∑ Z : ι → ZMod ℓ,
      digitPhase hζ (∑ i, ((x i - s i) * X i + (y i - t i) * Z i + X i * Z i))

theorem singlePair_kernel (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (x y s t : ZMod ℓ) :
    (⅟ (ℓ : K))^2 * (∑ X : ZMod ℓ, ∑ Z : ZMod ℓ,
      digitPhase hζ ((x-s)*X + (y-t)*Z + X*Z)) =
    ⅟ (ℓ : K) * digitPhase hζ ((x-s)*(t-y)) := by
  have he := sum_quadratic_query_phase hζ 1 x y s t
  simp only [Units.val_one, one_mul, inv_one] at he
  rw [he]
  calc
    _ = (⅟ (ℓ : K) * (ℓ : K)) * (⅟ (ℓ : K) * digitPhase hζ ((x-s)*(t-y))) := by ring
    _ = _ := by rw [invOf_mul_self, one_mul]

/-- Fourier inversion on both tuples is a product of the one-pair kernels. -/
theorem primeTupleKernelRing_eq (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (x y s t : ι → ZMod ℓ) :
    primeTupleKernelRing hζ x y s t =
      (⅟ (ℓ : K)) ^ Fintype.card ι * digitPhase hζ (∑ i, (x i - s i) * (t i - y i)) := by
  let f (i : ι) (u v : ZMod ℓ) :=
    digitPhase hζ ((x i - s i) * u + (y i - t i) * v + u * v)
  have hsum :
      (∑ X : ι → ZMod ℓ, ∑ Z : ι → ZMod ℓ, ∏ i, f i (X i) (Z i)) =
        ∏ i, ∑ u : ZMod ℓ, ∑ v : ZMod ℓ, f i u v := by
    rw [Fintype.prod_sum (fun i u => ∑ v : ZMod ℓ, f i u v)]
    exact Finset.sum_congr rfl fun X _ => (Fintype.prod_sum (fun i v => f i (X i) v)).symm
  unfold primeTupleKernelRing
  simp_rw [digitPhase_sum]
  change _ * (∑ X : ι → ZMod ℓ, ∑ Z : ι → ZMod ℓ, ∏ i, f i (X i) (Z i)) = _
  rw [hsum, pow_mul]
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using
    Finset.prod_congr (s₁ := Finset.univ) rfl
      (fun i _ => singlePair_kernel hζ (x i) (y i) (s i) (t i))

/-- Input and output chirp factors and the swapped positive-sign Fourier phase. -/
theorem primeTupleKernelRing_eq_fourierPhase (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (x y s t : ι → ZMod ℓ) :
    primeTupleKernelRing hζ x y s t = (⅟ (ℓ : K)) ^ Fintype.card ι *
      digitPhase hζ (-(∑ i, x i * y i)) * digitPhase hζ (-(∑ i, s i * t i)) *
      digitPhase hζ (∑ i, (x i * t i + y i * s i)) := by
  rw [primeTupleKernelRing_eq, mul_assoc, mul_assoc, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCommonKernel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ordinary prime query in common coordinates

Each column carries a pair of vectors in the common space. All coordinates
outside the selected query travel unchanged. Paired changes of basis leave
this kernel invariant, even if the two changes of basis are different.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

variable {K : Type*} [CommRing K] {ℓ : ℕ} [NeZero ℓ] [Invertible (ℓ : K)] {ζ : K}
variable {C V W T : Type*} [Fintype C]
variable [AddCommGroup V] [Module (ZMod ℓ) V] [AddCommGroup W] [Module (ZMod ℓ) W]

open scoped Classical in
/-- Ordinary kernel of an invertible query power on a common space of dimension
`D`. The source is the second matrix index and the target is the first. -/
noncomputable def primeCommonKernel (hζ : IsPrimitiveRoot ζ ℓ)
    (B : V →ₗ[ZMod ℓ] V →ₗ[ZMod ℓ] ZMod ℓ) (a : (ZMod ℓ)ˣ) (D : ℕ) :
    Matrix (PrimeCommonAddress C V T) (PrimeCommonAddress C V T) K :=
  fun o i => if i.2 = o.2 then (⅟(ℓ : K)) ^ (Fintype.card C * D) *
    digitPhase hζ ((↑(a⁻¹) : ZMod ℓ) * ∑ c, B (i.1.1 c - o.1.1 c) (o.1.2 c - i.1.2 c))
    else 0

/-- An identification by paired bases sends the ordinary kernel to the kernel
of the induced pairing. In particular the same common matrix can be used for
every label, with different coordinate permutations. -/
theorem primeCommonKernel_chart (hζ : IsPrimitiveRoot ζ ℓ) (a : (ZMod ℓ)ˣ) (D : ℕ)
    (A : V →ₗ[ZMod ℓ] V →ₗ[ZMod ℓ] ZMod ℓ) (B : W →ₗ[ZMod ℓ] W →ₗ[ZMod ℓ] ZMod ℓ)
    (p q : V ≃ₗ[ZMod ℓ] W) (hpq : ∀ x y, B (p x) (q y) = A x y) :
    (primeCommonKernel (C := C) (T := T) hζ B a D).submatrix (primeCommonChart p q)
      (primeCommonChart p q) = primeCommonKernel hζ A a D := by
  classical
  ext o i
  change (if i.2 = o.2 then _ * digitPhase hζ (_ * ∑ c,
    B (p (i.1.1 c) - p (o.1.1 c)) (q (o.1.2 c) - q (i.1.2 c))) else _) = _
  simp only [← map_sub, hpq, primeCommonKernel]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeQueryProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

/-- Congruence of the number of distinguished digits to one makes the repeated
auxiliary terms contribute precisely once. -/
theorem sum_primeQueryExponent (hm : Fintype.card J ≡ 1 [MOD ℓ])
    (X Z : C → J ⊕ U → ZMod ℓ) :
    ∑ j, primeQueryExponent X Z j = ∑ c, ∑ i, X c i * Z c i := by
  have hc : (Fintype.card J : ZMod ℓ) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).2 hm
  unfold primeQueryExponent
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, one_mul]

/-- The multiplier of a query at the pair of digit arrays `(X,Z)`. -/
noncomputable def primeQueryMultiplier (ψ : AddChar (ZMod ℓ) K) (X Z : C → J ⊕ U → ZMod ℓ) (j : J) : K :=
  ψ (primeQueryExponent X Z j)

/-- The multiplier of the entire product is the dot-product phase. -/
theorem prod_primeQueryMultiplier (ψ : AddChar (ZMod ℓ) K) (hm : Fintype.card J ≡ 1 [MOD ℓ])
    (X Z : C → J ⊕ U → ZMod ℓ) :
    ∏ j, primeQueryMultiplier ψ X Z j = ψ (∑ c, ∑ i, X c i * Z c i) := by
  rw [← sum_primeQueryExponent hm X Z]
  exact congrArg Additive.toMul (map_sum ψ.toAddMonoidHom (primeQueryExponent X Z) _).symm

open scoped Classical in
/-- Fourier inversion of the product of the query multipliers on all frequency
tuples gives the ordinary kernel of the quadratic dot-product phase. -/
theorem primeQueryProduct_kernel_ring [NeZero ℓ] [Invertible (ℓ : K)] {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ)
    (hm : Fintype.card J ≡ 1 [MOD ℓ]) (x y s t : C × (J ⊕ U) → ZMod ℓ) :
    (⅟ (ℓ : K)) ^ (2 * Fintype.card (C × (J ⊕ U))) *
        (∑ X : C × (J ⊕ U) → ZMod ℓ, ∑ Z : C × (J ⊕ U) → ZMod ℓ,
          digitPhase hζ (∑ i, ((x i - s i) * X i + (y i - t i) * Z i)) *
            ∏ j, primeQueryMultiplier (digitPhase hζ) (Function.curry X) (Function.curry Z) j) =
      primeTupleKernelRing hζ x y s t := by
  unfold primeTupleKernelRing
  congr 1
  refine Finset.sum_congr (by ext; simp) fun X _ ↦ ?_
  refine Finset.sum_congr (by ext; simp) fun Z _ ↦ ?_
  rw [prod_primeQueryMultiplier _ hm, ← AddChar.map_add_eq_mul]
  simp only [Finset.sum_add_distrib, Fintype.sum_prod_type, Function.curry_apply]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCommonSplit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier inversion of an individual query power

The distinguished slot selected by the query and all its auxiliary slots
carry a quadratic phase. In the remaining slots, character orthogonality
gives the identity kernel.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

variable {C J U : Type*}

open scoped Classical

variable {ℓ : ℕ} [NeZero ℓ] {K : Type*} [CommRing K] [Invertible (ℓ : K)] {ζ : K}

/-- Two unconstrained frequency digits produce the identity on their positions. -/
theorem spectator_kernel (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (x y s t : ZMod ℓ) :
    (⅟ (ℓ : K)) ^ 2 * (∑ X : ZMod ℓ, ∑ Z : ZMod ℓ,
      digitPhase hζ ((x - s) * X + (y - t) * Z)) =
      if x = s ∧ y = t then 1 else 0 := by
  simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [mul_comm (x - s), mul_comm (y - t), digitPhase_orthogonality]
  by_cases hx : x = s <;> by_cases hy : y = t <;> simp [hx, hy, sub_eq_zero]
  rw [sq, mul_assoc, invOf_mul_cancel_left, invOf_mul_self]

theorem active_kernel (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (a : (ZMod ℓ)ˣ)
    (x y s t : ZMod ℓ) :
    (⅟ (ℓ : K)) ^ 2 * (∑ X : ZMod ℓ, ∑ Z : ZMod ℓ,
      digitPhase hζ ((x - s) * X + (y - t) * Z + (a : ZMod ℓ) * X * Z)) =
        ⅟ (ℓ : K) * digitPhase hζ ((x - s) * ((a⁻¹ : (ZMod ℓ)ˣ) * (t - y))) := by
  rw [sum_quadratic_query_phase, mul_comm (digitPhase hζ _), sq, mul_assoc, invOf_mul_cancel_left]

/-- Fourier inversion of a phase diagonal in the pairs of coordinates
factors into the product of the individual normalized two-digit sums. -/
theorem diagonal_kernel_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hζ : IsPrimitiveRoot ζ ℓ) (x y s t b : ι → ZMod ℓ) :
    (⅟ (ℓ : K)) ^ (2 * Fintype.card ι) *
      (∑ X : ι → ZMod ℓ, ∑ Z : ι → ZMod ℓ,
        digitPhase hζ (∑ i, ((x i - s i) * X i + (y i - t i) * Z i)) *
        digitPhase hζ (∑ i, b i * X i * Z i)) =
      ∏ i, ((⅟ (ℓ : K)) ^ 2 * ∑ X : ZMod ℓ, ∑ Z : ZMod ℓ,
        digitPhase hζ ((x i - s i) * X + (y i - t i) * Z + b i * X * Z)) := by
  let f (i : ι) (X Z : ZMod ℓ) :=
    digitPhase hζ ((x i - s i) * X + (y i - t i) * Z + b i * X * Z)
  simp_rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib, digitPhase_sum]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, pow_mul]
  congr 1
  change (∑ X : ι → ZMod ℓ, ∑ Z : ι → ZMod ℓ, ∏ i, f i (X i) (Z i)) =
    ∏ i, ∑ X : ZMod ℓ, ∑ Z : ZMod ℓ, f i X Z
  rw [Fintype.prod_sum (fun i X => ∑ Z : ZMod ℓ, f i X Z)]
  exact Finset.sum_congr rfl fun X _ => (Fintype.prod_sum (fun i Z => f i (X i) Z)).symm

variable [Fintype C] [Fintype J] [Fintype U]

/-- The inverse Fourier kernel of a nonzero query power is a chirp on the
active slots times the identity kernel on the spectator slots. -/
theorem primeCommonSplit_kernel (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (j : J) (a : (ZMod ℓ)ˣ)
    (x y s t : C × (J ⊕ U) → ZMod ℓ) :
    (⅟ (ℓ : K)) ^ (2 * Fintype.card (C × (J ⊕ U))) *
      (∑ X : C × (J ⊕ U) → ZMod ℓ, ∑ Z : C × (J ⊕ U) → ZMod ℓ,
        digitPhase hζ (∑ i, ((x i - s i) * X i + (y i - t i) * Z i)) *
        digitPhase hζ ((a : ZMod ℓ) * primeQueryExponent (Function.curry X) (Function.curry Z) j)) =
      (⅟ (ℓ : K)) ^ Fintype.card (C × (Unit ⊕ U)) *
        digitPhase hζ (∑ i : C × (Unit ⊕ U),
          (x (primeQueryActiveSlot j i) - s (primeQueryActiveSlot j i)) * (↑a⁻¹ : ZMod ℓ) *
            (t (primeQueryActiveSlot j i) - y (primeQueryActiveSlot j i))) *
        (if x ∘ primeQuerySpectatorSlot j = s ∘ primeQuerySpectatorSlot j ∧
          y ∘ primeQuerySpectatorSlot j = t ∘ primeQuerySpectatorSlot j then 1 else 0) := by
  let b : C × (J ⊕ U) → ZMod ℓ :=
    fun i => Sum.elim (fun k => if k = j then (a : ZMod ℓ) else 0) (fun _ => a) i.2
  have hq (X Z : C × (J ⊕ U) → ZMod ℓ) :
      (a : ZMod ℓ) * primeQueryExponent (Function.curry X) (Function.curry Z) j =
        ∑ i, b i * X i * Z i := by
    simp [b, primeQueryExponent, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Finset.mul_sum, mul_add, ite_mul, mul_assoc]
  let g (i : C × (J ⊕ U)) := (⅟ (ℓ : K)) ^ 2 *
    ∑ X : ZMod ℓ, ∑ Z : ZMod ℓ,
      digitPhase hζ ((x i - s i) * X + (y i - t i) * Z + b i * X * Z)
  simp_rw [hq]
  rw [diagonal_kernel_product hζ x y s t b]
  change (∏ i, g i) = _
  rw [← (primeQuerySlotEquiv j).prod_comp g, Fintype.prod_sum_type]
  have hactive (i : C × (Unit ⊕ U)) :
      b (primeQueryActiveSlot j i) = a := by
    rcases i with ⟨c, u | u⟩ <;> simp [primeQueryActiveSlot, b]
  have hother (i : C × {k : J // k ≠ j}) :
      b (primeQuerySpectatorSlot (U := U) j i) = 0 := by
    simp [primeQuerySpectatorSlot, b, i.2.property]
  change (∏ i, g (primeQueryActiveSlot j i)) * (∏ i, g (primeQuerySpectatorSlot j i)) = _
  simp only [g, hactive, hother, zero_mul, add_zero, active_kernel, spectator_kernel]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← digitPhase_sum, Fintype.prod_boole]
  simp only [Function.comp_def, funext_iff, forall_and, mul_assoc]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeSpectrumEquiv
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

variable {ι : Type*} [Fintype ι] {ℓ : ℕ}

variable [NeZero ℓ] {K : Type*} [CommRing K] {ζ : K}

variable [Invertible (ℓ : K)]

theorem primeSpectrumEquiv_symm_apply (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (v : PrimeSpectrumDigits ι ℓ → K) (x : PrimeSpectrumDigits ι ℓ) :
    (primeSpectrumEquiv hζ).symm v x = (⅟ (ℓ : K)) ^ (2 * Fintype.card ι) *
      ∑ ω, digitPhase hζ (-(primeSpectrumPair x ω)) * v ω := rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeSpectrumQueries
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

/-- Ordinary matrix entries are the inversion sum at the input minus the output. -/
theorem primeSpectrumMultiplier_matrix (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (f : PrimeSpectrumDigits ι ℓ → K) (s x : PrimeSpectrumDigits ι ℓ) :
    (primeSpectrumMultiplier hζ f).toMatrix' s x = (⅟ (ℓ : K)) ^ (2 * Fintype.card ι) *
      ∑ X : ι → ZMod ℓ, ∑ Z : ι → ZMod ℓ,
        digitPhase hζ (∑ i, ((x.1 i - s.1 i) * X i + (x.2 i - s.2 i) * Z i)) * f (X, Z) := by
  rw [LinearMap.toMatrix'_apply, primeSpectrumMultiplier_apply, primeSpectrumEquiv_symm_apply]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Z _ => ?_
  simp only [Pi.mul_apply, primeSpectrumEquiv_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
  rw [mul_comm (f (X, Z)), ← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [primeSpectrumPair, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Multiplication of spectral scalars corresponds to composition in ordinary coordinates. -/
noncomputable def primeSpectrumMultiplierHom (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] :
    (PrimeSpectrumDigits ι ℓ → K) →* Module.End K (PrimeSpectrumDigits ι ℓ → K) where
  toFun := primeSpectrumMultiplier hζ
  map_one' := by ext v ω; simp [primeSpectrumMultiplier_apply]
  map_mul' f g := by ext v ω; simp [Module.End.mul_apply, primeSpectrumMultiplier_apply, mul_assoc]

theorem primeSpectrumMultiplier_pow (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (f : PrimeSpectrumDigits ι ℓ → K)
    (n : ℕ) : (primeSpectrumMultiplier hζ f) ^ n = primeSpectrumMultiplier hζ (f ^ n) :=
  ((primeSpectrumMultiplierHom hζ).map_pow f n).symm

/-- The ordered product of the ordinary queries multiplies their phases, for an arbitrary
finite family of exponents. -/
theorem primeSpectrumQuery_prod (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] {m : ℕ}
    (k : Fin m → PrimeSpectrumDigits ι ℓ → ZMod ℓ) :
    (List.ofFn fun j => primeSpectrumQuery hζ (k j)).prod =
      primeSpectrumMultiplier hζ (fun ω => ∏ j, digitPhase hζ (k j ω)) := by
  let f (j : Fin m) (ω : PrimeSpectrumDigits ι ℓ) := digitPhase hζ (k j ω)
  have h := ((primeSpectrumMultiplierHom hζ).map_list_prod (List.ofFn f)).symm
  have hf : (∏ j, f j) = fun ω => ∏ j, digitPhase hζ (k j ω) := by
    funext ω
    exact Finset.prod_apply ..
  rw [← hf]
  simpa [List.map_ofFn, List.prod_ofFn, Function.comp_def, f,
    primeSpectrumMultiplierHom, primeSpectrumQuery] using h

/-- Raising a query to a digit power multiplies its exponent by that digit. -/
theorem primeSpectrumQuery_pow (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (k : PrimeSpectrumDigits ι ℓ → ZMod ℓ)
    (a : ZMod ℓ) : (primeSpectrumQuery hζ k) ^ a.val =
      primeSpectrumQuery hζ (fun ω => a * k ω) := by
  unfold primeSpectrumQuery
  rw [primeSpectrumMultiplier_pow]
  congr 1
  funext ω
  rw [Pi.pow_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem primeSpectrumQuery_pow_matrix (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] (k : PrimeSpectrumDigits ι ℓ → ZMod ℓ)
    (a : ZMod ℓ) (s x : PrimeSpectrumDigits ι ℓ) :
    ((primeSpectrumQuery hζ k) ^ a.val).toMatrix' s x = (⅟ (ℓ : K)) ^ (2 * Fintype.card ι) *
      ∑ X : ι → ZMod ℓ, ∑ Z : ι → ZMod ℓ,
        digitPhase hζ (∑ i, ((x.1 i - s.1 i) * X i + (x.2 i - s.2 i) * Z i)) *
          digitPhase hζ (a * k (X, Z)) := by
  rw [primeSpectrumQuery_pow]
  exact primeSpectrumMultiplier_matrix hζ _ s x

variable {C J U : Type*} [Fintype C] [Fintype J] [Fintype U]

/-- The repaired product has the ordinary matrix of the unshifted quadratic tuple query. -/
theorem primeSpectrumQueryProduct_matrix (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (hm : Fintype.card J ≡ 1 [MOD ℓ]) :
    (primeSpectrumMultiplier hζ (fun ω : PrimeSpectrumDigits (C × (J ⊕ U)) ℓ =>
      ∏ j, primeQueryMultiplier (digitPhase hζ) (Function.curry ω.1) (Function.curry ω.2) j)).toMatrix' =
      Matrix.of (fun s x => primeTupleKernelRing hζ x.1 x.2 s.1 s.2) := by
  let f (ω : PrimeSpectrumDigits (C × (J ⊕ U)) ℓ) :=
    ∏ j, primeQueryMultiplier (digitPhase hζ) (Function.curry ω.1) (Function.curry ω.2) j
  ext s x
  refine (primeSpectrumMultiplier_matrix hζ f s x).trans ?_
  rw [Matrix.of_apply, ← primeQueryProduct_kernel_ring hζ hm x.1 x.2 s.1 s.2]
  congr 1
  refine Finset.sum_congr (by ext; simp) fun X _ => ?_
  exact Finset.sum_congr (by ext; simp) fun Z _ => rfl

/-- Composing the ordinary query operators for all distinguished digits gives
the quadratic tuple kernel, including its Fourier-inversion normalization. -/
theorem primeSpectrumQuery_prod_matrix {m : ℕ} (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (hm : m ≡ 1 [MOD ℓ]) :
    (List.ofFn (fun j : Fin m => primeSpectrumQuery hζ
      (fun ω : PrimeSpectrumDigits (C × (Fin m ⊕ U)) ℓ =>
        primeQueryExponent (Function.curry ω.1) (Function.curry ω.2) j))).prod.toMatrix' =
        Matrix.of (fun s x => primeTupleKernelRing hζ x.1 x.2 s.1 s.2) := by
  let k (j : Fin m) (ω : PrimeSpectrumDigits (C × (Fin m ⊕ U)) ℓ) :=
    primeQueryExponent (Function.curry ω.1) (Function.curry ω.2) j
  exact (congrArg LinearMap.toMatrix' (primeSpectrumQuery_prod hζ k)).trans
    (primeSpectrumQueryProduct_matrix (C := C) (J := Fin m) (U := U) hζ (by simpa using hm))

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeCommonQuery
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Every ordinary query power is the common kernel in label coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Classical

variable {ℓ : ℕ} [NeZero ℓ] {K : Type*} [CommRing K] [Invertible (ℓ : K)] {ζ : K}
variable {C J U E : Type*} [Fintype C] [Fintype J] [Fintype U]
variable [AddCommGroup E] [Module (ZMod ℓ) E]

/-- Simultaneous spectral exponent of each query, in the ordinary array's frequencies. -/
noncomputable def primeCommonQueryExponents (ω : PrimeSpectrumDigits (C × (J ⊕ U)) ℓ) (j : J) : ZMod ℓ :=
  primeQueryExponent (Function.curry ω.1) (Function.curry ω.2) j

/-- The common-coordinate transfer on a diagonal label block is exactly the
matrix of the specified power of the ordinary query. This identity holds
simultaneously for all choices of distinguished slot and paired label charts. -/
theorem primeCommonKernel_eq_queryPower (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ]
    (B : E →ₗ[ZMod ℓ] E →ₗ[ZMod ℓ] ZMod ℓ)
    (p q : (Unit ⊕ U → ZMod ℓ) ≃ₗ[ZMod ℓ] E)
    (hpq : ∀ x y, B (p x) (q y) = dotProduct x y)
    (j : J) (a : (ZMod ℓ)ˣ) :
    (primeCommonKernel (C := C) (T := PrimeCommonSpectators C j ℓ) hζ B a (Fintype.card (Unit ⊕ U))).submatrix
      (primeCommonQueryChart j p q) (primeCommonQueryChart j p q) =
      ((primeSpectrumQuery hζ (fun ω => primeCommonQueryExponents ω j)) ^ (a : ZMod ℓ).val).toMatrix' := by
  let A := (dotProductBilin (ZMod ℓ) (ZMod ℓ) :
    (Unit ⊕ U → ZMod ℓ) →ₗ[ZMod ℓ] (Unit ⊕ U → ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ)
  have hc := primeCommonKernel_chart (C := C) (T := PrimeCommonSpectators C j ℓ)
    hζ a (Fintype.card (Unit ⊕ U)) A B p q hpq
  change ((primeCommonKernel (C := C) (T := PrimeCommonSpectators C j ℓ) hζ B a
    (Fintype.card (Unit ⊕ U))).submatrix (primeCommonChart p q) (primeCommonChart p q)).submatrix (primeCommonQueryPack j)
    (primeCommonQueryPack j) = _
  rw [hc]
  ext o i
  have hp := primeSpectrumQuery_pow_matrix (ι := C × (J ⊕ U)) hζ
    (fun ω => primeCommonQueryExponents ω j) (a : ZMod ℓ) o i
  refine Eq.trans ?_ (hp.symm.trans (toMatrixEntry_instances _ _ _ _ _ o i))
  have hk := primeCommonSplit_kernel hζ j a i.1 i.2 o.1 o.2
  refine Eq.trans ?_ hk.symm |>.trans ?_
  · have hs : (primeCommonQueryPack j i).2 = (primeCommonQueryPack j o).2 ↔
        i.1 ∘ primeQuerySpectatorSlot j = o.1 ∘ primeQuerySpectatorSlot j ∧
        i.2 ∘ primeQuerySpectatorSlot j = o.2 ∘ primeQuerySpectatorSlot j :=
      Prod.mk.injEq .. |>.to_iff
    simp only [Matrix.submatrix_apply, primeCommonKernel]
    by_cases h : (primeCommonQueryPack j i).2 = (primeCommonQueryPack j o).2
    · rw [ite_eq_left h, ite_eq_left (hs.mp h), mul_one, Fintype.card_prod]
      congr 2
      change (↑a⁻¹ : ZMod ℓ) * ∑ c, ∑ u, (i.1 (primeQueryActiveSlot j (c,u)) -
        o.1 (primeQueryActiveSlot j (c,u))) * (o.2 (primeQueryActiveSlot j (c,u)) -
          i.2 (primeQueryActiveSlot j (c,u))) = _
      simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, mul_left_comm (↑a⁻¹ : ZMod ℓ)]
    · rw [ite_eq_right h, ite_eq_right (hs.not.mp h), mul_zero]
  · congr 1
    exact Finset.sum_congr (by ext; simp) fun X _ => Finset.sum_congr (by ext; simp) fun Z _ => rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectangleTransfer
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-coordinate transfers between ordinary query arrays -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
namespace BitRoutingGeometry

variable {ℓ L b : ℕ} [Fact ℓ.Prime] (G : BitRoutingGeometry ℓ L b)

/-- The ordinary coordinates of a paired row in the pencil. -/
noncomputable abbrev RowAddress (m f : ℕ) := PrimeSpectrumDigits (Fin f × (Fin m ⊕ Fin (G.D-1))) ℓ

/-- Common kernel in the target and source label charts, including transfers between labels. -/
noncomputable def transfer {K : Type*} [CommRing K] [Invertible (ℓ : K)] {ζ : K}
    (hζ : IsPrimitiveRoot ζ ℓ) {m : ℕ} (f : ℕ) (a : (ZMod ℓ)ˣ) (j : Fin m)
    (w v : BitLabel L b) : Matrix (G.RowAddress m f) (G.RowAddress m f) K :=
  (primeCommonKernel (C := Fin f) (T := PrimeCommonSpectators (Fin f) j ℓ) hζ G.form a G.D).submatrix
    (G.queryChart f j w) (G.queryChart f j v)

end BitRoutingGeometry

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Local
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Cancellation motif at a single stage plane. T are triple indices (vary current
tensor factor), C labels central scratch. Side scratch for all pairs of triples,
though only neighbors will be touched between terminals. -/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net
open Finset
namespace Motif
variable (T C : Type)
variable {T C} {R : Type}

noncomputable instance instFintypePhysicalBank : Fintype PhysicalBank where
  elems := {.x, .y}
  complete := by
    intro bank
    cases bank <;> simp

end Motif
end Net

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Triple
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.march_len _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.rhythm_len
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net
open Finset Motif
namespace Triple
variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def phase : Loom (Triple J) (J ⊕ Fin 1) where
  near := fun a b => decide (common a b % 2 = 0)
  sideCoef := fun a b => if common a b = 2 then .half true else .half false
  getCoef := fun a c => match c with
    | .inl j => spot a j
    | .inr _ => .unit false
  putCoef := fun a c => match c with
    | .inl j => if j ∈ a.val then .half false else .none
    | .inr _ => .half true

omit [Fintype J] in
theorem phase_near_symm (a b : Triple J) : phase.near a b = phase.near b a := by
  simp [phase, common_symm a b]

variable {R : Type} [Ring R]

theorem half_read (h : R) (p : Prop) [Decidable p] :
    Amount.read h (if p then .half false else .none) = if p then h else 0 := by
  split <;> simp_all [Amount.read]

end Triple
end Net

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Tensor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm'' _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.orthog _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.pins _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Notch.pins _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.kernel_at _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Tensor
open Finset Matrix
variable {I J R : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [CommRing R]

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem flip (a : I → Mat J R) : (mat a).transpose = mat (fun i => (a i).transpose) := rfl

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem outer (a b : I → Vec J R) :
    mat (fun i => vecMulVec (a i) (b i)) = vecMulVec (vec a) (vec b) := by
  ext x y
  simp [vec, app, vecMulVec_apply, Finset.prod_mul_distrib]

end Net.Tensor

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Pins
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.book _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm'' _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.kernel_at _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Tensor
open Finset Matrix Chart

namespace License
variable {T J R : Type} [DecidableEq T] [Fintype J] [DecidableEq J] [CommRing R]

variable (v w : T → Vec J R) {t u : T}
variable (hb : ∀ a, a=t ∨ a=u → ∀ b, b=t ∨ b=u → w a ⬝ᵥ v b = if a=b then 1 else 0)
variable (atA : T → J) (diff : t ≠ u → atA t ≠ atA u)

include diff in
theorem byKick (z : ∀ x : R, x+x=0)
    (hb : ∀ a, a=t ∨ a=u → ∀ b, b=t ∨ b=u → v a ⬝ᵥ v b = if a=b then 1 else 0)
    (zero : ∀ a, a=t ∨ a=u → ∀ b, b=t ∨ b=u → v b (atA a) = 0) :
    Nonempty (License T J R (fun c => c.pull = c.push.transpose)
      (fun a => vecMulVec (v a) (v a)) t u) := by
  let P := ids atA t u
  let X := decode atA t u
  have oo := vec_ortho v v hb atA diff
  have ex : ∀ i ∈ P, ∀ j ∈ P, (v ∘ X) j i = 0 := by
    intro i hi j _
    have va := zero (X i) (decode_bound ..) (X j) (decode_bound ..)
    simpa [roundtrip atA diff i hi, Function.comp_apply, X] using va
  refine ⟨⟨Kick.mint P (v ∘ X) z ex oo, rfl, atA, diff, ?_⟩⟩
  intro a h
  have ha : atA a ∈ P := by rcases h with rfl|rfl <;> simp [P, ids]
  rw [Kick.pins P _ z ex oo _ ha]
  simp only [X, Function.comp_apply, decode_at atA diff a h]

end License
end Net.Tensor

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
open Finset Tensor Matrix
variable {J R : Type} [Fintype J] [DecidableEq J] [CommRing R]

-- pick two external pivots (only use one when triples coincide)
theorem exterior (c : 8 ≤ Fintype.card J) (a b : Triple J) :
    ∃ i j : J, i ≠ j ∧ ∀ t, t=a ∨ t=b → i ∉ t.val ∧ j ∉ t.val := by
  let u := univ \ (a.val ∪ b.val)
  have cu : 1 < u.card := by
    have key := Finset.card_union_le a.val b.val
    rw [a.property,b.property] at key
    dsimp [u]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨i,hi,j,hj,d⟩ := Finset.one_lt_card.mp cu
  refine ⟨i,j,d,?_⟩
  simp only [u, mem_sdiff, mem_union] at hi hj
  rintro t (h|h)
  all_goals subst t; tauto

noncomputable def binary (t : Triple J) : Mat J (ZMod 2) := vecMulVec (oneIn _ t) (oneIn _ t)

end Net.Triple

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Weight
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.book _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm'' _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.orthog _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.pins _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Notch.pins _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.Quarter.bright _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.Quarter.fine _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.Quarter.null _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.Quarter.sing _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.common _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.kernel_at _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.osc_zero _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh
theorem flip_clock (a : Clock) : a+a = 2*a := (two_mul a).symm
-- odd classification
theorem tick (a : Clock) (h : 2*a=2) : a=1 ∨ a= -1 := by revert a; decide

open Finset Matrix Tensor
variable {J : Type} [Fintype J] [DecidableEq J]
omit [Fintype J] [DecidableEq J] in
theorem neg_eq (v : Addr J) : -v=v := by
  funext t; change -(v t)= v t
  have := double (v t)
  exact neg_eq_of_add_eq_zero_left this

omit [DecidableEq J] in
theorem scaled (v : Addr J) (a : B) : weight (a • v) = weight v * digit a := by
  rcases bit_value a with e|e
  · simp [e, digit]
  rw [e, one_smul, show digit 1=1 by decide, mul_one]

variable (z : Chart J B) (orth : z.pull = z.push.transpose)
include orth in
theorem star (i : J) : z.dual i = z.primal i := by
  unfold Chart.dual Chart.primal; rw [orth]; rfl

include orth in
theorem respects (i j : J) : z.primal i ⬝ᵥ z.primal j = if i=j then 1 else 0 := by
  have e := congrFun (congrFun z.rev i) j
  simpa [orth, dotProduct, mul_apply, one_apply, Chart.primal] using e

omit [DecidableEq J] in
theorem outer_apply (p q x : Addr J) :
    vecMulVec p q *ᵥ x = (q ⬝ᵥ x) • p := by
  funext i
  simp only [mulVec, dotProduct, vecMulVec, of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply sum_congr rfl; intros; ring

include orth in
theorem carve (s : Finset J) (x : Addr J) :
    (∑ i ∈ s, z.ray i) *ᵥ x =
      ∑ i ∈ s, (z.primal i ⬝ᵥ x) • z.primal i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, add_mulVec, ih,
      Chart.ray, outer_apply, star z orth]

end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Stamp
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh
open Finset Matrix Tensor Motif _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo
variable {J T : Type} [DecidableEq J] [Fintype J] [DecidableEq T]

variable (P : T → Mat J B)
noncomputable def standing (l : Place T) (x : Addr (S → J)) := weight (operator P l *ᵥ x)

end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Second
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Shuttle
open Finset Matrix Motif Tensor _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo Walsh
noncomputable abbrev FPclock := Bank Piece (Core⊕Fin 1)
noncomputable abbrev adapt (a b : Piece) : Prop := Triple.phase.near a b = true
noncomputable def addressPhase := standing (Triple.binary (J:=Core))

variable {R : Type} [CommRing R]

noncomputable def rayQ (a : Keys Piece) : Addr Point := Tensor.vec (fun j => Triple.oneIn B (a j))
theorem opener (a : Keys Piece) :
    proj Triple.binary 0 a = Matrix.vecMulVec (rayQ a) (rayQ a) := by
  rw [rayQ, proj, Tensor.Plate.cube, ← Tensor.outer]
  congr 1

noncomputable def witness (w : FPclock) : Addr Point :=
  match w with
  | .inl a => rayQ a
  | _ => 0

end Net.Shuttle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Staff_Nat
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Staff
open Strip Code Loom Dims Iter

variable {I : Type} (r : Regime I)
variable {r}
theorem Classified.learn (s : I → Bool) (h : r.Has s) :
    Classified r (fun i=> s i=true) :=
  ⟨s,h,fun _=> Iff.rfl⟩

-- transfer Realizes premise across any Has tally from back transport
end Staff

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Shape
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Filter

theorem load_below (n) :
    load n ≤ 2*(4*amount n+1) := logBound _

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
noncomputable section

noncomputable def reward (n:ℕ):ℝ := (beta n:ℝ)^((1:ℝ)-(2:ℝ)⁻¹^(182:ℕ))
end
end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Spacing
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Nat URL-gap construction from project independent variant Docs/Roadmap. -/
namespace Param

theorem square_{d t : ℕ} (v : 1 ≤ d) (w:(256*d)^2≤ t) :
    let J := root_ d t
    Odd J ∧ 64*d ≤ J ∧ Margin d t (J^2) := by
  let D := high8 d
  let u := seed d t
  let q := Nat.sqrt u
  let J := root_ d t
  change Odd J ∧ 64*d ≤ J ∧ Margin d t (J^2)
  have d₁ : 8 ≤ D := by unfold D high8; omega
  have d₂ : D-1+1=D := by omega
  have hp : (66*d)^2 ≤ u := by
    unfold u seed
    apply (Nat.le_div_iff_mul_le (by omega : 0<D)).mpr
    change _*D ≤ (D-1)*t
    have a : 2*(66*d)^2 ≤ t := le_trans (by nlinarith : _ ≤ (256*d)^2) w
    calc
      _ ≤ (66*d)^2*(2*(D-1)) := by gcongr; omega
      _ = (D-1)*(2*(66*d)^2) := by ring
      _ ≤ _ := by gcongr
  have hq : 66*d ≤ q := Nat.le_sqrt'.mpr hp
  have hj : J≤q ∧ q≤J+2 := by unfold J root_; change _ ≤ q ∧ q ≤ 2*(q/2)-1+2; change 2*(q/2)-1≤ q ∧ _; omega
  have hJ : 64*d≤ J := by omega
  have s0 : J^2≤u := le_trans (Nat.pow_le_pow_left hj.1 2) (Nat.sqrt_le' _)
  have s1 : u < (J+3)^2 := (Nat.lt_succ_sqrt' u).trans_le (Nat.pow_le_pow_left (by change q+1 ≤ _; omega) 2)
  have v0 : D*J^2 ≤ (D-1)*t := by
    apply le_trans (Nat.mul_le_mul_left D s0)
    unfold u seed; change D*(_/D)≤_; rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have v1 : (D-1)*t < D*(J+3)^2 := by
    unfold u seed at s1
    rw [Nat.div_lt_iff_lt_mul (show 0<D by omega)] at s1
    rw [mul_comm D]
    exact s1
  -- D*(6J+9) ≤ t
  have a : J^2 ≤ t := by
    refine s0.trans ?_
    -- u ≤ ((D)*t)/D
    unfold u seed
    change (D-1)*t/D ≤ _
    calc
     _ ≤ D*t/D := Nat.div_le_div_right (by gcongr; omega)
     _ = _ := Nat.mul_div_cancel_left t (by omega)
    -- rw t everywhere!
  have e : D*(6*J+9) ≤ t := by
    refine le_trans ?_ a
    have h : 6*J+9 ≤ 7*J := by omega
    calc
     _ ≤ D*(7*J) := by gcongr
     _ = (7*D)*J := by ring
     _ ≤ _ := by rw [pow_two]; apply Nat.mul_le_mul_right; unfold D high8; omega
  refine ⟨?_,hJ,⟨?_,v0⟩⟩
  · refine ⟨q/2-1,?_⟩
    unfold J root_
    change 2*(q/2)-1=_
    omega
  change (D-2)*t≤ _
  change (D-2)*t≤ D*J^2
  have c : D-1=(D-2)+1 := by omega
  rw [show (J+3)^2=J^2+(6*J+9) by ring,Nat.mul_add] at v1
  nlinarith

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Progression
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param

theorem stage_margin {d t D i} (a : 1≤d) (b : 1≤D) (c : i<d)
    (h : 128*d^2*D≤t) :
    Margin d t (stage d t D i) := by
  let B := 8*d
  let C := B*D
  let F := (B-2)*t
  have b₁ : 2 ≤ B := by dsimp [B]; omega
  have c₁ : 0<C := by unfold C; exact Nat.mul_pos (by omega) b
  have u : F/C*C≤F := Nat.div_mul_le_self _ _
  have v : F<C*lift_ d t D := by
    unfold lift_
    change F < C*(F/C+1)
    rw [mul_comm C]; apply (Nat.div_lt_iff_lt_mul c₁).mp; omega
  refine ⟨le_trans (Nat.le_of_lt v) ?_,?_⟩
  · unfold stage C B
    rw [show 8*d*(_*D+1) = (8*d*D)*lift_ d t D +(8*d*D)*i+8*d by ring]
    omega
  have q : (B-2)+1=B-1 := by omega
  change B*stage d t D i ≤ _
  change _ ≤ (B-1)*t
  rw [← q,Nat.add_mul,one_mul]
  unfold stage lift_
  change B*((F/C+1+i)*D+1)≤ F+t
  have e : C*(1+i)+B≤t := by
    refine le_trans ?_ h
    unfold C B
    have t := Nat.mul_le_mul_left (8*d*D) (by omega : 1+i ≤ d)
    have n : 8*d ≤ 8*d*D*d := le_trans (by nlinarith [Nat.mul_le_mul_left (8*d) b] : 8*d ≤ 8*d*D) (by
      exact Nat.le_mul_of_pos_right _ a)
    nlinarith [Nat.zero_le (d^2*D)]
  rw [show B*((F/C+1+i)*D+1)=F/C*C+(C*(1+i)+B) by unfold C; ring]
  exact Nat.add_le_add u e

theorem stage_odd {d t J i} : Odd (stage d t (red d J) i) := by
  let v := lift_ d t (red d J)
  refine ⟨Nat.factorial d*J*(v+i),?_⟩
  unfold stage red
  unfold v red
  ring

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
variable {n:ℕ} (h:Season n)
include h
theorem large : 1 ≤ n := by
  rcases n with _|n
  · have v := h.wide
    have p : 1≤load 0 := Nat.pow_pos (by decide)
    have x : 1≤P 0 := budget_p _
    nlinarith [Nat.mul_le_mul p x]
  · omega

end Season
end Scale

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
-- fits code
structure Lines (x:List S) (f:Fin n→ℤ) : Prop where
  issued : ∃ v:Fin n→S, x=List.ofFn v ∧ ∀ i,whole (v i)=f i
structure frame (x:F) (p:Notes n) : Prop where
  l_ : Lines x.1 p.1
  verify : whole x.2=p.2
structure shown (p:Plan) (x:Scene n) (k:ℕ) : Prop where
  stack : ∃ f:Fin n→Brick,p.1= List.ofFn f ∧
    (∀ i, Lines (f i).2 (x.square i)) ∧ ∀ i,whole (f i).1=x.ray i
  end_ : whole p.2.1 = x.end_
  serial : p.2.2=tally k

theorem lockS (f g:Fin n→S) :
    lock times Z0 Z0 (List.ofFn f,List.ofFn g)=List.ofFn (fun i=> times (f i,g i)) := by
  let V:=List.ofFn id (n:=n)
  have e (g : Fin n→S) : List.ofFn g = V.map g := by simp [V,List.map_ofFn]
  have t:= fair f g V Z0 Z0
  rw [lock,e f,e g,t]
  unfold V; rw [List.map_map,List.map_ofFn]; rfl
end Garden

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Germ
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Garden
open Brief Staff Strip Code Carry IntegerMultiplication.Fourier Finset
-- exact integer scale implementation. assumptions denominators positive.
noncomputable section
noncomputable def jewel (D:ℕ) (i:ℤ) : ℕ :=
  if D<(i.natAbs) then 0 else Nat.choose (2*D) (unoff D i)
theorem jewel_le (D i): jewel D i ≤ 2^(2*D) := by unfold jewel; split; exact Nat.zero_le _; exact Nat.choose_le_two_pow ..
theorem jewel_pos (D i) (v:i.natAbs ≤ D):
    0 < jewel D i := by
  unfold jewel
  rw [ite_eq_right (Nat.not_lt.mpr v)]
  apply Nat.choose_pos
  unfold unoff; omega

variable {s:ℕ} (t D:ℕ) [NeZero s]
noncomputable abbrev value_ (i:Spot s) := jewel D (delta s t i)
noncomputable def blocks : ℤ := ∏ i:Spot s, (value_ t D i:ℤ)
noncomputable def left (i:Spot s) : ℤ := ∏ j:Spot s,if j=i then 1 else (value_ t D j:ℤ)
omit [NeZero s] in
theorem leftr (i:Spot s) :
    value_ t D i * left t D i = blocks (s:=s) t D := by
  let V j:ℤ:=value_ t D (j:Spot s)
  let W j:ℤ:=if j=i then V i else 1
  let L j:ℤ:=if j=i then 1 else V j
  have e (j:Spot s): V j=W j*L j := by unfold W L; split <;> simp_all
  unfold blocks left
  change V i* (∏ j,L j)=∏ j,V j
  calc
    V i*(∏ j,L j)= (∏ j:Spot s,W j)*∏ j,L j := by simp [W]
    _ = ∏ j:Spot s,W j*L j := (Finset.prod_mul_distrib).symm
    _ = _ := by simp only [← e]

noncomputable def baseline (s:ℕ):ℤ := t*blocks (s:=s) t D
noncomputable def begins (i j:Spot s):ℤ :=
  if i=j then 4^D*left t D i else 0
noncomputable def bends_ (i : Spot s) (a:ℤ):ℤ :=
  (t:ℕ)*(left t D i : ℤ)*(jewel D (delta s t i - t*a):ℤ)
noncomputable def first (j:Spot s):Notes s :=
  (fun i=> begins t D i j,1)

variable (v:∀ i:Spot s,(delta s t i).natAbs ≤D)
include v
omit [NeZero s] v in
theorem beginCast (i j:Spot s) :
    ((begins t D i j):ℝ)=(4:ℝ)^D*(left t D i:ℝ)*(if i=j then 1 else 0) := by
  unfold begins; split <;> simp

end
end Garden

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Flurry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue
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

omit [NeZero s] in
theorem common (f: Spot s→ℤ) (hf:∀i, 0 ≤f i ∧ f i ≤2^(2*D)):
    |∏ x:Spot s,f x| ≤ (2:ℤ)^(2*D*s) := by
  rw [pow_mul]
  rw [abs_of_nonneg (prod_nonneg fun _ _=> (hf _).1)]
  calc
    _ ≤ ∏ i:Spot s,(2:ℤ)^(2*D) := Finset.prod_le_prod (fun i _=> (hf i).1) (fun i _ => (hf i).2)
    _ = _ := by simp [Spot]
omit [NeZero s] in
theorem valueHold (i:Spot s):
    (0:ℤ) ≤ value_ t D i ∧ (value_ t D i:ℤ) ≤ 2^(2*D) :=
  ⟨by positivity,by exact_mod_cast (jewel_le ..)⟩
omit [NeZero s] in
theorem blockHold :
    |blocks (s:=s) t D| ≤ (2:ℤ)^(2*D*s) := common _ _ (valueHold t D)
omit [NeZero s] in
theorem fence (i:Spot s) :
    |left t D i| ≤ (2:ℤ)^(2*D*s) :=
  common _ (fun j=>if j=i then 1 else (value_ t D j:ℤ)) (by
    intro j; split
    · exact ⟨by decide,one_le_pow₀ (by norm_num)⟩
    exact valueHold t D j)

omit [NeZero s] in
theorem baseline_p (v:∀ i:Spot s,(delta s t i).natAbs ≤D) (ht:0<t):
    0 < baseline t D s := by
  unfold baseline blocks
  refine mul_pos (by exact_mod_cast ht) (prod_pos (fun i _=>?_))
  exact_mod_cast (jewel_pos _ _ (v i))
omit [NeZero s] in
theorem baseHold :
    |baseline t D s| ≤ (2:ℤ)^(preset D s t) := by
  unfold baseline
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  have A : (t:ℤ)≤ (2:ℤ)^t := by exact_mod_cast (Nat.lt_pow_self (a:=2) (n:=t) (by decide)).le
  calc
    _ ≤ 2^t*2^(2*D*s) := by gcongr; exact blockHold ..
    _ = (2:ℤ)^(2*D*s+t) := by rw [pow_add,mul_comm]
    _ ≤ _ := by unfold preset; gcongr <;> [norm_num;nlinarith]
omit [NeZero s] in
theorem firstHold (i j:Spot s) :
    |begins t D i j| ≤ (2:ℤ)^(preset D s t) := by
  unfold begins
  split
  · rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤4^D)]
    calc
      _ ≤ 4^D*(2:ℤ)^(2*D*s) := by gcongr; exact fence ..
      _ = (2:ℤ)^(2*D*(s+1)) := by rw [show (4:ℤ)=(2:ℤ)^2 by norm_num,← pow_mul,← pow_add]; congr 1; ring
      _ ≤ _ := by unfold preset; gcongr <;> [norm_num; omega]
  · simp

omit [NeZero s] in
theorem bentHold (i:Spot s) (a:ℤ) :
    |bends_ t D i a| ≤ (2:ℤ)^(preset D s t) := by
  unfold bends_
  rw [abs_mul,abs_mul, abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (Int.natCast_nonneg _)]
  calc
    _ ≤ (2^t * (2:ℤ)^(2*D*s))*2^(2*D) := by
      gcongr
      · exact_mod_cast (Nat.lt_pow_self (a:=2) (n:=t) (by decide)).le
      · exact fence ..
      · exact_mod_cast jewel_le ..
    _ = _ := by
      unfold preset; rw [← pow_add,← pow_add]; congr 1; ring

noncomputable def Shield (v:Notes s) (k:ℕ) : Prop :=
  (∀ i:Spot s, |v.1 i| ≤ (2:ℤ)^k) ∧ |v.2| ≤ (2:ℤ)^k
end
end Garden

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

theorem tip {n} (h:4≤n) {x:ℝ} (t:|x|≤1) :
    ‖needle n x-Fourier.cis x‖ ≤ (2:ℝ)^34*drop_ n := by
  obtain ⟨i,e⟩:= gap h t
  have q:= tower (x:=emotor (inclination n x) n) (y:=character (π*x/16)) e
    (char_norm _ |>.le) 32
  rw [char_pow] at q
  have g : character (((32:ℕ):ℝ)*(π*x/16))=Fourier.cis x := by
    unfold character Fourier.cis
    congr 2
    push_cast <;> ring
  rw [g] at q
  apply q.trans
  calc
    _ ≤ (2:ℝ)^32 * (4*drop_ n) := by gcongr
    _ = _ := by ring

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

theorem cis_half (x:ℝ) :
    (Fourier.cis (x/2)).re = Real.cos (π*x) := by
  rw [Fourier.cis,show x/2*(2*π)=π*x by ring,Complex.exp_mul_I]
  rw [← Complex.ofReal_sin,← Complex.ofReal_cos]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem pointed {n} (h:4≤n) {x:ℝ} (t:|x|≤1):
    |pin n x - Real.cos (π*x)| ≤ (2:ℝ)^34*drop_ n := by
  have L : |x/2|≤1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have P:= (throttle_gap (abs_le.mpr ⟨Real.neg_one_le_cos (π*x),Real.cos_le_one _⟩)
    (needle n (x/2)).re)
  refine P.trans ?_
  rw [← cis_half]
  have e := Complex.abs_re_le_norm (needle n (x/2) - Fourier.cis (x/2))
  simpa using e.trans (tip h L)

theorem sails {n} (h:4≤n) {x:ℝ} (t:|x|≤1) (d):
    |sail n d x - Real.cos (π*x)^(2*d)| ≤ (2*d)*(2^34*drop_ n) := by
  unfold sail
  apply (reach (p:= throttle_bound (needle n (x/2)).re) (h:=abs_le.mpr ⟨Real.neg_one_le_cos (π*x),Real.cos_le_one _⟩) (2*d)).trans
  push_cast; exact mul_le_mul_of_nonneg_left (pointed h t) (by positivity)
end
end Star

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Star_Stroke
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Star
open Code Brief Grid Carry Staff Strip Dusk
variable {J:Type} {r:Regime J}
variable (x:J→ℂ) (n k:J→ℕ)
variable (p:Realizes r n) (w: Realizes r k)
noncomputable abbrev Satisfactory (r:Regime J) (f:(i:J)→Grain (k i)) := r.Has (fun i=>Dusk.mark (f i))
end Star

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Hay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Garden
open Code Brief Carry Grid IntegerMultiplication.Fourier Staff Strip
variable {I:Type} {r:Regime I} (n:I→ℕ) (p:Realizes r n)
include p
variable {D s t l:I→ℕ}
variable [∀ i,NeZero (s i)]
variable (d:Realizes r D) (S:Realizes r s) (T:Realizes r t) (L:Realizes r l)

omit p
include d
omit d
variable {i:(j:I)→Spot (s j)}
variable (x:Figure r (fun j=>(i j).val))
include S T x

omit [∀ i,NeZero (s i)] in
theorem pointS :
    Figure r (fun j=>pickRaw (s j) (t j) (i j)) :=
  let a := Figure.of_spoken S
  let b := Figure.of_spoken T
  ((((Figure.natural 2).multiplied b).multiplied x).added a).quotients
    ((Figure.natural 2).multiplied a)

end Garden

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Deeds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Scale
open Param Staff Grid Code Brief IntegerMultiplication.Star Strip Carry Dusk
open scoped BigOperators Real
variable {I:Type} {r:Regime I} (n:I→ℕ)
variable {n}
variable (i:(j:I)→Direction (n j))
namespace RoomLine

open IntegerMultiplication.Fourier
noncomputable abbrev G (i:I):=Grain (Scale.W (n i))
noncomputable abbrev φ (x): G (n:=n) x→ℂ := meaning (Scale.F (n x)) (Scale.W (n x))
end RoomLine
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Newsroom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Scale
open Param Staff Grid Code Brief IntegerMultiplication.Star Strip Carry Dusk IntegerMultiplication.Fourier
variable {I:Type} {r:Regime I} (n:I→ℕ)

open RoomLine
variable {n} (a:(i:I)→Direction (n i))

noncomputable abbrev ord (n:I→ℕ) (i:I) := Grain (W (n i))
-- generalized gather of assignment with supplied estimates per entry
variable (v m : I→ℕ) (V:Realizes r v) (M:Realizes r m)
noncomputable abbrev Chart i := Fin (v i)→Fin (m i)→ ord n i
noncomputable abbrev Dossier (f:(i:I)→Chart (n:=n) v m i) (i:I) :=
  List.ofFn fun j=> List.ofFn fun k=> Dusk.mark (f i j k)


end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Stars
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Scale
open Param Code Carry Brief Staff Strip Loom Hook Dusk Grid IntegerMultiplication.Star
open IntegerMultiplication.Fourier
variable {I:Type} (n:I→ℕ)

variable {r:Regime I}
noncomputable abbrev hub := lanes ∘ n
noncomputable abbrev pos_ (i:Across (hub n)) := i.1
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Prism
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Halo
open Param Scale Echo Cap IntegerMultiplication.Fourier Finset
variable (n:ℕ)
variable {n} (h:Season n)

-- induction on directions
include h
noncomputable abbrev senior (i:rays (n:=n)): Direction n :=
  Sum.elim rook (fun b=> bif b then rear h else near h) i

noncomputable def gallery : rays (n:=n)≃Direction n where
  toFun:=senior h
  invFun:=origin h
  left_inv i := by cases i with
    | inl v=>exact originP h v
    | inr b=> cases b <;> first | exact originR h|exact originS h
  right_inv x := by
    refine cases_ h (fun i=>senior h (origin h i)=i) ?_ ?_ ?_ x
    · intro i; rw [originP]; rfl
    · rw [originS]; rfl
    · rw [originR]; rfl

theorem productF (f:Direction n→ℂ):
    ∏ i,f i=(∏ i:Scouts n,f (rook i))*f (near h)*f (rear h) := by
  rw [← (gallery h).prod_comp f,Fintype.prod_sum_type]
  simp [gallery,senior]
  ring

theorem sums_ (f:Tri n→ℂ):
    ∑ i,f i=
      ∑ a:primeV n,∑ b:sucV n,∑ c:dayV n,f (gluer h (a,b,c)) := by
  rw [← (prism h).symm.sum_comp f,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Group
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Halo
open Param Scale Echo Cap IntegerMultiplication.Fourier Finset Cone Grid Axon
noncomputable section
variable {n k f:ℕ}
variable (h:Season n)
include h
theorem paidA :(Focn n+2)*ell n ≤P n := by
  have p:Focn n+2=lanes n := by have v:=h.dim; unfold Focn scouts; omega
  rw [p]; exact wall_small n
theorem paidB :(1+2)*reach n ≤ P n := by
  let k:=reach n
  have v:=h.shortWidth
  have Q: reach n ≤ ell n:=by omega
  exact (Nat.mul_le_mul (h.dim) Q).trans (wall_small n)
theorem paidC :(1+2)*ell n ≤ P n :=
  le_trans (Nat.mul_le_mul_right _ (h.dim)) (wall_small n)

end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Minor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Halo
open Param Scale Echo Cap IntegerMultiplication.Fourier Finset Cone Grid Axon Dusk
open scoped ComplexConjugate
noncomputable section
variable {n:ℕ} (i:Bool)
variable (h: Season n) (b:ℕ→ G n)
@[simp] theorem wist_n (x:ℂ):‖wist i x‖=‖x‖ := by cases i <;> simp [wist]
@[simp] theorem wist_w (x:ℂ):wist i (wist i x)=x:=by cases i <;> simp [wist]

@[simp] theorem wist_g (x y:ℂ):
    ‖wist i x-wist i y‖=‖x-y‖ := by
  cases i <;> simp [wist,← map_sub]

end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Ordinal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

theorem cart_rank (s:Series A)(t:Series B) (a:A)(b:B):
    ((s.cart t).index (a,b)).val=(s.index a).val*t.count+(t.index b).val := by
  let n:=s.index a
  let m:=t.index b
  let q:=s.cart t
  have h:n.val < s.explore.length:=n.isLt
  have v:m.val<t.explore.length:=m.isLt
  have W:= prod_get _ _ _ _ h v
  let u:=n.val*t.count+m.val
  have p: u<q.count:=by
    rw [Series.count_cart]; change _< s.explore.length*t.explore.length
    unfold u; change n.val*t.explore.length+m.val<_; nlinarith [Nat.mul_le_mul_right t.explore.length h]
  have E : q.follow ⟨u,p⟩=(a,b):= by
    change (s.explore.product t.explore)[_]'_=(a,b)
    exact W.trans (Prod.ext (s.follow_index _) (t.follow_index _))
  have z:= congrArg Fin.val (show q.index (a,b)=⟨u,p⟩ by rw [← E,q.index_follow])
  exact z

theorem natural_rank {n:ℕ} (i:Fin n):
    ((Series.natural n).index i).val=i.val := by
  let s:=Series.natural n
  have j:s.follow ⟨i.val,by simp [s]⟩=i := Series.get_natural ..
  exact congrArg Fin.val (show s.index i= _ by rw [← j,Series.index_follow])
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Terminal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Strip Dims Loom Cap Atoll
variable {d:ℕ}(s:Bounds d)(u:Bool)(i:Fin d)
noncomputable abbrev road : Series (Vector_ s):=bif u then top s else bot s
noncomputable abbrev botS := Series.natural (s i)
variable [∀ i,NeZero (s i)]
theorem pos(s:Bounds d)[∀ i,NeZero (s i)]:0< Cap.space s:= Finset.prod_pos (fun _i _=> Nat.pos_of_neZero _)

end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Cap Echo Carry Moira Staff Brief
variable {I:Type}(n:I→ℕ)(h:∀i,Season (n i))(a:(i:I)→Direction (n i))(u:Bool)
noncomputable abbrev T0(i:I):Series (Tri (n i)):= road (criterion (n i)) u
include h
omit h
variable {r:Regime I}(g:Guide r n)(e:Realizes r (fun i=> (a i).val))
include g e
include h
omit e in
theorem boon : Figure r (fun i=>Cap.space (criterion (n i))):= by
  change Figure _ (fun i=> landscape (n i))
  simp_rw [show ∀ i:I,landscape _=load (n i) from fun i=>(h i).volume]
  exact (Figure.natural 2).repeated (g.exSize n)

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
open Param Scale Halo Strip Dims Adic Code Bits Axon Cap Loom Staff Brief Carry Echo
theorem recolorE : Easy recolor := (Easy.finite ink).mapping
theorem spectral (x:Raw 2):
    Bits.value (recolor x) = Adic.code x:= by
  induction x with
  | nil=>rfl
  | cons a l ih=>
    change digit (ink a)+2*Bits.value (recolor l)=a.val+2*Adic.code l
    rw [ih]; congr 1; fin_cases a <;> decide
variable {I:Type}{r:Regime I}{A:I→Type}
noncomputable section
variable (s:(i:I)→Series (A i))(k:I→ℕ)
variable (v:∀ i,(s i).count=2^k i)(h:Realizes r k)
include v h
noncomputable abbrev markNum(i:I): A i→Bits.Word:=
  fun a=> Bits.short (k i) (((s i).index a).val)

variable (n:I→ℕ)(a:(i:I)→Direction (n i))
noncomputable abbrev ν(i):=Scale.P (n i)

end
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Local
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Adic Cap Loom Staff Brief Carry Echo Moira
variable {I:Type}(n:I→ℕ)(h:∀i,Season (n i))(a:(i:I)→Direction (n i))
variable {r:Regime I}
  (A:Realizes r (fun i=>(a i).val))
include h
omit h
include A
omit A

-- define little regime. Header constructed globally via r.
noncomputable abbrev NoteHead:=Bits.Word× Tally ×Bits.Word
noncomputable abbrev topic (n:ℕ):=Bits.short (P n+1) n
theorem topic_v(n):Bits.value (topic n)=n:= by
  rw [topic,Bits.value_short]
  have V:= Nat.le_pow_clog (b:=2) (by decide) n
  have h:=Param.four_beta n
  have u:Nat.clog 2 n ≤ beta n:= Nat.le_max_right ..
  exact Nat.mod_eq_of_lt (V.trans_lt ((Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mpr (by unfold Scale.P; omega)))

end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Ticket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Adic Cap Loom Staff Brief Carry Echo Moira
variable {I:Type}(n:I→ℕ)(h:∀i,Season (n i))(a:(i:I)→Direction (n i))
noncomputable section
include h
noncomputable abbrev Ticket:= Tally×Tally

end
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Liner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Moira

variable {I:Type}(n:I→ℕ)(h:∀i,Season (n i))(a:(i:I)→Direction (n i))(u:Bool)
variable (x:(i:I)→Tri (n i)→Tree)
noncomputable abbrev stripeN := stackRun (T0 n u) x

variable {r:Regime I}
  (A:Realizes r (fun i=> (a i).val))
variable {p:I→Tree}{f:I→ℝ}
include h A
omit A
-- typed variant
variable {X:Type}[Codec X](g:(i:I)→Tri (n i)→X) -- ≥1
noncomputable abbrev SpeakN := stripeN n u (fun i a=>send (g i a))
include A
omit A h
theorem specs :
    SpeakN n u g=(fun i=>send ((road (criterion (n i)) u).tab (g i))) :=
  funext fun _i=>stripe_eq' ..
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Circle
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Moira
open Atoll
variable {X:Type}[Codec X]
variable {n m:ℕ}(e:n ≤ m)
-- cut & rotate in list
noncomputable abbrev Valley:=Ticket ×List X
noncomputable def wcut (t:Tally)(x:List X):List X:=
  (cutLists (t,x)).2 ++ (cutLists (t,x)).1
noncomputable def spin (q:Valley (X:=X)):List X :=
  let p:=cutLists (q.1.1,q.2)
  wcut q.1.2 p.1 ++ p.2
theorem easyW : Easy (fun q:Tally×List X=>wcut q.1 q.2):=
  ((easy_cut Easy.identity).compose Easy.exchange).compose Easy.append
@[fun_prop] theorem spinE : Easy (spin (X:=X)) := by
  let H:Valley (X:=X)→List X×List X:=fun i=>cutLists (i.1.1,i.2)
  have P:Easy H:=by unfold H; fun_prop
  exact (((Easy.fst.sndCompose.pair P.fstCompose).compose easyW).pair P.sndCompose).compose Easy.append
-- wrap proof get by actual cut
variable (a:ℕ)(x:Fin m→X)
include e
omit e in
theorem roundW {Y:Type}(x:Fin n→Y)(p:0<n):
    wcut (Code.tally (a%n)) (List.ofFn x)=List.ofFn (fun i:Fin n=> x (⟨(i.val+a)%n, Nat.mod_lt _ p⟩)) := by
  have h : a % n <(List.ofFn x).length := by simp [Nat.mod_lt _ p]
  rw [wcut,cutLists]
  dsimp only
  rw [tally_length]
  suffices H:(List.ofFn x).rotate (a%n)=List.ofFn (fun i:Fin n=> x (⟨(i.val+a)%n,Nat.mod_lt _ p⟩)) by
    rwa [List.rotate_eq_drop_append_take_mod,Nat.mod_eq_of_lt h] at H
  refine List.ext_getElem (by simp) ?_
  intro i hh hv
  rw [List.getElem_rotate,List.getElem_ofFn,List.getElem_ofFn]
  congr 2
  simp

end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Mask
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dune
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Moira Atoll Wave

noncomputable def smother (x:Tally × List (List Bool)):List (List Bool) :=
  let v:= cutLists x
  v.1 ++ v.2.map (List.map (fun _=>false))
@[fun_prop] theorem smotherE:Easy smother:=
  (easy_cut Easy.identity).compose ((Easy.fst.pair (Easy.snd.compose (Easy.const false).mapping.mapping)).compose Easy.append)
theorem memberN (x:Tally) (n:ℕ)(z:Fin n→List Bool):
    smother (x,List.ofFn z)= List.ofFn fun i:Fin n=> if i.val<x.length then z i else (z i).map (fun _=> false):= by
  unfold smother cutLists; dsimp
  apply List.ext_getElem
  · simp; omega
  intro i h v
  have p:i<n:=by simpa using v
  by_cases U:i<x.length
  · simp [List.getElem_append_left,p,U]
  rw [List.getElem_append_right (by simp;omega),List.getElem_map,List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]
  rw [ite_eq_right U]
  simp only [List.length_take,List.length_ofFn, Nat.min_eq_left (show x.length≤n by omega)]
  congr 3; omega

end Dune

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
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Moira
open Atoll
variable {I J : Type}
  (n:I→ℕ)
  {r:Regime I}
  (h:∀ i,Season (n i))
variable (k i:ℕ)
variable {A:Type}

noncomputable abbrev landF(i:I):ℝ:=(lanes (n i):ℝ)+1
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
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Moira Atoll Wave
variable {X:Type}[Codec X]
noncomputable def release_ (u:X)(g:List Bool × List X):List X :=
  Ribbon.read true (zipFair false u g)
@[fun_prop] theorem releaseE (u:X): Easy (release_ u):=
  (easy_zip ..).compose (Ribbon.easyRead true easy_id)
@[fun_prop] theorem collectE :Easy (collect (X:=X)) := by
  -- default variable x.2. list test via case line
  let f (q:List X × X):= (q.1++[q.2])
  have t : Nonempty X ∨ IsEmpty X := Classical.em _
    |>.imp (fun t => t) (fun v=> not_nonempty_iff.mp v)
  rcases t with T|v
  -- a Nonempty
  -- force choose
  · let a:X:=Classical.choice T
    have Q:=Iter.leader a (X:=X)
    have U:collect = (fun i:List X×X=> (f i).headD a):=by
      funext q; rcases q with ⟨_|⟨a,l⟩,b⟩ <;> rfl
    rw [U]
    exact Easy.compose (by unfold f; fun_prop) Q
  · suffices e:collect (X:=X)=Prod.snd from e ▸ Easy.snd
    funext k; exact (v.false k.2).elim
noncomputable def gather_ (a:X)(x: List Bool × List X × List X):List X :=
  lock collect [] a (Ribbon.dress true (x.1,x.2.1),x.2.2)
@[fun_prop] theorem gatherE (a:X):Easy (gather_ a) :=
  (((Easy.fst.pair Easy.snd.fstCompose).compose (Ribbon.easyDress _)).pair Easy.snd.sndCompose).compose
    (easy_lock _ collectE ..)

variable {Y:Type}(s:Series Y)(l:Y→Bool)(x:Y→X)
omit [Codec X] in
theorem moment :
    Ribbon.read true (s.tab (fun a=>(l a,x a)))=(s.explore.filter l).map x := by
  unfold Series.tab Ribbon.read
  induction s.explore with
  | nil => rfl
  | cons a g ih=>
    simp only [List.map_cons,List.flatten_cons,List.filter]
    cases e:l a <;> simpa [Ribbon.keep,e] using ih
omit [Codec X] in
theorem releaseV (a):
    release_ a (s.tab l,s.tab x)=(s.explore.filter l).map x := by
  change Ribbon.read true (zipFair _ _ (s.explore.map _,s.explore.map _))=_
  rw [fair]; exact moment s l x
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Lace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dune
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Moira Atoll Wave Dusk
variable {I:Type}
  (n:I→ℕ)
  {r:Regime I}
  (h:∀ i,Season (n i))
noncomputable section

noncomputable abbrev fullF(i:I):=bot (criterion (n i))
end
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Interface
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateBool _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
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

theorem letters_word (b : Bool) : send b=Tree.atom b := rfl

theorem inList_cost (E₁ E₂ : Cmd) (s m : List Ltr) (L : ℕ) (E : Env)
    (h : Does (inList E₁ E₂) (inList E₁ E₂::E) s (Ltr.bit false::m) L) (x : List Bool) :
    Does (inList E₁ E₂) (inList E₁ E₂::E) (x.map Ltr.bit ++ s) ((send x).spell ++ m)
      (11*x.length+L) := by
  induction x with
  | nil => simpa [Tree.spell] using h
  | cons x l ih =>
    have he := Prog.Run.again (Γ:=inList E₁ E₂::E) (i:=0) (c:=inList E₁ E₂) (by simp) ih
    have hw := Prog.Run.join he (Prog.Run.join (Does.push _ (.bit x) _) (Does.push _ .node _))
    simp only [List.map_cons,List.cons_append,send_cons,letters_word,Tree.spell,List.append_assoc,List.length_cons]
    simp only [List.nil_append]
    -- cost: br4 + join two ops=4 + recursion via again1 + 2 join =7 ->11
    rw [show 11*(l.length+1)+L = 1+(1+1+1+(1+(1+(11*l.length+L))+1+(1+1+1+1))) by omega]
    exact Does.br (.bit x) _ _ _ _ _ hw

theorem Xbase (y : List Bool) (E) :
    Does codeX (codeX::E) (.sep::y.map Ltr.bit) (.bit false::(send y).spell)
      (13+11*y.length) := by
  -- br4 + joining tieY (1+11len+5) and push1 gives 13
  have e := Prog.Run.tie (by simpa only [List.append_nil] using inList_cost _ _ [] [] 5 (codeX::E) (Ybase (codeX::E)) y)
  have h := Prog.Run.join e (Does.push _ (.bit false) _)
  rw [show 13+11*y.length=1+(1+1+1+(1+(1+(11*y.length+5))+1+1)) by omega]
  exact Does.br Ltr.sep _ _ _ _ _ h

theorem load (x y : List Bool) (E) :
    let t := 17+11*(x.length+y.length)
    Does go E (x.map Ltr.bit ++ .sep::y.map Ltr.bit) ((send (x,y)).spell) t := by
  have h := inList_cost _ _ _ _ _ _ (Xbase y E) x
  have g := Prog.Run.join (Prog.Run.tie h) (Does.push E Ltr.node _)
  dsimp only
  rw [show 17+11*(x.length+y.length)=1+(1+(11*x.length+(13+11*y.length)))+1+1 by omega]
  exact g

end Interface

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Pose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Code Bits Dusk Grid Cone Halo Param Scale
-- wire radix value to gaussian grid
variable (n:ℕ)
noncomputable abbrev raw (b:ℕ):Grid.Cell:=⟨(b*(2^Scale.F n):ℕ),0⟩
theorem counts (b:ℕ)(v:b<2^P n) : b*2^Scale.F n<2^W n:= by
  have P: P n+Scale.F n≤W n:=by unfold Scale.F Scale.W; omega
  exact (Nat.mul_lt_mul_of_pos_right v (Nat.pow_pos (by decide))).trans_le (by rw [← pow_add]; gcongr <;> omega)

end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Ruler
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Param Scale Dune Cone Halo Echo Code Strip Brief Carry Staff Cap
variable {n:ℕ}(h:Season n)
include h

variable {I:Type}{r:Regime I}(n:I→ℕ)(g:Guide r n)
omit h
include g
omit g

variable (v:∀i,Season (n i))
include v
noncomputable abbrev budgetK:= Scale.P ∘ n
end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Partial
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

open Bits Interface Code
variable {X Y : Type*}

theorem endianness (l : List Bool) : bitValue l=value l.reverse := by
  suffices h : ∀ (l : Word) (n : ℕ),
    l.foldl (fun v b => 2*v + b.toNat) n = n*2^l.length+value l.reverse by simpa [bitValue] using h l 0
  intro l n
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    simp [ih,value_append,pow_succ]
    have he : digit a=a.toNat := by cases a <;> rfl
    rw [he]
    ring

/-- Domain of pairs with a common bit length (including zero). -/
noncomputable abbrev Inputs := {i : Toom.IW // i.1.length=i.2.length}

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
open Code Bits Dusk Cone Param Scale Birch Grid Strip Dune Staff Brief
variable {I:Type}(n:I→ℕ)(h:∀ i,Season (n i))
noncomputable abbrev wx (n:ℕ):=Scale.F n-1
theorem w1 (k):wx k+1=Scale.F k:= by unfold wx Scale.F; have e:=budget_p k; unfold Scale.P; omega
end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Assembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Param Scale Code Strip Cap Echo Dusk Cone Brief Dune Staff Carry Bits
variable {I:Type} (n:I→ℕ)(h:∀i,Season (n i))(x y:I→Word)
variable (p:∀i,(x i).length=n i)(q:∀i,(y i).length=n i)

theorem value_ans {j:Interface.Pair}(v:j.1.length=j.2.length):
    bitValue j.1 * bitValue j.2 < 2^(2*j.1.length):= by
  have V:= value_lt j.1.reverse; have H:= value_lt j.2.reverse
  rw [endianness,endianness,two_mul,pow_add]
  rw [List.length_reverse] at V H
  rw [← v] at H
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ V.le) (Nat.mul_lt_mul_of_pos_left H (Nat.pow_pos (by decide)))
noncomputable section
include h p q
noncomputable abbrev goalB (n:ℕ):ℝ:= (n:ℝ)*Param.reward n
end
end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Foundation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- # Existence of a finite-alphabet multiplication TM with power saving. -/
open Param Scale Code Strip Cap Echo Dusk Cone Brief Dune Staff Carry Bits Lea Interface
variable (k n:ℕ)
theorem rewardP : 1≤ Param.reward n:=
  Real.one_le_rpow (by exact_mod_cast (show 1≤Param.beta _ from Nat.le_max_left 1 (Nat.clog 2 n))) (by norm_num)
theorem headP (h:1≤n):(n:ℝ)≤goalB n:=
  le_mul_of_one_le_right (by positivity) (rewardP n)
theorem headK (h:1≤n):1≤goalB n:=(show (1:ℝ)≤n by exact_mod_cast h).trans (headP n h)

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxCoprimeTest
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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

noncomputable abbrev Pair := Tally × Tally

/-- One subtraction leaves a zero component fixed. -/
noncomputable def step (p : Pair) : Pair :=
  bif Iter.small p then (p.1, (cutLists p).2) else ((cutLists (p.2, p.1)).2, p.2)

theorem step_poly : Poly step := by
  have hlt := (Iter.small_easy (X := Unit) (Y := Unit)).poly
  have hcut := (easy_cut (X := Unit) (Z := Pair) Easy.identity).sndCompose.poly
  have hswap := (easy_cut (X := Unit) (Z := Pair) Easy.exchange).sndCompose.poly
  unfold step
  exact Poly.choose hlt (Easy.fst.poly.pair hcut) (hswap.pair Easy.snd.poly)

theorem step_size (p : Pair) : size (step p) ≤ size p + 0 := by
  unfold step
  cases e : Iter.small p <;> simp [cutLists, size_prod, size_tally]

theorem zero_left (y : Tally) : step ([], y) = ([], y) := by
  cases y <;> simp [step, Iter.small, cutLists]

theorem zero_right (x : Tally) : step (x, []) = (x, []) := by
  simp [step, Iter.small, cutLists]

theorem step_gcd (p : Pair) :
    ((step p).1.length).gcd (step p).2.length = p.1.length.gcd p.2.length := by
  by_cases h : p.1.length < p.2.length
  · simpa [step, Iter.small, h, cutLists] using Nat.gcd_sub_self_right h.le
  · simpa [step, Iter.small, h, cutLists] using Nat.gcd_sub_self_left (Nat.le_of_not_gt h)

theorem iterate_sum (t : ℕ) (p : Pair) (ht : p.1.length + p.2.length ≤ t) :
    (step^[t] p).1.length + (step^[t] p).2.length = p.1.length.gcd p.2.length := by
  rcases p with ⟨x, y⟩
  by_cases hx : x = []
  · subst x
    rw [Function.iterate_fixed (zero_left y)]
    simp
  by_cases hy : y = []
  · subst y
    rw [Function.iterate_fixed (zero_right x)]
    simp
  have hx' : 0 < x.length := List.length_pos_iff.mpr hx
  have hy' : 0 < y.length := List.length_pos_iff.mpr hy
  cases t with
  | zero => simp only at ht; omega
  | succ t =>
    rw [Function.iterate_succ_apply, ← step_gcd (x, y)]
    apply iterate_sum
    by_cases h : x.length < y.length <;>
      simp [step, Iter.small, cutLists, h] at * <;> omega
termination_by t

/-- Euclid finishes in at most the sum of the unary argument lengths. -/
noncomputable def gcd (p : Pair) : Tally :=
  let s := ride step (p.1 ++ p.2, p)
  s.1 ++ s.2

theorem gcd_poly : Poly gcd := by
  have hinit : Poly (fun p : Pair => (p.1 ++ p.2, p)) := by fun_prop
  have h := hinit.compose (Poly.rider step step_poly 0 step_size)
  exact Poly.app h.fstCompose h.sndCompose

@[simp] theorem gcd_length (x y : Tally) : (gcd (x,y)).length = x.length.gcd y.length := by
  unfold gcd
  simp only [List.length_append, ride_t]
  exact iterate_sum _ _ (by simp)

noncomputable def coprime (p : Pair) : Bool := decide ((gcd p).length = 1)

theorem coprime_poly : Poly coprime := by
  have h := (gcd_poly.pair ((Easy.const (tally 1)).poly)).compose
    (Iter.linked (X := Unit) (Y := Unit)).poly
  change Poly (fun p : Pair => decide ((gcd p).length = 1))
  simpa only [tally_length] using h

@[simp] theorem coprime_eq (x y : Tally) :
    coprime (x,y) = decide (x.length.Coprime y.length) := by
  simp [coprime, Nat.Coprime]

/-- Test all old axes and the factor two of the residual axis. -/
noncomputable def compatible (p : Tally × List Tally) : Bool :=
  (polyPush coprime (p.1, tally 2 :: p.2)).foldl (· && ·) true

theorem compatible_poly : Poly compatible := by
  have hinit : Poly (fun p : Tally × List Tally => (p.1,tally 2 :: p.2)) := by fun_prop
  have h := hinit.compose (Poly.push [] [] coprime_poly)
  have hf := Poly.fold_left (f := fun p : Bool × Bool => p.1 && p.2)
    (Easy.finite _).poly 1 1 (by intro s l hl; change 1 ≤ _; simp)
  exact (h.pair ((Easy.const true).poly)).compose hf

theorem compatible_iff (a : Tally) (xs : List Tally) :
    compatible (a,xs) = true ↔ a.length.Coprime 2 ∧ ∀ b ∈ xs, a.length.Coprime b.length := by
  simp [compatible, and_fold, polyPush]

/-- Compilable predicate for the test in the descending Jacobsthal search. -/
theorem test_poly :
    Poly (fun p : Tally × List Tally =>
      decide (p.1.length.Coprime (2 * (p.2.map List.length).prod))) := by
  suffices he : compatible = (fun p : Tally × List Tally =>
      decide (p.1.length.Coprime (2 * (p.2.map List.length).prod))) from he ▸ compatible_poly
  funext ⟨a, xs⟩
  apply Bool.eq_iff_iff.mpr
  simp [compatible_iff, Nat.coprime_mul_iff_right, Nat.coprime_list_prod_right_iff]

end BoxCoprimeTest

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxMaskStep
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

theorem sourceVolume : Volume (fun p : Input => (budget p : ℝ)) send := by
  refine ⟨8, fun p => ?_⟩
  change (size p : ℝ) ≤ 8 * (budget p : ℝ)
  exact_mod_cast (show size p ≤ 8 * budget p from by
    rcases p with ⟨⟨a,b⟩,l⟩
    simp only [budget, size_prod, size_tally, size_word]
    nlinarith)

end BoxMaskStep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxMaskedRecords
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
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

theorem read_selected (xs : List (Bool × A)) : Ribbon.read true xs = selected xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b, x⟩ := x
    cases b <;> simp [Ribbon.read, Ribbon.keep, selected] at ih ⊢ <;> exact ih

/-- Expand the compact input using one segment of size zero or one per padded address. -/
noncomputable def expand (pad : A) (p : List Bool × List A) : List A :=
  (Ribbon.dress true p).map fun chunk => chunk.headD pad

/-- Extract from aligned streams. The fixed dummy handles an incomplete input pair. -/
noncomputable def compress (dummy : A) (p : List Bool × List A) : List A :=
  Ribbon.read true (zipFair false dummy p)

theorem expand_tagged (pad : A) (xs : List (Bool × A)) :
    expand pad (xs.map Prod.fst, selected xs) = xs.map (fun p => bif p.1 then p.2 else pad) := by
  rw [← read_selected, expand, Ribbon.frame, List.map_map]
  apply List.map_congr_left
  rintro ⟨b,x⟩ _
  cases b <;> rfl

theorem compress_tagged (dummy : A) (xs : List (Bool × A)) :
    compress dummy (xs.map Prod.fst, xs.map Prod.snd) = selected xs := by
  rw [compress, fair]
  simpa using read_selected xs

@[fun_prop] theorem expand_easy [Codec A] (pad : A) : Easy (expand pad) :=
  (Ribbon.easyDress true).compose (Iter.leader pad).mapping

@[fun_prop] theorem compress_easy [Codec A] (dummy : A) : Easy (compress dummy) :=
  (easy_zip false dummy).compose (Ribbon.easyRead true Easy.identity)

theorem expand_cons (pad : A) (b : Bool) (mask : List Bool) (rows : List A) :
    expand pad (b::mask,rows) = if b then
      rows.headD pad :: expand pad (mask, rows.tail) else pad :: expand pad (mask,rows) := by
  cases b <;> cases rows <;> rfl

@[simp] theorem length_expand (pad : A) (mask : List Bool) (rows : List A) :
    (expand pad (mask, rows)).length = mask.length := by
  induction mask generalizing rows with
  | nil => rfl
  | cons b mask ih => cases b <;> simp [expand_cons, ih]

/-- A valid slot reads the compact record whose ordinal is the number of true
bits preceding it. An invalid slot reads the padding without advancing. -/
theorem get_expand (pad : A) (mask : List Bool) (rows : List A) (i : ℕ) (hi : i < mask.length) :
    (expand pad (mask, rows))[i]? = some
      (bif mask[i] then rows[(mask.take i).count true]?.getD pad else pad) := by
  induction mask generalizing rows i with
  | nil => simp at hi
  | cons b mask ih =>
    cases i with
    | zero => cases b <;> cases rows <;> rfl
    | succ i =>
      have hi' : i < mask.length := by simpa using hi
      cases b with
      | false => simpa [expand_cons] using ih rows i hi'
      | true =>
        cases rows with
        | nil => simpa [expand_cons] using ih [] i hi'
        | cons x rows => simpa [expand_cons] using ih rows i hi'

/-- Under the valid-slot count promise, unpacking then repacking is the identity. -/
theorem compress_expand (pad dummy : A) (mask : List Bool) (rows : List A)
    (hlen : mask.count true = rows.length) : compress dummy (mask, expand pad (mask,rows)) = rows := by
  let xs := mask.zip (expand pad (mask,rows))
  have hx : xs.map Prod.fst = mask := by simp [xs, List.map_fst_zip]
  have hy : xs.map Prod.snd = expand pad (mask,rows) := by simp [xs, List.map_snd_zip]
  have hcomp := compress_tagged dummy xs
  rw [hx, hy] at hcomp
  rw [hcomp]
  change selected (mask.zip (expand pad (mask,rows))) = rows
  clear hcomp hx hy xs
  induction mask generalizing rows with
  | nil => cases rows <;> simp_all [selected]
  | cons b mask ih =>
    cases b with
    | false =>
      simpa [expand_cons, selected] using ih rows (by simpa using hlen)
    | true =>
      cases rows with
      | nil => simp at hlen
      | cons x rows =>
        simpa [expand_cons, selected] using ih rows (by simpa using hlen)

/-- Padding record supplied on the tape, with one copy created per address. -/
noncomputable def expandWith (p : List Bool × List A × A) : List A :=
  mergePads (List.replicate p.1.length [p.2.2], Ribbon.dress true (p.1,p.2.1))

theorem expandWith_tagged (pad : A) (xs : List (Bool × A)) :
    expandWith (xs.map Prod.fst, selected xs, pad) =
      xs.map (fun p => bif p.1 then p.2 else pad) := by
  unfold expandWith mergePads lock
  rw [← read_selected, Ribbon.frame, List.length_map, ← List.map_const' (l := xs), fair]
  simp only [List.map_map]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,x⟩ := x
    cases b <;> simpa [Function.comp_def, Ribbon.keep, preferRecord] using ih

/-- A data-dependent pad may occupy the width of a whole record. This budget
explicitly charges for writing its `N` copies. -/
theorem expandWith_computes [Codec A] :
    Computes (fun p : List Bool × List A × A => size p + (p.1.length+1)*size [p.2.2])
      expandWith := by
  let pre (p : List Bool × List A × A) :=
    ((ruler p.1, [p.2.2]), Ribbon.dress true (p.1,p.2.1))
  let mid (p : List Bool × List A × A) :=
    (List.replicate p.1.length [p.2.2], Ribbon.dress true (p.1,p.2.1))
  have hpre : Easy pre := by
    apply Easy.pair (by fun_prop)
    exact (show Easy (fun p : List Bool × List A × A => (p.1,p.2.1)) by fun_prop).compose
      (Ribbon.easyDress true)
  have hg := (generate.on (fun p : List Bool × List A × A => (ruler p.1,[p.2.2]))).left
    (fun p => send (Ribbon.dress true (p.1,p.2.1)))
  have gen : Task (fun p : List Bool × List A × A => (p.1.length+1)*size [p.2.2])
      (fun p => send (pre p)) (fun p => send (mid p)) := by
    simpa only [pre, mid, ruler_length, send_prod] using hg
  have stage := Task.compose hpre gen
  have pref : Easy (preferRecord (A := A)) := by
    have empty : Easy (fun t : List A => t.isEmpty) := by
      have e : (fun t : List A => t.isEmpty) =
          (fun t => List.casesOn (motive := fun _ => Bool) t true (fun _ _ => false)) := by
        funext xs; cases xs <;> rfl
      rw [e]
      exact Easy.listCase true (Easy.const false)
    exact ((Easy.snd.compose empty).pair Easy.identity).compose
      (Easy.ifst Easy.snd Easy.fst)
  have post : Easy (mergePads (A := A)) := (easy_lock _ pref [] []).compose Easy.flatten
  obtain ⟨C,hC⟩ := stage.sizeBound
  refine (stage.compose (post.on mid)).bound (C+3) ?_
  intro p
  specialize hC p
  change size (mid p) ≤ size p + C * (size p + (p.1.length+1)*size [p.2.2] + 1) at hC
  rw [Nat.add_mul C 3]
  omega

theorem rows_size [Codec A] (rows : List A) (w : ℕ) (hw : ∀ x ∈ rows, size x ≤ w) :
    size rows ≤ rows.length * (w+1) + 1 := by
  induction rows with
  | nil => simp
  | cons x rows ih =>
    have h := hw x List.mem_cons_self
    have t := ih fun y hy => hw y (List.mem_cons_of_mem _ hy)
    rw [size_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem pair_size [Codec A] (mask : List Bool) (rows : List A) (w : ℕ)
    (hlen : rows.length ≤ mask.length) (hw : ∀ x ∈ rows, size x ≤ w) :
    size (mask,rows) ≤ 3 * scanVolume mask.length w + 3 := by
  have a := (rows_size rows w hw).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right (w+1) (hlen.trans (Nat.le_succ _))) 1)
  have b : mask.length + 1 ≤ scanVolume mask.length w :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change size rows ≤ scanVolume mask.length w + 1 at a
  simp only [size_prod, Bits.size_word]
  omega

/-- Any of the fixed linear scans above has a single task with an explicit
`(N+1)(w+1)` step budget, including framing the encoded mask and all records. -/
theorem scan_task {I B : Type} [Codec A] [Codec B]
    (f : List Bool × List A → B) (hf : Easy f) (mask : I → List Bool)
    (rows : I → List A) (w : I → ℕ) (hlen : ∀ i, (rows i).length ≤ (mask i).length)
    (hw : ∀ i x, x ∈ rows i → size x ≤ w i) :
    Task (fun i => scanVolume (mask i).length (w i)) (fun i => send (mask i, rows i))
      (fun i => send (f (mask i, rows i))) := by
  apply (hf.on fun i => (mask i, rows i)).bound 4
  intro i
  have := pair_size (mask i) (rows i) (w i) (hlen i) (hw i)
  omega

/-- Supplying a width-dependent record on the tape preserves the same scan budget. -/
theorem expandWith_task {I : Type} [Codec A] (mask : I → List Bool)
    (rows : I → List A) (pad : I → A) (w : I → ℕ) (hlen : ∀ i, (rows i).length ≤ (mask i).length)
    (hw : ∀ i x, x ∈ rows i → size x ≤ w i) (hpad : ∀ i, size (pad i) ≤ w i) :
    Task (fun i => scanVolume (mask i).length (w i)) (fun i => send (mask i,rows i,pad i))
      (fun i => send (expandWith (mask i,rows i,pad i))) := by
  apply (expandWith_computes.on fun i => (mask i,rows i,pad i)).bound 8
  intro i
  let N := (mask i).length
  let W := w i
  let V := scanVolume N W
  have pairBound := pair_size (mask i) (rows i) W (hlen i) (hw i)
  change size (mask i,rows i) ≤ 3 * V + 3 at pairBound
  have addrBound : N+1 ≤ V := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have wordBound : W+1 ≤ V := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hp : size (pad i) ≤ W := hpad i
  have extra : (N+1)*size [pad i] ≤ V + (N+1) := by
    simp only [size_cons, size_nil]
    rw [show V+(N+1)=(N+1)*(W+1+1) by simp [V, scanVolume, Nat.mul_add]]
    exact Nat.mul_le_mul_left _ (by omega)
  change size (mask i,rows i,pad i) + (N+1)*size [pad i] + 1 ≤ 8*(V+1)
  simp only [size_prod] at pairBound ⊢
  omega

end BoxMaskedRecords

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxParameterTask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the axis search parameters from a unary address width

The P192 header programs compute the binary magnitudes using charged addition,
products, division and exponentiation. Conversion to a tally calls `Figure.pay`,
whose premise bounds the numerical value by a polynomial in the input size.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxParameterTask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry
open IntegerMultiplication.Staff IntegerMultiplication.Strip BoxScale

noncomputable def input : Regime Tally := ⟨size, send, Dom.base _⟩

theorem address : Realizes input (fun t : Tally => t.length) := by
  change Poly (fun t : Tally => tally t.length)
  simpa only [recover_tally] using (Poly.identity (X := Tally))

theorem length_dom : Dom input.scale (fun t : Tally => t.length) :=
  (Dom.base _).mono fun t => (duration t).le

theorem span_dom : Dom input.scale (fun t : Tally => span t.length) := by
  refine (((Dom.const input.scale 2).mul (length_dom.add (Dom.const _ 1))).pow 20).mono ?_
  intro t
  by_cases h : 1 < t.length
  · exact (span_le h).trans (Nat.pow_le_pow_left (by omega) _)
  · have hsmall : t.length = 0 ∨ t.length = 1 := by omega
    rcases hsmall with e | e <;> rw [e] <;> decide

theorem width_poly : Poly (fun t : Tally => tally (width t.length)) :=
  Realizes.times (Realizes.fix (r := input) 20) (Figure.of_spoken address).short_log

theorem span_figure : Figure input (fun t : Tally => span t.length) :=
  Figure.repeated (Figure.natural 2)
    (show Realizes input (fun t : Tally => width t.length) from width_poly)

theorem span_poly : Poly (fun t : Tally => tally (span t.length)) :=
  span_figure.pay span_dom

theorem window_poly : Poly (fun t : Tally => tally (span t.length / t.length ^ 2)) := by
  have sq := (Figure.of_spoken address).multiplied (Figure.of_spoken address)
  rw [show (fun t : Tally => tally (span t.length / t.length ^ 2)) =
      (fun t : Tally => tally (span t.length / (t.length * t.length))) by simp [pow_two]]
  exact (span_figure.quotients sq).pay (span_dom.mono fun _ => Nat.div_le_self ..)

theorem count_poly : Poly (fun t : Tally => tally (count t.length)) :=
  Realizes.dividing address (show Realizes input (fun t : Tally => width t.length) from width_poly)

theorem remainder_poly : Poly (fun t : Tally => tally (t.length % width t.length)) :=
  Realizes.rem address (show Realizes input (fun t : Tally => width t.length) from width_poly)

theorem remainderSpan_poly : Poly (fun t : Tally => tally (2 ^ (t.length % width t.length))) := by
  have hf := Figure.repeated (Figure.natural 2)
    (show Realizes input (fun t : Tally => t.length % width t.length) from remainder_poly)
  apply hf.pay
  refine ((Dom.const input.scale 2).mul span_dom).mono ?_
  intro t
  by_cases h : 1 < t.length
  · have hr := (remainder_lt h).le
    exact (Nat.pow_le_pow_right (by decide) hr).trans (Nat.le_mul_of_pos_left _ (by decide))
  · have hsmall : t.length = 0 ∨ t.length = 1 := by omega
    rcases hsmall with e | e <;> rw [e] <;> decide

end BoxParameterTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxScanTask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time bounded search for coprime axes on the P192 stack compiler

The inner loop starts at the top of a candidate interval, drops one unary mark on
failure, and freezes at the first passing candidate. Its state never grows. Each
outer iteration prepends one of these bounded candidates to the list of axes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxScanTask

open IntegerMultiplication.Code
open CoprimeBox

noncomputable abbrev TestInput := Tally × List Tally

noncomputable def test (i : TestInput) : Bool := decide (i.1.length.Coprime (2 * (i.2.map List.length).prod))

noncomputable abbrev Cursor := Tally × Bool

noncomputable def step (i : List Tally × Cursor) : Cursor :=
  bif i.2.2 || test (i.2.1, i.1) then (i.2.1, true) else (i.2.1.tail, false)

theorem step_poly (h : Poly test) : Poly step := by
  have ht : Easy (fun t : Tally => t.tail) := by
    have he : (fun t : Tally => t.tail) = (fun t => List.casesOn t [] (fun _ xs => xs)) := by
      funext t; cases t <;> rfl
    rw [he]
    exact Easy.listCase [] (Easy.snd (Y := Tally))
  have hor : Poly (fun p : Bool × Bool => p.1 || p.2) := (Easy.finite _).poly
  have hc : Poly (fun i : List Tally × Cursor => i.2.2 || test (i.2.1, i.1)) := by
    apply Poly.compose (f := fun i : List Tally × Cursor => (i.2.2, test (i.2.1,i.1))) _ hor
    apply Poly.pair (by fun_prop)
    exact Poly.compose (by fun_prop) h
  unfold step
  apply Poly.choose hc (by fun_prop)
  exact Poly.pair ((show Poly (fun i : List Tally × Cursor => i.2.1) by fun_prop).compose ht.poly) ((Easy.const false).poly)

theorem step_size (a : List Tally) (c : Cursor) : size (step (a,c)) ≤ size c := by
  obtain ⟨u,b⟩ := c
  simp only [step]
  cases (b || test (u,a)) <;> simp [size_prod, size_tally, show size b = 1 from rfl, show size true = 1 from rfl, show size false = 1 from rfl]

theorem step_frozen (a : List Tally) (u : Tally) (i : ℕ) :
    ((fun c => step (a,c))^[i]) (u,true) = (u,true) := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [Function.iterate_succ_apply, step] using ih

theorem search_eq (a : List Tally) (lo h : ℕ) :
    (((fun c => step (a,c))^[h]) (tally (lo+h),false)).1 =
      tally (search lo (2 * (a.map List.length).prod) h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply, search]
    by_cases hp : (lo + (h+1)).Coprime (2 * (a.map List.length).prod)
    · simp only [ite_eq_left hp]
      rw [show step (a, tally (lo + (h+1)), false) = (tally (lo + (h+1)), true) by
        simp [step, test, hp, cond_eq_if]]
      rw [step_frozen]
    · simp only [ite_eq_right hp]
      rw [show step (a, tally (lo + (h+1)), false) = (tally (lo + h), false) by
        simp only [step, test, tally_length, decide_eq_false hp, Bool.false_or, Bool.cond_false]
        simp [← Nat.add_assoc]]
      exact ih

/-- Static inputs are the unary lower endpoint and window width. -/
noncomputable abbrev Interval := Tally × Tally

noncomputable def chooseAxis (i : Interval × List Tally) : Tally :=
  tally (search i.1.1.length (2 * (i.2.map List.length).prod) i.1.2.length)

theorem chooseAxis_poly (h : Poly test) : Poly chooseAxis := by
  have ride := Poly.bounder step (step_poly h) 0 (by simpa using step_size)
  have init : Poly (fun i : Interval × List Tally => (i.1.2, i.2, i.1.1 ++ i.1.2, false)) := by fun_prop
  have pass := (init.compose ride).fstCompose
  convert pass using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  have hi : i.1.1 ++ i.1.2 = tally (i.1.1.length + i.1.2.length) := by
    rw [← List.length_append, recover_tally]
  dsimp only [chooseAxis]
  rw [hi]
  exact (search_eq ..).symm

noncomputable def addAxis (i : Interval × List Tally) : List Tally := chooseAxis i :: i.2

theorem addAxis_size (w : Interval) (a : List Tally) :
    size (addAxis (w,a)) ≤ 2 * size w + size a := by
  have hm := (search_mem w.1.length (2*(a.map List.length).prod) w.2.length).2
  simp only [addAxis, chooseAxis, size_cons, size_prod, size_tally, tally_length]
  omega

/-- One unknown list of odd coprime moduli is computed by the same fixed program
for all `m`, endpoints, and window sizes. -/
noncomputable def axesFrom (i : Tally × Interval) : List Tally :=
  ((fun a => addAxis (i.2,a))^[i.1.length]) []

theorem axesFrom_poly (h : Poly test) : Poly axesFrom := by
  have hAdd : Poly addAxis := (Poly.pair (chooseAxis_poly h) Easy.snd.poly).compose Poly.cons
  have iter := Poly.bounder addAxis hAdd 2 addAxis_size
  exact (show Poly (fun i : Tally × Interval => (i.1,i.2,([] : List Tally))) by fun_prop).compose iter

theorem axesFrom_fullAxes (k m : ℕ) :
    axesFrom (tally m, tally (BoxScale.span k - window k), tally (window k)) =
      (fullAxes k m).map tally := by
  simp only [axesFrom, tally_length]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [fullAxes, addAxis, chooseAxis, List.map_map, Function.comp_def]

end BoxScanTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed polynomial-time program producing the densely occupied coprime box

The P192 tree-stack task reads the unary address width and returns a list of
pairs of unary words `(padded width, modulus)`. Polynomial setup time allows this
temporary representation even though the data array uses binary addresses.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxProgram

open IntegerMultiplication.Code BoxParameterTask BoxScale CoprimeBox BoxScanTask

/-- Serialize each width and modulus separately, preserving the order of the CRT axes. -/
noncomputable def encoded (t : Tally) : List (Tally × Tally) :=
  (box t.length).map fun p => (tally p.1, tally p.2)

theorem lower_poly : Poly (fun t : Tally => tally (span t.length - window t.length)) := by
  have cut := (easy_cut (Easy.identity (X := Tally × Tally))).sndCompose.poly
  have h := (Poly.pair window_poly span_poly).compose cut
  simpa only [cutLists, id_eq, tally_length, window, tally, List.length_replicate, List.drop_replicate] using h

theorem full_poly : Poly (fun t : Tally => (fullAxes t.length (count t.length)).map tally) := by
  have init := count_poly.pair (lower_poly.pair window_poly)
  have h := init.compose (axesFrom_poly BoxCoprimeTest.test_poly)
  change Poly (fun t : Tally => axesFrom (tally (count t.length), tally (span t.length - window t.length), tally (window t.length))) at h
  simpa only [axesFrom_fullAxes] using h

theorem padded_poly : Poly (fun t : Tally =>
    ((fullAxes t.length (count t.length)).map tally).map (fun a => (tally (width t.length),a))) := by
  exact (width_poly.pair full_poly).compose (Poly.push ([] : Tally) ([] : Tally) (f := id) Poly.identity)

theorem tail_poly : Poly (fun t : Tally =>
    if t.length % width t.length = 0 then ([] : List (Tally × Tally))
    else [(tally (t.length % width t.length), tally (2 ^ (t.length % width t.length)))]) := by
  let empty : Tally → Bool := List.isEmpty
  have he : Easy empty := by
    have eq : empty = (fun t : Tally => List.casesOn t true (fun _ _ => false)) := by
      funext t; cases t <;> rfl
    rw [eq]; exact Easy.listCase true (Easy.const false)
  have hrem := remainder_poly.compose he.poly
  have hsing : Poly (fun t : Tally => [(tally (t.length % width t.length), tally (2 ^ (t.length % width t.length)))]) :=
    (Poly.pair (remainder_poly.pair remainderSpan_poly) ((Easy.const []).poly)).compose Poly.cons
  have h := Poly.choose hrem ((Easy.const ([] : List (Tally × Tally))).poly) hsing
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  by_cases hz : t.length % width t.length = 0 <;> simp [empty, tally, hz]

/-- Uniform polynomial-time box setup. All search operations, including on failing small
inputs, have a polynomial bound on the coded stack machine. -/
theorem encoded_poly : Poly encoded := by
  convert padded_poly.app tail_poly using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  simp only [encoded, box, BoxShape.axes, List.map_append, List.map_map, Function.comp_def]
  split <;> simp

end BoxProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBenes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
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

include eqCost in
theorem poly_matching : Poly (matching (V:=V)) := by
  unfold matching
  have eqc : Poly (fun x : V × V × V × Bool => decide (x.1 = x.2.1)) :=
    (show Poly (fun x : V × V × V × Bool => (x.1,x.2.1)) by fun_prop).compose eqCost
  apply Poly.choose eqc _ (IntegerMultiplication.Code.Poly.const [])
  exact (Poly.pair (X := V×V×V×Bool) (by fun_prop) (IntegerMultiplication.Code.Poly.const [])).compose Poly.cons

omit [Codec V] in
theorem matching_head (v : V) (t : Labels V) :
    ((polyPush matching (v,t)).flatten ++ [(v,false)]).headD (v₀,false) = label t v := by
  induction t with
  | nil => rfl
  | cons row t ih =>
    rcases row with ⟨a,b⟩
    by_cases h : v = a
    · subst v; simp [polyPush,matching,label]
    · have hb : (v == a) = false := by simpa using h
      simpa only [label,List.lookup_cons,polyPush,List.map_cons,List.flatten_cons,
        matching,decide_eq_false h,Bool.cond_false,List.nil_append,hb] using ih

include eqCost v₀ in
theorem label_poly : Poly (fun t : V × Labels V => label t.2 t.1) := by
  let rows : V × Labels V → List (V × Bool) := fun t => (polyPush matching t).flatten
  have hr : Poly rows := (Poly.push v₀ (v₀,(v₀,false)) (poly_matching eqCost)).compose Easy.flatten.poly
  have hd : Poly (fun t : V × Labels V => [(t.1,false)]) :=
    (Poly.pair (show Poly (fun t : V × Labels V => (t.1,false)) by fun_prop)
      (IntegerMultiplication.Code.Poly.const ([] : List (V × Bool)))).compose Poly.cons
  have H := (hr.app hd).compose (Iter.leader (v₀,false)).poly
  simpa only [rows, matching_head v₀] using H

include eqCost in
theorem rewrite_poly : Poly (rewriteRow (V:=V)) := by
  let X := ((V × Bool) × (V × Bool) × Bool) × Triple V
  have b : Poly (fun x : Bool × Bool => x.1 ^^ x.2) := (Easy.finite _).poly
  have test : Poly (fun x : X => decide (x.2.2.1 = x.1.2.1.1)) :=
    (show Poly (fun x : X => (x.2.2.1, x.1.2.1.1)) by fun_prop).compose eqCost
  have bits : Poly (fun x : X => ((x.1.1.2,x.1.2.1.2))) := by fun_prop
  have t₂ := ((bits.compose b).pair (show Poly (fun x : X => x.1.2.2) by fun_prop)).compose b
  have t₃ := ((show Poly (fun x : X => x.2.2.2) by fun_prop).pair t₂).compose b
  exact Poly.pair (by fun_prop) (Poly.choose test (Poly.pair (by fun_prop) t₃) (by fun_prop))

include eqCost v₀ in
theorem joinLabels_poly : Poly (fun t : Labels V × Triple V => joinLabels (asEq t.2) t.1) := by
  let X := Labels V × Triple V
  have leftCost : Poly (fun t : X => label t.1 t.2.1) :=
    (show Poly (fun t : X => (t.2.1,t.1)) by fun_prop).compose (label_poly v₀ eqCost)
  have rightCost : Poly (fun t : X => label t.1 t.2.2.1) :=
    (show Poly (fun t : X => (t.2.2.1,t.1)) by fun_prop).compose (label_poly v₀ eqCost)
  have parameters := leftCost.pair (rightCost.pair (show Poly (fun t : X => t.2.2.2) by fun_prop))
  have h := (parameters.pair (show Poly (fun t : Labels V × Triple V => t.1) from Easy.fst.poly)).compose
    (Poly.push ((v₀,false),(v₀,false),false) (v₀,v₀,false) (rewrite_poly eqCost))
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  unfold joinLabels polyPush
  apply List.map_congr_left
  intro row _
  by_cases h : row.2.1 = (label t.1 t.2.2.1).1 <;> simp [asEq,rewriteRow,amend,h]

theorem label_small {B : ℕ} {t : Labels V} (ht : Small B t) {v : V} (hv : size v ≤ B) :
    size (label t v).1 ≤ B := by
  unfold label
  cases h : t.lookup v with
  | none => exact hv
  | some q =>
    obtain ⟨s,u,hh,_⟩ := List.lookup_eq_some_iff.mp h
    have hm : (v,q) ∈ t := by simp [hh]
    exact (ht _ hm).2

theorem small_join {B : ℕ} {t : Labels V} (ht : Small B t) (e : Triple V)
    (he : size e.1 ≤ B) : Small B (joinLabels (asEq e) t) := by
  intro _ hm
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hm
  refine ⟨(ht _ hrow).1,?_⟩
  simp only [amend]
  split
  · exact label_small ht he
  · exact (ht _ hrow).2

theorem small_run {B : ℕ} (es : List (Triple V)) (hes : ∀ e ∈ es, size e.1 ≤ B)
    (t : Labels V) (ht : Small B t) : Small B (compileEquations (es.map asEq) t) := by
  induction es generalizing t with
  | nil => exact ht
  | cons e es ih =>
    exact ih (fun e he => hes e (by simp [he])) _ (small_join ht e (hes e (by simp)))

omit [DecidableEq V] in
theorem small_bound {B : ℕ} (t : Labels V) (ht : Small B t) :
    size t ≤ t.length * (2*B+4) + 1 := by
  induction t with
  | nil => simp
  | cons row tl ih =>
    have a := ht row (by simp)
    have b := ih (fun v hv => ht v (by simp [hv]))
    rcases a with ⟨ha,hb⟩
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul, size_cons, size_prod, size_bit]
    omega

include eqCost v₀ in
theorem compileEquations_poly :
    Poly (fun t : List (Triple V) × Labels V => compileEquations (t.1.map asEq) t.2) := by
  have fold (es : List (Triple V)) (t : Labels V) : compileEquations (es.map asEq) t =
      es.foldl (fun T e => joinLabels (asEq e) T) t := by simp [compileEquations,List.foldl_map]
  simp_rw [fold]
  apply Poly.fold_left (joinLabels_poly v₀ eqCost) 6 2
  intro t l hl
  rw [← fold]
  let B := size t
  have hr : ∀ u ∈ t.2, size u.1 ≤ B ∧ size u.2.1 ≤ B := by
    intro u hu
    have h := size_bel hu
    dsimp [B]
    simp only [size_prod] at h ⊢
    omega
  have he : ∀ e ∈ l, size e.1 ≤ B := by
    intro e h
    have hd := size_bel (hl.subset h)
    dsimp [B]
    simp only [size_prod] at hd ⊢
    omega
  have hb := small_bound _ (small_run l he t.2 hr)
  rw [compile_length] at hb
  have hd := duration t.2
  have ht : t.2.length ≤ B := by change t.2.length ≤ size t.1 + size t.2 + 1; omega
  apply hb.trans
  change _ ≤ 6*(B+1)^2
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right (2*B+4) ht) 1).trans (by nlinarith)

include eqCost v₀ in
theorem prepareControls_poly : Poly (prepareControls (V := V)) := by

  have band : Poly (fun x : Bool × Bool => x.1 && x.2) := (Easy.finite _).poly
  have beq : Poly (fun x : Bool × Bool => decide (x.1 = x.2)) := (Easy.finite _).poly
  have bXor : Poly (fun x : Bool × Bool => x.1 ^^ x.2) := (Easy.finite _).poly
  have eq₁ := (show Poly (fun x : (Bool × V) × (Bool × V) => (x.1.1,x.2.1)) by fun_prop).compose beq
  have eq₂ := (show Poly (fun x : (Bool × V) × (Bool × V) => (x.1.2,x.2.2)) by fun_prop).compose eqCost
  have heq : Poly (fun x : (Bool × V) × (Bool × V) => decide (x.1 = x.2)) := by
    convert (eq₁.pair eq₂).compose band using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    by_cases hf : x.1.1 = x.2.1 <;> by_cases hs : x.1.2 = x.2.2 <;> simp [Prod.ext_iff,hf,hs]
  have bits := (show Poly (fun x : Entry V => (x.1.1,x.2.1)) by fun_prop).compose bXor
  have E : Poly (equationRow (V:=V)) := Poly.pair (by fun_prop) (Poly.pair (by fun_prop) bits)
  have T : Poly (fun x : Entry V => (x.1,x.1,false)) := by fun_prop
  have setup := (Poly.maps _ E).pair (Poly.maps _ T)
  unfold prepareControls initialLabels
  simpa only [List.map_map, Function.comp_def] using
    setup.compose (compileEquations_poly (false,v₀) heq)

section Rename
variable {A D : Type} [DecidableEq A] [DecidableEq D] (f : A → D) (hf : Function.Injective f)

include hf in
theorem label_rename (t : Labels A) (v : A) :
    label (renameLabels f t) (f v) = (f (label t v).1,(label t v).2) := by
  induction t with
  | nil => rfl
  | cons row t ih =>
    rcases row with ⟨u,c,b⟩
    by_cases h : v = u
    · subst v; simp [renameLabels,label]
    · have hb : (v == u) = false := by simpa using h
      have hf' : (f v == f u) = false := by simpa [hf.eq_iff] using h
      simpa only [renameLabels, List.map_cons, label, List.lookup_cons, hb, hf'] using ih

include hf in
theorem join_rename (t : Labels A) (e : Equation A) :
    joinLabels (renameEq f e) (renameLabels f t) = renameLabels f (joinLabels e t) := by
  simp only [joinLabels, renameEq, label_rename f hf]
  simp only [renameLabels,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro row _
  by_cases he : row.2.1 = (label t e.right).1 <;> simp [amend, he, hf.eq_iff]

include hf in
theorem compile_rename (es : List (Equation A)) (t : Labels A) :
    compileEquations (es.map (renameEq f)) (renameLabels f t) =
      renameLabels f (compileEquations es t) := by
  induction es generalizing t with
  | nil => rfl
  | cons e l ih =>
    change compileEquations _ (joinLabels (renameEq f e) (renameLabels f t)) = _
    rw [join_rename f hf, ih]
    rfl

end Rename

/-- The polynomial-time coloring on unary-coded ports supplies exactly the lane
equations needed by the Beneš recursion on the finite logical address type. -/
theorem tapeColors_correct {A D : Type} [Fintype A] [DecidableEq A] [DecidableEq D] (num : A → D)
    (hn : Function.Injective num) (p : Equiv.Perm (Bool × A)) (ports : List (Bool × A))
    (hports : ∀ x, x ∈ ports) (x : Bool × A) :
    let entries := ports.map fun z => (indexedPort num z,indexedPort num (p z))
    let table := prepareControls entries
    (x.1 ^^ (label table (false,num x.2)).2) =
      ((p x).1 ^^ (label table (true,num (p x).2)).2) := by
  let f := indexedPort num
  have hf : Function.Injective f := by
    intro x y h
    have h₁ := congrArg (Prod.fst : Bool × D → Bool) h
    have h₂ := congrArg (Prod.snd : Bool × D → D) h
    exact Prod.ext h₁ (hn h₂)
  have H : prepareControls (ports.map (fun z => (f z,f (p z)))) =
      renameLabels f (portTable p ports) := by
    unfold prepareControls portTable
    rw [← compile_rename f hf]
    simp only [initialLabels, renameLabels, List.map_map, Function.comp_def]
    rfl
  change (x.1 ^^ (label (prepareControls _) (f (false,x.2))).2) =
    ((p x).1 ^^ (label (prepareControls _) (f (true,(p x).2))).2)
  rw [H,label_rename f hf,label_rename f hf]
  exact portTable_correct p ports hports x

end Tape
end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBenesSplit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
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

/-- The filter/project procedure implements the two recursive permutations.
Its factorization reads the outer switches from the very same raw table. -/
theorem raw_split_correct {d : ℕ} (p : Equiv.Perm (Word (d+1))) (t : RawTable)
    (ht : RawRepresents p t) :
    ∃ q : Bool → Equiv.Perm (Word d),
      (∀ b, RawRepresents (q b) (childTable t b)) ∧
      ∀ (b : Bool) (x : Word d),
        let lane := b ^^ rawControl t false x
        let y := q lane x
        p (Fin.cons b x) = Fin.cons (lane ^^ rawControl t true y) y := by
  let P := (consPort.trans p).trans consPort.symm
  obtain ⟨zs,hd,ha,hz⟩ := in_ports p t ht
  change t = zs.map (portGraph P) at hz
  let left := rawControl (d:=d) t false
  let right := rawControl (d:=d) t true
  have hentries : t.map unconsRow = zs.map (fun z =>
      (indexedPort List.ofFn z, indexedPort List.ofFn (P z))) := by
    rw [hz, List.map_map]
    rfl
  have hcolor (z : Bool × Word d) : (z.1 ^^ left z.2) = ((P z).1 ^^ right (P z).2) := by
    have H := tapeColors_correct List.ofFn List.ofFn_injective P zs ha z
    unfold left right rawControl rawLabels
    rw [hentries]
    exact H
  obtain ⟨q,hq⟩ := bool_lanes P left right hcolor
  refine ⟨q,?_,?_⟩
  · intro b
    let pick (z : Bool × Word d) := decide ((z.1 ^^ left z.2) = b)
    let sel := zs.filter pick
    have H := selected_keys zs hd ha left b
    refine ⟨sel.map Prod.snd, H.1,H.2, ?_⟩
    let test (row : List Bool × List Bool) :=
      decide ((row.1.headD false ^^ (label (rawLabels t) (false,row.1.tail)).2) = b)
    change (t.filter test).map _ = _
    rw [hz]
    simp only [List.filter_map, List.map_map]
    change (zs.filter pick).map _ = (zs.filter pick).map _
    apply List.map_congr_left
    intro z h
    have hz' := of_decide_eq_true (List.mem_filter.mp h).2
    change (z.1 ^^ left z.2) = b at hz'
    have ho := congrArg Prod.snd (hq z)
    change (P z).2 = q (z.1 ^^ left z.2) z.2 at ho
    rw [hz'] at ho
    change (List.ofFn z.2, List.ofFn (P z).2) = (List.ofFn z.2, List.ofFn (q b z.2))
    rw [ho]
  · intro b x
    have he := congrArg consPort (hq (b,x))
    change consPort (consPort.symm (p (consPort (b,x)))) = _ at he
    rw [Equiv.apply_symm_apply] at he
    exact he

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledWord
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary word operations for routing tables

P192's stack programs compare both the lengths and the binary values of two words.
The length test ensures that distinct zero-padded keys stay distinct. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open IntegerMultiplication IntegerMultiplication.Code

theorem easyWordHead : Easy (fun l : List Bool => l.headD false) := Code.Iter.leader false

theorem easyWordTail : Easy (fun l : List Bool => l.tail) := by
  have H := Easy.listCase ([] : List Bool) (Easy.snd (X := Bool) (Y := List Bool))
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  funext l
  cases l <;> rfl

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBenesCompiler
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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

theorem pairKeyEq : Poly (fun t : (Bool × Key) × (Bool × Key) => decide (t.1 = t.2)) := by
  let bEq : Bool × Bool → Bool := fun t => decide (t.1 = t.2)
  have b := (show Poly (fun t : (Bool × Key) × (Bool × Key) => (t.1.1,t.2.1)) by fun_prop).compose
    (Easy.finite bEq).poly
  have w := (show Poly (fun t : (Bool × Key) × (Bool × Key) => (t.1.2,t.2.2)) by fun_prop).compose
    easyWordEq.poly
  convert (b.pair w).compose (Easy.finite (fun t : Bool × Bool => t.1 && t.2)).poly using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  by_cases h : x.1.1 = x.2.1 <;> by_cases k : x.1.2 = x.2.2 <;> simp [Prod.ext_iff,bEq,h,k]

theorem rawLabels_poly : Poly rawLabels := by
  have cut : Poly (fun w : Key => (w.headD false,w.tail)) := easyWordHead.poly.pair easyWordTail.poly
  have R : Poly unconsRow := (Easy.fst.poly.compose cut).pair (Easy.snd.poly.compose cut)
  exact (Poly.maps _ R).compose (prepareControls_poly [] easyWordEq.poly)

theorem pick_poly : Poly pick := by
  let T := (Table × Bool) × Row
  have headCost := (show Poly (fun t : T => t.2.1) by fun_prop).compose easyWordHead.poly
  have leftTail := (show Poly (fun t : T => t.2.1) by fun_prop).compose easyWordTail.poly
  have rightTail := (show Poly (fun t : T => t.2.2) by fun_prop).compose easyWordTail.poly
  have port := (IntegerMultiplication.Code.Poly.const false).pair leftTail
  have c := (port.pair (show Poly (fun t : T => t.1.1) by fun_prop)).compose
    (label_poly (false,[]) pairKeyEq)
  have outcome := (headCost.pair c.sndCompose).compose (Easy.finite (fun t : Bool × Bool => t.1 ^^ t.2)).poly
  have ok := (outcome.pair (show Poly (fun t : T => t.1.2) by fun_prop)).compose
    (Easy.finite (fun t : Bool × Bool => decide (t.1=t.2))).poly
  exact Poly.choose ok (((leftTail.pair rightTail).pair (IntegerMultiplication.Code.Poly.const [])).compose Poly.cons)
    (IntegerMultiplication.Code.Poly.const [])

theorem childTable_poly : Poly (fun t : RawTable × Bool => childTable t.1 t.2) := by
  have pre := ((Easy.fst (X:=RawTable) (Y:=Bool)).poly.compose rawLabels_poly).pair (Easy.snd (X:=RawTable) (Y:=Bool)).poly
  have rows := ((pre.pair Easy.fst.poly).compose (Poly.push ([],false) ([],[]) pick_poly)).compose Easy.flatten.poly
  convert rows using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  unfold childTable polyPush
  generalize rawLabels t.1 = L
  induction t.1 with
  | nil => rfl
  | cons w l ih =>
    by_cases h : (w.1.headD false ^^ (label L (false,w.1.tail)).2) = t.2
    · simpa only [List.filter_cons,ite_true, if_true,Bool.false_eq_true,ite_false, if_false,List.map_cons,List.flatten_cons,pick,h,decide_true,Bool.cond_true,
        List.cons_append,List.nil_append,List.cons.injEq,true_and] using congrArg (List.cons (w.1.tail,w.2.tail)) ih
    · simpa only [List.filter_cons,ite_true, if_true,Bool.false_eq_true,ite_false, if_false,List.map_cons,List.flatten_cons,pick,decide_eq_false h,Bool.cond_false,
        List.nil_append] using ih

theorem bytes_tail (x : Key) : size x.tail ≤ size x := by
  cases x with
  | nil => rfl
  | cons a l => simp; omega

theorem size_childTable_le (t : RawTable) (b : Bool) : size (childTable t b) ≤ size t := by
  unfold childTable
  generalize rawLabels t = L
  induction t with
  | nil => rfl
  | cons row t ih =>
    by_cases h : (row.1.headD false ^^ (label L (false,row.1.tail)).2) = b
    · simp only [List.filter_cons,h,decide_true,ite_true, if_true, List.map_cons,size_cons,size_prod]
      have := bytes_tail row.1
      have := bytes_tail row.2
      omega
    · simp only [List.filter_cons,decide_eq_false h,Bool.false_eq_true,ite_false, if_false,size_cons]
      exact ih.trans (by omega)

theorem size_descend_le (t : RawTable) (path : Key) : size (descend t path) ≤ size t := by
  induction path generalizing t with
  | nil => rfl
  | cons b bits ih => exact (ih (childTable t b)).trans (size_childTable_le t b)

theorem descend_poly : Poly (fun x : Key × RawTable => descend x.2 x.1) := by
  apply Poly.fold_left childTable_poly 1 1
  intro x l _
  simpa [descend] using (size_descend_le x.2 l).trans (show size x.2 ≤ size x+1 by simp; omega)

theorem decisions_poly : Poly decisions := by
  let X := (RawTable × Key) × Key
  have T := ((show Poly (fun x : X => (x.1.2,x.1.1)) by fun_prop).compose descend_poly).compose rawLabels_poly
  have side (b : Bool) : Poly (fun x : X => (label (rawLabels (descend x.1.1 x.1.2)) (b,x.2)).2) :=
    ((((IntegerMultiplication.Code.Poly.const b).pair (show Poly (fun x : (RawTable × Key) × Key => x.2) from Easy.snd.poly)).pair T).compose
      (label_poly (false,[]) pairKeyEq)).sndCompose
  exact (side false).pair (side true)

theorem switchRow_poly : Poly switchRow := by
  let X := (RawTable × Tally) × Key
  have cuts := (show Poly (fun q : X => (q.1.2,q.2)) by fun_prop).compose (easy_cut Easy.identity).poly
  exact (show Poly (fun q : (RawTable × Tally) × Key => q.2) from Easy.snd.poly).pair
    ((((show Poly (fun q : X => q.1.1) by fun_prop).pair cuts.fstCompose).pair
      (cuts.sndCompose.compose easyWordTail.poly)).compose decisions_poly)

theorem switchLayer_poly : Poly switchLayer := by
  have h : Poly (fun x : (RawTable × Tally) × Row => switchRow (x.1,x.2.1)) :=
    (show Poly (fun x : (RawTable × Tally) × Row => (x.1,x.2.1)) by fun_prop).compose switchRow_poly
  exact (Poly.identity.pair Easy.fst.poly).compose (Poly.push ([],[]) ([],[]) h)

theorem generateTables_poly : Poly generateTables :=
  (Easy.snd.poly.pair (Easy.fst.poly.compose Iter.poly_line)).compose
    (Poly.push [] [] switchLayer_poly)

theorem generatedLayer (t : RawTable) {d j : ℕ} (hj : j < d) :
    (generateTables (tally d,t))[j]? = some (switchLayer (t,tally j)) := by
  simp [generateTables,Iter.lineup,hj]

theorem lookup_generated_rows {t : RawTable} {j : Tally} (L : RawTable) (x : Key)
    (hx : x ∈ L.map Prod.fst) :
    (L.map (fun r => switchRow ((t,j),r.1))).lookup x = some (switchRow ((t,j),x)).2 := by
  induction L with
  | nil => simp at hx
  | cons r l ih =>
    by_cases h : x = r.1
    · subst x; simp [switchRow]
    · have hb : (x == r.1) = false := by simpa using h
      have hx' := (List.mem_cons.mp (show x ∈ r.1::l.map Prod.fst from hx)).resolve_left h
      simpa only [List.map_cons,switchRow,List.lookup_cons,hb] using ih hx'

/-- Reading the actual table at any depth and occupied input address returns exactly
the two switch decisions of the corresponding residual subproblem. -/
theorem generated_lookup (t : RawTable) {d j : ℕ} (hj : j < d) (x : Key) (hx : x ∈ t.map Prod.fst) :
    ((generateTables (tally d,t))[j]?.bind (fun rows => rows.lookup x)) =
      some (switchRow ((t,tally j),x)).2 := by
  rw [generatedLayer t hj]
  exact lookup_generated_rows t x hx

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBenesPrefix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the Boolean prefix in physical pin order

The P192 address markers list digits least significant first. The local program reverses
each marker and converts its binary digits to Booleans, retaining its full width.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic

@[simp] theorem field_replicate (p n : ℕ) : field p n = List.replicate n p := by
  induction n <;> simp_all [field, List.replicate_succ]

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

theorem rawStages_run {d : ℕ} (p : Equiv.Perm (Word d)) (t : RawTable)
    (h : RawRepresents p t) (x : Word d) :
    rawStages t d (List.ofFn x) = List.ofFn (p x) := by
  induction d generalizing t with
  | zero => simp [rawStages,runDepths]
  | succ d ih =>
    obtain ⟨q,hq,hp⟩ := raw_split_correct p t h
    let b := x 0
    let z : Word d := Fin.tail x
    let lane := b ^^ rawControl t false z
    have ex : Fin.cons b z = x := Fin.cons_self_tail x
    rw [← ex,List.ofFn_cons,rawStages_cons,hp,List.ofFn_cons]
    change ((_ ^^ (label _ (true,rawStages (childTable t lane) d (List.ofFn z))).2) ::
      rawStages (childTable t lane) d (List.ofFn z)) = _
    rw [ih (q lane) (childTable t lane) (hq lane) z]
    rfl

theorem stagesPerm_run {d : ℕ} (p : Equiv.Perm (Word d)) (t : RawTable)
    (h : RawRepresents p t) (x : Word d) :
    (executionOrder d).foldl (fun w a => stagePerm t a.1 a.2 w) x = p x := by
  apply List.ofFn_injective
  rw [ofFn_foldPerm]
  simpa only [executionOrder,List.foldl_append,List.foldl_map,rawStages,runDepths]
    using rawStages_run p t h x

theorem stagesPerm_padded_run {d : ℕ} (p : Equiv.Perm (Word d)) (t : RawTable)
    (h : RawRepresents p t) (x : Word d) (D : ℕ) (hD : d ≤ D) :
    (executionOrder D).foldl (fun w a => stagePerm t a.1 a.2 w) x = p x := by
  induction D, hD using Nat.le_induction with
  | base => exact stagesPerm_run p t h x
  | succ D hD ih =>
    simpa only [executionOrder,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,List.foldl_nil,
      stagePerm_past_end t _ hD] using ih

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBenesRead
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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

theorem asLabels_poly (side : Bool) : Poly (asLabels side) := by
  apply Poly.maps
  cases side
  · exact Easy.fst.poly.pair ((IntegerMultiplication.Code.Poly.const []).pair (Easy.snd.compose Easy.fst).poly)
  · exact Easy.fst.poly.pair ((IntegerMultiplication.Code.Poly.const []).pair (Easy.snd.compose Easy.snd).poly)

/-- One fixed tape program reads either control bit at arbitrary depth and width. -/
theorem switchBit_poly : Poly switchBit := by
  have layer := (show Poly (fun q : ReadInput => (q.1,q.2.2.1)) by fun_prop).compose
    (Iter.facile ([] : Layer)).poly
  have col (side : Bool) := ((show Poly (fun q : ReadInput => q.2.2.2) by fun_prop).pair
    (layer.compose (asLabels_poly side))).compose (label_poly [] easyWordEq.poly).sndCompose
  convert Poly.choose (show Poly (fun q : ReadInput => q.2.1) by fun_prop) (col true) (col false) using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  rcases q with ⟨tables,side,j,x⟩
  cases side <;> simp only [switchBit,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,
    ite_true, if_true,ite_false, if_false,read_labels,Iter.pick,List.headD_eq_head?_getD,List.head?_drop] <;>
    cases tables[j.length]? <;> rfl

/-- A missing depth is the identity stage even for synchronized variable-width blocks. -/
theorem switchBit_generated {d : ℕ} {p : Equiv.Perm (Word d)} {t : RawTable}
    (h : RawRepresents p t) (side : Bool) (j : ℕ) (x : Word d) :
    switchBit (generateTables (tally d,t),side,tally j,List.ofFn x) =
      let c := rawSetting t j (List.ofFn x)
      if j < d then (if side then c.2 else c.1) else false := by
  by_cases hj : j < d
  · simp only [switchBit,rawSetting,tally_length,generated_lookup t hj _ (represented_key h x),Option.getD_some,ite_eq_left hj]
  · have he : (generateTables (tally d,t))[j]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)
    simp only [switchBit,tally_length,he,Option.bind_none,Option.getD_none,ite_eq_right hj,ite_self]

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBenesMask
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiled Beneš switches in the packed XOR stage

A prepared prefix contains the external controls and all nontarget bits of each
active block. A polynomial command reads the header and this prefix to select each
block's permutation table and address. The mask is then computed from these tables
by the finite P192 compiler and table reader.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Packed IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
open IntegerMultiplication.Loom NearSquareRoot.Controlled

noncomputable abbrev SwitchQuery := (Tally × RawTable) × Bool × Tally × List Bool

/-- Generate the actual local switch table and read its selected column and row. -/
noncomputable def queryBit (q : SwitchQuery) : Bool :=
  switchBit (generateTables q.1,q.2)

theorem queryBit_poly : Poly queryBit :=
  ((Easy.fst.poly.compose generateTables_poly).pair Easy.snd.poly).compose switchBit_poly

noncomputable def query (d : ℕ) (t : RawTable) (side : Bool) (j : ℕ) (s : Word d) : SwitchQuery :=
  ((tally d,t),side,tally j,List.ofFn s)

/-- Zero-based prefix bit positions. Any offset at or beyond the end reads false
and can be used as the placeholder for the missing target. -/
noncomputable def prefixBit (a : List Bool × Tally) := (a.1.drop a.2.length).headD false

theorem prefixBit_poly : Poly prefixBit :=
  (easy_cut Easy.exchange).sndCompose.poly.compose easyWordHead.poly

noncomputable def prefixBits (a : List Bool × List Tally) := a.2.map fun k => prefixBit (a.1,k)

theorem prefixBits_poly : Poly prefixBits :=
  Poly.push [] [] prefixBit_poly

noncomputable abbrev BlockPlan (A : Type) := A × Tally × List Tally
noncomputable abbrev BatchPlan (A : Type) := (Bool × Tally × List Tally) × List (BlockPlan A)

noncomputable abbrev Frame := Bool × Tally × List Bool × List Bool

noncomputable def buildQuery {A : Type} (table : A × List Bool → RawTable)
    (q : Frame × BlockPlan A) : SwitchQuery :=
  ((q.2.2.1, table (q.2.1,q.1.2.2.1)),q.1.1,q.1.2.1,prefixBits (q.1.2.2.2,q.2.2.2))

theorem buildQuery_poly {A : Type} [Codec A] (table : A × List Bool → RawTable)
    (ht : Poly table) : Poly (buildQuery table) := by
  let X := Frame × BlockPlan A
  have ft := (show Poly (fun q : X => (q.2.1,q.1.2.2.1)) by fun_prop).compose ht
  have ft' := (show Poly (fun q : X => q.2.2.1) by fun_prop).pair ft
  have fx := (show Poly (fun q : X => (q.1.2.2.2,q.2.2.2)) by fun_prop).compose prefixBits_poly
  exact ft'.pair ((show Poly (fun q : X => q.1.1) by fun_prop).pair
    ((show Poly (fun q : X => q.1.2.1) by fun_prop).pair fx))

/-- Assemble all queries from one header and the actual nontarget prefix.
The supplied table program receives only the designated external controls. -/
noncomputable def buildBatch {A : Type} (table : A × List Bool → RawTable) (q : BatchPlan A × List Bool) :=
  q.1.2.map fun b => buildQuery table
    ((q.1.1.1,q.1.1.2.1,prefixBits (q.2,q.1.1.2.2),q.2),b)

theorem buildBatch_poly {A : Type} [Codec A] (a : A) (table : A × List Bool → RawTable)
    (ht : Poly table) : Poly (buildBatch table) := by
  let X := BatchPlan A × List Bool
  have ext := (show Poly (fun q : X => (q.2,q.1.1.2.2)) by fun_prop).compose prefixBits_poly
  have ctx := (show Poly (fun q : X => q.1.1.1) by fun_prop).pair
    ((show Poly (fun q : X => q.1.1.2.1) by fun_prop).pair (ext.pair Easy.snd.poly))
  exact (ctx.pair (show Poly (fun q : X => q.1.2) by fun_prop)).compose
    (Poly.push (false,[],[],[]) (a,[],[]) (buildQuery_poly table ht))

noncomputable def makePlan {A : Type} {i : ℕ} (side : Bool) (j : ℕ) (outer : List Tally)
    (w : Fin i → ℕ) (tag : Fin i → A) (pos : (b : Fin i) → Fin (w b) → ℕ) : BatchPlan A :=
  ((side,tally j,outer),List.ofFn fun b => (tag b,tally (w b),List.ofFn fun k => tally (pos b k)))

noncomputable def prefixWordAt {d : ℕ} (pos : Fin d → ℕ) (z : List Bool) : Word d :=
  fun k => prefixBit (z,tally (pos k))

theorem buildBatch_plan {A : Type} {i : ℕ} (table : A × List Bool → RawTable)
    (side : Bool) (j : ℕ) (outer : List Tally) (w : Fin i → ℕ) (tag : Fin i → A)
    (pos : (b : Fin i) → Fin (w b) → ℕ) (z : List Bool) :
    buildBatch table (makePlan side j outer w tag pos,z) = List.ofFn (fun b =>
      query (w b) (table (tag b,prefixBits (z,outer))) side j (prefixWordAt (pos b) z)) := by
  simp [buildBatch,buildQuery,makePlan,query,prefixBits,List.map_ofFn,Function.comp_def]
  rfl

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

theorem packedStages_run {E B : Type*} (w : B → ℕ) (t : E → B → RawTable)
    (p : E → (b : B) → Equiv.Perm (Word (w b))) (ht : ∀ e b, RawRepresents (p e b) (t e b))
    (D : ℕ) (hw : ∀ b, w b ≤ D) (x : PackedAddress E w) :
    (executionOrder D).foldl (fun y a => packedStage w t a y) x = controlledPerm p x := by
  unfold packedStage
  rw [controlled_fold]
  exact congrArg (Prod.mk x.1) (funext fun b =>
    stagesPerm_padded_run (p x.1 b) (t x.1 b) (ht x.1 b) (x.2 b) D (hw b))

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledWordSlots
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Little-endian positions of the controlled XOR

For chunk width `H+1` and no low guard, the target bit of physical
chunk `j < i` is at offset `j*(H+1)`. The control array has its segments in
most-significant-first order, so this bit uses control `j.rev`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Packed IntegerMultiplication.Adic
open IntegerMultiplication.Code IntegerMultiplication.Loom IntegerMultiplication.Strip
open IntegerMultiplication.Strip.Dims

noncomputable section

noncomputable def littleSeg {H : ℕ} (v : Seg 0 H) : Raw 2 := v.2.2 :: (most v.2.1).reverse

noncomputable def segmentsLE {H i : ℕ} (s : Fin i → Seg 0 H) : Raw 2 :=
  (List.ofFn fun j => most ((furrow H 0).cast (s j))).flatten.reverse


end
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

/-- A finite selector reads a bit of the physical prefix in little-endian order. -/
noncomputable def prefixBit {p : ℕ} (a : Block 2 p) (j : Fin p) : Bool :=
  title ((least a)[j.val]'(by simpa only [length'] using j.isLt))

theorem prefixBit_list {p : ℕ} (a : Block 2 p) :
    List.ofFn (prefixBit a) = (least a).map title := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp [prefixBit]

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlatNumber
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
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

theorem code_cons_bit (a : Fin 2) (s : Raw 2) :
    code (a :: s) = Nat.bit (title a) (code s) := by
  fin_cases a <;> simp [code, title, Nat.bit_false_apply, Nat.bit_true_apply, Nat.add_comm]

theorem code_read (s : Raw 2) (j : ℕ) (hj : j < s.length) :
    title (s[j]'hj) = (code s).testBit j := by
  induction s generalizing j with
  | nil => simp at hj
  | cons a s ih =>
    rw [code_cons_bit]
    cases j with
    | zero => rw [Nat.testBit_bit_zero]; rfl
    | succ j =>
      rw [Nat.testBit_bit_succ]
      exact ih j (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hj)

/-- The least-significant-first physical bit selector reads the canonical bit of
the record's array address. -/
theorem prefixBit_number {k : ℕ} (y : Block 2 k) (j : Fin k) :
    prefixBit y j = (number y).testBit j.val :=
  code_read (least y) j.val (by simpa only [length'] using j.isLt)

/-- Physical field order is the increasing sequence of its base-`b` numbers. -/
theorem lineIndex_number {b k : ℕ} [NeZero b] (y : Block b k) :
    ((line b k).index y).val = number y := by
  let s := line b k
  let ord (i : Fin s.count) : Fin s.count :=
    ⟨number (s.follow i), by simpa only [s,lineSize] using number_lt (s.follow i)⟩
  have asc : StrictMono ord := by
    intro i j hij
    exact List.pairwise_iff_getElem.mp (clean b k) _ _ i.isLt j.isLt hij
  have eqn := congrFun asc.eq_id (s.index y)
  have vals := congrArg Fin.val eqn
  simpa only [ord,Series.follow_index,id_eq] using vals.symm

/-- Canonical numeric address of a boxed word, with the physical series index
transported to the actual cardinality. -/
noncomputable def flatAddress (b k : ℕ) : Block b k ≃ Fin (b ^ k) :=
  (line b k).index.trans (finCongr (lineSize b k))

@[simp] theorem flatAddress_val {b k : ℕ} [NeZero b] (y : Block b k) :
    (flatAddress b k y).val = number y := lineIndex_number y

@[simp] theorem prefixBit_address {k : ℕ} (i : Fin (2^k)) (j : Fin k) :
    prefixBit ((flatAddress 2 k).symm i) j = i.val.testBit j.val := by
  rw [prefixBit_number, ← flatAddress_val, Equiv.apply_symm_apply]

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlatSwaps
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sequential address transpositions on a flat record stream -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Packed
open IntegerMultiplication.Code IntegerMultiplication.Strip

noncomputable section

theorem prefixBit_injective (k : ℕ) : Function.Injective (prefixBit (p := k)) := by
  intro a b e
  have hb : (least a).map title = (least b).map title := by
    rw [← prefixBit_list, ← prefixBit_list, e]
  have hd : Function.Injective title := by decide
  have h := List.map_injective_iff.mpr hd hb
  exact distinct 2 k (by simpa only [least,List.reverse_reverse] using congrArg List.reverse h)

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledPrefixStage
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

noncomputable def prefixView {p n k : ℕ} (size : p+n=k) :
    Adopt ((line 2 p).cart (line 2 n)) (line 2 k) :=
  (tile 2 p n).thenDo (castN 2 _ _ size)

noncomputable def underPrefix {p n k : ℕ} (size : p+n=k) (f : Block 2 n → Block 2 n)
    (word : Block 2 k) : Block 2 k :=
  let v := (prefixView size).cast
  let t := v.symm word
  v (t.1,f t.2)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionDescriptor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

noncomputable abbrev Table := List Tally
noncomputable abbrev Pair := Tally × Tally
noncomputable abbrev State := Pair × Pair

/-- The actual table consumed by the tape program. -/
noncomputable def table {k : ℕ} (p : Equiv.Perm (Fin k)) : Table :=
  List.ofFn (fun i : Fin k => tally (p i).val)

noncomputable def next (inpt : Table × Tally) : Tally := Iter.pick [] inpt

@[fun_prop] theorem easy_next : Easy next := Iter.facile []

theorem next_table {k : ℕ} (p : Equiv.Perm (Fin k)) (x : Fin k) :
    next (table p,tally x.val) = tally (p x).val := Iter.entry _ _ _

noncomputable def cursors (z : Table × State) : Pair :=
  (next (z.1,z.2.1.1), next (z.1,next (z.1,z.2.1.2)))

noncomputable def record (z : Pair × Pair) : Pair :=
  bif Iter.small (z.1.1,z.2.1) then z.1 else z.2

noncomputable def step (z : Table × State) : State :=
  (cursors z,record (cursors z,z.2.2))

@[fun_prop] theorem easy_cursors : Easy cursors := by unfold cursors; fun_prop
@[fun_prop] theorem poly_record : Poly record := by
  exact Poly.choose (show Easy (fun z : Pair × Pair => Iter.small (z.1.1,z.2.1)) by fun_prop).poly
    Easy.fst.poly Easy.snd.poly

@[fun_prop] theorem poly_cursors : Poly cursors := easy_cursors.poly
@[fun_prop] theorem poly_step : Poly step := by unfold step; fun_prop
@[fun_prop] theorem poly_next : Poly next := easy_next.poly

theorem bounded_step (t : Table) (s : State) : size (step (t,s)) ≤ 12 * size t + size s := by
  have h (a : Tally) : size (next (t,a)) ≤ size t + 1 := Iter.search_size t [] a
  have h₁ := h s.1.1
  have h₂ := h (next (t,s.1.2))
  have ht := size_pos t
  simp only [step,record,cursors]
  cases Iter.small (next (t,s.1.1),s.2.1) <;> simp only [Bool.cond_true,Bool.cond_false,size_prod]
  · omega
  · omega

noncomputable def scan (z : Table × Tally) : State :=
  (fun s => step (z.1,s))^[z.1.length] ((z.2,z.2),z.2,z.2)

@[fun_prop] theorem poly_scan : Poly scan := by
  let input (z : Table × Tally) := (ruler z.1,z.1,((z.2,z.2),z.2,z.2))
  have hi : Poly input := (show Easy input by unfold input; fun_prop).poly
  unfold scan
  simpa only [input,scan,ruler_length,Function.comp_def] using
    hi.compose (Poly.bounder step poly_step 12 bounded_step)

noncomputable def reflectPair (z : Table × Tally) : Pair :=
  let a := (scan z).2.2
  (a,next (z.1,a))

@[fun_prop] theorem poly_reflectPair : Poly reflectPair := by unfold reflectPair; fun_prop

/-- Store both reflected addresses in index order, one row per original position. -/
noncomputable def make (t : Table) : List Pair :=
  polyPush reflectPair (t,Iter.lineup (ruler t))

@[fun_prop] theorem poly_make : Poly make := by
  have clock : Easy (fun t : Table => ruler t) := by fun_prop
  exact (Easy.identity.poly.pair (clock.poly.compose Iter.poly_line)).compose
    (Poly.push [] [] poly_reflectPair)

/-- Separate the two image columns for subsequent matching stages. -/
noncomputable def prepare (t : Table) : Table × Table := ((make t).map Prod.fst,(make t).map Prod.snd)

@[fun_prop] theorem poly_prepare : Poly prepare :=
  (poly_make.compose (Poly.maps _ Easy.fst.poly)).pair (poly_make.compose (Poly.maps _ Easy.snd.poly))

end Reflections
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveMiddle
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

noncomputable abbrev CropInput := Tally × Tally × Reflections.Table

noncomputable def rest (z : CropInput) := (cutLists (z.1, z.2.2)).2
noncomputable def midRows (z : CropInput) :=
  (cutLists ((cutLists (z.2.1, ruler (rest z))).2, rest z)).1

theorem easy_rest : Easy rest :=
  (easy_cut (g := fun z : CropInput => (z.1, z.2.2)) (by fun_prop)).sndCompose

theorem easy_midRows : Easy midRows := by
  have len : Easy (fun z : CropInput => (cutLists (z.2.1, ruler (rest z))).2) :=
    (easy_cut ((by fun_prop : Easy (fun z : CropInput => z.2.1)).pair (Easy.ruler easy_rest))).sndCompose
  exact (easy_cut (len.pair easy_rest)).fstCompose

/-- A tape program first crops the rows and then removes the common low
offset from each retained image. -/
noncomputable def crop (z : CropInput) : Reflections.Table :=
  polyPush (fun t : Tally × Tally => (cutLists t).2) (z.1, midRows z)

@[fun_prop] theorem crop_poly : Poly crop :=
  (Easy.fst.pair easy_midRows).poly.compose
    (Poly.push [] [] (easy_cut (X := Unit) Easy.identity).sndCompose.poly)

end Controlled.ReserveMiddle

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveShortTape
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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

theorem poly_filterWith {A B : Type} [Codec A] [Codec B] (a : A) (b : B)
    {pred : A × B → Bool} (h : Poly pred) : Poly (filterWith pred) := by
  let emit (p : A × B) : List B := bif pred p then [p.2] else []
  have he : Poly emit := Poly.choose h (by fun_prop) (Code.Poly.const [])
  have H := (Poly.push a b he).compose Easy.flatten.poly
  suffices eq : filterWith pred = fun z => (polyPush emit z).flatten from eq ▸ H
  funext z
  rcases z with ⟨v,bs⟩
  unfold filterWith polyPush
  induction bs with
  | nil => rfl
  | cons x xs ih => cases e : pred (v,x) <;> simp [emit, e, ih]

noncomputable def addresses (t : Table) : List Tally := Iter.lineup (ruler t)

@[local fun_prop] theorem poly_addresses : Poly addresses := (Easy.ruler Easy.identity).poly.compose Iter.poly_line

noncomputable def smaller (z : Table × Tally) : Bool := Iter.small (z.2, next z)

@[local fun_prop] theorem poly_smaller : Poly smaller := (Easy.snd.poly.pair Reflections.poly_next).compose Iter.small_easy.poly

noncomputable def quota (t : Table) : Tally := (Staff.quot (ruler t ++ tally 3,tally 4)).1

@[local fun_prop] theorem poly_quota : Poly quota := by
  have h : Easy (fun t : Table => (ruler t ++ tally 3,tally 4)) := by fun_prop
  exact (h.poly.compose Staff.stable_q).fstCompose

/-- Encoded smaller endpoints used by the first factor. -/
noncomputable def kept (t : Table) : List Tally := (filterWith smaller (t,addresses t)).take (quota t).length

@[fun_prop] theorem poly_kept : Poly kept := by
  have hl := (Poly.identity.pair poly_addresses).compose (poly_filterWith [] [] poly_smaller)
  exact ((poly_quota.pair hl).compose (easy_cut Easy.identity).poly).fstCompose

noncomputable def contains (z : Tally × Table) : Bool := decide (z.1 ∈ z.2)

theorem poly_contains : Poly contains := by
  let same (z : Tally × Tally) := decide (z.1.length = z.2.length)
  have found := poly_filterWith ([] : Tally) ([] : Tally) (pred := same) Iter.linked.poly
  have test := ((Code.Poly.const ([] : Table)).pair found).compose (Iter.small_easy (X := Tally) (Y := Tally)).poly
  convert test using 1
  all_goals try with_reducible_and_instances rfl
  funext z
  change decide (z.1 ∈ z.2) = decide (0 < (z.2.filter fun b => decide (z.1.length = b.length)).length)
  simp only [decide_eq_decide]
  constructor
  · intro hz
    exact List.length_pos_iff_exists_mem.mpr ⟨z.1, List.mem_filter.mpr ⟨hz, by simp⟩⟩
  · intro h
    obtain ⟨b,hb⟩ := List.length_pos_iff_exists_mem.mp h
    obtain ⟨mem,test⟩ := List.mem_filter.mp hb
    have eq : z.1 = b := by rw [← recover_tally z.1, of_decide_eq_true test, recover_tally]
    rwa [eq]

noncomputable def minor (z : Tally × Tally) : Tally := bif Iter.small z then z.1 else z.2

@[local fun_prop] theorem poly_minor : Poly minor := Poly.choose Iter.small_easy.poly Easy.fst.poly Easy.snd.poly

noncomputable def allot (z : Table × (Tally × Tally)) : Tally × Tally :=
  bif contains (minor z.2,z.1) then (z.2.2,z.2.1) else z.2

theorem poly_allot : Poly allot := by
  unfold allot
  exact Poly.choose ((by fun_prop : Poly (fun z : Table × (Tally × Tally) => (minor z.2,z.1))).compose
    poly_contains) (by fun_prop) (by fun_prop)

noncomputable def successors (t : Table) : List (Tally × Tally) :=
  polyPush (fun z => (z.2,next z)) (t,addresses t)

@[local fun_prop] theorem poly_successors : Poly successors :=
  (Poly.identity.pair poly_addresses).compose (Poly.push [] [] (by fun_prop))

/-- Produce both permutation tables in their original position order. -/
noncomputable def split (t : Table) : Table × Table :=
  let rows := polyPush allot (kept t,successors t)
  (rows.map Prod.fst, rows.map Prod.snd)

@[fun_prop] theorem poly_split : Poly split := by
  have rows := (poly_kept.pair poly_successors).compose (Poly.push [] ([],[]) poly_allot)
  exact (rows.compose (Poly.maps _ Easy.fst.poly)).pair (rows.compose (Poly.maps _ Easy.snd.poly))

end Controlled.ReserveShort

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveShort
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

/-- A uniform compiler from one physical permutation table to four short matching tables. -/
noncomputable def fourTables (t : Reflections.Table) : List Reflections.Table :=
  let z := Reflections.prepare t
  let a := split z.1
  let b := split z.2
  [a.1, a.2, b.1, b.2]

@[fun_prop] theorem poly_fourTables : Poly fourTables := by
  unfold fourTables
  fun_prop

open Filter

end Controlled.ReserveShort

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveConjugate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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

noncomputable def endpointPair {k : ℕ} (p : Fin k × Fin k) : Pair := (tally p.1.val,tally p.2.val)

noncomputable def encodedMoves {k : ℕ} (l : List (Fin k × Fin k)) := l.map endpointPair

noncomputable def cursorSwap (z : Tally × Pair) :=
  bif decide (z.1.length = z.2.1.length) then z.2.2 else
  bif decide (z.1.length = z.2.2.length) then z.2.1 else z.1

theorem cursorSwap_poly : Poly cursorSwap := by
  have eq₁ := (Easy.fst.pair (Easy.snd.compose Easy.fst) : Easy (fun z : Tally × Pair => (z.1,z.2.1))).compose (Iter.linked (X := Unit) (Y := Unit))
  have eq₂ := (Easy.fst.pair (Easy.snd.compose Easy.snd) : Easy (fun z : Tally × Pair => (z.1,z.2.2))).compose (Iter.linked (X := Unit) (Y := Unit))
  exact Poly.choose eq₁.poly (by fun_prop) (Poly.choose eq₂.poly (by fun_prop) (by fun_prop))

theorem cursorSwap_size (x : Tally) (y : Pair) : size (cursorSwap (x,y)) ≤ size x + size y := by
  unfold cursorSwap
  cases h : decide (x.length = y.1.length) <;> cases g : decide (x.length = y.2.length) <;>
    simp only [Bool.cond_false,Bool.cond_true,size_prod] <;> omega

noncomputable def sweep (z : List Pair × Tally) := z.1.foldl (fun x y => cursorSwap (x,y)) z.2

theorem sweep_size (l : List Pair) (x : Tally) : size (sweep (l,x)) ≤ size x + size l := by
  induction l generalizing x with
  | nil => simp [sweep]
  | cons p ps ih =>
    change size (sweep (ps,cursorSwap (x,p))) ≤ _
    have ht := ih (cursorSwap (x,p))
    have hu := cursorSwap_size x p
    rw [size_cons]; omega

@[fun_prop] theorem sweep_poly : Poly sweep := by
  apply Poly.fold_left cursorSwap_poly 1 1
  intro z l h
  obtain ⟨rest,ht⟩ := h
  have e := sweep_size l z.2
  have cap := size_append_right l rest
  rw [ht] at cap
  have := size_pos rest
  simp only [one_mul,pow_one]
  exact e.trans (by rw [size_prod]; omega)

theorem cursorSwap_value {k : ℕ} (p : Fin k × Fin k) (x : Fin k) :
    cursorSwap (tally x.val,endpointPair p) = tally ((Equiv.swap p.1 p.2) x).val := by
  by_cases h : x = p.1
  · subst x
    simp [cursorSwap,endpointPair]
  · by_cases v : x = p.2
    · subst x
      have ne : p.2.val ≠ p.1.val := fun e => h (Fin.ext e)
      simp [cursorSwap,endpointPair,ne]
    · have u₁ : x.val ≠ p.1.val := fun e => h (Fin.ext e)
      have u₂ : x.val ≠ p.2.val := fun e => v (Fin.ext e)
      simp [cursorSwap,endpointPair,u₁,u₂,Equiv.swap_apply_of_ne_of_ne h v]

theorem sweep_value {k : ℕ} (l : List (Fin k × Fin k)) (x : Fin k) :
    sweep (encodedMoves l,tally x.val) = tally ((positionExchanges l).symm x).val := by
  induction l generalizing x with
  | nil => rfl
  | cons p ps ih =>
    change sweep (encodedMoves ps,cursorSwap (tally x.val,endpointPair p)) = _
    rw [cursorSwap_value, ih]
    rfl

noncomputable def image (z : (List Pair × Table) × Tally) :=
  let mv := z.1.1
  sweep (mv, next (z.1.2, sweep (mv.reverse,z.2)))

@[fun_prop] theorem image_poly : Poly image := by
  unfold image
  fun_prop

noncomputable def conjugate (z : List Pair × Table) : Table :=
  polyPush image (z,Iter.lineup (ruler z.2))

@[fun_prop] theorem conjugate_poly : Poly conjugate := by
  have ticks : Poly (fun z : List Pair × Table => Iter.lineup (ruler z.2)) := (Easy.ruler Easy.snd).poly.compose Iter.poly_line
  exact (Poly.identity.pair ticks).compose (Poly.push ([],[]) [] image_poly)

end Controlled.ReserveProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveMoves
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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

noncomputable abbrev Input := Tally × Tally × Table

noncomputable def starts (z : Input) : Tally :=
  (cutLists (z.2.1, ruler z.2.2)).2

@[local fun_prop] theorem starts_poly : Poly starts :=
  (easy_cut (show Easy (fun z : Input => (z.2.1, ruler z.2.2)) by fun_prop)).sndCompose.poly

noncomputable def onEnd (v : Input × Tally) :=
  Iter.small (v.2, v.1.1) || !(Iter.small (v.2, starts v.1))

@[local fun_prop] theorem onEnd_poly : Poly onEnd := by
  have left : Poly (fun v : Input × Tally => (v.2,v.1.1)) := by fun_prop
  have right : Poly (fun v : Input × Tally => (v.2,starts v.1)) := by fun_prop
  exact ((left.compose Iter.small_easy.poly).pair ((right.compose Iter.small_easy.poly).compose
    Iter.negate.poly)).compose Iter.conn_easy.poly

noncomputable def stays (v : Input × Tally) := decide ((next (v.1.2.2, v.2)).length = v.2.length)

@[local fun_prop] theorem stays_poly : Poly stays := by
  have args : Poly (fun v : Input × Tally => (next (v.1.2.2,v.2),v.2)) := by fun_prop
  exact args.compose Iter.linked.poly

noncomputable def keep (bad : Bool) (v : Input × Tally) :=
  bif bad then onEnd v && !(stays v) else !(onEnd v) && stays v

@[local fun_prop] theorem keep_poly (bad : Bool) : Poly (keep bad) := by
  have both : Easy (fun b : Bool × Bool => b.1 && b.2) := Easy.finite _
  cases bad with
  | false => exact ((onEnd_poly.compose Iter.negate.poly).pair stays_poly).compose both.poly
  | true => exact (onEnd_poly.pair (stays_poly.compose Iter.negate.poly)).compose both.poly

noncomputable def endpoints (bad : Bool) (z : Input) : List Tally :=
  ((polyPush id (z, Iter.lineup (ruler z.2.2))).filter (keep bad)).map Prod.snd

@[local fun_prop] theorem endpoints_poly (bad : Bool) : Poly (endpoints bad) := by
  have len : Easy (fun z : Input => ruler z.2.2) := by fun_prop
  have enumeration := (Poly.identity (X := Input)).pair (len.poly.compose Iter.poly_line)
  have pairs := enumeration.compose (Poly.push ([],[],[]) ([] : Tally) Poly.identity)
  exact (pairs.compose (Poly.filter _ (keep_poly bad))).compose (Poly.maps _ Easy.snd.poly)

theorem zip_easy : Easy (fun z : List Tally × List Tally => z.1.zip z.2) := by
  let fit (z : List Tally × List Tally) :=
    ((cutLists (ruler z.2,z.1)).1, (cutLists (ruler z.1,z.2)).1)
  have hfit : Easy fit := (easy_cut (by fun_prop)).fstCompose.pair (easy_cut (by fun_prop)).fstCompose
  convert hfit.compose (easy_zip [] []) using 1
  all_goals try with_reducible_and_instances rfl
  funext z
  rcases z with ⟨l,r⟩
  have h := fair Prod.fst Prod.snd (l.zip r) ([] : Tally) ([] : Tally)
  have proj (a b : List Tally) : (a.zip b).map Prod.fst = a.take b.length ∧
      (a.zip b).map Prod.snd = b.take a.length := by
    induction a generalizing b with
    | nil => simp
    | cons c a ih => cases b with
      | nil => simp
      | cons d b => simp [List.take_succ_cons, (ih b).1, (ih b).2]
  simpa [fit, cutLists, (proj l r).1, (proj l r).2] using h.symm

/-- The unary pairs passed to the elementary exchanges, in matching order. -/
noncomputable def gather (z : Tally × Tally × Table) : List Pair :=
  (endpoints true z).zip (endpoints false z)

@[fun_prop] theorem gather_poly : Poly gather :=
  ((endpoints_poly true).pair (endpoints_poly false)).compose zip_easy.poly

end Controlled.ReserveProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveCompiler
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

noncomputable abbrev Descriptor := List Pair × Table
noncomputable abbrev Source := Tally × Tally × Table

noncomputable def stage (z : Source) : Descriptor :=
  let moves := gather z
  (moves, ReserveMiddle.crop (z.1, z.2.1, conjugate (moves,z.2.2)))

@[fun_prop] theorem stage_poly : Poly stage := by
  unfold stage
  fun_prop

noncomputable def compiler (z : Source) : List Descriptor :=
  polyPush (fun t : (Tally × Tally) × Table => stage (t.1.1,t.1.2,t.2))
    ((z.1,z.2.1), ReserveShort.fourTables z.2.2)

@[fun_prop] theorem compiler_poly : Poly compiler :=
  (show Poly (fun z : Source => ((z.1,z.2.1),ReserveShort.fourTables z.2.2)) by fun_prop).compose
    (Poly.push ([],[]) [] (show Poly (fun t : (Tally × Tally) × Table =>
      stage (t.1.1,t.1.2,t.2)) by fun_prop))

end Controlled.ReserveProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveSmallTape
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

/-- Emit the position and its image in ascending position order, retaining precisely
the lower endpoint of each transposition when the table is an involution. -/
noncomputable def compile (t : Table) : List Pair :=
  (polyPush (fun z => (z.2, next z)) (t, Iter.lineup (ruler t))).filter Iter.small

@[fun_prop] theorem poly_compile : Poly compile := by
  have inputs : Poly (fun t : Table => (t, Iter.lineup (ruler t))) :=
    Poly.identity.pair ((Easy.ruler Easy.identity).poly.compose Iter.poly_line)
  have rows := inputs.compose
    (Poly.push [] [] (show Poly (fun z : Table × Tally => (z.2, next z)) by fun_prop))
  exact rows.compose (Poly.filter _ Iter.small_easy.poly)

/-- Emit the second reflection's moves followed by the first reflection's moves,
in the order used by `positionExchanges`. -/
noncomputable def compileBoth (t : Table) : List Pair :=
  let z := Reflections.prepare t
  compile z.2 ++ compile z.1

@[fun_prop] theorem poly_compileBoth : Poly compileBoth := by
  unfold compileBoth
  fun_prop

end Controlled.ReserveSmall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveSmall
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

/-- Prepare both width and swap endpoints from the original unary permutation descriptor. -/
noncomputable def fullHeader (t : Reflections.Table) := (ruler t, compileBoth t)

@[fun_prop] theorem poly_fullHeader : Poly fullHeader :=
  (Easy.ruler Easy.identity).poly.pair poly_compileBoth

end Controlled.ReserveSmall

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

/-- Scale the residue modulo each radix by the inverse of its place value. -/
noncomputable def weight (a : Fin d → ℕ) (i : Fin d) : ZMod (a i) := («prefix» a i : ZMod (a i))⁻¹

variable (a : Fin d → ℕ) (h : Pairwise (fun i j => (a i).Coprime (a j)))

include h in
theorem prefix_coprime (i : Fin d) : («prefix» a i).Coprime (a i) :=
  Nat.Coprime.prod_left fun _ hj => h (Finset.mem_Iio.mp hj).ne

end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionChunkView
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address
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

@[simp] theorem underPrefix_pair {p n k : ℕ} (size : p+n=k) (f : Block 2 n → Block 2 n)
    (a : Block 2 p) (b : Block 2 n) :
    underPrefix size f ((prefixView size).cast (a,b)) = (prefixView size).cast (a,f b) := by simp [underPrefix]

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionLayerTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

noncomputable abbrev ChunkQuery := Tally × Tally × Tally × List Tally

/-- Keep an in-range position and subtract the first index of the chunk. -/
noncomputable def localIndex (x : Tally × Tally × Tally) : Option Tally :=
  bif Iter.small (x.2.2,x.2.1) then none else
    bif Iter.small (x.2.2,x.2.1 ++ x.1) then some ((cutLists (x.2.1,x.2.2)).2) else none

theorem localIndex_poly : Poly localIndex := by
  let X := Tally × Tally × Tally
  have lo : Poly (fun x : X => Iter.small (x.2.2,x.2.1)) :=
    (show Easy (fun x : X => (x.2.2,x.2.1)) by fun_prop).poly.compose Iter.small_easy.poly
  have hi : Poly (fun x : X => Iter.small (x.2.2,x.2.1 ++ x.1)) :=
    (show Easy (fun x : X => (x.2.2,x.2.1 ++ x.1)) by fun_prop).poly.compose Iter.small_easy.poly
  have off : Easy (fun x : X => (cutLists (x.2.1,x.2.2)).2) :=
    (easy_cut (g := fun x : X => (x.2.1,x.2.2)) (by fun_prop)).sndCompose
  exact Poly.choose lo (Code.Poly.const _) (Poly.choose hi (off.compose Easy.some).poly (Code.Poly.const _))

noncomputable def partner (x : ChunkQuery × Tally) : Option Tally :=
  localIndex (x.1.1,x.1.2.1,Iter.pick ([] : Tally) (x.1.2.2.2,x.1.2.2.1 ++ x.2))

theorem partner_poly : Poly partner := by
  have y : Easy (fun x : ChunkQuery × Tally =>
      Iter.pick ([] : Tally) (x.1.2.2.2,x.1.2.2.1 ++ x.2)) :=
    (show Easy (fun x : ChunkQuery × Tally => (x.1.2.2.2,x.1.2.2.1 ++ x.2)) by fun_prop).compose (Iter.facile _)
  exact ((show Easy (fun x : ChunkQuery × Tally => (x.1.1,(x.1.2.1,
    Iter.pick ([] : Tally) (x.1.2.2.2,x.1.2.2.1 ++ x.2)))) from
    Easy.pair (by fun_prop) (Easy.pair (by fun_prop) y)).poly).compose localIndex_poly

/-- The read ports of a directed XOR between two complete chunks. -/
noncomputable def crossDescriptor (q : ChunkQuery) : List (Option Tally) :=
  polyPush partner (q, Iter.lineup q.1)

@[fun_prop] theorem crossDescriptor_poly : Poly crossDescriptor := by
  exact (Poly.pair Poly.identity ((Easy.fst (Y := Tally × Tally × List Tally)).poly.compose Iter.poly_line)).compose
    (Poly.push ([],[],[],[]) [] partner_poly)

noncomputable abbrev BorrowQuery := Tally × Tally × List Tally
noncomputable abbrev BorrowPorts := Option Tally × Option Tally × Option Tally

noncomputable def localDefault (x : (Tally × Tally × Tally) × Tally) : Tally :=
  bif Iter.small (x.1.2.2,x.1.2.1) then x.2 else
    bif Iter.small (x.1.2.2,x.1.2.1 ++ x.1.1) then (cutLists (x.1.2.1,x.1.2.2)).2 else x.2

theorem localDefault_poly : Poly localDefault := by
  let X := (Tally × Tally × Tally) × Tally
  have lo : Poly (fun x : X => Iter.small (x.1.2.2,x.1.2.1)) :=
    (show Easy (fun x : X => (x.1.2.2,x.1.2.1)) by fun_prop).poly.compose Iter.small_easy.poly
  have hi : Poly (fun x : X => Iter.small (x.1.2.2,x.1.2.1 ++ x.1.1)) :=
    (show Easy (fun x : X => (x.1.2.2,x.1.2.1 ++ x.1.1)) by fun_prop).poly.compose Iter.small_easy.poly
  exact Poly.choose lo Easy.snd.poly (Poly.choose hi
    (easy_cut (g := fun x : X => (x.1.2.1,x.1.2.2)) (by fun_prop)).sndCompose.poly Easy.snd.poly)

noncomputable def ports (x : Tally × Tally) : BorrowPorts :=
  (bif Iter.small x then some x.1 else none,
    bif Iter.small x then some x.2 else none,
    bif Iter.small x.swap then some x.2 else none)

theorem ports_poly : Poly ports := by
  have s : Poly (fun x : Tally × Tally => Iter.small x.swap) := Easy.exchange.poly.compose Iter.small_easy.poly
  have fst : Poly (fun x : Tally × Tally => some x.1) := (Easy.fst.compose Easy.some).poly
  have snd : Poly (fun x : Tally × Tally => some x.2) := (Easy.snd.compose Easy.some).poly
  exact (Poly.choose Iter.small_easy.poly fst (Code.Poly.const _)).pair
    ((Poly.choose Iter.small_easy.poly snd (Code.Poly.const _)).pair (Poly.choose s snd (Code.Poly.const _)))

noncomputable def borrowPartner (x : BorrowQuery × Tally) : BorrowPorts :=
  ports (x.2,localDefault ((x.1.1,x.1.2.1,Iter.pick ([] : Tally) (x.1.2.2,x.1.2.1 ++ x.2)),x.2))

theorem borrowPartner_poly : Poly borrowPartner := by
  let X := BorrowQuery × Tally
  have y : Easy (fun x : X => Iter.pick ([] : Tally) (x.1.2.2,x.1.2.1 ++ x.2)) :=
    (show Easy (fun x : X => (x.1.2.2,x.1.2.1 ++ x.2)) by fun_prop).compose (Iter.facile _)
  have z := (((show Easy (fun x : X => x.1.1) by fun_prop).pair
    ((show Easy (fun x : X => x.1.2.1) by fun_prop).pair y)).pair Easy.snd).poly.compose localDefault_poly
  exact (Easy.snd.poly.pair z).compose ports_poly

/-- Three directional read ports per local index for a matching within one chunk.
The ports respectively select the initial borrowing swap and the two directions
of the middle exchange. The final swap uses the first port again. -/
noncomputable def borrowedDescriptor (x : BorrowQuery) : List BorrowPorts :=
  polyPush borrowPartner (x, Iter.lineup x.1)

@[fun_prop] theorem borrowedDescriptor_poly : Poly borrowedDescriptor :=
  (Poly.pair Poly.identity ((Easy.fst (Y := Tally × List Tally)).poly.compose Iter.poly_line)).compose
    (Poly.push ([],[],[]) [] borrowPartner_poly)

noncomputable def unaryPort {m : ℕ} (i : Option (Fin m)) : Option Tally := i.map fun j => tally j.val

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionPreparation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

/-- Width of a contiguous equal-sized chunk, taken by P192's unary divider. -/
noncomputable def third (t : Tally) : Tally := (IntegerMultiplication.Staff.quot (t,tally 3)).1

@[fun_prop] theorem poly_third : Poly third :=
  ((Easy.identity.poly.pair (IntegerMultiplication.Code.Poly.const (tally 3))).compose IntegerMultiplication.Staff.stable_q).fstCompose

noncomputable abbrev ReadTable := List (Option Tally)
noncomputable abbrev Both := ReadTable × ReadTable
noncomputable abbrev Borrow := List BorrowPorts
noncomputable abbrev RoundTables := (Both × Both × Both) × (Borrow × Borrow × Borrow)

noncomputable def both (q : ChunkQuery) : Both :=
  (crossDescriptor q,crossDescriptor (q.1,q.2.2.1,q.2.1,q.2.2.2))

@[fun_prop] theorem poly_both : Poly both := by unfold both; fun_prop

noncomputable def twice (m : Tally) : Tally := m ++ m

@[fun_prop] theorem poly_twice : Poly twice := (show Easy twice by unfold twice; fun_prop).poly

noncomputable def roundTables (z : Tally × Table) : RoundTables :=
  let m := z.1
  let t := z.2
  ((both (m,[],m,t),both (m,[],twice m,t),both (m,m,twice m,t)),
    borrowedDescriptor (m,[],t),borrowedDescriptor (m,m,t),borrowedDescriptor (m,twice m,t))

@[fun_prop] theorem poly_roundTables : Poly roundTables := by unfold roundTables; fun_prop

end Controlled.PositionPreparation

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionTailTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

noncomputable abbrev Query := Tally × Table

noncomputable def bulkImage (x : Query × Tally) : Tally :=
  let y := next (x.1.2,x.2)
  bif Iter.small (y,x.1.1) then y else x.2

theorem poly_bulkImage : Poly bulkImage := by
  let Y := Query × Tally
  have q : Easy (fun x : Y => next (x.1.2,x.2)) := by fun_prop
  exact Poly.choose ((q.pair (by fun_prop)).compose Iter.small_easy).poly q.poly Easy.snd.poly

noncomputable def tailRow (z : Tally × Tally × Tally) : List Pair :=
  bif Iter.small (z.2.2,z.1) then [(z.2.1,z.2.2)] else
    bif Iter.small (z.2.1,z.2.2) then [(z.2.1,z.2.2)] else []

theorem poly_tailRow : Poly tailRow := by
  let Z := Tally × Tally × Tally
  have a : Poly (fun z : Z => Iter.small (z.2.2,z.1)) := (show Easy _ by fun_prop).poly
  have b : Poly (fun z : Z => Iter.small (z.2.1,z.2.2)) := (show Easy _ by fun_prop).poly
  have entry : Poly (fun z : Z => [z.2]) :=
    (Easy.snd.poly.pair (Code.Poly.const [])).compose Code.Poly.cons
  exact Poly.choose a entry (Poly.choose b entry (Code.Poly.const []))

noncomputable def tailImage (x : Query × Tally) : List Pair :=
  let j := x.1.1 ++ x.2
  tailRow (x.1.1,j,next (x.1.2,j))

theorem poly_tailImage : Poly tailImage := by
  have h : Easy (fun x : Query × Tally => (x.1.1,x.1.1 ++ x.2,next (x.1.2,x.1.1 ++ x.2))) := by
    fun_prop
  exact h.poly.compose poly_tailRow

/-- The first table addresses the bulk alone. Each pair in the second table is
an exchange on the original index space. -/
noncomputable def prepare (q : Query) : Table × List Pair :=
  (polyPush bulkImage (q,Iter.lineup q.1),
    (polyPush tailImage (q,Iter.lineup (cutLists (q.1,ruler q.2)).2)).flatten)

@[fun_prop] theorem poly_prepare : Poly prepare := by
  have a := (Easy.identity.poly.pair (Easy.fst.poly.compose Iter.poly_line)).compose
    (Poly.push ([],[]) [] poly_bulkImage)
  have clock : Easy (fun x : Query => (cutLists (x.1,ruler x.2)).2) :=
    (easy_cut (g := fun x : Query => (x.1,ruler x.2)) (by fun_prop)).sndCompose
  have b := ((Easy.identity.poly.pair (clock.poly.compose Iter.poly_line)).compose
    (Poly.push ([],[]) [] poly_tailImage)).compose Easy.flatten.poly
  exact a.pair b

end Controlled.TailTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionCompilation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

noncomputable abbrev RoundCode := RoundTables × List Reflections.Pair

noncomputable def completeRound (z : Tally × Table) : RoundCode :=
  let cut := TailTable.prepare (twice z.1 ++ z.1,z.2)
  (roundTables (z.1,cut.1),cut.2)

@[fun_prop] theorem poly_completeRound : Poly completeRound := by
  have join : Poly (fun q : Tally × Tally => q.1 ++ q.2) := Easy.append.poly
  have triple := ((show Poly (fun z : Tally × Table => twice z.1) by fun_prop).pair Easy.fst.poly).compose join
  have cut : Poly (fun z : Tally × Table => TailTable.prepare (twice z.1 ++ z.1,z.2)) :=
    (triple.pair Easy.snd.poly).compose TailTable.poly_prepare
  exact ((Easy.fst.poly.pair cut.fstCompose).compose poly_roundTables).pair cut.sndCompose

noncomputable def compilePositions (t : Table) : RoundCode × RoundCode :=
  let m := third (ruler t)
  let f := Reflections.prepare t
  (completeRound (m,f.1),completeRound (m,f.2))

@[fun_prop] theorem poly_compilePositions : Poly compilePositions := by
  have m := (show Easy (ruler (X := Tally)) by fun_prop).poly.compose poly_third
  exact ((m.pair poly_prepare.fstCompose).compose poly_completeRound).pair
    ((m.pair poly_prepare.sndCompose).compose poly_completeRound)

end Controlled.PositionPreparation

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionReadRows
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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

/-- Decode a port whose source and destination lie in equal-width chunks. Missing
entries and out-of-range indices disable the XOR at that destination. -/
noncomputable def decodePort {m : ℕ} (t : List (Option Tally)) (i : Fin m) : Option (Fin m) :=
  (Iter.pick none (t,tally i.val)).bind fun j =>
    if h : j.length < m then some ⟨j.length,h⟩ else none

@[simp] theorem decodePort_encoded {m : ℕ} (q : Fin m → Option (Fin m)) :
    decodePort (List.ofFn fun i => unaryPort (q i)) = q := by
  funext i
  unfold decodePort
  rw [Iter.entry]
  cases h : q i with
  | none => rfl
  | some j => simp [unaryPort,j.isLt]

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramGates
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

noncomputable abbrev Gate := Fin 3 × Fin 3 × ReadTable

noncomputable def triple (s d : Fin 3) (t : Both) : List Gate :=
  [(s,d,t.1),(d,s,t.2),(s,d,t.1)]

noncomputable def borrow (c d : Fin 3) (rows : Borrow) : List Gate :=
  let idRead := rows.map Prod.fst
  let upRead := rows.map (Prod.fst ∘ Prod.snd)
  let downRead := rows.map (Prod.snd ∘ Prod.snd)
  let aux := triple c d (idRead,idRead)
  aux ++ triple c d (upRead,downRead) ++ aux

/-- Flatten the ordered six matching stages to their directed XORs. -/
noncomputable def gates (t : RoundTables) : List Gate :=
  borrow 0 (NativeRound.auxiliary 0) t.2.1 ++ triple 0 1 t.1.1 ++
  triple 0 2 t.1.2.1 ++ borrow 1 (NativeRound.auxiliary 1) t.2.2.1 ++
  triple 1 2 t.1.2.2 ++ borrow 2 (NativeRound.auxiliary 2) t.2.2.2

@[fun_prop] theorem triple_poly (s d : Fin 3) : Poly (triple s d) := by
  unfold triple
  fun_prop

@[fun_prop] theorem borrow_poly (s d : Fin 3) : Poly (borrow s d) := by
  unfold borrow
  fun_prop

@[fun_prop] theorem gates_poly : Poly gates := by
  unfold gates
  fun_prop

@[simp] theorem gates_length (t : RoundTables) : (gates t).length = 36 := rfl

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramPasses
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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

noncomputable abbrev Op := (Fin 3 × Fin 3) ⊕ ((Tally × List Tally) ⊕ ((Tally × Tally) ⊕ (Tally × Tally)))
noncomputable abbrev swapChunks (v : Fin 3 × Fin 3) : Op := .inl v
noncomputable abbrev packed (v : Tally × List Tally) : Op := .inr (.inl v)
noncomputable abbrev highCnot (v : Tally × Tally) : Op := .inr (.inr (.inl v))
noncomputable abbrev tailSwap (v : Tally × Tally) : Op := .inr (.inr (.inr v))

@[fun_prop] theorem poly_left {A B : Type} [Codec A] [Codec B] : Code.Poly (@Sum.inl A B) :=
  (Easy.pair (Easy.const false) Easy.identity : Easy (fun a : A => (false,a))).poly

@[fun_prop] theorem poly_right {A B : Type} [Codec A] [Codec B] : Code.Poly (@Sum.inr A B) :=
  (Easy.pair (Easy.const true) Easy.identity : Easy (fun a : B => (true,a))).poly

noncomputable def optBits : Option Tally → List Bool
  | none => []
  | some v => true :: v.map (fun _ => false)

theorem optBits_easy : Easy optBits := by
  have enc (t : Tally) : send (t.map (fun _ => false)) = send t := by
    induction t with
    | nil => rfl
    | cons u t ih => simp only [List.map_cons,send_cons,ih]; rfl
  have eq : (fun t : Option Tally => send (optBits t)) = send := by
    funext t
    cases t with
    | none => rfl
    | some v => simp only [optBits,send_cons,enc,send_some]; rfl
  change Task size send (fun t : Option Tally => send (optBits t))
  rw [eq]
  exact Task.self

noncomputable def normEntry (q : (Tally × List (Option Tally)) × Tally) : Tally :=
  let x := optBits (Iter.pick none (q.1.2,q.2))
  if x = [] ∨ q.1.1.length ≤ x.tail.length then q.1.1 else ruler x.tail

theorem normEntry_poly : Code.Poly normEntry := by
  let get (q : (Tally × List (Option Tally)) × Tally) := optBits (Iter.pick none (q.1.2,q.2))
  have getEasy : Easy get := (show Easy (fun q : (Tally × List (Option Tally)) × Tally => (q.1.2,q.2)) by fun_prop).compose
    ((Iter.facile none).compose optBits_easy)
  have tailEasy : Easy (@List.tail Bool) := by
    convert (Easy.listCase ([] : List Bool) (Easy.snd (X := Bool) (Y := List Bool))) using 1
    all_goals try with_reducible_and_instances rfl
    funext t; cases t <;> rfl
  have tl : Easy (fun q => (get q).tail) := getEasy.compose tailEasy
  have nonempty : Easy (fun q => !(get q).isEmpty) := by
    have form : Easy (@List.isEmpty Bool) := by
      convert (Easy.listCase true (Easy.const (X := Bool × List Bool) false)) using 1
      all_goals try with_reducible_and_instances rfl
      funext t; cases t <;> rfl
    exact getEasy.compose (form.compose (Easy.finite (!·)))
  have valid := (tl.pair (show Easy (fun q : (Tally × List (Option Tally)) × Tally => q.1.1) by fun_prop)).compose Iter.small_easy
  have select := Code.Poly.choose nonempty.poly (Code.Poly.choose valid.poly tl.ruler.poly
    (show Easy (fun q : (Tally × List (Option Tally)) × Tally => q.1.1) by fun_prop).poly)
    (show Easy (fun q : (Tally × List (Option Tally)) × Tally => q.1.1) by fun_prop).poly
  convert select using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  change (if get q = [] ∨ q.1.1.length ≤ (get q).tail.length then q.1.1 else ruler (get q).tail) =
    (bif !(get q).isEmpty then (bif Iter.small ((get q).tail,q.1.1) then ruler (get q).tail else q.1.1) else q.1.1)
  cases h : get q with
  | nil => simp
  | cons a t =>
    by_cases ht : t.length < q.1.1.length <;> simp [ht,Iter.small,Nat.not_le_of_lt,Nat.le_of_not_gt]

noncomputable def normalize (q : Tally × List (Option Tally)) : List Tally :=
  polyPush normEntry (q,Iter.lineup q.1)

@[fun_prop] theorem normalize_poly : Code.Poly normalize :=
  (Code.Poly.identity.pair (Easy.fst.poly.compose Iter.poly_line)).compose
    (Code.Poly.push ([],[]) [] normEntry_poly)

noncomputable abbrev PassData := Tally × Tally × List Tally
noncomputable abbrev PassInput := PassData × Tally

noncomputable def upperIndex (z : PassInput) : Tally :=
  ((cutLists (z.1.2.1,z.2)).2 ++ [()] |> fun u => (cutLists (u,z.1.1)).2)

theorem upperIndex_easy : Easy upperIndex := by
  have h := (easy_cut (show Easy (fun z : PassInput => (z.1.2.1,z.2)) by fun_prop)).sndCompose
  exact (easy_cut ((((h.pair (Easy.const [()])).compose Easy.append).pair
    (show Easy (fun z : PassInput => z.1.1) by fun_prop)))).sndCompose

noncomputable def pass (z : PassInput) : List Op :=
  let n := z.1.1
  let g := z.1.2.1
  let p := z.2
  if p.length < g.length then [packed (p,z.1.2.2)]
  else
    let j := upperIndex z
    let b := Iter.pick n (z.1.2.2,j)
    if p.length-g.length < n.length ∧ n.length < j.length+2*g.length ∧ b.length<n.length then
      [highCnot (b,j)] else []

theorem pickDefault_poly : Code.Poly (fun z : (List Tally × Tally) × Tally =>
    Iter.pick z.2 z.1) := by
  let dropped := fun z : (List Tally × Tally) × Tally => (cutLists (z.1.2,z.1.1)).2
  have dr : Easy dropped := (easy_cut (show Easy (fun z : (List Tally × Tally) × Tally => (z.1.2,z.1.1)) by fun_prop)).sndCompose
  have h := (dr.pair ((Easy.snd.pair (Easy.const [])).compose Easy.cons)).compose Easy.append
  convert (h.compose (Iter.leader ([] : Tally))).poly using 1
  all_goals try with_reducible_and_instances rfl
  funext z
  change (z.1.1.drop z.1.2.length).headD z.2 = (_ ++ [z.2]).headD []
  change _ = (z.1.1.drop z.1.2.length ++ [z.2]).headD []
  cases z.1.1.drop z.1.2.length <;> rfl

@[fun_prop] theorem pass_poly : Code.Poly pass := by
  let reg : Strip.Regime PassInput := ⟨size,send,Dom.base _⟩
  have num (f : PassInput → Tally) (h : Code.Poly f) : Staff.Realizes reg (fun z => (f z).length) := by
    change Code.Poly (fun z => tally (f z).length)
    simpa only [recover_tally] using h
  have n := num (fun z => z.1.1) (by fun_prop)
  have g := num (fun z => z.1.2.1) (by fun_prop)
  have p := num (fun z => z.2) (by fun_prop)
  have j := num upperIndex upperIndex_easy.poly
  let b := fun z : PassInput => Iter.pick z.1.1 (z.1.2.2,upperIndex z)
  have hb : Code.Poly b := (((show Code.Poly (fun z : PassInput => z.1.2.2) by fun_prop).pair upperIndex_easy.poly).pair
    (show Code.Poly (fun z : PassInput => z.1.1) by fun_prop)).compose pickDefault_poly
  have less (f h : PassInput → ℕ) (hf : Staff.Realizes reg f) (hh : Staff.Realizes reg h) :
      Code.Poly (fun z => decide (f z < h z)) := by
    change reg.Has (fun z => decide (f z < h z))
    simpa only [Iter.small,Function.comp_def,tally_length] using (Strip.Regime.Has.pair hf hh).ez Iter.small_easy
  have one {f : PassInput → Op} (h : Code.Poly f) : Code.Poly (fun z => [f z]) :=
    (h.pair (Code.Poly.const [])).compose Code.Poly.cons
  have yes : Code.Poly (fun z : PassInput => [packed (z.2,z.1.2.2)]) := one (by unfold packed; fun_prop)
  have high : Code.Poly (fun z : PassInput => [highCnot (b z,upperIndex z)]) :=
    one (((hb.pair upperIndex_easy.poly).compose poly_left).compose poly_right |>.compose poly_right)
  have a := less _ _ (p.minused g) n
  have c := less _ _ n (j.plus (g.plus g))
  have e := less _ _ (num b hb) n
  have answer := Code.Poly.choose (less _ _ p g) yes (Code.Poly.choose a
    (Code.Poly.choose c (Code.Poly.choose e high (Code.Poly.const [])) (Code.Poly.const [])) (Code.Poly.const []))
  convert answer using 1
  all_goals try with_reducible_and_instances rfl
  funext z
  change (if z.2.length < z.1.2.1.length then _ else
    if z.2.length-z.1.2.1.length < z.1.1.length ∧
      z.1.1.length < (upperIndex z).length+2*z.1.2.1.length ∧ (b z).length<z.1.1.length then _ else _) = _
  by_cases h₁ : z.2.length < z.1.2.1.length <;>
    by_cases h₂ : z.2.length-z.1.2.1.length < z.1.1.length <;>
    by_cases h₃ : z.1.1.length < (upperIndex z).length+(z.1.2.1.length+z.1.2.1.length) <;>
    by_cases h₄ : (b z).length < z.1.1.length <;> simp [h₁,h₂,h₃,h₄,two_mul]
  rfl

noncomputable def passes (q : PassData) : List Op :=
  (polyPush pass (q,Iter.lineup (q.2.1 ++ q.2.1 ++ q.2.1))).flatten

@[fun_prop] theorem passes_poly : Code.Poly passes := by
  have t : Easy (fun q : PassData => q.2.1 ++ q.2.1 ++ q.2.1) := by fun_prop
  exact ((Code.Poly.identity.pair (t.poly.compose Iter.poly_line)).compose
    (Code.Poly.push ([],[],[]) [] pass_poly)).compose Easy.flatten.poly

end Controlled.PositionProgram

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

open IntegerMultiplication IntegerMultiplication.Code PositionPreparation

variable {k n : ℕ}

noncomputable def readRow (tab : List Tally) (j : Fin n) : Option (Fin n) :=
  port n (Iter.pick (tally n) (tab,tally j.val)).length

/-- Execute the packed or singleton XOR named by a pass descriptor. -/
noncomputable def passAction (g : ℕ) (w : Fin k → Bool) : Op → Fin k → Bool
  | .inr (.inl (r,tab)) => gathered (fun j => if residuePass g j = r.length then readRow tab j else none) w
  | .inr (.inr (.inl (s,d))) => gathered (fun j => if j.val = d.length then port (k/3) s.length else none) w
  | _ => w

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramGather
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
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

theorem gather_poly : Poly (fun q : Fin 3 × Fin 3 => gather q.1 q.2) := (Easy.finite _).poly

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramLift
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

/-- Exchange two unary-indexed positions when both are in range. -/
noncomputable def swapPair {k : ℕ} (q : Reflections.Pair) (w : Fin k → Bool) (x : Fin k) : Bool :=
  if h : q.1.length < k ∧ q.2.length < k then
    w (Equiv.swap ⟨q.1.length,h.1⟩ ⟨q.2.length,h.2⟩ x)
  else w x

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramStream
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

noncomputable abbrev ExpandInput := (Tally × Tally) × Gate

/-- One directed gate is gathered, run in the middle chunk, and ungathered. -/
noncomputable def expand (z : ExpandInput) : List Op :=
  let t := gather z.2.1 z.2.2.1
  t.map swapChunks ++ passes (z.1.1,z.1.2,normalize (z.1.1,z.2.2.2)) ++ t.reverse.map swapChunks

@[fun_prop] theorem expand_poly : Code.Poly expand := by
  let y (z : ExpandInput) := gather z.2.1 z.2.2.1
  have hy : Code.Poly y :=
    (show Code.Poly (fun z : ExpandInput => (z.2.1,z.2.2.1)) by fun_prop).compose gather_poly
  have mark : Code.Poly (List.map swapChunks) := Code.Poly.maps _ poly_left
  have run : Code.Poly (fun z : ExpandInput => passes (z.1.1,z.1.2,normalize (z.1.1,z.2.2.2))) := by fun_prop
  exact ((hy.compose mark).app run).app (hy.rev.compose mark)

noncomputable def roundStream (q : (Tally × Tally) × RoundCode) : List Op :=
  q.2.2.reverse.map tailSwap ++ (polyPush expand (q.1,gates q.2.1)).flatten

@[fun_prop] theorem roundStream_poly : Code.Poly roundStream := by
  let X := (Tally × Tally) × RoundCode
  have t : Code.Poly (List.map tailSwap) := Code.Poly.maps _ ((poly_right.compose poly_right).compose poly_right)
  have lhs := (show Code.Poly (fun z : X => z.2.2) by fun_prop).rev.compose t
  have r := ((Easy.fst.poly.pair (show Code.Poly (fun z : X => gates z.2.1) by fun_prop)).compose
    (Code.Poly.push ([],[]) (0,0,[]) expand_poly)).compose Easy.flatten.poly
  exact lhs.app r

/-- Input is the guard width and the explicit unary image table. The second
reflection is executed first to realize pullback along the specified permutation. -/
noncomputable def assemble (z : Tally × Table) : List Op :=
  let n := third (ruler z.2)
  let code := compilePositions z.2
  roundStream ((n,z.1),code.2) ++ roundStream ((n,z.1),code.1)

@[fun_prop] theorem assemble_poly : Code.Poly assemble := by
  have n := (show Easy (fun z : Tally × Table => ruler z.2) by fun_prop).poly.compose poly_third
  have hdr := n.pair Easy.fst.poly
  have c := (Easy.snd (X := Tally) (Y := Table)).poly.compose poly_compilePositions
  exact ((hdr.pair c.sndCompose).compose roundStream_poly).app ((hdr.pair c.fstCompose).compose roundStream_poly)

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgram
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

/-- Forward action of one serialized physical descriptor on a binary array address. -/
noncomputable def act {k : ℕ} (g : ℕ) (w : Fin k → Bool) : Op → Fin k → Bool
  | .inl q => swapWord q w
  | .inr (.inr (.inr q)) => swapPair q w
  | q => passAction g w q

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionNativeOp
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair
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

noncomputable def nativeWord (k : ℕ) : Block 2 k ≃ (Fin k → Bool) := by
  letI : Fintype (Block 2 k) := Fintype.ofEquiv (Fin (2^k)) (flatAddress 2 k).symm
  apply Equiv.ofBijective prefixBit
  apply (Fintype.bijective_iff_injective_and_card _).2
  exact ⟨prefixBit_injective k,by rw [Fintype.card_congr (flatAddress 2 k)]; simp⟩

@[simp] theorem nativeWord_apply (k : ℕ) (a : Block 2 k) : nativeWord k a = prefixBit a := rfl

noncomputable def nativeOp (k G : ℕ) (q : Op) (a : Block 2 k) : Block 2 k :=
  (nativeWord k).symm (act G (prefixBit a) q)

@[simp] theorem nativeOp_bits (k G : ℕ) (q : Op) (a : Block 2 k) :
    prefixBit (nativeOp k G q a) = act G (prefixBit a) q :=
  (nativeWord k).apply_symm_apply _

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramNative
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair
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

/-- Reindex the bits of a native block by a permutation of positions. -/
noncomputable def permuteNative {k : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (Block 2 k) :=
  let e : Equiv.Perm (Fin k → Bool) := {
    toFun w := w ∘ p
    invFun w := w ∘ p.symm
    left_inv w := funext fun j => by simp
    right_inv w := funext fun j => by simp }
  ((nativeWord k).trans e).trans (nativeWord k).symm

@[simp] theorem permuteNative_bits {k : ℕ} (p : Equiv.Perm (Fin k)) (b : Block 2 k) :
    prefixBit (permuteNative p b) = prefixBit b ∘ p :=
  (nativeWord k).apply_symm_apply _

@[simp] theorem permuteNative_symm_bits {k : ℕ} (p : Equiv.Perm (Fin k)) (b : Block 2 k) :
    prefixBit ((permuteNative p).symm b) = prefixBit b ∘ p.symm :=
  (nativeWord k).apply_symm_apply _

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTRouting
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Balanced CRT merges on a padded box

A child permutation leaves its complementary coordinates fixed. Its inverse on the left
child recovers the controlling digits using just the left address. One parent merge then
performs independent translations on the right axes and fixes their padding.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRT

variable {d : ℕ} {a : Fin d → ℕ} {E : Fin d → Type}


noncomputable def partialRank (a : Fin d → ℕ) (s : Finset (Fin d)) (t : ∀ j, ZMod (a j)) : ℕ :=
  ∑ j ∈ s, CRT.prefix a j * (t j).val

end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableArithmetic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Unary arithmetic for the small moduli of the CRT routing tables.
Each `Poly` theorem gives a stack program with a polynomial time bound in the
encoded input size. In particular the inverse search only enumerates residues
of its supplied axis modulus. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication IntegerMultiplication.Code

/-- Unary remainder; for modulus zero this returns the dividend. -/
noncomputable def rem (i : Tally × Tally) : Tally := (Staff.quot i).2

@[fun_prop] theorem rem_poly : Poly rem := Staff.stable_q.sndCompose

@[simp] theorem rem_length (x a : Tally) : (rem (x,a)).length = x.length % a.length := by
  conv_lhs => rw [← recover_tally x, ← recover_tally a]
  simp [rem, Staff.quot_r]

noncomputable def mul (p : Tally × Tally) : Tally :=
  (p.1.map (fun _ => p.2)).flatten

theorem mul_poly : Poly mul :=
  (Packed.chamber (X := Tally)).compose Easy.flatten.poly

theorem mul_length (x y : Tally) : (mul (x,y)).length = x.length * y.length := by
  simp [mul, List.map_const', List.length_flatten]

noncomputable def mulMod (i : Tally × Tally × Tally) : Tally :=
  rem (mul (i.1, i.2.1), i.2.2)

@[fun_prop] theorem mulMod_poly : Poly mulMod := by
  have h := (show Poly (fun i : Tally × Tally × Tally => (i.1,i.2.1)) by fun_prop).compose mul_poly
  exact (h.pair (by fun_prop)).compose rem_poly

@[simp] theorem mulMod_length (x y a : Tally) :
    (mulMod (x,y,a)).length = x.length * y.length % a.length := by
  simp [mulMod, mul_length]

noncomputable def addMod (i : Tally × Tally × Tally) : Tally := rem (i.1 ++ i.2.1, i.2.2)

@[fun_prop] theorem addMod_poly : Poly addMod := by
  exact (show Poly (fun i : Tally × Tally × Tally => (i.1 ++ i.2.1,i.2.2)) by fun_prop).compose rem_poly

@[simp] theorem addMod_length (x y a : Tally) :
    (addMod (x,y,a)).length = (x.length + y.length) % a.length := by
  simp [addMod]

/-- A modular elimination step reduces the accumulator before adding the
modulus and subtracting the already-reduced product. -/
noncomputable def subtractMul (i : Tally × Tally × Tally × Tally) : Tally :=
  let a := i.2.2.2
  rem ((cutLists (mulMod i.2, rem (i.1,a) ++ a)).2, a)

@[fun_prop] theorem subtractMul_poly : Poly subtractMul := by
  let A := Tally × Tally × Tally × Tally
  have ha : Poly (fun i : A => i.2.2.2) := by fun_prop
  have hv := (Easy.fst.poly.pair ha).compose rem_poly
  have hp := (Easy.snd (X := Tally) (Y := Tally × Tally × Tally)).poly.compose mulMod_poly
  have cut := (hp.pair (Poly.app hv ha)).compose (easy_cut (X := Unit) Easy.identity).sndCompose.poly
  exact (cut.pair ha).compose rem_poly

@[simp] theorem subtractMul_length (v c t a : Tally) :
    (subtractMul (v,c,t,a)).length =
      (v.length % a.length + a.length - (c.length * t.length % a.length)) % a.length := by
  simp [subtractMul, cutLists]

noncomputable def inverseTest (p : (Tally × Tally) × Tally) : Bool :=
  decide ((mulMod (p.1.1,p.2,p.1.2)).length = (rem (tally 1,p.1.2)).length)

theorem inverseTest_poly : Poly inverseTest := by
  let A := (Tally × Tally) × Tally
  have h := (show Poly (fun p : A => (p.1.1,p.2,p.1.2)) by fun_prop).compose mulMod_poly
  have t := (show Poly (fun p : A => (tally 1,p.1.2)) by fun_prop).compose rem_poly
  exact (h.pair t).compose (Iter.linked (X:=Unit) (Y:=Unit)).poly

noncomputable def accept (p : (Tally × Tally) × Tally) : List Tally :=
  bif inverseTest p then [p.2] else []

theorem accept_poly : Poly accept := by
  unfold accept
  apply Code.Poly.choose inverseTest_poly
  · fun_prop
  · exact (Easy.const ([] : List Tally)).poly

noncomputable def candidates (p : Tally × Tally) : List Tally :=
  (polyPush accept (p, Iter.lineup p.2)).flatten

theorem candidates_poly : Poly candidates := by
  have h := (Poly.identity.pair (Easy.snd.poly.compose Iter.poly_line)).compose
    (Poly.push ([],[]) [] accept_poly)
  exact h.compose Easy.flatten.poly

/-- First multiplicative inverse in increasing residue order, or zero if none
exists. Modulus one gives zero, the sole valid residue. -/
noncomputable def inverse (p : Tally × Tally) : Tally := (candidates p).headD []

@[fun_prop] theorem inverse_poly : Poly inverse :=
  candidates_poly.compose (Iter.leader []).poly

@[simp] theorem inverse_zero (x : Tally) : inverse (x,[]) = [] := by
  simp [inverse,candidates,Iter.lineup,polyPush]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableInputRows
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing CRT substitution rows

The two consecutive axis lists are in ascending axis order. Each descriptor
holds a width and a modulus. A control contributes its decoded coordinate to
the substitution system, and each target starts with the unary value zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication.Code

theorem zipFair_eq_zip {A B : Type} (a : A) (b : B) (xs : List A) (ys : List B)
    (h : xs.length = ys.length) :
    zipFair a b (xs, ys) = xs.zip ys := by
  have z (u : List A) (v : List B) (hv : u.length = v.length)
      (x : List A) (y : List B) :
      ((u ++ x).zip (v ++ y)).take u.length = u.zip v := by
    induction u generalizing v with
    | nil => simp
    | cons k ks ih =>
      cases v with
      | nil => simp at hv
      | cons l ls => simp [ih ls (by simpa using hv)]
  simpa [zipFair, zipSafe, cutLists] using
    z xs ys h (List.replicate ys.length a) (List.replicate xs.length b)

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableInput
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parsing the control setting for a triangular CRT table

Each axis descriptor contains a bit width and an actual modulus, both in
unary. A control setting concatenates MSF fields in decreasing axis order.
The polynomial-time parser splits these fields, bounds every decoded tally by
its modulus, and reports whether all fields are occupied. All program bounds
include the cost of constructing the unary coordinates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication IntegerMultiplication.Code

noncomputable abbrev ControlAxis := Tally × Tally

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableBatch
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Slicing the controls of one CRT routing level

All bits of a control setting arrive in one MSF word. Each node of a
balanced level consumes the contiguous fields for its own left child.
We scan the nodes in decreasing axis order and accumulate the outputs in
increasing order. One node table program can therefore be used at every
node of the level, including levels with unequal child counts.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication IntegerMultiplication.Code

noncomputable abbrev LevelBlock := List ControlAxis × List ControlAxis

/-- Unary ruler for the number of bits supplied by the left child. -/
noncomputable def leftRuler (b : LevelBlock) : Tally := (b.1.map Prod.fst).flatten

@[simp] theorem leftRuler_length (b : LevelBlock) :
    (leftRuler b).length = (b.1.map (fun a => a.1.length)).sum := by
  simp [leftRuler, List.length_flatten, List.map_map, Function.comp_def]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableCoefficients
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded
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


noncomputable def accumulate (v : (Tally × Tally) × Tally) : Tally × Tally :=
  (v.1.1, (cutLists (v.1.1, mulMod (v.1.2, v.2, v.1.1))).1)

noncomputable def residue (p : Tally × List Tally) : Tally :=
  (p.2.foldl (fun s y => accumulate (s,y)) (p.1, tally 1)).2

/-- The shared context consists of the target modulus and its preceding axes.
A column index is supplied in unary. -/
noncomputable def entry (p : (Tally × List Tally) × Tally) : Tally :=
  inverse (residue (p.1.1, (cutLists (p.2, p.1.2)).2), p.1.1)

noncomputable def row (p : List Tally × Tally) : List Tally :=
  polyPush (entry)
    ((Iter.pick [] p, (cutLists (p.2,p.1)).1), Iter.lineup p.2)

/-- Generate the entire lower-triangular table in physical axis order. -/
noncomputable def coefficients (axes : List Tally) : List (List Tally) :=
  polyPush (row) (axes, Iter.lineup (ruler axes))

@[simp] theorem coefficients_length (axes : List Tally) :
    (coefficients axes).length = axes.length := by simp [coefficients,polyPush]

theorem coefficients_row (axes : List Tally) (i : ℕ) (hi : i < axes.length) :
    (coefficients axes)[i]'(by simpa using hi) =
      ((Iter.lineup (tally i)).map fun j =>
        inverse (residue (axes[i],(axes.take i).drop j.length),axes[i])) := by
  simp [coefficients,polyPush,row,entry,Iter.lineup,cutLists,Iter.pick,Function.comp_def]

@[simp] theorem row_length (axes : List Tally) (i : ℕ) (hi : i < axes.length) :
    ((coefficients axes)[i]'(by simpa using hi)).length = i := by
  rw [coefficients_row axes i hi]
  simp

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableElimination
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

noncomputable abbrev Row := Tally × Tally × List Tally

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePadded
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

theorem padded_poly : Poly padded := by
  let r : Regime Descriptor := ⟨size, send, Dom.base _⟩
  have w : Realizes r (fun d : Descriptor => d.1.length) := by
    change Poly (fun d : Descriptor => tally d.1.length)
    simpa only [recover_tally] using (Easy.fst (X := Tally) (Y := Tally)).poly
  have a : Realizes r (fun d : Descriptor => d.2.length) := by
    change Poly (fun d : Descriptor => tally d.2.length)
    simpa only [recover_tally] using (Easy.snd (X := Tally) (Y := Tally)).poly
  have pow := (Figure.natural 2).repeated w
  have cap := (Figure.natural 2).multiplied (Figure.of_spoken a)
  have hmin : Figure r (fun d : Descriptor => min (2^d.1.length) (2*d.2.length)) := by
    simpa only [min_def_lt] using pow.variant cap (pow.compare_ cap)
  apply hmin.pay
  refine ((Dom.const r.scale 2).mul (Dom.base r.scale)).mono ?_
  intro d
  refine (min_le_right ..).trans (Nat.mul_le_mul_left 2 ?_)
  change d.2.length ≤ size d
  simp only [size_prod, size_tally]
  omega

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableRotation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Generate one complete padded axis table by enumerating its addresses in unary. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication.Code

/-- Rotate residues by a displacement and fix all padding addresses. -/
noncomputable def rotateEntry (i : (Tally × Tally) × Tally) : Tally :=
  bif Iter.small (i.2,i.1.2) then addMod (i.2,i.1.1,i.1.2) else i.2

@[fun_prop] theorem rotateEntry_poly : Poly rotateEntry := by
  let A := (Tally × Tally) × Tally
  have test := (show Poly (fun i : A => (i.2,i.1.2)) by fun_prop).compose
    (Iter.small_easy (X:=Unit) (Y:=Unit)).poly
  have value := (show Poly (fun i : A => (i.2,i.1.1,i.1.2)) by fun_prop).compose addMod_poly
  exact Poly.choose test value Easy.snd.poly

/-- Arguments are displacement, modulus and padded address count. The table has
one unary entry for each address, ordered from zero to the padded count minus one. -/
noncomputable def rotation (i : Tally × Tally × Tally) : List Tally :=
  polyPush rotateEntry ((i.1,i.2.1), Iter.lineup i.2.2)

@[fun_prop] theorem rotation_poly : Poly rotation := by
  let A := Tally × Tally × Tally
  have init := (show Poly (fun i : A => (i.1,i.2.1)) by fun_prop).pair
    ((show Poly (fun i : A => i.2.2) by fun_prop).compose Iter.poly_line)
  exact init.compose (Poly.push ([],[]) [] rotateEntry_poly)

@[simp] theorem rotation_length (s a L : Tally) : (rotation (s,a,L)).length = L.length := by
  simp [rotation,polyPush]

/-- Displacement of the inverse translation, computed in unary. -/
noncomputable def inverseOffset (p : Tally × Tally) : Tally :=
  (cutLists (rem p, p.2)).2

@[fun_prop] theorem inverseOffset_poly : Poly inverseOffset :=
  (rem_poly.pair Easy.snd.poly).compose (easy_cut (X := Unit) Easy.identity).sndCompose.poly

@[simp] theorem inverseOffset_length (s a : Tally) :
    (inverseOffset (s,a)).length = a.length - s.length % a.length := by
  simp [inverseOffset, cutLists]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableWordRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Converting a unary axis table into a raw Beneš word table -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication IntegerMultiplication.Code

/-- A fixed-width, big-endian bit field produced directly from a unary index. -/
noncomputable def wordField (q : Tally × Tally) : List Bool :=
  (Bits.resize (q.1, Carry.born q.2.length)).reverse

theorem wordField_easy : Easy wordField := by
  have v := (Easy.snd (X := Tally)).compose Carry.easy_chart
  exact (Bits.easy_resize (Easy.fst.pair v)).compose Easy.reverse

theorem wordField_eq (w n : ℕ) :
    wordField (tally w,tally n) = (Bits.short w n).reverse := by
  apply congrArg List.reverse
  change Bits.sized w (Carry.born (tally n).length) = _
  apply Bits.word_inject
  · simp
  · simp [Bits.sized_low, Carry.birthValue]

noncomputable def wordRow (s : (Tally × List Tally) × Tally) : List Bool × List Bool :=
  (wordField (s.1.1,s.2), wordField (s.1.1,Iter.pick [] (s.1.2,s.2)))

theorem wordRow_easy : Easy wordRow := by
  have h := (show Easy (fun s : (Tally × List Tally) × Tally => (s.1.2,s.2)) by fun_prop).compose
    (Iter.facile ([] : Tally))
  exact ((show Easy (fun s : (Tally × List Tally) × Tally => (s.1.1,s.2)) by fun_prop).compose
    wordField_easy).pair (((show Easy (fun s : (Tally × List Tally) × Tally => s.1.1) by fun_prop).pair h).compose wordField_easy)

/-- The stage compiler consumes a pair of bit addresses for every switch
port. The first member is the input address and the second is the destination
stored at that index by the CRT table generator. -/
noncomputable def wordRows (q : Tally × List Tally) : Benes.RawTable :=
  polyPush wordRow (q,Iter.lineup (ruler q.2))

theorem wordRows_poly : Poly wordRows := by
  have hs := (Easy.ruler (Easy.snd (X := Tally) (Y := List Tally))).poly.compose Iter.poly_line
  exact (Poly.identity.pair hs).compose (Poly.push ([],[]) [] wordRow_easy.poly)

theorem wordRows_eq (w : ℕ) (t : List Tally) :
    wordRows (tally w,t) = List.ofFn (fun j : Fin t.length =>
      ((Bits.short w j.val).reverse, (Bits.short w (t[j.val]).length).reverse)) := by
  have line : Iter.lineup (ruler t) = List.ofFn fun j : Fin t.length => tally j.val := by
    rw [← recover_tally (ruler t), ruler_length, Iter.lined]
  simp only [wordRows, line, polyPush, List.map_ofFn]
  congr 1
  funext j
  simp only [Function.comp_apply, wordRow, Iter.search t [] j.val j.isLt, wordField_eq]
  rw [← recover_tally (t[j.val]), wordField_eq, tally_length]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableWordEquiv
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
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

noncomputable def decodeWord (d : ℕ) (w : Benes.Word d) : Fin (2 ^ d) :=
  ⟨Bits.value (List.ofFn w).reverse, by simpa using Bits.value_lt (List.ofFn w).reverse⟩

/-- Binary spelling with the most significant bit at Beneš port zero. -/
noncomputable def wordEquiv (d : ℕ) : Fin (2 ^ d) ≃ Benes.Word d where
  toFun := encodeWord d
  invFun := decodeWord d
  left_inv j := by
    apply Fin.ext
    simp [decodeWord, encodeWord_ofFn, Bits.value_phrase j.isLt]
  right_inv w := by
    apply List.ofFn_injective
    rw [encodeWord_ofFn]
    apply List.reverse_injective
    rw [List.reverse_reverse]
    exact Bits.word_inject _ _ (by simp [Bits.phrase_length])
      (Bits.value_phrase (decodeWord d w).isLt)

@[simp] theorem ofFn_wordEquiv (d : ℕ) (j : Fin (2 ^ d)) :
    List.ofFn (wordEquiv d j) = (Bits.phrase d j.val).reverse :=
  encodeWord_ofFn d j

theorem finRows_represents (d : ℕ) (π : Equiv.Perm (Fin (2 ^ d))) :
    Benes.RawRepresents ((wordEquiv d).symm.trans (π.trans (wordEquiv d)))
      ((List.finRange (2 ^ d)).map (fun j =>
        ((Bits.phrase d j.val).reverse,(Bits.phrase d (π j).val).reverse))) := by
  refine ⟨(List.finRange (2 ^ d)).map (wordEquiv d), ?_, ?_, ?_⟩
  · exact (List.nodup_finRange _).map (wordEquiv d).injective
  · intro w
    exact List.mem_map.mpr ⟨(wordEquiv d).symm w, by simp, (wordEquiv d).apply_symm_apply w⟩
  · simp [List.map_map, Function.comp_def]

theorem ofFn_rows_eq (d : ℕ) (tab : List Tally) (π : Equiv.Perm (Fin (2 ^ d)))
    (hlen : tab.length = 2 ^ d)
    (entries : ∀ j : Fin (2 ^ d), (tab[j.val]'(by rw [hlen]; exact j.isLt)).length = (π j).val) :
    List.ofFn (fun j : Fin tab.length =>
      ((Bits.short d j.val).reverse, (Bits.short d (tab[j.val]).length).reverse)) =
      (List.finRange (2 ^ d)).map (fun j =>
        ((Bits.phrase d j.val).reverse,(Bits.phrase d (π j).val).reverse)) := by
  apply List.ext_getElem
  · simpa using hlen
  · intro j hl hr
    have hj : j < 2 ^ d := by simpa using hr
    let i : Fin (2 ^ d) := ⟨j,hj⟩
    have he := entries i
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange, Bits.short]
    change (_, (Bits.phrase d ((tab[j]).length % 2 ^ d)).reverse) = (_, (Bits.phrase d (π i).val).reverse)
    rw [he, Nat.mod_eq_of_lt (π i).isLt, Nat.mod_eq_of_lt hj]
    rfl

/-- If each entry of a full padded unary table is the destination index of
its port, the generated raw bit rows represent the same permutation on
most-significant-first Beneš words. -/
theorem wordRows_represents (d : ℕ) (tab : List Tally) (π : Equiv.Perm (Fin (2 ^ d)))
    (hlen : tab.length = 2 ^ d)
    (entries : ∀ j : Fin (2 ^ d), (tab[j.val]'(by rw [hlen]; exact j.isLt)).length = (π j).val) :
    Benes.RawRepresents ((wordEquiv d).symm.trans (π.trans (wordEquiv d))) (wordRows (tally d,tab)) := by
  rw [wordRows_eq, ofFn_rows_eq d tab π hlen entries]
  exact finRows_represents _ _

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAxisWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Encoded instructions for one short-axis transform

The first unary field selects one of ten instructions. Its argument, when
used, is a radix-bit position. The Boolean selects the adjoint. Instructions
appear in matrix multiplication order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord
open IntegerMultiplication.Code

noncomputable abbrev Inst := Tally × Tally × Bool

/-- An instruction in forward orientation. -/
noncomputable def inst (tag : ℕ) (arg : Tally := []) : Inst := (tally tag, arg, false)

noncomputable def flip (x : Inst) : Inst := (x.1, x.2.1, !x.2.2)
noncomputable def adj (w : List Inst) : List Inst := w.reverse.map flip

/-- Bit reversal (0), twiddle (1), normalized butterfly (2). -/
noncomputable def radix (k : Tally) : List Inst :=
  inst 0 :: (Iter.lineup k).reverse.flatMap (fun i => [inst 1 i, inst 2 i])

/-- The two-coordinate chirp dilation (3) and outer quadratic phase (4). -/
noncomputable def dilate (k : Tally) : List Inst :=
  [inst 4] ++ adj (radix k) ++ [inst 3] ++ radix k ++ [inst 4]

/-- Bare positive and negative active-coordinate reflections (5 and 6). -/
noncomputable def reflections (k : Tally) : List Inst :=
  dilate k ++ [inst 5] ++ adj (dilate k) ++ [inst 6]

noncomputable def amplify (k : Tally) : List Inst :=
  (List.replicate 64 (reflections k)).flatten ++ dilate k

/-- Final three phase diagonals (7, 8, 9) restore the borrowed complement. -/
noncomputable def restored (k : Tally) : List Inst :=
  [inst 7] ++ adj (amplify k) ++ [inst 8] ++ amplify k ++ [inst 9]

end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAxisProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the short-axis circuit on fixed tapes

The input is a unary radix exponent. The fixed stack program constructs the
actual instruction word, including each adjoint and all 64 repetitions. The
released finite-tape machine writes the whole encoded instruction stream.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open IntegerMultiplication IntegerMultiplication.Code

theorem flip_poly : Poly flip := by
  unfold flip
  exact Easy.fst.poly.pair (Easy.snd.poly.fstCompose.pair (Easy.snd.poly.sndCompose.compose Iter.negate.poly))

theorem adj_poly : Poly adj :=
  Easy.reverse.poly.compose (Poly.maps _ flip_poly)

theorem radix_poly : Poly radix := by
  have h₁ (tag : ℕ) : Poly (fun i : Tally => inst tag i) := by unfold inst; fun_prop
  have h₂ : Poly (fun i : Tally => [inst 1 i, inst 2 i]) := by
    exact ((h₁ 1).pair (((h₁ 2).pair (Code.Poly.const [])).compose Poly.cons)).compose Poly.cons
  have h := (Iter.poly_line.rev.compose (Poly.maps _ h₂)).compose Easy.flatten.poly
  unfold radix
  simp_rw [List.flatMap_def]
  exact ((Code.Poly.const _).pair h).compose Poly.cons

theorem dilate_poly : Poly dilate := by
  unfold dilate
  exact (((((Code.Poly.const _).app (radix_poly.compose adj_poly)).app (Code.Poly.const _)).app radix_poly).app
    (Code.Poly.const _))

theorem reflections_poly : Poly reflections := by
  unfold reflections
  exact ((dilate_poly.app (Code.Poly.const _)).app (dilate_poly.compose adj_poly)).app (Code.Poly.const _)

theorem repeat_poly (n : ℕ) : Poly (fun w : List Inst => (List.replicate n w).flatten) := by
  induction n with
  | zero => simpa using (Code.Poly.const ([] : List Inst) (X := List Inst))
  | succ n ih =>
    simpa [List.replicate_succ] using Poly.identity.app ih

theorem amplify_poly : Poly amplify := by
  unfold amplify
  exact (reflections_poly.compose (repeat_poly 64)).app dilate_poly

/-- One physical stack program generates the exact restored instruction list. -/
theorem restored_poly : Poly restored := by
  unfold restored
  exact ((((Code.Poly.const _).app (amplify_poly.compose adj_poly)).app (Code.Poly.const _)).app amplify_poly).app
    (Code.Poly.const _)

end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedLowerWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Expanding local pair stages into unconditional Walsh and phase slots

The same unary record format is used for the expanded program. The first added
Walsh (10) acts on the half selector. The other (14) uses the exposed internal
radix bit on both halves. Each has three corresponding phase opcodes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

/-- Expand one forward-oriented interleaved Walsh/diagonal template. -/
noncomputable def threeRounds (walshTag firstPhase : ℕ) (arg : IntegerMultiplication.Code.Tally) : List Inst :=
  [inst walshTag arg, inst firstPhase arg, inst walshTag arg, inst (firstPhase+1) arg,
    inst walshTag arg, inst (firstPhase+2) arg]

/-- Adjoint templates reverse the six instructions and conjugate the three phase tables. -/
noncomputable def lowerInst (x : Inst) : List Inst :=
  let orient := fun w => if x.2.2 then adj w else w
  if x.1.length = 2 then orient (threeRounds 14 15 x.2.1)
  else if x.1.length = 3 then orient (threeRounds 10 11 x.2.1)
  else [x]

noncomputable def lower (w : List Inst) : List Inst := w.flatMap lowerInst
noncomputable def loweredRestored (k : IntegerMultiplication.Code.Tally) : List Inst := lower (restored k)

end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedFixedWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing every butterfly to the same physical bit -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord
open IntegerMultiplication.Code

/-- Exchange an internal address bit with the half selector, apply the fixed
Walsh (10), and return both fields. The conditional covers malformed bit indices.
The direction flag is preserved by reversing the whole three-instruction word. -/
noncomputable def fixedInst (k : Tally) (x : Inst) : List Inst :=
  if x.1.length = 14 then
    if x.2.1.length < k.length then
      let w := [inst 18 x.2.1, inst 10, inst 18 x.2.1]
      if x.2.2 then adj w else w
    else []
  else [x]

noncomputable def fixedWord (k : Tally) : List Inst := (loweredRestored k).flatMap (fixedInst k)

end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedLowerProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generation of the routed single-bit Walsh instruction stream

The generator expands each local instruction on its encoded unary fields and
replaces each internal-bit Walsh by a three-instruction routed call. The
resulting program includes both directions of each permutation and each
phase instruction needed for the adjoint transform.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open IntegerMultiplication IntegerMultiplication.Code

theorem adjoint_poly : Poly adj := by
  have hf : Poly flip := by
    unfold flip
    exact Easy.fst.poly.pair (Easy.snd.poly.fstCompose.pair (Easy.snd.poly.sndCompose.compose Iter.negate.poly))
  exact Easy.reverse.poly.compose (Poly.maps _ hf)

/-- Polynomial case analysis on a Boolean field of the input. -/
theorem chooseBool {A B : Type} [Codec A] [Codec B] {b : A → Bool}
    {f g : A → B} (p : Poly b) (q : Poly f) (r : Poly g) :
    Poly (fun x => if b x then f x else g x) := by
  simpa only [Bool.cond_eq_ite] using p.choose q r

theorem chooseTest {A B : Type} [Codec A] [Codec B] {p : A → Prop}
    [DecidablePred p] {f g : A → B} (test : Poly (fun x => decide (p x)))
    (q : Poly f) (r : Poly g) : Poly (fun x => if p x then f x else g x) := by
  simpa using chooseBool test q r

theorem tag_test (tag : ℕ) : Poly (fun x : Inst => decide (x.1.length = tag)) := by
  have fstTag : Poly (fun x : Inst => x.1) := Easy.fst.poly
  have h := fstTag.pair (Code.Poly.const (tally tag))
  simpa only [tally_length] using h.compose (Iter.linked (X := Unit) (Y := Unit)).poly

theorem instruction_poly (t : ℕ) : Poly (fun arg : Tally => inst t arg) := by unfold inst; fun_prop

theorem cons_poly {A B : Type} [Codec A] [Codec B] {f : A → B} {g : A → List B}
    (hf : Poly f) (hg : Poly g) : Poly (fun x => f x :: g x) :=
  (hf.pair hg).compose Poly.cons

theorem threeRounds_poly (t p : ℕ) : Poly (threeRounds t p) := by
  unfold threeRounds
  repeat apply cons_poly (instruction_poly _)
  exact Code.Poly.const []

theorem oriented_poly {f : Inst → List Inst} (hf : Poly f) :
    Poly (fun i : Inst => if i.2.2 then adj (f i) else f i) :=
  chooseBool Easy.snd.poly.sndCompose (hf.compose adjoint_poly) hf

theorem lowerInst_poly : Poly lowerInst := by
  unfold lowerInst
  apply chooseTest (tag_test 2)
  · exact oriented_poly (Easy.snd.poly.fstCompose.compose (threeRounds_poly 14 15))
  · apply chooseTest (tag_test 3)
    · exact oriented_poly (Easy.snd.poly.fstCompose.compose (threeRounds_poly 10 11))
    · exact cons_poly Poly.identity (Code.Poly.const [])

theorem loweredRestored_poly : Poly loweredRestored := by
  unfold loweredRestored lower
  simp_rw [List.flatMap_def]
  exact (restored_poly.compose (Poly.maps _ lowerInst_poly)).compose Easy.flatten.poly

theorem route_template : Poly (fun i : Tally × Inst =>
    [inst 18 i.2.2.1, inst 10, inst 18 i.2.2.1]) := by
  have h : Poly (fun i : Tally × Inst => inst 18 i.2.2.1) :=
    Easy.snd.poly.sndCompose.fstCompose.compose (instruction_poly 18)
  exact cons_poly h (cons_poly (Code.Poly.const _) (cons_poly h (Code.Poly.const [])))

theorem fixedInst_poly : Poly (fun p : Tally × Inst => fixedInst p.1 p.2) := by
  have argTest : Poly (fun p : Tally × Inst => decide (p.2.2.1.length < p.1.length)) :=
    (Easy.snd.poly.sndCompose.fstCompose.pair Easy.fst.poly).compose Iter.small_easy.poly
  unfold fixedInst
  apply chooseTest (p := fun (p : Tally × Inst) => p.2.1.length = 14) (Easy.snd.poly.compose (tag_test 14))
  · apply chooseTest argTest
    · exact chooseBool Easy.snd.poly.sndCompose.sndCompose (route_template.compose adjoint_poly) route_template
    · exact Code.Poly.const []
  · exact cons_poly Easy.snd.poly (Code.Poly.const [])

/-- Stack program generating the exact final singleton-bit layout from the unary exponent. -/
theorem fixedWord_poly : Poly fixedWord := by
  unfold fixedWord
  simp_rw [List.flatMap_def]
  exact ((Poly.identity.pair loweredRestored_poly).compose
    (Poly.push ([] : Tally) (inst 0) fixedInst_poly)).compose Easy.flatten.poly

end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchWord
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the fifteen borrowed-fiber batches for every axis of a block

An instruction records its axis, batch and underlying fixed-bit circuit opcode.
The order of the generated instructions is the matrix multiplication order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication IntegerMultiplication.Code AxisWord

noncomputable abbrev Descriptor := Tally × Tally × Inst

/-- The mathematically indexed word, also recording exactly which copy is executed. -/
noncomputable def typed {m : ℕ} (k : Fin m → ℕ) : List (Fin m × Fin 15 × Inst) :=
  (List.finRange m).flatMap fun i => (List.finRange 15).flatMap fun j =>
    (fixedWord (tally (k i))).map fun x => (i,j,x)

noncomputable def encode {m : ℕ} (p : Fin m × Fin 15 × Inst) : Descriptor :=
  (tally p.1.val, tally p.2.1.val, p.2.2)

noncomputable def oneBatch (z : (Tally × Tally) × Tally) : List Descriptor :=
  (fixedWord z.1.2).map fun x => (z.1.1, z.2, x)

noncomputable def oneAxis (p : Tally × Tally) : List Descriptor :=
  (Iter.lineup (tally 15)).flatMap fun j => oneBatch (p,j)

noncomputable def block (k : List Tally) : List Descriptor :=
  (Iter.lineup (ruler k)).flatMap fun i => oneAxis (i, Iter.pick [] (k,i))

theorem oneBatch_poly : Poly oneBatch := by
  let addFields (p : (Tally × Tally) × Inst) : Descriptor := (p.1.1, p.1.2, p.2)
  have h : Poly addFields := Easy.fst.poly.fstCompose.pair (Easy.fst.poly.sndCompose.pair Easy.snd.poly)
  let prep (z : (Tally × Tally) × Tally) := ((z.1.1, z.2),fixedWord z.1.2)
  have hprep : Poly prep := ((Easy.fst.poly.fstCompose).pair Easy.snd.poly).pair
    (Easy.fst.poly.sndCompose.compose fixedWord_poly)
  change Poly (fun z => polyPush addFields (prep z))
  exact hprep.compose (Poly.push ([],[]) (inst 0) h)

theorem oneAxis_poly : Poly oneAxis :=
  ((Code.Poly.identity.pair (Code.Poly.const (Iter.lineup (tally 15)))).compose
    (Poly.push ([],[]) [] oneBatch_poly)).compose Easy.flatten.poly

/-- The bounded stack implementation constructs every axis number and batch number. -/
theorem block_poly : Poly block := by
  have h := (Easy.snd (X := List Tally) (Y := Tally)).poly.pair (Iter.facile ([] : Tally)).poly
  exact ((Code.Poly.identity.pair ((Easy.ruler Easy.identity).poly.compose Iter.poly_line)).compose
    (Poly.push ([] : List Tally) ([] : Tally) (h.compose oneAxis_poly))).compose Easy.flatten.poly

/-- The output tape describes every opcode in every mathematical batch in order. -/
theorem block_eq_typed {m : ℕ} (k : Fin m → ℕ) :
    block (List.ofFn (fun i => tally (k i))) = (typed k).map encode := by
  let ks := List.ofFn (fun i => tally (k i))
  have hsize : (ruler ks).length = m := by simp [ks]
  have hline : Iter.lineup (ruler ks) = (List.finRange m).map (fun i => tally i.val) := by
    rw [← recover_tally (ruler ks), hsize, Iter.lined, List.ofFn_eq_map]
  have h15 : Iter.lineup (tally 15) = (List.finRange 15).map (fun i => tally i.val) := by
    rw [Iter.lined, List.ofFn_eq_map]
  have he (i : Fin m) : Iter.pick ([] : Tally) (ks,tally i.val) = tally (k i) := by
    have hi : i.val < ks.length := by simp [ks]
    rw [Iter.search _ _ _ hi]
    simp [ks]
  change block ks = _
  simp only [block, hline, oneAxis, h15, oneBatch, typed, List.flatMap_map, List.map_flatMap,
    Function.comp_def, List.map_map, encode, he]

end ShortFourier.BatchWord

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

variable [∀ i, DecidableEq (A i)]


omit [DecidableEq ι] [∀ i, Fintype (A i)] in
/-- The global phase stream is the product of the local table entries. -/
theorem tensorMatrix_diagonal (d : ∀ i, A i → R) :
    tensorMatrix (fun i ↦ diagonal (d i)) = diagonal (fun x ↦ ∏ i, d i (x i)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [tensorMatrix]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [diagonal_apply_ne _ h]
    apply prod_eq_zero (mem_univ i)
    exact diagonal_apply_ne _ hi

end SynchronizedPadding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedScheduleProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_kinds _root_.OAI.Computability.NearSquareRoot.SynchronizedLayers.ScheduleProgram.readBlock_serialize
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

noncomputable def row (kind : X → Kind) (s : Kind) (p : List (List X) × Tally) : Row X :=
  (kindCode s, p.1.map (fun w => ((w.map (mask kind s)).drop p.2.length).headD none))

noncomputable def cycle (kind : X → Kind) (p : List (List X) × Tally) : List (Row X) :=
  [row kind .permutation p, row kind .diagonal p, row kind .walsh p]

noncomputable def plan (kind : X → Kind) (p : List (List X) × Tally) : List (Row X) :=
  (Iter.lineup p.2).flatMap (fun t => cycle kind (p.1, t))

variable [Codec X] {kind : X → Kind}

theorem mask_poly (h : ∀ s, Poly (fun x => decide (kind x = s))) (s : Kind) :
    Poly (mask kind s) := by
  have hm := Code.Poly.choose (h s) (Easy.some (X := X)).poly (Code.Poly.const (none : Option X))
  change Poly (fun x => if kind x = s then some x else none)
  simpa only [Bool.cond_decide] using hm

theorem row_poly (h : ∀ s, Poly (fun x => decide (kind x = s))) (s : Kind) :
    Poly (row kind s) := by
  let fetch (p : Tally × List X) := Iter.pick none (p.2.map (mask kind s), p.1)
  have hm : Poly fetch :=
    ((Easy.snd.poly.compose (Poly.maps _ (mask_poly h s))).pair Easy.fst.poly).compose
      (Iter.facile _).poly
  exact (Code.Poly.const (kindCode s)).pair
    (Easy.exchange.poly.compose (Poly.push ([] : Tally) ([] : List X) hm))

theorem cycle_poly (h : ∀ s, Poly (fun x => decide (kind x = s))) :
    Poly (cycle kind) := by
  exact ((row_poly h .permutation).pair
    (((row_poly h .diagonal).pair (((row_poly h .walsh).pair (Code.Poly.const [])).compose
      Code.Poly.cons)).compose Code.Poly.cons)).compose Code.Poly.cons

/-- One bounded stack program constructs the encoded global word for every set of inputs. -/
theorem plan_poly (h : ∀ s, Poly (fun x => decide (kind x = s))) : Poly (plan kind) := by
  have h₁ := (Easy.fst (X := List (List X)) (Y := Tally)).poly.pair
    (Easy.snd.poly.compose Iter.poly_line)
  exact (h₁.compose (Poly.push ([] : List (List X)) ([] : Tally) (cycle_poly h))).compose Easy.flatten.poly

open ShortFourier.AxisWord

/-- Classifier for the physically lowered short-axis instructions.
Tags 0 and 18 route addresses. Tags 10 and 14 apply Walsh.
The fixed-bit word replaces internal Walsh 14 with the route/10/route triple. -/
noncomputable def instructionKind (x : Inst) : Kind :=
  if x.1.length = 0 ∨ x.1.length = 18 then .permutation
  else if x.1.length = 10 ∨ x.1.length = 14 then .walsh else .diagonal

theorem test_tag (n : ℕ) : Poly (fun x : Inst => decide (x.1.length = n)) := by
  have h := ((Easy.fst (X := Tally) (Y := Tally × Bool)).poly.pair
    (Code.Poly.const (tally n))).compose (Iter.linked (X := Unit) (Y := Unit)).poly
  simpa using h

theorem instructionKind_poly (s : Kind) : Poly (fun x : Inst => decide (instructionKind x = s)) := by
  have H := Code.Poly.choose (test_tag 0) (Code.Poly.const (decide (Kind.permutation = s)))
    (Code.Poly.choose (test_tag 18) (Code.Poly.const (decide (Kind.permutation = s)))
      (Code.Poly.choose (test_tag 10) (Code.Poly.const (decide (Kind.walsh = s)))
        (Code.Poly.choose (test_tag 14) (Code.Poly.const (decide (Kind.walsh = s)))
          (Code.Poly.const (decide (Kind.diagonal = s))))))
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  by_cases hp : x.1.length = 0 <;> by_cases hr : x.1.length = 18 <;>
    by_cases h₁ : x.1.length = 10 <;> by_cases h₂ : x.1.length = 14 <;>
    simp [instructionKind, hp, hr, h₁, h₂]

end SynchronizedLayers.ScheduleProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchSlots
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_kinds _root_.OAI.Computability.NearSquareRoot.SynchronizedLayers.ScheduleProgram.readBlock_serialize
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

noncomputable abbrev SlotDescriptor := Descriptor × Tally

noncomputable def microcode : List Tally := [tally 1,tally 2,tally 3,tally 4,tally 5,tally 6,tally 7,tally 8]

/-- Local physical instructions implementing one batch-tagged fixed-bit operation. -/
noncomputable def lower (z : Descriptor) : List SlotDescriptor :=
  if z.2.2.1.length = 10 then microcode.map (fun t => (z,t)) else [(z,[])]

theorem isTag {X : Type} [Codec X] {f : X → Tally} (h : Poly f) (n : ℕ) :
    Poly (fun x => decide ((f x).length = n)) := by
  have hp := (h.pair (Code.Poly.const (tally n))).compose (Iter.linked (X := Unit) (Y := Unit)).poly
  simpa only [tally_length] using hp

theorem lower_poly : Poly lower := by
  have ht := isTag (show Poly (fun z : Descriptor => z.2.2.1) by fun_prop) 10
  have yes := (Code.Poly.identity (X := Descriptor)).pair (Code.Poly.const microcode)
  have hpos := yes.compose (Poly.push (([],[],AxisWord.inst 0) : Descriptor) ([] : Tally)
    (Code.Poly.identity (X := Descriptor × Tally)))
  have hz : Poly (fun z : Descriptor => [(z,([] : Tally))]) := by fun_prop
  change Poly (fun z : Descriptor => if z.2.2.1.length = 10 then microcode.map (fun t => (z,t)) else [(z,[])])
  simpa only [Bool.cond_decide, polyPush] using Code.Poly.choose ht hpos hz

noncomputable def localSlots (w : List Descriptor) : List SlotDescriptor := w.flatMap lower

theorem localSlots_poly : Poly localSlots :=
  (Poly.maps _ lower_poly).compose Easy.flatten.poly

noncomputable def slotKind (z : SlotDescriptor) : Kind :=
  if z.2.length = 0 then instructionKind z.1.2.2 else microKind z.2.length

theorem poly_case {X : Type} [Codec X] (p : X → Prop) [DecidablePred p]
    (h : Poly (fun x => decide (p x))) (f g : X → Bool) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => if p x then f x else g x) := by
  simpa only [Bool.cond_decide] using Code.Poly.choose h hf hg

theorem microKind_poly (s : Kind) : Poly (fun t : Tally => decide (microKind t.length = s)) := by
  let select (n : ℕ) (k : Kind) (f : Tally → Bool) := fun t =>
    if t.length = n then decide (k = s) else f t
  have hs (n : ℕ) (k : Kind) (f : Tally → Bool) (hf : Poly f) : Poly (select n k f) :=
    poly_case _ (isTag Code.Poly.identity n) _ _ (Code.Poly.const _) hf
  let q := select 1 .permutation <| select 8 .permutation <| select 2 .walsh <| select 4 .walsh <|
    select 6 .walsh (fun _ => decide (Kind.diagonal = s))
  have hq : Poly q := hs _ _ _ (hs _ _ _ (hs _ _ _ (hs _ _ _ (hs _ _ _ (Code.Poly.const _)))))
  convert hq using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  simp only [q, select, microKind]
  split_ifs <;> simp_all

theorem slotKind_poly (s : Kind) : Poly (fun z => decide (slotKind z = s)) := by
  have h := poly_case (fun z : SlotDescriptor => z.2.length = 0) (isTag Easy.snd.poly 0) _ _
    ((show Poly (fun z : SlotDescriptor => z.1.2.2) by fun_prop).compose (instructionKind_poly s))
    (Easy.snd.poly.compose (microKind_poly s))
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext z
  by_cases hz : z.2.length = 0 <;> simp [slotKind, hz]

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxBatchProgram
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.SynchronizedBlocks.regroup_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the actual per-block axis/batch words from a unary box width -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry
open IntegerMultiplication.Staff IntegerMultiplication.Strip
open SynchronizedBlocks

noncomputable def regime (X : Type) [Codec X] : Regime X := ⟨size, send, Dom.base _⟩

/-- Physical exponent used for the padded Bluestein convolution of an axis. -/
theorem paddedLog_poly : Poly (fun t : Tally => tally (paddedLog t.length)) := by
  have h : Realizes (regime Tally) (fun t : Tally => t.length) := by
    change Poly (fun t : Tally => tally t.length)
    simpa only [recover_tally] using (Code.Poly.identity (X := Tally))
  exact (Figure.of_spoken (((Realizes.fix 2).times h).minused (Realizes.fix 1))).short_log

variable {X : Type}

noncomputable def extract (p : List X × Tally) : List X :=
  let rem := p.1.length - 4 * p.2.length
  (p.1.drop (4 * p.2.length)).take (if rem < 8 then rem else 4)

/-- Group four consecutive axes together, assigning the final zero to three
extra axes to the final group. -/
noncomputable def group (l : List X) : List (List X) :=
  (Iter.lineup (tally (l.length / 4))).map fun j => extract (l,j)

theorem group_poly [Codec X] : Poly (group (X := X)) := by
  let r := regime (List X × Tally)
  have hlen : Realizes r (fun p => p.1.length) := by
    change Poly (fun p : List X × Tally => tally p.1.length)
    have hr := (Easy.ruler (Easy.fst (X := List X) (Y := Tally))).poly
    convert hr using 1
    all_goals try with_reducible_and_instances rfl
    funext p
    rw [← recover_tally (ruler p.1), ruler_length]
  have hind : Realizes r (fun p => p.2.length) := by
    change Poly (fun p : List X × Tally => tally p.2.length)
    simpa only [recover_tally] using (Easy.snd (X := List X) (Y := Tally)).poly
  have hbegin := (Realizes.fix 4).times hind
  have hrem := hlen.minused hbegin
  have htake := hrem.select (Realizes.fix 4) (hrem.below (Realizes.fix 8))
  have hdrop := (Code.Poly.pair (show Poly (fun p : List X × Tally => tally (4 * p.2.length)) from hbegin)
    Easy.fst.poly).compose (easy_cut Easy.identity).sndCompose.poly
  have he := (Code.Poly.pair (show Poly (fun p : List X × Tally =>
    tally (if p.1.length - 4 * p.2.length < 8 then p.1.length - 4 * p.2.length else 4)) from htake)
    hdrop).compose (easy_cut Easy.identity).fstCompose.poly
  have hq : Realizes (regime (List X)) (fun l : List X => l.length) := by
    change Poly (fun l : List X => tally l.length)
    convert (Easy.ruler (Easy.identity (X := List X))).poly using 1
    all_goals try with_reducible_and_instances rfl
    funext l
    change tally l.length = ruler l
    rw [← recover_tally (ruler l), ruler_length]
  have hgroups : Poly (fun l : List X => tally (l.length / 4)) := hq.dividing (Realizes.fix 4)
  change Poly (fun l : List X => polyPush extract (l,Iter.lineup (tally (l.length / 4))))
  exact (Code.Poly.identity.pair (hgroups.compose Iter.poly_line)).compose (Poly.push [] [] (by
    change Poly (fun p : List X × Tally => (p.1.drop (4*p.2.length)).take
      (if p.1.length-4*p.2.length < 8 then p.1.length-4*p.2.length else 4))
    simpa only [cutLists, id_eq, tally_length] using he))

/-- The groups are in physical axis order on every input, including an empty list. -/
theorem group_eq {d : ℕ} (x : Fin d → X) :
    group (List.ofFn x) = List.ofFn (fun j : Fin (d/4) => List.ofFn (fun i : Fin (count j) => x (axis j i))) := by
  simp only [group, List.length_ofFn, Iter.lined, List.map_ofFn, Function.comp_def]
  congr 1
  funext j
  have hc : count j = if d - 4 * j.val < 8 then d - 4 * j.val else 4 := by
    have := j.isLt
    unfold SynchronizedBlocks.count
    split_ifs <;> omega
  apply List.ext_getElem
  · simp only [extract, tally_length, List.length_ofFn, List.length_take, List.length_drop, hc]
    split <;> omega
  · intro i hi h
    simp [extract, axis]

/-- On a unary input width, first build the certified box, then its actual
per-block list of placed short-transform opcodes. -/
noncomputable def boxWords (u : Tally) : List (List Descriptor) :=
  (group ((BoxProgram.encoded u).map (fun x => tally (paddedLog x.2.length)))).map block

theorem boxWords_poly : Poly boxWords :=
  (((BoxProgram.encoded_poly.compose (Poly.maps _ (Easy.snd.poly.compose paddedLog_poly))).compose
    group_poly).compose (Poly.maps _ block_poly))

/-- On every input the machine's word is the list of all explicitly indexed
local batches from the computed coprime box. -/
theorem boxWords_eq (k : ℕ) :
    boxWords (tally k) = List.ofFn (fun j : Fin ((CoprimeBox.box k).length / 4) =>
      (typed (fun i : Fin (count j) =>
        paddedLog (BoxFin.modulus (CoprimeBox.box k) (axis j i)))).map encode) := by
  let b := CoprimeBox.box k
  have h : (BoxProgram.encoded (tally k)).map (fun x => tally (paddedLog x.2.length)) =
      List.ofFn (fun i : Fin b.length => tally (paddedLog (BoxFin.modulus b i))) := by
    apply List.ext_getElem
    · simp [BoxProgram.encoded, b]
    · intro i hi hj
      simp [BoxProgram.encoded, BoxFin.modulus, b]
  unfold boxWords
  rw [h, group_eq, List.map_ofFn]
  congr 1
  funext j
  exact block_eq_typed _

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedScheduleSemantics
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_kinds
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

theorem row_eq_serialize (s : Kind) (w : Fin n → List X) (t : ℕ) :
    row kind s (List.ofFn w, tally t) =
      serialize kind (slotLayer (fun _ => kind) s (fun i => (w i).drop t)) := by
  change (kindCode s, (List.ofFn w).map (fun v => ((v.map (mask kind s)).drop (tally t).length).headD none)) =
    (kindCode s, List.ofFn _)
  simp only [tally_length, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  change ((List.map (mask kind s) (w i)).drop t).headD none = ((w i).drop t).head?.bind (mask kind s)
  rw [← List.map_drop]
  cases (w i).drop t <;> rfl

theorem cycles_eq_schedule (w : Fin n → List X) (D start : ℕ) :
    (List.ofFn (fun j : Fin D => tally (start + j.val))).flatMap (fun t => cycle kind (List.ofFn w,t)) =
      (schedule (fun _ => kind) D (fun i => (w i).drop start)).map (serialize kind) := by
  induction D generalizing start with
  | zero => rfl
  | succ D ih =>
    rw [List.ofFn_succ]
    simp only [List.flatMap_cons, Fin.val_zero, Nat.add_zero, Fin.val_succ, cycle, schedule, List.map_cons,
      List.cons_append, List.nil_append, row_eq_serialize]
    congr 1
    congr 1
    congr 1
    simpa only [List.tail_drop, cycle, Nat.add_right_comm start, Nat.add_assoc] using ih (start+1)

/-- The generated rows spell every slot of the mathematical schedule in order. -/
theorem plan_eq_schedule (w : Fin n → List X) (D : ℕ) :
    plan kind (List.ofFn w,tally D) =
      (schedule (fun _ => kind) D w).map (serialize kind) := by
  change (Iter.lineup (tally D)).flatMap _ = _
  rw [Iter.lined]
  simpa using cycles_eq_schedule kind w D 0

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

noncomputable def boxPlan (u : Tally) : List (Row SlotDescriptor) :=
  plan slotKind ((boxWords u).map localSlots, tally (boxDepth u.length))

noncomputable def directedPlan (p : Bool × Tally) : List (Bool × Row SlotDescriptor) :=
  orientRows (p.1,boxPlan p.2)

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxPlanProgram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial release and depth of the generated physical box word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Staff IntegerMultiplication.Strip
open SynchronizedLayers.ScheduleProgram SynchronizedBlocks

theorem affine_poly (A B : ℕ) : Poly (fun u : Tally => tally (A*u.length + B)) := by
  let r : Regime Tally := ⟨size, send, Dom.base _⟩
  have hu : Realizes r (fun u : Tally => u.length) := by
    change Poly (fun u : Tally => tally u.length)
    simpa only [recover_tally] using (Code.Poly.identity (X := Tally))
  exact ((Realizes.fix A).times hu).plus (Realizes.fix B)

theorem boxDepth_poly : Poly (fun u : Tally => tally (boxDepth u.length)) := by
  have h := BoxParameterTask.width_poly.compose (affine_poly
    (8*(7*(15*(18*1032)))) (8*(7*(15*(18*(1032+1549))))))
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext u
  apply congrArg tally
  simp only [boxDepth, tally_length]
  ring

theorem boxPlan_poly : Poly boxPlan :=
  ((boxWords_poly.compose (Poly.maps _ localSlots_poly)).pair boxDepth_poly).compose
    (plan_poly slotKind_poly)

theorem orientRows_poly {X : Type} [Codec X] (x : X) : Poly (orientRows (X := X)) := by
  have b := (Easy.snd (X := Bool) (Y := List X)).poly
  have h := Code.Poly.choose (Easy.fst (X := Bool) (Y := List X)).poly b.rev b
  exact (Easy.fst.poly.pair h).compose (Poly.push false x Code.Poly.identity)

theorem directedPlan_poly : Poly directedPlan :=
  (Easy.fst.poly.pair (Easy.snd.poly.compose boxPlan_poly)).compose (orientRows_poly ((false,false),[]))

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxPlanDepth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Depth of the generated physical box word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Staff IntegerMultiplication.Strip
open SynchronizedLayers.ScheduleProgram SynchronizedBlocks

/-- The literal tape rows are exactly the schedule on the local mathematical block words. -/
theorem boxPlan_eq (k : ℕ) :
    boxPlan (tally k) = plan slotKind (List.ofFn (fun j : Fin ((CoprimeBox.box k).length/4) =>
      localSlots (block (List.ofFn (fun i : Fin (count j) => tally
        (paddedLog (BoxFin.modulus (CoprimeBox.box k) (axis j i))))))), tally (boxDepth k)) := by
  unfold boxPlan
  rw [tally_length, boxWords_eq, List.map_ofFn]
  congr 1
  refine Prod.ext ?_ rfl
  apply congrArg List.ofFn
  funext j
  exact congrArg localSlots (block_eq_typed _).symm

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerTickets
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

noncomputable abbrev Key := Bool × Tally
noncomputable abbrev Ticket := (Bool × Bool) × Tally × Bool × Tally
noncomputable abbrev Entry := Bool × Row SlotDescriptor

noncomputable def header (p : Key × Tally) : Ticket :=
  ((Iter.pick (default : Entry) (directedPlan p.1,p.2)).2.1,
    p.1.2,p.1.1,p.2)

end FixedLayerTickets

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPlacementTape
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tape evaluation of borrowing-batch addresses -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedBorrowing
open IntegerMultiplication Code Strip Staff

variable {J : Type} {s : Regime J} {start v a r i flat phys : J → ℕ}

theorem min_realizes {f g : J → ℕ} (F : Realizes s f) (G : Realizes s g) :
    Realizes s (fun j => min (f j) (g j)) := by
  have h : (fun j => min (f j) (g j)) = (fun j => if f j < g j then f j else g j) := by
    funext j
    split_ifs with h
    · exact min_eq_left h.le
    · exact min_eq_right (Nat.le_of_not_gt h)
  rw [h]
  exact F.select G (F.below G)

theorem first_realizes {b : J → ℕ} {batch : J → Fin 15}
    (B : Realizes s b) (T : Realizes s (fun j => (batch j).val)) :
    Realizes s (fun j => first (b j) (batch j)) :=
  min_realizes B (T.times (B.dividing (.fix 8)))

theorem size_realizes {b : J → ℕ} {batch : J → Fin 15}
    (B : Realizes s b) (T : Realizes s (fun j => (batch j).val)) :
    Realizes s (fun j => size (b j) (batch j)) :=
  min_realizes (B.dividing (.fix 8)) (B.minused (first_realizes B T))

/-- Compute the global row-major rank of a local cell from unary parameters. -/
theorem physicalRank_realizes (S : Realizes s start) (V : Realizes s v)
    (A : Realizes s a) (R : Realizes s r) (I : Realizes s i) (F : Realizes s flat) :
    Realizes s (fun j => physicalRank (start j) (v j) (a j) (r j) (i j) (flat j)) := by
  have C := ((Realizes.fix 2).times R).minused A
  have Z := (I.times C).plus (F.minused A)
  exact (((S.plus I).times A).plus F).select
    (Z.select (Z.plus (V.times A)) (Z.below (S.times A))) (F.below A)

namespace PlacementTape

/-- The four fields are the start and size of the batch, the primary dimension,
and the padded dimension. -/
noncomputable abbrev Shape := (Tally × Tally) × (Tally × Tally)

end PlacementTape
end SynchronizedBorrowing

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
open IntegerMultiplication Code Strip Staff

theorem row_realizes {J : Type} {s : Regime J} {p m q : J → ℕ}
    (P : Realizes s p) (M : Realizes s m) (Q : Realizes s q) :
    Realizes s (fun i => row (p i) (m i) (q i)) :=
  (Q.rem P).plus (P.times (Q.dividing (P.times M)))

theorem col_realizes {J : Type} {s : Regime J} {p m q : J → ℕ}
    (P : Realizes s p) (M : Realizes s m) (Q : Realizes s q) :
    Realizes s (fun i => col (p i) (m i) (q i)) :=
  (Q.dividing P).rem M

theorem join_realizes {J : Type} {s : Regime J} {p m f t : J → ℕ}
    (P : Realizes s p) (M : Realizes s m) (F : Realizes s f) (T : Realizes s t) :
    Realizes s (fun i => join (p i) (m i) (f i) (t i)) :=
  (F.rem P).plus (P.times (T.plus (M.times (F.dividing P))))

end FieldSplit

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPhysicalFiber
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Spectator coordinates in the flat selected Walsh transform -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open Finset SynchronizedBlocks ShortFourier

variable {box : List (ℕ × ℕ)} {k L : ℕ} (hb : BoxShape.Valid k L box)

/-- All axis-bit positions form the ordinary interval of physical address bits. -/
noncomputable def bitPosition : (Σ i : Fin box.length, Fin (box.get i).1) ≃ Fin k :=
  finSigmaFinEquiv.trans (finCongr ((Fin.sum_univ_fun_getElem box Prod.fst).trans hb.widthSum))

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPackedPermutation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effect of the grouped Beneš execution on the original register array -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open Matrix SynchronizedBlocks ShortFourier
noncomputable section

variable {box : List (ℕ × ℕ)} {k L : ℕ} (hb : BoxShape.Valid k L box)
  [∀ i, NeZero (modulus box i)] (hd : 4 ≤ box.length)

/-- Serialize each contiguous block as a most-significant-first Beneš word. -/
noncomputable def blockWord (j : Fin (box.length/4)) :
    BlockAddress (BoxAxis box) j ≃ Benes.Word (physicalWidth j) :=
  (blockBitRank hb j).trans (CRTTable.wordEquiv _)

/-- The single outer control lane and all grouped binary words of one tape array address. -/
noncomputable def packedRecord : Fin (2^k) ≃ Benes.PackedAddress Unit (physicalWidth (box := box)) :=
  (recordIndex hb).symm.trans ((regroup hd _).trans
    ((Equiv.piCongrRight (blockWord hb)).trans (Equiv.uniqueProd (∀ j, Benes.Word (physicalWidth (box := box) j)) Unit).symm))

/-- The physical word in a group is its source tape field in most-significant-first order. -/
theorem packedRecord_field (t : Fin (2^k)) (j : Fin (box.length/4)) :
    List.ofFn ((packedRecord hb hd t).2 j) =
      (IntegerMultiplication.Bits.phrase (physicalWidth j)
        ((blockAddressRank hb j) ((regroup hd _ ((recordIndex hb).symm t)) j)).val).reverse :=
  CRTTable.ofFn_wordEquiv _ _

end
end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPackedPorts
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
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

/-- In the most-significant-first labeling of the Beneš compiler, port `i` belongs
to bit `offset + (width - 1 - i)` of the original physical address word. -/
theorem packedRecord_port (t : Fin (2^k)) (j : Fin (box.length/4)) (i : Fin (physicalWidth (box := box) j)) :
    ((packedRecord hb hd t).2 j) i =
      t.val.testBit (blockOffset (box := box) j + (physicalWidth (box := box) j - 1 - i.val)) := by
  let d := physicalWidth (box := box) j
  let n := ((blockAddressRank hb j) ((regroup hd _ ((recordIndex hb).symm t)) j)).val
  let b := d-1-i.val
  have hdigit : n < 2^d := by
    have h := ((blockAddressRank hb j) ((regroup hd _ ((recordIndex hb).symm t)) j)).isLt
    exact h.trans_eq (radix_is_pow j)
  have hi : i.val < d := i.isLt
  have hbnd : b < d := by dsimp [b];omega
  have he := congrArg (fun s : List Bool => s[i.val]?) (packedRecord_field hb hd t j)
  change (List.ofFn ((packedRecord hb hd t).2 j))[i.val]? = (Bits.phrase d n).reverse[i.val]? at he
  have llen : i.val < (List.ofFn ((packedRecord hb hd t).2 j)).length := by simp
  rw [List.getElem?_eq_getElem llen,List.getElem_ofFn] at he
  have rlen : i.val < (Bits.phrase d n).reverse.length := by simpa [Bits.phrase_length] using hi
  rw [List.getElem?_eq_getElem rlen,List.getElem_reverse] at he
  have hbit := value_bit (Bits.phrase d n) b (by simpa [Bits.phrase_length] using hbnd)
  rw [Bits.value_phrase hdigit] at hbit
  have hh : ((packedRecord hb hd t).2 j) i = n.testBit b := by
    rw [hbit]
    exact Option.some.inj (by simpa [b,Bits.phrase_length] using he)
  rw [hh]
  change n.testBit b = _
  rw [show n = _ from packedRank_extract hb hd t j]
  rw [Nat.testBit_mod_two_pow,decide_eq_true hbnd,Bool.true_and,Nat.testBit_div_two_pow,Nat.add_comm]

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FourierBatchDirectory
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.FieldDirectory.finitePort_val _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded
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

noncomputable def lower (q : List Tally × Tally) : Tally :=
  (cutLists (q.2,q.1)).1.flatten

/-- All natural address-bit positions of the selected block, in local MSF order. -/
noncomputable def ports (q : List Tally × Tally) : List Tally :=
  polyPush (fun p : Tally × Tally => p.1 ++ p.2)
    (lower q,(Iter.lineup (Iter.pick [] q)).reverse)

theorem ports_poly : Poly ports := by
  have early : Easy lower := (easy_cut Easy.exchange).fstCompose.compose Easy.flatten
  have localBits := ((Iter.facile ([] : Tally)).poly.compose Iter.poly_line).rev
  exact (early.poly.pair localBits).compose
    (Poly.push [] [] (show Poly (fun p : Tally × Tally => p.1 ++ p.2) by fun_prop))

theorem lower_eq {d : ℕ} (w : Fin d → ℕ) (b : Fin d) :
    (lower (List.ofFn fun j => tally (w j),tally b.val)).length =
      ∑ u : Fin b.val, w (Fin.castLE b.isLt.le u) := by
  let xs := List.ofFn fun j => tally (w j)
  have take : xs.take b.val = List.ofFn (fun u : Fin b.val => tally (w (Fin.castLE b.isLt.le u))) := by
    apply List.ext_getElem <;> simp [xs]
  change ((xs.take (tally b.val).length).flatten).length = _
  rw [tally_length,take]
  simp [List.length_flatten,List.map_ofFn,Function.comp_def,List.sum_ofFn]

theorem ports_eq {d : ℕ} (w : Fin d → ℕ) (b : Fin d) :
    ports (List.ofFn fun j => tally (w j),tally b.val) =
      List.ofFn (fun i => tally (position w b i)) := by
  simp only [ports, Iter.entry, Iter.lined,polyPush]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hl := lower_eq w b
    rw [List.getElem_map,List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
    rw [← recover_tally (lower (List.ofFn fun j => tally (w j),tally b.val) ++ _)]
    simp [position,hl]

noncomputable abbrev Row := List Tally × List Tally

/-- Skip inactive blocks. Each active result gives the target followed by the
other positions needed to reconstruct its local control word. -/
noncomputable def split (q : Tally × List Tally) : Row :=
  let parts := cutLists q
  let cut := cutLists (tally 1,parts.2)
  bif Iter.small q then (cut.1,parts.1 ++ cut.2) else ([],[])

theorem split_easy : Easy split := by
  let X := Tally × List Tally
  have pieces := easy_cut (Easy.identity (X := X))
  have one := easy_cut ((Easy.const (tally 1)).pair pieces.sndCompose)
  have select := one.fstCompose.pair (easy_append pieces.fstCompose one.sndCompose)
  exact Carry.condition _ _ _ (Iter.small_easy (X := Unit) (Y := Tally)) select (Easy.const ([],[]))

theorem split_active (l : List Tally) (j : ℕ) (hj : j < l.length) :
    split (tally j,l) = ([l[j]],l.take j ++ l.drop (j+1)) := by
  simp [split,Iter.small,hj,cutLists,List.take_one,List.head?_drop,List.drop_drop]

/-- Select arbitrary block numbers in their physical batch order. -/
noncomputable def batch (q : (List Tally × Tally) × List Tally) : List Row :=
  polyPush split (q.1.2,polyPush ports (q.1.1,q.2))

theorem batch_poly : Poly batch := by
  let X := (List Tally × Tally) × List Tally
  have pp := (show Poly (fun x : X => (x.1.1,x.2)) by fun_prop).compose (Poly.push [] [] ports_poly)
  exact ((show Poly (fun x : X => x.1.2) by fun_prop).pair pp).compose (Poly.push [] [] split_easy.poly)

theorem batch_eq {d : ℕ} (w : Fin d → ℕ) (j : ℕ) (bs : List (Fin d)) :
    batch ((List.ofFn fun b => tally (w b),tally j),bs.map (fun b => tally b.val)) =
      bs.map (fun b => split (tally j,List.ofFn (fun i => tally (position w b i)))) := by
  simp [batch,polyPush,List.map_map,Function.comp_def,ports_eq]

end Benes.FieldDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBatchRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical batching by the leading radix digit of an interchange

The input is flat in prefix, digit, suffix order. A row is flat in prefix,
batch, suffix order. P192's sequential stack programs carve out suffix blocks
and transpose a fixed digit index, with no random reads of the stream. The
incomplete final batch reuses earlier digits in that fibre. The reverse scan
copies only the genuine slots.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BatchRows
open IntegerMultiplication.Code IntegerMultiplication.Strip

variable {I : Type} {P T : I → Type} (p : (i : I) → Series (P i)) (t : (i : I) → Series (T i))
variable {w : I → ℝ} {input : I → Tree}

/-- A lexicographic stream with a fixed-width middle index. -/
noncomputable def layout (digits : ℕ) (i : I) : Series ((P i × Fin digits) × T i) :=
  ((p i).cart (Series.natural digits)).cart (t i)

end BatchRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBatchFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Batching a central interchange in the native spectator layout

The first digit of the earlier field lives at the end of the prefix tape.
Each child has the same coordinate order, with this digit replaced by a
quotient spectator. Prefix dimensions, the gap, and the suffix may all vary.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BatchFrame

open IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
  IntegerMultiplication.Adic IntegerMultiplication.Loom

variable {I J : Type} {n b : ℕ} (ord : J ≃ Fin n) (P G B : I → Tape) (f : I → ℕ)

noncomputable abbrev front (k : ℕ) := fun i => P i ++ [k]
noncomputable abbrev Value (k : ℕ) := (i : I) → Keys (front P k i) (G i) (B i) J (Block b (f i)) → Tree
noncomputable abbrev outer := fun i => Dims.layout (P i)

/-- `[P] × [k]` has exactly the native order and address representation
of the augmented prefix tape. -/
noncomputable def prefixView (D : Tape) (k : ℕ) : Adopt ((Dims.layout D).cart (Series.natural k))
    (Dims.layout (D ++ [k])) :=
  let digit : Adopt (Series.natural k) (Dims.layout [k]) :=
    ((Adopt.skip (Series.natural k)).back).thenDo (Adopt.turn _ (hinge k []))
  ((Adopt.same _).split digit).thenDo (unite D [k])

/-- Select the original prefix and genuine leading digit for a padded row record. -/
noncomputable def padded {W : ℕ} (hb : 0 < b) (v : Value (J:=J) (b:=b) P G B f b) (u : Fin W) :
    Value (J:=J) (b:=b) P G B f (BatchRows.groups b W) := fun i a =>
  let x := (prefixView (P i) (BatchRows.groups b W)).cast.symm a.1
  v i ((prefixView (P i) b).cast (x.1, BatchRows.select hb u x.2), a.2)

/-- For each native output address, fetch its unique genuine row and group. -/
noncomputable def gather {W : ℕ} (hW : 0 < W)
    (v : Fin W → Value (J:=J) (b:=b) P G B f (BatchRows.groups b W)) :
    Value (J:=J) (b:=b) P G B f b := fun i a =>
  let x := (prefixView (P i) b).cast.symm a.1
  v (BatchRows.row hW x.2) i
    ((prefixView (P i) (BatchRows.groups b W)).cast (x.1, BatchRows.group hW x.2), a.2)

end BatchFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling pivot descriptors from finite positional data

All radices, field positions and parent dimensions are inputs of the same
polynomial header program. A finite sequence of pivots changes only the
literal installed ahead of this program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Loom

noncomputable abbrev Header := Tally × List Tally × List Tally × List Tally

noncomputable def header (f : ℕ) (p g s : Tape) : Header := (tally f,shape p,shape g,shape s)

noncomputable def copies (t : Tally × List Tally) : List Tally := (t.1.map fun _ => t.2).flatten

theorem copies_poly : Poly copies := Packed.chamber.compose Easy.flatten.poly

theorem shape_field (b f : ℕ) :
    (tally f).map (fun _ => tally b) = shape (field b f) := by
  induction f with
  | zero => rfl
  | succ f ih => simpa only [field,shape_cons,tally,List.replicate_succ,List.map_cons,List.cons.injEq,
      true_and] using ih

theorem copy_shape (k : ℕ) (s : Tape) : copies (tally k,shape s) = shape (Rack s k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((tally (k+1)).map (fun _ => shape s)).flatten = _
    rw [show tally (k+1) = () :: tally k by simp [tally,List.replicate_succ]]
    simp only [List.map_cons,List.flatten_cons]
    rw [show ((tally k).map (fun _ => shape s)).flatten = _ from ih]
    simp [Loom.Rack,shape]

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralRuns
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interchange comparison masks in physical record order

A later field of length `d` is compared with the retained rank of an earlier
field. The innermost suffix has arbitrary shape. One P192 program expands the
three runs directly in the product-series order. Its charge is the number of
output records, including every copy on the suffix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SpectralRuns
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Bits IntegerMultiplication.Carry

noncomputable section

/-- Duplicate only the current ruler. Leave the previously emitted rows parked
 behind it while incrementing the working ruler and appending its old value. -/
theorem emitRuler {X : Type} (cur rest : X → Tree) :
    Task (fun x => (cur x).count) (fun x => Tree.fork (cur x) (rest x))
      (fun x => .fork (.fork (.atom false) (cur x)) (.fork (cur x) (rest x))) := by
  let c : Cmd := (clone 0 1 2).join ((pack 0).join ((move 1 0 2).join
    ((give 0 false).join ((pack 0).join (pack 0)))))
  refine ⟨splitRoot 0 (fun _ => .pass) c, 100, fun x env r => ?_⟩
  let u := cur x
  let v := rest x
  have h₁ := fits_clone (i:=0) (j:=1) (u:=2) (by decide) (by decide) (by decide) u env (pile 0 v r)
  rw [pile_comm 1 u r 0 v (by decide)] at h₁
  have h₂ := fits_pack u v (pile 1 u r) 0 env
  rw [pile_comm 0 (.fork u v) r 1 u (by decide)] at h₂
  have h₃ := fits_move (i:=1) (j:=0) (u:=2) (by decide) (by decide) u env (pile 0 (.fork u v) r)
  have h₄ := fits_give false (pile 0 u (pile 0 (.fork u v) r)) 0 env
  have h₅ := fits_pack (.atom false) u (pile 0 (.fork u v) r) 0 env
  have h₆ := fits_pack (.fork (.atom false) u) (.fork u v) r 0 env
  exact (fits_pair (h₁.join (h₂.join (h₃.join (h₄.join (h₅.join h₆)))))).mono (by dsimp [u]; omega)

noncomputable def down : Tally → List Tally
  | [] => []
  | _ :: t => t :: down t

theorem down_ranks (l : Tally) : (down l).reverse = Iter.lineup l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [down, List.reverse_cons, ih, Iter.lineup, List.length_cons,
      List.ofFn_succ', Fin.val_castSucc, Fin.val_last, List.concat_eq_append]
    rw [recover_tally l]

/-- Enumerate the ascending field ranks as unary rulers. The spent work and
 the stored list are quadratic in the field range. -/
theorem enumerate_ranks : Computes (fun l : Tally => (l.length+1)^2) Iter.lineup := by
  let rep (l : Tally) (_ : Unit) := Tree.fork (send l) (send (down l))
  let seed (_ : Unit) := Tree.fork (send ([] : Tally)) (send ([] : List Tally))
  let D (_ : Tally) (_ : Unit) := True
  let I := {s : Unit × Tally × Unit // D (s.1::s.2.1) s.2.2}
  have step : Task (fun i : I => size i.val.2.1) (fun i => .fork (send i.val.1) (rep i.val.2.1 i.val.2.2))
      (fun i => rep (i.val.1::i.val.2.1) i.val.2.2) := by
    have clip := Task.dropLeft (fun i : I => send i.val.1) (fun i => rep i.val.2.1 i.val.2.2)
    refine (clip.compose (emitRuler (fun i : I => send i.val.2.1) (fun i => send (down i.val.2.1)))).bound 2 ?_
    intro i
    change 1 + size i.val.2.1 + 1 ≤ 2 * (size i.val.2.1 + 1)
    omega
  have fold := Task.foldRight (p:=fun _ (x : Unit) => send x) (f:=rep) (seed:=seed) (D:=D)
    (a:=fun _ l _ => size l) (b:=fun _ => 0) (fun _ _ _ _ => trivial) Task.self step
  have body := fold.on (fun l : Tally => ⟨(l,()),trivial⟩)
  simp only [Task.forest_send] at body
  have begin_ : Easy (fun l : Tally => (l,([] : Tally),([] : List Tally))) := by fun_prop
  have run := (Task.compose begin_ body).compose (Task.dropLeft (fun l : Tally => send l) (fun l => send (down l)))
  have spend (l : Tally) : Task.foldCost (fun _ (t : Tally) => size t + (send ()).count) l = (l.length+1)^2 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change size l + 1 + 1 + Task.foldCost _ l = _
      rw [ih, size_tally, List.length_cons]
      ring
  have rev := Easy.reverse (X:=Tally)
  have cost (l : Tally) : size (down l) ≤ 5*(l.length+1)^2 := by
    induction l with
    | nil => decide
    | cons a l ih => simp only [down, size_cons, size_tally, List.length_cons] <;> nlinarith
  refine ((run.compose (rev.on down)).bound 15 (fun l => ?_)).conform (fun _ => rfl) (fun _ => rfl) (fun l => congrArg send (down_ranks l))
  change size l + (0 + Task.foldCost _ l) + size l + size (down l) + 1 ≤ _
  rw [spend, size_tally]
  nlinarith [cost l]

end
end SpectralRuns

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralMask
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Address comparison masks in the physical interchange layout

A compact tape shape determines a unary ruler in time linear in its number of
records. Splitting a pair of distinguished fields out of the physical layout
preserves the order of all records. In this layout the rank comparisons used
by the streaming mask agree with the usual base-`b` integer comparisons.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SpectralMask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Adic
  IntegerMultiplication.Loom

/-- Physical rank on an adic field has its numeric order. -/
theorem rank_lt {b f : ℕ} [NeZero b] (a c : Block b f) :
    (line b f).index a < (line b f).index c ↔ number a < number c := by
  let s := line b f
  have advance (x y : Block b f) (h : s.index x < s.index y) : number x < number y := by
    have e := List.pairwise_iff_getElem.mp (clean b f) _ _ (s.index x).isLt (s.index y).isLt h
    change number (s.follow (s.index x)) < number (s.follow (s.index y)) at e
    simpa only [Series.follow_index] using e
  refine ⟨advance a c, fun h => ?_⟩
  rcases lt_trichotomy (s.index a) (s.index c) with h' | h' | h'
  · exact h'
  · have := s.index.injective h'
    simp_all
  · exact False.elim (Nat.lt_asymm h (advance _ _ h'))

end SpectralMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffine
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating compact binary addresses for the affine router

A field occurs twice in the enclosing array. Its quadratic unary rank
enumeration is therefore paid for once by the array volume. The program
compresses the ranks before copying them to the spectator positions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace AffineAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry
  IntegerMultiplication.Bits IntegerMultiplication.Strip IntegerMultiplication.Adic
  IntegerMultiplication.Loom IntegerMultiplication.Strip.Dims

theorem rank_number {b f : ℕ} [NeZero b] (x : Block b f) :
    ((line b f).index x).val = number x := by
  let s := line b f
  let F (i : Fin s.count) : Fin s.count :=
    ⟨number (s.index.symm i), by simpa only [s,lineSize] using number_lt (s.index.symm i)⟩
  have inc : StrictMono F := by
    intro i j hij
    exact (SpectralMask.rank_lt _ _).mp (by simpa only [s,Equiv.apply_symm_apply] using hij)
  have e := congrArg Fin.val (congrFun inc.eq_id (s.index x))
  simpa only [F,Equiv.symm_apply_apply,id_eq] using e.symm

variable {I : Type} {w : I → ℝ} {src : I → Tree}

/-- A single rank bank in physical series order, with the same command for
every field and alphabet. -/
theorem binaryRanks {A : I → Type} (s : (i : I) → Series (A i))
    (count : Carries w src (fun i => send (tally (s i).count)))
    (budget : ∀ i, ((((s i).count+1)^2 : ℕ) : ℝ) ≤ w i) :
    Carries w src (fun i => stripe (s i) (fun a => send (born ((s i).index a).val))) := by
  have q := count.sequence (show Sized w _ (fun i => send (Iter.lineup (tally (s i).count))) from
    ⟨count.budget, _, SpectralRuns.enumerate_ranks.on (fun i => tally (s i).count), 2, fun i => by
      simp only [tally_length]
      change _ ≤ 2*w i
      linarith [budget i,count.budget i]⟩)
  let bit (t : Tally) := born t.length
  have z := q.chain (Carries.func q.budget q.out (List.map bit) (easy_chart.mapping))
  convert z using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  rw [stripe_eq', Iter.lined]
  congr 1
  apply List.ext_getElem (by simp)
  intro n hn hn'
  let t : Fin (s i).count := ⟨n,by simpa only [Series.card] using hn⟩
  rw [(s i).get _ t]
  simp [t,bit]

/-- Replicate a complete stripe across a leading Cartesian factor. Its
per-cell bound may vary with the field width. -/
theorem prepend {P H : I → Type} (p : (i : I) → Series (P i)) (h : (i : I) → Series (H i))
    (v : (i : I) → H i → Tree) (k : I → ℕ) (bound : ∀ i x, (v i x).count ≤ k i)
    (posP : ∀ i, 1 ≤ (p i).count) (posH : ∀ i, 1 ≤ (h i).count)
    (ct : Carries w src (fun i => send (tally (p i).count)))
    (row : Carries w src (fun i => stripe (h i) (v i)))
    (budget : ∀ i, (((p i).count * ((h i).count * (k i + 2)) : ℕ) : ℝ) ≤ w i) :
    Carries w src (fun i => stripe ((p i).cart (h i)) (fun x => v i x.2)) := by
  apply IntegerMultiplication.Strip.flatten p h
  apply spread p _ (ct.twice row)
  refine ⟨2, fun i => ?_⟩
  have sz : (stripe (h i) (v i)).count ≤ (h i).count * (k i+2) := by
    have a := stripe_size (h i) (v i) (k i) (bound i)
    have := posH i
    rw [Nat.mul_add] at a ⊢
    omega
  have sz' : ((p i).count + 1) * (stripe (h i) (v i)).count ≤
      2 * ((p i).count * ((h i).count * (k i+2))) := by
    rw [← Nat.mul_assoc 2]
    exact Nat.mul_le_mul (by have := posP i; omega) sz
  calc
    _ ≤ 2 * (((p i).count * ((h i).count * (k i+2)) : ℕ) : ℝ) := by exact_mod_cast sz'
    _ ≤ _ := by exact mul_le_mul_of_nonneg_left (budget i) (by norm_num)

/-- Replicate the value of each cell across the trailing factor, then flatten
the list in the requested order. -/
theorem appendCopies {H B : I → Type} (h : (i : I) → Series (H i)) (b : (i : I) → Series (B i))
    (v : (i : I) → H i → Tree) (k : I → ℕ) (bound : ∀ i x, (v i x).count ≤ k i)
    (posH : ∀ i, 1 ≤ (h i).count) (posB : ∀ i, 1 ≤ (b i).count)
    (ctH : Carries w src (fun i => send (tally (h i).count)))
    (ctB : Carries w src (fun i => send (tally (b i).count)))
    (row : Carries w src (fun i => stripe (h i) (v i)))
    (budget : ∀ i, (((h i).count * ((b i).count * (k i+2)) : ℕ) : ℝ) ≤ w i) :
    Carries w src (fun i => stripe ((h i).cart (b i)) (fun x => v i x.1)) := by
  let weight (i : I) := (b i).count * (k i + 2)
  have bright i : 1 ≤ weight i := by
    exact Nat.mul_pos (posB i) (by omega)
  have rulerSize i : (send (tally (b i).count)).count ≤ 3*(b i).count := by
    change size (tally _) ≤ _
    rw [size_tally,tally_length]
    have := posB i
    omega
  have bweight i : (b i).count ≤ weight i := Nat.le_mul_of_pos_right _ (by omega)
  have kweight i : k i ≤ weight i := (show k i ≤ k i+2 by omega).trans (Nat.le_mul_of_pos_left _ (posB i))
  have rulers : Carries w src (stackRun h (fun i _ => send (tally (b i).count))) := by
    apply spread h _ (ctH.twice ctB)
    refine ⟨6, fun i => ?_⟩
    have s : ((h i).count+1)*(send (tally (b i).count)).count ≤ 6*((h i).count*weight i) := by
      calc
        _ ≤ (2*(h i).count)*(3*weight i) :=
          Nat.mul_le_mul (by have := posH i; omega) ((rulerSize _).trans (Nat.mul_le_mul_left _ (bweight _)))
        _ = _ := by ring
    calc
      _ ≤ 6*((((h i).count*weight i) : ℕ) : ℝ) := by exact_mod_cast s
      _ ≤ _ := by have := budget i; change _ ≤ 6*w i; dsimp only [weight] <;> linarith
  let inlet (a : Sigma H) := Tree.fork (send (tally (b a.1).count)) (v a.1 a.2)
  have vb : Volume (fun a : Sigma H => (weight a.1 : ℝ)) inlet := by
    refine ⟨5,fun a => ?_⟩
    have : (inlet a).count ≤ 5*weight a.1 := by
      dsimp only [inlet,Tree.count]
      have z := (rulerSize a.1).trans (Nat.mul_le_mul_left 3 (bweight a.1))
      have u := (bound _ a.2).trans (kweight a.1)
      have := bright a.1
      omega
    change ((inlet a).count : ℝ) ≤ 5*(weight a.1 : ℝ)
    exact_mod_cast this
  have one a : (1 : ℝ) ≤ weight a := by exact_mod_cast bright a
  have each : Carries (fun a : Sigma H => (weight a.1 : ℝ)) inlet
      (fun a => stripe (b a.1) (fun _ => v a.1 a.2)) := by
    apply spread (fun a : Sigma H => b a.1) (fun a => v a.1 a.2)
      (Carries.idles (fun a => one a.1) vb)
    refine ⟨2,fun a => ?_⟩
    have z : ((b a.1).count+1)*(v a.1 a.2).count ≤ 2*weight a.1 := by
      unfold weight
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (by have := posB a.1; omega) ((bound _ _).trans (by omega))
    exact_mod_cast z
  have pairs := coalesce h _ _ rulers row
  apply IntegerMultiplication.Strip.flatten h b
  apply pairs.chain
  exact (liftoff h (fun i a => inlet ⟨i,a⟩) _ (fun i => (weight i : ℝ)) each).times ctH.budget 2
    (fun i => by have hh := budget i; have := ctH.budget i
                 change ((h i).count : ℝ) * (weight i : ℝ) + 1 ≤ 2*w i
                 rw [← Nat.cast_mul]
                 change (((h i).count * weight i : ℕ) : ℝ) ≤ _ at hh
                 linarith)

end AffineAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineProject
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed binary field-address program on native shape headers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace AffineAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry
  IntegerMultiplication.Bits IntegerMultiplication.Strip IntegerMultiplication.Adic
  IntegerMultiplication.Loom IntegerMultiplication.Strip.Dims

/-- A field may have arbitrary surrounding dimensions. The three shape lists
are precisely the data read by the program. -/
structure Geometry where
  pre : Tape
  field : Tape
  post : Tape
  preSolid : solid pre
  fieldSolid : solid field
  postSolid : solid post

namespace Geometry

noncomputable abbrev desc (g : Geometry) := (shape g.pre, shape g.field, shape g.post)

noncomputable abbrev rows (g : Geometry) := Board g.pre (layout g.field) g.post

noncomputable abbrev bits (g : Geometry) := 2 * Nat.clog 2 (room g.field) + 3

noncomputable def budget (g : Geometry) : ℕ :=
  size g.desc + (room g.field + 1)^2 + g.rows.count * (g.bits + 2) + 1

noncomputable def result (g : Geometry) : Tree :=
  stripe g.rows (fun x => send (born ((layout g.field).index x.2.1).val))

theorem counts (g : Geometry) :
    room g.pre ≤ g.budget ∧ room g.field ≤ g.budget ∧ room g.post ≤ g.budget := by
  have hp := wide _ g.preSolid
  have hd := wide _ g.fieldSolid
  have hs := wide _ g.postSolid
  have ds := Nat.mul_pos hd hs
  have b := Nat.le_mul_of_pos_right (room g.pre * (room g.field * room g.post))
    (by positivity : 0 < g.bits+2)
  have p := Nat.le_mul_of_pos_right (room g.pre) ds
  have h := Nat.le_mul_of_pos_left (room g.field * room g.post) hp
  have d := Nat.le_mul_of_pos_right (room g.field) hs
  have s := Nat.le_mul_of_pos_left (room g.post) hd
  unfold budget rows Board
  simp only [Series.count_cart,Dims.space]
  omega

theorem ruler (proj : Geometry → Tape) (valid : ∀ g, solid (proj g))
    (pick : ∃ f : List Tally × List Tally × List Tally → List Tally,
      Easy f ∧ ∀ g : Geometry, f g.desc = shape (proj g))
    (sz : ∀ g, room (proj g) ≤ g.budget) :
    Carries (fun g : Geometry => (g.budget : ℝ)) (fun g => send g.desc)
      (fun g => send (tally (layout (proj g)).count)) := by
  have pos (g : Geometry) : (1 : ℝ) ≤ g.budget := by
    exact_mod_cast (show 1 ≤ g.budget by unfold budget; omega)
  have data : Volume (fun g : Geometry => (g.budget : ℝ)) (fun g => send g.desc) := by
    refine ⟨1, fun g => ?_⟩
    simp only [Nat.cast_one,one_mul]
    exact_mod_cast (show size g.desc ≤ g.budget by unfold budget; omega)
  obtain ⟨f,fe,eq⟩ := pick
  have read := Carries.func pos data f fe
  simp_rw [eq] at read
  have prog := Dims.unary.on (fun g : Geometry => (⟨proj g,valid g⟩ : {s : Tape // solid s}))
  simp only [Dims.space]
  exact read.sequence ⟨pos, _, prog, 2, fun g => by
    change (room (proj g) : ℝ)+1 ≤ 2*(g.budget:ℝ)
    have sm : (room (proj g) : ℝ) ≤ g.budget := by exact_mod_cast (sz g)
    linarith [pos g]⟩

end Geometry
end AffineAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAffineMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval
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

noncomputable abbrev Query := Header Word × Word × Word

noncomputable def values (r : Row Word) : Row ℕ := (value r.1,value r.2.1,value r.2.2)

noncomputable def offsetWord (p : Row Word × Word) : Word :=
  Bits.add (school (p.1.2.1,p.2),p.1.2.2)

noncomputable def stampWord (p : Row Word × Word × Word) : Word :=
  Bits.add (school (p.1.1,p.2.2),offsetWord (p.1,p.2.1))

@[fun_prop] theorem offset_poly : Poly offsetWord := by unfold offsetWord; fun_prop
@[fun_prop] theorem stamp_poly : Poly stampWord := by
  unfold stampWord offsetWord
  fun_prop

@[simp] theorem offset_value (r : Row Word) (c : Word) :
    value (offsetWord (r,c)) = offset (values r) (value c) := by
  simp [offsetWord,add_val,offset,values]
@[simp] theorem stamp_value (r : Row Word) (c x : Word) :
    value (stampWord (r,c,x)) = stamp (values r) (value c) (value x) := by
  simp [stampWord,add_val,stamp,values]

/-- Input consists of the modulus and the two rows, the two requested
carries, and the earlier and current address words. Reverse routing swaps
the two rows and the two carries. -/
noncomputable def inspect (i : Query) : Bool :=
  let shape := i.1.1
  let M := shape.1
  let A := shape.2.1
  let B := shape.2.2
  let c := i.2.1
  let z := nat_div (stampWord (A,c,i.2.2),M)
  let t := Bits.add (z.2,school (M,i.1.2.2))
  let q := offsetWord (B,c)
  let d := nat_div (sub0 (t,q),B.1)
  eqWord (z.1,i.1.2.1) && !(lt_ (t,q)) && eqWord (d.2,[]) && lt_ (d.1,M)

theorem inspect_poly : Poly inspect := by
  unfold inspect
  fun_prop

/-- Arithmetic specification of the mask. -/
noncomputable def selects (M : ℕ) (A B : Row ℕ) (k l c x : ℕ) : Prop :=
  let z := stamp A c x
  let t := z%M+M*l
  let q := offset B c
  z/M=k ∧ q≤t ∧ (t-q)%B.1=0 ∧ (t-q)/B.1<M

theorem inspect_true (M : Word) (A B : Row Word) (k l c x : Word) :
    inspect (((M,A,B),(k,l)),c,x) = true ↔
      selects (value M) (values A) (values B) (value k) (value l) (value c) (value x) := by
  let z := nat_div (stampWord (A,c,x),M)
  let t := Bits.add (z.2,school (M,l))
  let q := offsetWord (B,c)
  let d := nat_div (sub0 (t,q),B.1)
  have u := division_rules (stampWord (A,c,x)) M
  have v := division_rules (sub0 (t,q)) B.1
  change value z.1 = _ ∧ value z.2 = _ at u
  change value d.1 = _ ∧ value d.2 = _ at v
  have te : value t = stamp (values A) (value c) (value x) % value M + value M*value l := by
    simp only [t,add_val,u.2,stamp_value,school_exact]
  change (eqWord (z.1,k) && !(lt_ (t,q)) && eqWord (d.2,[]) && lt_ (d.1,M)) = true ↔ _
  simp only [Bool.and_eq_true,Bool.not_eq_true',eqWord_true,lt_r,decide_eq_true_eq,decide_eq_false_iff_not,
    not_lt,value_nil,u.1,v.1,v.2,stamp_value,sub0_v,te,q,offset_value,selects,values]
  tauto

theorem selects_iff {M : ℕ} (hM : 0<M) {A B : Row ℕ} (hB : 0<B.1) (k l c x : ℕ) :
    selects M A B k l c x ↔ stamp A c x/M=k ∧
      ∃ y<M, stamp B c y/M=l ∧ stamp A c x % M = stamp B c y % M := by
  let z := stamp A c x
  let t := z%M+M*l
  let q := offset B c
  change (z/M=k ∧ q≤t ∧ (t-q)%B.1=0 ∧ (t-q)/B.1<M) ↔
    z/M=k ∧ ∃ y<M, (B.1*y+q)/M=l ∧ z%M=(B.1*y+q)%M
  constructor
  · rintro ⟨hk,hle,h0,hl⟩
    let y := (t-q)/B.1
    have e : B.1*y+q=t := by
      have a := Nat.mod_add_div (t-q) B.1
      rw [h0,Nat.zero_add] at a
      change B.1*((t-q)/B.1)+q=t
      omega
    refine ⟨hk,y,hl,?_,?_⟩
    · rw [e]
      simp [t,Nat.add_mul_div_left _ _ hM,Nat.div_eq_of_lt (Nat.mod_lt z hM)]
    · rw [e]
      simp [t]
  · rintro ⟨hk,y,hy,hl,hr⟩
    have e : B.1*y+q=t := by
      have a := Nat.mod_add_div (B.1*y+q) M
      rw [hl,←hr] at a
      exact a.symm
    have le : q ≤ t := by omega
    have diff : t-q = B.1*y := by omega
    refine ⟨hk,le,?_,?_⟩
    · simp [diff]
    · simpa [diff,Nat.mul_div_cancel_left _ hB] using hy

/-- For a unit slope the shared low residue determines the other address
uniquely, hence the predicate recognizes exactly the two true carries. -/
theorem selects_of_pair {M : ℕ} (hM : 0<M) {A B : Row ℕ} (hB : 0<B.1)
    (unit : Nat.Coprime M B.1) {c x y : ℕ} (hy : y<M)
    (link : stamp A c x % M = stamp B c y % M) (k l : ℕ) :
    selects M A B k l c x ↔ stamp A c x/M=k ∧ stamp B c y/M=l := by
  rw [selects_iff hM hB]
  constructor
  · rintro ⟨hk,v,hv,hl,hr⟩
    have agree : Nat.ModEq M (B.1*v) (B.1*y) :=
      Nat.ModEq.add_right_cancel' (offset B c) (hr.symm.trans link)
    have e := Nat.ModEq.cancel_left_of_coprime unit agree
    have same : v=y := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hy] using e
    exact ⟨hk,same ▸ hl⟩
  · rintro ⟨hk,hl⟩
    exact ⟨hk,y,hy,hl,link⟩

end InterchangeAffineMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineClass
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Full affine class masks from two physical field descriptors

The two descriptors need only have equal physical length. At position
`i`, the Boolean is computed from the two independently projected field
words at position `i`. All numerical parameters are supplied as data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace AffineAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry
  IntegerMultiplication.Bits IntegerMultiplication.Strip IntegerMultiplication.Adic
  IntegerMultiplication.Loom IntegerMultiplication.Strip.Dims

open InterchangeAffineMask (inspect inspect_poly)

noncomputable abbrev Triple := List Tally × List Tally × List Tally

structure Comparison where
  first : Geometry
  second : Geometry
  aligned : first.rows.count = second.rows.count
  scalar : InterchangeAffineMask.Header Word

namespace Comparison

noncomputable abbrev desc (z : Comparison) := (z.scalar,z.first.desc,z.second.desc)

noncomputable abbrev heightBound (z : Comparison) := size z.scalar + z.first.bits + z.second.bits + 2

noncomputable def budget (d : ℕ) (z : Comparison) := size z.desc + z.first.budget + z.second.budget +
  (z.first.rows.count+1) * (z.heightBound + (z.heightBound+1)^d + 2) + 1

noncomputable abbrev address (g : Geometry) {α : Type} (s : Series α)
    (e : s.count = g.rows.count) (x : α) :=
  born ((layout g.field).index (g.rows.follow (Fin.cast e (s.index x))).2.1).val

theorem aligned_stripe {α : Type} (s : Series α) (g : Geometry) (e : s.count = g.rows.count) :
    stripe s (fun x => send (address g s e x)) = g.result := by
  rw [Geometry.result,stripe_eq',stripe_eq']
  apply congrArg send
  apply List.ext_getElem (by simpa only [Series.card] using e)
  intro n hn hm
  let i : Fin s.count := ⟨n,by simpa only [Series.card] using hn⟩
  rw [s.get _ i,g.rows.get _ (⟨n, by simpa only [Series.card] using hm⟩ : Fin g.rows.count)]
  simp only [address,Series.index_symm,Series.index_follow]
  rfl

noncomputable def query (z : Comparison) (x : Pin z.first.pre × Pin z.first.field × Pin z.first.post) : InterchangeAffineMask.Query :=
  (z.scalar,address z.first z.first.rows rfl x,address z.second z.first.rows z.aligned x)

noncomputable def result (z : Comparison) := stripe z.first.rows fun x => send (inspect (z.query x))

end Comparison
end AffineAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressMirrorHeader
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Projecting a native layout header onto a single field -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic

noncomputable abbrev Shape3 := List Tally × List Tally × List Tally
noncomputable abbrev Location := Bool × Tally × Tally × Tally × Tally

/-- Side, radix, number of fields per side, and numbers to the left and right. -/
noncomputable def location {J : Type} {n : ℕ} (ord : J ≃ Fin n) (b : ℕ) (s : Spot J) : Location :=
  (s.1,tally b,tally n,tally (ord s.2).val,tally (n-(ord s.2).val-1))

noncomputable def word (v : Location × Header) := v.2.1.map (fun _ => v.1.2.1)

theorem word_poly : Poly word :=
  (show Poly (fun v : Location × Header => (v.2.1,v.1.2.1)) from by fun_prop).compose
    Packed.chamber

theorem repeat_poly {X : Type} [Codec X] {u : X → Tally} {v : X → List Tally}
    (a : Poly u) (b : Poly v) : Poly (fun i => copies (u i,v i)) :=
  (a.pair b).compose copies_poly

/-- The chosen field is always contiguous in the resulting physical layout. -/
noncomputable def projection (u : Location × Header) : Shape3 :=
  let whole := copies (u.1.2.2.1,word u)
  let left := copies (u.1.2.2.2.1,word u)
  let right := copies (u.1.2.2.2.2,word u)
  let P := u.2.2.1
  let G := u.2.2.2.1
  let S := u.2.2.2.2
  bif u.1.1 then (P ++ (whole ++ (G ++ left)),word u,right ++ S)
  else (P ++ left,word u,right ++ (G ++ (whole ++ S)))

attribute [local fun_prop] repeat_poly word_poly in
theorem projection_poly : Poly projection := by
  unfold projection
  fun_prop

theorem projection_correct {J : Type} {n : ℕ} (ord : J ≃ Fin n) (b f : ℕ)
    (p g s : Tape) (slot : Spot J) :
    projection (location ord b slot,header f p g s) =
      (shape (preamble ord p g (field b f) slot),shape (field b f),
        shape (appendix ord g s (field b f) slot)) := by
  obtain ⟨a,j⟩ := slot
  cases a <;>
    simp only [projection,location,header,word,shape_field,copy_shape,
      preamble_false,preamble_true,appendix_false,appendix_true,leftF,rightF,ranking] <;>
    simp [shape]

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineNative
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Connecting projected addresses and class masks to the actual layout -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace AffineAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry
  IntegerMultiplication.Bits IntegerMultiplication.Strip IntegerMultiplication.Adic
  IntegerMultiplication.Port IntegerMultiplication.Loom IntegerMultiplication.Strip.Dims
open InterchangeROMAddress (location projection projection_correct header)
open InterchangeAffineMask (inspect)

variable {J : Type} {n b f : ℕ} (ord : J ≃ Fin n) (P G B : Tape)
    (validP : solid P) (validG : solid G) (validB : solid B) (hb : 2 ≤ b)

theorem goodField (hb : 2 ≤ b) : solid (field b f) := by
  induction f with
  | zero => simp [field,solid]
  | succ f ih => exact (solid_cons ..).mpr ⟨hb,ih⟩

theorem goodRack (d : Tape) (ok : solid d) (m : ℕ) : solid (Loom.Rack d m) := by
  induction m with
  | zero => simp [Loom.Rack,solid]
  | succ m ih => exact (solid_cat ..).mpr ⟨ok,ih⟩

noncomputable def selected (ord : J ≃ Fin n) (P G B : Tape) (validP : solid P) (validG : solid G)
    (validB : solid B) (hb : 2 ≤ b) (s : Spot J) : Geometry where
  pre := preamble ord P G (field b f) s
  field := field b f
  post := appendix ord G B (field b f) s
  preSolid := by
    obtain ⟨t,j⟩ := s
    cases t <;> simp [leftF,goodRack _ (goodField hb),validP,validG]
  fieldSolid := goodField hb
  postSolid := by
    obtain ⟨t,j⟩ := s
    cases t <;> simp [rightF,goodRack _ (goodField hb),validB,validG]

end AffineAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressLanes
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stable carry classes on native interchange layouts

Each carry class can be gathered and scattered once on the entire flat
stream. An earlier field controls the choice of permutation, while every
prefix, gap and suffix coordinate retains its value and physical order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic
variable {A B C T V W : Type} [DecidableEq T]

theorem read_append (k : T) (u v : List (T × V)) :
    Ribbon.read k (u ++ v) = Ribbon.read k u ++ Ribbon.read k v := by simp [Ribbon.read]

theorem read_constant (k t : T) (w : List V) :
    Ribbon.read k (w.map fun z => (t,z)) = if t = k then w else [] := by
  induction w with
  | nil => simp [Ribbon.read]
  | cons a w ih =>
    simp only [List.map_cons,Ribbon.read,List.map_cons,List.flatten_cons] at *
    rw [ih]
    by_cases e : t=k <;> simp [Ribbon.keep,e]

/-- A flattened product of differently labeled blocks is read one block at
a time, preserving their original order. -/
theorem read_product (s : Series A) (t : Series B) (k : T) (v : A × B → T × V) :
    Ribbon.read k ((s.cart t).tab v) =
      (s.tab fun a => Ribbon.read k (t.tab fun b => v (a,b))).flatten := by
  rw [Series.grouped]
  unfold Series.tab
  induction s.explore with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.flatten_cons,read_append,ih]

/-- A suffix of arbitrary extent can be carried intact through a monochrome
class. This identity applies also to an empty suffix enumeration. -/
theorem read_suffix (s : Series A) (t : Series B) (key : A → T) (k : T)
    (v : A × B → V) :
    Ribbon.read k (blob (s.cart t) (fun x => key x.1) v) =
      (Ribbon.read k (blob s key (fun a => t.tab fun b => v (a,b)))).flatten := by
  unfold blob
  rw [read_product]
  unfold Series.tab
  induction s.explore with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.flatten_cons]
    rw [show t.explore.map (fun b => (key a,v (a,b))) =
      (t.explore.map fun b => v (a,b)).map (fun w => (key a,w)) by simp]
    rw [read_constant, ih]
    by_cases e : key a = k <;> simp [Ribbon.read,Ribbon.keep,e]

theorem suffix_lane {s : Series A} {d : Series C} {key : A → T} {tag : C → T}
    (r : Ranger s d key tag) (t : Series B) (v : A × B → V) (k : T) :
    Ribbon.read k (blob (s.cart t) (fun x => key x.1) v) =
      Ribbon.read k (blob (d.cart t) (fun x => tag x.1) (fun x => v (r.run.symm x.1,x.2))) := by
  rw [read_suffix,read_suffix]
  exact congrArg List.flatten (r.lane (fun a => t.tab fun b => v (a,b)) k)

/-- Lift a matching carry lane through an arbitrary unchanged prefix. -/
theorem prefix_lane (l : Series A) (s : Series B) (d : Series C)
    (f : A × B → T × V) (g : A × C → T × V) (k : T)
    (matchLane : ∀ a, Ribbon.read k (s.tab fun b => f (a,b)) =
      Ribbon.read k (d.tab fun c => g (a,c))) :
    Ribbon.read k ((l.cart s).tab f) = Ribbon.read k ((l.cart d).tab g) := by
  rw [read_product,read_product]
  simp only [matchLane]

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMColorBatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed physical command for all finite color partitions

The routing input consists of Boolean source/destination mask pairs followed by
one copy of the source payload stream. The natural class numbers and the
expected destination occur only in the specification.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMColors

open IntegerMultiplication.Code Space

noncomputable abbrev Tagged := List (ℕ × Tree)

structure Rows where
  source : Tagged
  target : Tagged
  lengths : source.length = target.length
  lanes : ∀ k : ℕ, Ribbon.read k source = Ribbon.read k target

noncomputable def taggedMask (k : ℕ) (s : Tagged) := s.map fun z => decide (z.1 = k)

noncomputable def Rows.masks (r : Rows) (k : ℕ) := (taggedMask k r.source, taggedMask k r.target)
noncomputable def Rows.values (r : Rows) := r.source.map Prod.snd
noncomputable def Rows.answer (r : Rows) := r.target.map Prod.snd

/-- The encoded source and destination sizes bound the work of one scan. -/
noncomputable def Rows.volume (r : Rows) := size r.values + size r.answer + 1

structure Batch extends Rows where
  colors : List ℕ
  distinct : colors.Nodup
  covers : ∀ z ∈ target, z.1 ∈ colors

noncomputable def Batch.query (x : Batch) :=
  Tree.fork (send (x.colors.map x.masks)) (send x.values)

noncomputable def Batch.work (x : Batch) := (x.colors.length + 1) * x.volume

end InterchangeROMColors

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMColorLabels
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Typed color masks for the fixed routing command

The mask producer may traverse an annotated list of digit carries. Relabeling
the carries by natural numbers affects only the proof of stable filtering.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMColors

open IntegerMultiplication.Code Space

structure Labeled (A : Type*) [DecidableEq A] where
  source : List (A × Tree)
  target : List (A × Tree)
  lengths : source.length = target.length
  lanes : ∀ k, Ribbon.read k source = Ribbon.read k target
  colors : List A
  distinct : colors.Nodup
  covers : ∀ z ∈ target, z.1 ∈ colors

namespace Labeled

variable {A : Type*} [DecidableEq A]

noncomputable def masks (r : Labeled A) (a : A) :=
  (r.source.map (fun z => decide (z.1 = a)), r.target.map (fun z => decide (z.1 = a)))

noncomputable def query (r : Labeled A) :=
  Tree.fork (send (r.colors.map r.masks)) (send (r.source.map Prod.snd))

noncomputable def answer (r : Labeled A) := send (r.target.map Prod.snd)

noncomputable def work (r : Labeled A) := (r.colors.length + 1) * (size (r.source.map Prod.snd) +
  size (r.target.map Prod.snd) + 1)

noncomputable def relabel (e : A ↪ ℕ) (s : List (A × Tree)) :=
  s.map fun z => (e z.1,z.2)

theorem rekey (e : A ↪ ℕ) (a : A) (s : List (A × Tree)) :
    Ribbon.read (e a) (relabel e s) = Ribbon.read a s := by
  unfold Ribbon.read relabel
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro z _
  by_cases h : z.1 = a <;> simp [Ribbon.keep, e.injective.eq_iff, h]

omit [DecidableEq A] in
theorem missing (e : A ↪ ℕ) (n : ℕ) (h : ∀ a, e a ≠ n) (s : List (A × Tree)) :
    Ribbon.read n (relabel e s) = [] := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    unfold Ribbon.read relabel at ih ⊢
    simp only [List.map_cons, List.flatten_cons, Ribbon.keep, decide_eq_false (h z.1), Bool.cond_false,
      ih, List.nil_append]

/-- An injective coding is sufficient even when some natural color numbers never
occur. The physical masks use the original annotations directly. -/
noncomputable def encode (e : A ↪ ℕ) (r : Labeled A) : Batch where
  source := relabel e r.source
  target := relabel e r.target
  lengths := by simpa only [relabel, List.length_map] using r.lengths
  lanes k := by
    by_cases hx : ∃ a, e a = k
    · obtain ⟨a,rfl⟩ := hx
      simpa only [rekey] using r.lanes a
    · have hn (a : A) : e a ≠ k := fun h => hx ⟨a,h⟩
      simp only [missing e k hn]
  colors := r.colors.map e
  distinct := r.distinct.map e.injective
  covers z hz := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact List.mem_map.mpr ⟨x.1, r.covers _ hx, rfl⟩

@[simp] theorem encode_query (e : A ↪ ℕ) (r : Labeled A) : (encode e r).query = r.query := by
  simp only [Batch.query, query, Rows.masks, Rows.values, encode, taggedMask, relabel,
    List.map_map, Function.comp_def, e.injective.eq_iff]
  rfl

@[simp] theorem encode_answer (e : A ↪ ℕ) (r : Labeled A) :
    send ((encode e r).answer) = r.answer := by
  simp only [Rows.answer, encode, answer, relabel, List.map_map, Function.comp_def]

@[simp] theorem encode_work (e : A ↪ ℕ) (r : Labeled A) : (encode e r).work = r.work := by
  simp only [Batch.work, Rows.volume, Rows.values, Rows.answer, encode, work, relabel,
    List.map_map, List.length_map, Function.comp_def]

end Labeled
end InterchangeROMColors

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressBank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling source and destination mask banks

The same descriptor processor runs on every pair of projections in a
runtime-length catalog. The data stream stays parked during this whole loop.
After the masks have been produced, one fixed stable routing program consumes
the mask bank and the stream.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  InterchangeROMColors Space

variable {D : Type} (desc mask : D → Tree) (cost : D → ℕ)

noncomputable def pairDesc (p : D × D) : Tree := .fork (desc p.1) (desc p.2)
noncomputable def pairMasks (p : D × D) : Tree := .fork (mask p.1) (mask p.2)

/-- Constraints for each computed pair of masks and the native row labels.
The comparison descriptors can carry proofs or data erased from their
physical representation. -/
structure BankInput (D : Type) (mask : D → Tree) where
  rows : Labeled (ℕ × ℕ)
  faces : (ℕ × ℕ) → D × D
  correct : ∀ k ∈ rows.colors, pairMasks mask (faces k) = send (rows.masks k)

namespace BankInput

variable {mask}

noncomputable def configs (x : BankInput D mask) := x.rows.colors.map x.faces

end BankInput
end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMLagEquation
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Directed natural-number congruences for signed address opcodes

Clearing a span's denominator gives two nonnegative affine forms with the
same remainder. A negative width reverses the input digit order by mirroring
its address, which contributes the numerator as a constant offset.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ROMLagEquation

open IntegerMultiplication.Port IntegerMultiplication.Adic

variable {b f : ℕ}

theorem slopes_coprime (s : Span b) (f : ℕ) :
    Nat.Coprime s.top.count (b ^ f) ∧ Nat.Coprime s.down.count (b ^ f) :=
  ⟨s.top.side.pow_right f, s.down.side.pow_right f⟩

theorem clear_den (s : Span b) :
    (s.down.count : Tower b f) * s.land f =
      (if s.neg then -1 else 1 : Tower b f) * s.top.count := by
  have h : s.down.own f * s.fold f = Span.polarity b f s.neg * s.top.own f := by
    rw [mul_comm, Span.fold, mul_assoc, inv_mul_cancel, mul_one]
  cases hs : s.neg <;>
    simpa [Span.land, Span.polarity, hs] using congrArg Units.val h

variable [NeZero b]

theorem width_pos (s : Span b) (h : s.neg = false) (x : Block b f) :
    s.top.count * number x % b ^ f = s.down.count * number (sweep s f x) % b ^ f := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  simp only [Nat.cast_mul, ← idx_nat, inj, ← mul_assoc, clear_den, h,
    Bool.false_eq_true, ite_false, if_false, one_mul]

theorem width_neg (s : Span b) (h : s.neg = true) (x : Block b f) :
    (s.top.count * number x + s.top.count) % b ^ f =
      s.down.count * number (sweep s f (mirror x)) % b ^ f := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  simp only [Nat.cast_add, Nat.cast_mul, ← idx_nat, inj, reflects, ← mul_assoc, clear_den, h,
    ite_true, if_true, neg_one_mul]
  ring

/-- The optional operand is exactly the signed span used when computing the glide offset. -/
theorem gather_index (s : Span b) (c x : Block b f) :
    index b f (glide (Pinpoint.stamp f (some s) * index b f c) x) =
      index b f x + s.land f * index b f c := move_nat _ _

theorem gather_pos (s : Span b) (h : s.neg = false) (c x : Block b f) :
    (s.down.count * number x + s.top.count * number c) % b ^ f =
      s.down.count * number (glide (Pinpoint.stamp f (some s) * index b f c) x) % b ^ f := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  simp only [Nat.cast_add, Nat.cast_mul, ← idx_nat, gather_index, mul_add, ← mul_assoc, clear_den, h,
    Bool.false_eq_true, ite_false, if_false, one_mul]

theorem gather_neg (s : Span b) (h : s.neg = true) (c x : Block b f) :
    s.down.count * number x % b ^ f =
      (s.down.count * number (glide (Pinpoint.stamp f (some s) * index b f c) x) +
        s.top.count * number c) % b ^ f := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  simp only [Nat.cast_add, Nat.cast_mul, ← idx_nat, gather_index, mul_add, ← mul_assoc, clear_den, h,
    ite_true, if_true, neg_one_mul]
  ring

@[simp] theorem gather_none (c x : Block b f) :
    glide (Pinpoint.stamp f (none : Pinpoint b) * index b f c) x = x := by
  apply (index b f).injective
  simp only [move_nat, Pinpoint.none, zero_mul, add_zero]

end ROMLagEquation

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAffineClasses
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Monotone classes of a rational affine address permutation

A fixed high carry on either side converts residue order into ordinary
integer order. This proves stability through an entire addressed field.
The literal mask test computes the carry of the unknown partner without
enumerating the field.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAffineMask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry IntegerMultiplication.Bits
  IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Strip

variable {p f : ℕ}

noncomputable def sourceKey (M : ℕ) (A B : Row ℕ) (c : ℕ) (op : Block p f ≃ Block p f) (x : Block p f) :
    Class ℕ := (stamp A c (number x)/M,stamp B c (number (op x))/M)

noncomputable def destKey (M : ℕ) (A B : Row ℕ) (c : ℕ) (op : Block p f ≃ Block p f) :=
  sourceKey M A B c op ∘ op.symm

/-- The classwise monotonicity only uses positive source slope and
nonnegative destination slope. -/
noncomputable def ranger [NeZero p] (A B : Row ℕ) (c : ℕ) (op : Block p f ≃ Block p f) (pos : 0<A.1)
    (link : ∀ x, stamp A c (number x) % p^f = stamp B c (number (op x)) % p^f) :
    Ranger (line p f) (line p f) (sourceKey (p^f) A B c op) (destKey (p^f) A B c op) where
  run := op
  same x := by simp [destKey]
  spot := number
  next := number
  ps := clean p f
  pt := clean p f
  mono x y h hxy := by
    let M := p^f
    have a : stamp A c (number x)/M = stamp A c (number y)/M := congrArg Prod.fst h
    have b : stamp B c (number (op x))/M = stamp B c (number (op y))/M := congrArg Prod.snd h
    have ax := Nat.mod_add_div (stamp A c (number x)) M
    have ay := Nat.mod_add_div (stamp A c (number y)) M
    have bx := Nat.mod_add_div (stamp B c (number (op x))) M
    have by' := Nat.mod_add_div (stamp B c (number (op y))) M
    rw [a] at ax
    rw [b] at bx
    have lx : _ % M = _ % M := link x
    have ly : _ % M = _ % M := link y
    have gain : stamp A c (number x) < stamp A c (number y) :=
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hxy pos) _
    by_contra! back
    have loss : stamp B c (number (op y)) ≤ stamp B c (number (op x)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ back) _
    omega

noncomputable def encoded (a : Row ℕ) : Row Word := (born a.1,born a.2.1,born a.2.2)

noncomputable def literal (M : ℕ) (A B : Row ℕ) (k : Class ℕ) : Header Word :=
  ((born M,encoded A,encoded B),(born k.1,born k.2))

@[simp] theorem values_encoded (a : Row ℕ) : values (encoded a) = a := by
  simp [encoded,values,birthValue]

theorem inspect_source [NeZero p] (A B : Row ℕ) (c : ℕ) (op : Block p f ≃ Block p f)
    (pos : 0<B.1) (unit : Nat.Coprime (p^f) B.1)
    (link : ∀ x, stamp A c (number x) % p^f = stamp B c (number (op x)) % p^f)
    (x : Block p f) (k : Class ℕ) (wc wx : Word) (hc : value wc=c) (hx : value wx=number x) :
    inspect (literal (p^f) A B k,wc,wx) = decide (sourceKey (p^f) A B c op x = k) := by
  apply Bool.eq_iff_iff.mpr
  simp only [literal,inspect_true,birthValue,values_encoded,hx,hc,decide_eq_true_eq]
  rw [selects_of_pair (Nat.pow_pos (NeZero.pos p)) pos unit (number_lt (op x)) (link x)]
  simp only [sourceKey,Prod.ext_iff]

theorem inspect_dest [NeZero p] (A B : Row ℕ) (c : ℕ) (op : Block p f ≃ Block p f)
    (pos : 0<A.1) (unit : Nat.Coprime (p^f) A.1)
    (link : ∀ x, stamp A c (number x) % p^f = stamp B c (number (op x)) % p^f)
    (y : Block p f) (k : Class ℕ) (wc wy : Word) (hc : value wc=c) (hy : value wy=number y) :
    inspect (literal (p^f) B A k.swap,wc,wy) = decide (destKey (p^f) A B c op y = k) := by
  have eq := (link (op.symm y)).symm
  rw [Equiv.apply_symm_apply] at eq
  apply Bool.eq_iff_iff.mpr
  simp only [literal,inspect_true,birthValue,values_encoded,hy,hc,decide_eq_true_eq,Prod.swap]
  rw [selects_of_pair (Nat.pow_pos (NeZero.pos p)) pos unit (number_lt (op.symm y)) eq]
  simp only [destKey,sourceKey,Function.comp_apply,Equiv.apply_symm_apply,Prod.ext_iff]
  tauto

/-- All possible carries lie in a rectangle independent of the address width. -/
noncomputable def colors (A B : Row ℕ) : List (Class ℕ) :=
  (List.range (A.1+A.2.1+A.2.2+1)).product (List.range (B.1+B.2.1+B.2.2+1))

theorem colors_nodup (A B : Row ℕ) : (colors A B).Nodup :=
  List.Nodup.product List.nodup_range List.nodup_range

theorem carry_bound {M c x : ℕ} (hm : 0<M) (hc : c≤M) (hx : x≤M) (A : Row ℕ) :
    stamp A c x/M ≤ A.1+A.2.1+A.2.2 := by
  have ht : stamp A c x ≤ (A.1+A.2.1+A.2.2)*M := by
    have h1 := Nat.mul_le_mul_left A.1 hx
    have h2 := Nat.mul_le_mul_left A.2.1 hc
    have h3 := Nat.mul_le_mul_left A.2.2 hm
    simp only [Nat.mul_one] at h3
    simp only [stamp,offset,Nat.add_mul]
    omega
  simpa only [Nat.mul_div_cancel _ hm] using Nat.div_le_div_right (c:=M) ht

theorem covers [NeZero p] (A B : Row ℕ) {c : ℕ} (hc : c≤p^f) (op : Block p f ≃ Block p f)
    (x : Block p f) : sourceKey (p^f) A B c op x ∈ colors A B := by
  apply List.mem_product.2
  simp only [List.mem_range]
  exact ⟨Nat.lt_succ_of_le (carry_bound (Nat.pow_pos (NeZero.pos p)) hc (number_lt x).le A),
    Nat.lt_succ_of_le (carry_bound (Nat.pow_pos (NeZero.pos p)) hc (number_lt (op x)).le B)⟩

end InterchangeAffineMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAffineLag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal carry-mask rows for free width and gather instructions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeAffineMask

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry IntegerMultiplication.Bits
  IntegerMultiplication.Port IntegerMultiplication.Adic IntegerMultiplication.Strip

variable {p f : ℕ} [NeZero p]

/-- Native equivalence and the two positive unit slopes agree with the
nonnegative forms consumed by the binary mask program. -/
structure Certified (A B : Row ℕ) (c : ℕ) (op : Block p f ≃ Block p f) : Prop where
  spos : 0 < A.1
  dpos : 0 < B.1
  sunit : Nat.Coprime (p^f) A.1
  dunit : Nat.Coprime (p^f) B.1
  control : c≤p^f
  link (x) : stamp A c (number x) % p^f = stamp B c (number (op x)) % p^f

namespace Certified

variable {A B : Row ℕ} {c : ℕ} {op : Block p f ≃ Block p f}

noncomputable def lanes (h : Certified A B c op) :
    Ranger (line p f) (line p f) (sourceKey (p^f) A B c op) (destKey (p^f) A B c op) :=
  ranger A B c op h.spos h.link

theorem source (h : Certified A B c op) (x : Block p f) (k : Class ℕ) (wc wx : Word)
    (hc : value wc=c) (hx : value wx=number x) :
    inspect (literal (p^f) A B k,wc,wx) = decide (sourceKey (p^f) A B c op x = k) :=
  inspect_source A B c op h.dpos h.dunit h.link x k wc wx hc hx

theorem dest (h : Certified A B c op) (x : Block p f) (k : Class ℕ) (wc wx : Word)
    (hc : value wc=c) (hx : value wx=number x) :
    inspect (literal (p^f) B A k.swap,wc,wx) = decide (destKey (p^f) A B c op x = k) :=
  inspect_dest A B c op h.spos h.sunit h.link x k wc wx hc hx

theorem covered (h : Certified A B c op) (x : Block p f) : destKey (p^f) A B c op x ∈ colors A B :=
  covers A B h.control op (op.symm x)
end Certified

/-- A negative width is preceded by reflection of the selected field. -/
noncomputable def widthRows (neg : Bool) (top down : ℕ) : Row ℕ × Row ℕ :=
  ((top,0,if neg then top else 0),(down,0,0))

end InterchangeAffineMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHaloTypes
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.BinaryHalo.instDecidableOccupied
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

noncomputable abbrev Header := Tally × Tally × Tally × Tally × Tally

noncomputable def Shape.header (s : Shape) : Header := (tally s.P,tally s.D,tally s.G,tally s.E,tally s.B)

end BinaryHalo

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHaloMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.BinaryHalo.instDecidableOccupied
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded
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

noncomputable def full (x : Tally) : Tally × Tally := (x,[])
noncomputable def extended (x y : Tally) : Tally × Tally := (x, (cutLists (x,y)).2)
noncomputable def axes (h : Header) : List (Tally × Tally) :=
  [full h.1, extended h.2.1 h.2.2.2.1, full h.2.2.1, extended h.2.1 h.2.2.2.1, full h.2.2.2.2]

noncomputable def keep (p : Tally × Tally) : List (Tally × Tally) :=
  bif Iter.small (tally 1, p.1 ++ p.2) then [p] else []

noncomputable def prepare (h : Header) := ((axes h).map keep).flatten

theorem prepare_easy : Easy prepare := by
  have hfull : Easy full := by unfold full; fun_prop
  have hext : Easy (fun t : Tally × Tally => extended t.1 t.2) :=
    Easy.fst.pair (easy_cut Easy.identity).sndCompose
  have he : Easy (fun h : Header => extended h.2.1 h.2.2.2.1) :=
    (show Easy (fun h : Header => (h.2.1,h.2.2.2.1)) by fun_prop).compose hext
  have hp : Easy axes := by unfold axes; fun_prop
  have test : Easy (fun p : Tally × Tally => Iter.small (tally 1, p.1 ++ p.2)) :=
    ((Easy.const _).pair Easy.append).compose Iter.small_easy
  have hk : Easy keep := (test.pair Easy.identity).compose
    (Easy.ifst (Easy.const []) (show Easy (fun p : Tally × Tally => [p]) by fun_prop))
  exact hp.compose (hk.mapping.compose Easy.flatten)

theorem prepare_header (s : Shape) : prepare s.header = BoxMask.header (trim s.axes) := by
  have h (xs : List (ℕ × ℕ)) : ((BoxMask.header xs).map keep).flatten = BoxMask.header (trim xs) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : 2 ≤ BoxOrder.total x
      · have ha : 1 < x.1+x.2 := h
        simp [BoxMask.header, trim, keep, Iter.small, BoxMask.encodeCounts, h,ha] at ih ⊢
        exact ih
      · have ha : ¬1 < x.1+x.2 := h
        simp [BoxMask.header, trim, keep, Iter.small, BoxMask.encodeCounts, h,ha] at ih ⊢
        exact ih
  have he : axes s.header = BoxMask.header s.axes := by
    simp [axes,Shape.header,Shape.axes,full,extended,BoxMask.header,BoxMask.encodeCounts,cutLists,tally]
  rw [prepare,he,h]

theorem header_bound {s : Shape} (g : Good s) : size s.header ≤ 10*s.volume+9 := by
  have hi := g.hDE
  have hp : 1 ≤ s.P := g.hP
  have hg : 1 ≤ s.G := g.hG
  have hb : 1 ≤ s.B := g.hB
  have he : 1 ≤ s.E := g.hD.trans_le hi
  have bounds (x : ℕ) (h : x = s.P ∨ x = s.E ∨ x = s.G ∨ x = s.B) : x ≤ s.volume := by
    apply Nat.le_of_dvd (show 0 < s.volume by unfold Shape.volume; positivity)
    rcases h with rfl|rfl|rfl|rfl <;> unfold Shape.volume
    · exact ⟨s.E*s.G*s.E*s.B, by ac_rfl⟩
    · exact ⟨s.P*s.G*s.E*s.B, by ac_rfl⟩
    · exact ⟨s.P*s.E*s.E*s.B, by ac_rfl⟩
    · exact ⟨s.P*s.E*s.G*s.E, by ac_rfl⟩
  have p := bounds _ (.inl rfl)
  have e := bounds _ (.inr (.inl rfl))
  have g := bounds _ (.inr (.inr (.inl rfl)))
  have b := bounds _ (.inr (.inr (.inr rfl)))
  simp only [Shape.header,size_prod,size_tally,tally_length]
  omega

end BinaryHalo

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHalo
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.BinaryHalo.instDecidableOccupied
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform linear-space register commands for five-axis padding and cropping -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BinaryHalo

open IntegerMultiplication Code CommonRegisters Space BoxMaskedRecords

/-- Trees represent arbitrary encoded records. The filling record is on the input
and may depend on the size of the payload lanes. -/
structure Packet where
  shape : Shape
  good : Good shape
  width : ℕ
  rows : List Tree
  fill : Tree
  length_le : rows.length ≤ shape.volume
  sized : ∀ x ∈ rows, size x ≤ width
  fill_sized : size fill ≤ width

noncomputable def cost (q : Packet) := scanVolume q.shape.volume q.width

noncomputable def input (grow : Bool) (q : Packet) : Tree :=
  if grow then send (q.shape.header, q.rows, q.fill) else send (q.shape.header, q.rows)

noncomputable def output (grow : Bool) (q : Packet) : Tree :=
  if grow then send (expandWith (q.shape.mask,q.rows,q.fill)) else send (compress (.atom false) (q.shape.mask,q.rows))

theorem le_cost (q : Packet) : q.shape.volume ≤ cost q := by
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

open _root_.OAI.Computability.NearSquareRoot.BinaryHalo (header_bound)
open _root_.OAI.Computability.NearSquareRoot.BoxMaskedRecords (rows_size)

/-- The header, records and supplied filling record all fit an absolute multiple
of the charged volume. This absorbs the input term in the physical fence. -/
theorem input_count_le (q : Packet) (grow : Bool) : (input grow q).count ≤ 16*(cost q + 1) := by
  have hs := header_bound q.good
  have hr := rows_size q.rows q.width q.sized
  have hf := q.fill_sized
  have hw : q.width+1 ≤ cost q := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have vol := le_cost q
  have hl : q.rows.length * (q.width+1) ≤ cost q :=
    Nat.mul_le_mul_right _ (q.length_le.trans (Nat.le_succ _))
  cases grow
  · change size (q.shape.header,q.rows) ≤ _
    change size q.shape.header + size q.rows + 1 ≤ _
    omega
  · change size (q.shape.header,q.rows,q.fill) ≤ _
    change size q.shape.header + (size q.rows + size q.fill + 1) + 1 ≤ _
    omega

end BinaryHalo

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHaloOrdinals
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair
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

theorem expandWith_eq {A : Type} (m : List Bool) (rows : List A) (pad : A)
    (h : m.count true = rows.length) : expandWith (m, rows, pad) = expand pad (m, rows) := by
  let xs := m.zip (expand pad (m,rows))
  have hx : xs.map Prod.fst = m := by simp [xs,List.map_fst_zip]
  have hy : xs.map Prod.snd = expand pad (m,rows) := by simp [xs,List.map_snd_zip]
  have hc := compress_tagged pad xs
  rw [hx,hy,compress_expand _ _ _ _ h] at hc
  rw [←hx, hc, expandWith_tagged, expand_tagged]

theorem expandWith_stream {s : Shape} (h : s.D ≤ s.E) {A : Type} (pad : A) (f : Addr s s.D → A) :
    expandWith (s.mask,stream f,pad) = stream (padded pad f) := by
  rw [expandWith_eq _ _ _ (by simp [stream,Shape.denseVolume])]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < s.volume
  · let x := (rank s s.E).symm ⟨i,hi⟩
    have he : (rank s s.E x).val = i := by simp [x]
    rw [←he,stream_get]
    have hb : (rank s s.E x).val < s.mask.length := by rw [mask_length s h]; exact (rank s s.E x).isLt
    rw [get_expand _ _ _ _ hb]
    have hm := mask_at s h x
    rw [List.getElem?_eq_getElem hb, Option.some.injEq] at hm
    by_cases hx : occupied x
    · simp [hm.mpr hx, ordinal_at s h x hx, stream_get, padded, hx]
    · have hz : s.mask[(rank s s.E x).val] = false := Bool.eq_false_iff.mpr (fun ht => hx (hm.mp ht))
      simp [hz,padded,hx]
  · have e := Nat.le_of_not_gt hi
    rw [List.getElem?_eq_none (by simpa only [length_expand, mask_length s h] using e),
      List.getElem?_eq_none (by simpa only [stream,List.length_ofFn, Shape.volume] using e)]

/-- Cropping depends only on the entries whose validity bit is set. -/
theorem compress_congr {A : Type} (pad : A) (m : List Bool) {n : ℕ} (hn : n = m.length)
    (g g' : Fin n → A) (he : ∀ i : Fin n, m[i.val]? = some true → g i = g' i) :
    compress pad (m,List.ofFn g) = compress pad (m,List.ofFn g') := by
  let test (i : Fin n) := m[i.val]?.getD false
  let tags (f : Fin n → A) := (List.finRange n).map (fun i => (test i,f i))
  have fst (f : Fin n → A) : (tags f).map Prod.fst = m := by
    apply List.ext_getElem
    · simp [tags,hn]
    · intro i _ hi
      simp [tags,test,List.getElem?_eq_getElem hi]
  have snd (f : Fin n → A) : (tags f).map Prod.snd = List.ofFn f := by
    simp [tags,List.ofFn_eq_map,Function.comp_def]
  have hc (f : Fin n → A) := compress_tagged pad (tags f)
  simp only [fst,snd] at hc
  rw [hc,hc]
  simp only [selected,tags,List.filter_map,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i hi
  have h := (List.mem_filter.mp hi).2
  change m[i.val]?.getD false = true at h
  have hi' : i.val < m.length := hn ▸ i.isLt
  apply he
  rw [List.getElem?_eq_getElem hi'] at h ⊢
  exact congrArg some h

/-- Extraction from any padded array reads its compact subarray in lexicographic order. -/
theorem compress_stream {s : Shape} (h : s.D ≤ s.E) {A : Type} (pad : A) (g : Addr s s.E → A) :
    compress pad (s.mask, stream g) = stream (g ∘ embed h) := by
  let f := g ∘ embed h
  change _ = stream f
  have hc : s.mask.count true = (stream f).length := by simp [stream,Shape.denseVolume]
  calc
    _ = compress pad (s.mask, stream (padded pad f)) := by
      apply compress_congr pad s.mask (mask_length s h).symm
      intro i hi
      let x := (rank s s.E).symm i
      have hx : occupied x := (mask_at s h x).mp (by
        rw [show rank s s.E x = i from (rank s s.E).apply_symm_apply i]
        exact hi)
      change g x = padded pad f x
      simp only [padded,hx,↓reduceDIte]
      rfl
    _ = _ := by rw [← expandWith_stream h pad f, expandWith_eq _ _ _ hc, compress_expand _ _ _ _ hc]

open IntegerMultiplication.Strip

noncomputable def series (s : Shape) (w : ℕ) : Series (Addr s w) :=
  (Series.natural s.P).cart ((Series.natural w).cart ((Series.natural s.G).cart
    ((Series.natural w).cart (Series.natural s.B))))

noncomputable def Lexical {A : Type} {n : ℕ} (S : Series A) (e : A ≃ Fin n) :=
  ∀ {B : Type} (f : A → B), S.tab f = List.ofFn (f ∘ e.symm)

theorem lexicalNat (n : ℕ) : Lexical (Series.natural n) (Equiv.refl _) := by
  intro B f
  simp [Series.natural, Series.tab, Series.fixed,List.ofFn_eq_map]

theorem lexicalCart {A : Type} {n : ℕ} (p : ℕ) {S : Series A} {e : A ≃ Fin n}
    (h : Lexical S e) : Lexical ((Series.natural p).cart S)
      (((Equiv.refl _).prodCongr e).trans finProdFinEquiv) := by
  intro B f
  rw [Series.grouped, lexicalNat p, List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  change S.tab (fun a => f (i,a)) = _
  rw [h]
  apply congrArg List.ofFn
  funext j
  change f (i,e.symm j) = f (((Equiv.refl _).prodCongr e).symm (finProdFinEquiv.symm _))
  have hj : i.val*n+j.val < p*n := by
    simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using (finProdFinEquiv (i,j)).isLt
  have hi : (⟨i.val*n+j.val,hj⟩ : Fin (p*n)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    dsimp
    ac_rfl
  rw [hi, Equiv.symm_apply_apply]
  rfl

/-- The five natural tape-order enumerations serialize records by the mixed-radix address. -/
theorem series_tab {s : Shape} {w : ℕ} {A : Type} (f : Addr s w → A) :
    (series s w).tab f = stream f := by
  let hn : s.P*(w*(s.G*(w*s.B)))=s.P*w*s.G*w*s.B := by ac_rfl
  have h := lexicalCart s.P (lexicalCart w (lexicalCart s.G (lexicalCart w (lexicalNat s.B)))) f
  exact h.trans (List.ofFn_congr hn _)
end BinaryHalo

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSlots
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true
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

/-- Physical embedding of the `C ⊕ R² ⊕ E` coordinates, in that order. -/
noncomputable def active (hce : c + e = a) (j : Fin m) (i : Fin (c + (2 + e))) :
    Spot (Fin (a + m + a)) :=
  if h : i.val < c then (false, ⟨i.val, by omega⟩)
  else if h₁ : i.val = c then (false, mainRank a j)
  else if h₂ : i.val = c + 1 then (true, mainRank a j)
  else (true, lateReserve hce ⟨i.val - (c + 2), by omega⟩)

noncomputable def physicalIndex {n : ℕ} (u : Spot (Fin n)) : ℕ :=
  (if u.1 then n else 0) + u.2.val

theorem active_strictMono (hce : c + e = a) (j : Fin m) :
    StrictMono (fun i => physicalIndex (active hce j i)) := by
  intro i k hik
  have hik' : i.val < k.val := hik
  have hj := j.isLt
  change physicalIndex (active hce j i) < physicalIndex (active hce j k)
  unfold active
  split_ifs <;> simp [physicalIndex, mainRank, lateReserve] <;> omega

theorem active_injective (hce : c + e = a) (j : Fin m) :
    Function.Injective (active hce j) :=
  fun _ _ h => (active_strictMono hce j).injective (congrArg physicalIndex h)

theorem active_first (hce : c + e = a) (j : Fin m) :
    active hce j ⟨c, by omega⟩ = (false, mainRank a j) := by simp [active]

theorem active_second (hce : c + e = a) (j : Fin m) :
    active hce j ⟨c+1, by omega⟩ = (true, mainRank a j) := by simp [active]

end InterchangeSlots

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSpectralRequest
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The recursive request of a spectral coordinate pass

A view of the two chosen fields exposes the ordinary two-field input to the
recursive interchange. Its prefix, gap and suffix are computed from the parent
header, while the view preserves the byte order of the original row.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeSpectralRequest

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port
  IntegerMultiplication.Adic IntegerMultiplication.Loom

variable {I J : Type} [DecidableEq J] {b n : ℕ}
    (ord : J ≃ Fin n) (P G B : I → Dims.Tape) (f : I → ℕ) (j : J)

variable {R : Type} [CommRing R]

/-- Numerical field labels index the occupied address cells in increasing order. -/
noncomputable def fieldRank (b f : ℕ) [NeZero b] : Block b f ≃ Fin (b^f) :=
  Equiv.ofBijective (fun a => ⟨number a, number_lt a⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => number_inj _ _ (congrArg Fin.val h), by rw [Adic.count, Fintype.card_fin]⟩)

@[simp] theorem number_rank_symm {b f : ℕ} [NeZero b] (k : Fin (b^f)) :
    number ((fieldRank b f).symm k) = k.val :=
  congrArg Fin.val ((fieldRank b f).apply_symm_apply k)

end InterchangeSpectralRequest

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeStageLift
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen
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

noncomputable def view (s : I ↪ Spot J) (x : Duplex J R) : I → R := fun i => hear x (s i)

noncomputable def duplexOf (f : Spot J → R) : Duplex J R :=
  (fun j => f (false,j), fun j => f (true,j))

theorem hear_duplexOf (f : Spot J → R) (u : Spot J) :
    hear (duplexOf f) u = f u := by
  rcases u with ⟨_ | _, j⟩ <;> rfl

/-- Perform a change on the selected fields, keeping the other fields at their
original positions. -/
noncomputable def update (s : I ↪ Spot J) (F : (I → R) → I → R) (x : Duplex J R) :
    Duplex J R := by
  classical
  exact duplexOf fun u => if h : ∃ i, s i = u then F (view s x) h.choose else hear x u

@[simp] theorem update_selected (s : I ↪ Spot J) (F : (I → R) → I → R) (x : Duplex J R) (i : I) :
    hear (update s F x) (s i) = F (view s x) i := by
  classical
  have h : ∃ i', s i' = s i := ⟨i, rfl⟩
  rw [update, hear_duplexOf, dite_eq_left h, s.injective h.choose_spec]

@[simp] theorem view_update (s : I ↪ Spot J) (F : (I → R) → I → R) (x : Duplex J R) :
    view s (update s F x) = F (view s x) := funext (update_selected s F x)

theorem update_outside (s : I ↪ Spot J) (F : (I → R) → I → R) (x : Duplex J R) (u : Spot J)
    (hu : ∀ i, u ≠ s i) : hear (update s F x) u = hear x u := by
  classical
  exact (hear_duplexOf _ _).trans (dite_eq_right (fun ⟨i,hi⟩ => hu i hi.symm))

end InterchangeStageLift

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

theorem even_child_normalization (h : ℕ) :
    (w : ℂ)^(2*h) = (2 : ℂ)⁻¹ ^ h := by rw [pow_mul, normalization_pair]

end
end KernelNormalization

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelColumn
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

variable {A f K : ℕ}

noncomputable def wordMatrix (w : Word A) : BinaryMatrix A := (w.map gateMatrix).prod

theorem exists_word (M : BinaryMatrix A) (hM : M.det ≠ 0) :
    ∃ w : Word A, wordMatrix w = M := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero (n := Fin A) (𝕜 := ZMod 2)
    (fun N => ∃ w : Word A, wordMatrix w = N) M hM ?_ ?_ ?_
  · intro d hd
    refine ⟨[], ?_⟩
    rw [Matrix.det_diagonal] at hd
    have h₁ (i : Fin A) : d i = 1 := by
      have h₀ : d i ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ i)
      have hbit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      exact (hbit _).resolve_left h₀
    simp [wordMatrix, funext h₁]
  · rintro ⟨i,j,hij,c⟩
    have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hc c with rfl | rfl
    · exact ⟨[], by simp [wordMatrix]⟩
    · exact ⟨[(i,j)], by simp [wordMatrix, gateMatrix, hij]⟩
  · rintro B C _ _ ⟨w,rfl⟩ ⟨v,rfl⟩
    exact ⟨w ++ v, by simp [wordMatrix]⟩

noncomputable def decodeWord (A n : ℕ) : Word A :=
  (Encodable.decode (α := Word A) n).getD []

theorem search_terminates (M : BinaryMatrix A) (hM : M.det ≠ 0) :
    ∃ n, wordMatrix (decodeWord A n) = M := by
  obtain ⟨w, hw⟩ := exists_word M hM
  exact ⟨Encodable.encode w, by simpa [decodeWord] using hw⟩

/-- A terminating enumeration of finite XOR programs for the fixed matrix. -/
noncomputable def compile (M : BinaryMatrix A) (hM : M.det ≠ 0) : Word A :=
  decodeWord A (Nat.find (search_terminates M hM))

theorem wordMatrix_compile (M : BinaryMatrix A) (hM : M.det ≠ 0) :
    wordMatrix (compile M hM) = M :=
  Nat.find_spec (search_terminates M hM)

end KernelColumn

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMonomial
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.BinaryQuery.chirp_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.halves_swap _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_twice _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_convertBank _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_route _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable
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

variable {A : ℕ}

theorem implements_identity : Implements (identity (A := A)) 1 := by
  intro h
  rw [lift_one]
  ext y x
  change (algebraMap ℚ ℂ) (if x = y then value (1,0) else 0) = _
  by_cases e : x = y
  · subst x; simp [value]
  · simp [e, Ne.symm e]

theorem lift_push (h : ℕ) (u : Bits A → Bits A) (y x : Addr A h) :
    lift h (pushAddress u) y x =
      if expose h y = u ∘ expose h x then 1 else 0 := by
  change (∏ t, if expose h y t = u (expose h x t) then (1 : ℂ) else 0) = _
  by_cases e : expose h y = u ∘ expose h x
  · simp [e]
  · obtain ⟨t,ht⟩ := Function.ne_iff.mp e
    simp only [e, ↓reduceIte]
    exact prod_eq_zero (mem_univ t) (by simpa [Function.comp_apply] using ht)

theorem implements_xor (g : Fin A × Fin A) :
    Implements (Plan.xor g) (pushAddress (KernelColumn.gateMatrix g).mulVec) := by
  intro h
  ext y x
  rw [lift_push]
  have eqv : expose h y = (KernelColumn.gateMatrix g).mulVec ∘ expose h x ↔
      y = xorColumn g ∘ x := by
    have E : expose h (xorColumn g ∘ x) = (KernelColumn.gateMatrix g).mulVec ∘ expose h x := by
      funext ⟨c,t⟩ a
      let v : KernelColumn.Address A h 2 := fun a c t => x c a t
      simpa [expose, xorColumn, KernelColumn.pass, v] using
        congrFun (KernelColumn.pass_at g t v c) a
    rw [← E]
    exact (expose h).injective.eq_iff
  change (algebraMap ℚ ℂ) (if y = xorColumn g ∘ x then 1 else 0) = _
  simp only [eqv]
  split <;> simp

noncomputable def reindexWord (w : KernelColumn.Word A) : Plan A 1 1 :=
  w.foldr (fun g tail => .seq (.xor g) tail) identity

theorem calls_reindexWord (w : KernelColumn.Word A) : (reindexWord w).calls = 0 := by
  induction w with
  | nil => rfl
  | cons g w ih => change 0 + (reindexWord w).calls = _; omega

theorem implements_reindexWord (w : KernelColumn.Word A) :
    Implements (reindexWord w) (pushAddress (KernelColumn.wordMatrix w).mulVec) := by
  induction w with
  | nil =>
    have he : pushAddress (KernelColumn.wordMatrix ([] : KernelColumn.Word A)).mulVec = 1 := by
      ext y x
      change (if y = (1 : KernelColumn.BinaryMatrix A).mulVec x then (1 : ℂ) else 0) = _
      simp [Matrix.one_apply]
    rw [he]
    exact implements_identity
  | cons g w ih =>
    have he : (KernelColumn.wordMatrix (g::w)).mulVec =
        (KernelColumn.gateMatrix g).mulVec ∘ (KernelColumn.wordMatrix w).mulVec :=
      funext (fun x => (Matrix.mulVec_mulVec x _ _).symm)
    rw [he, pushAddress_comp]
    exact (implements_xor g).seq ih

/-- Simultaneously implement a coordinate change, with no child calls. -/
theorem reindex_linear (e : Bits A ≃ₗ[ZMod 2] Bits A) :
    ∃ p : Plan A 1 1, p.calls = 0 ∧ Implements p (pushAddress e) := by
  let M := e.toLinearMap.toMatrix'
  have hM : M.det ≠ 0 := by
    apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply LinearMap.isUnit_toMatrix'_iff.mpr
    exact ⟨⟨e.toLinearMap, e.symm.toLinearMap, by ext; simp, by ext; simp⟩, rfl⟩
  let w := KernelColumn.compile M hM
  refine ⟨reindexWord w, calls_reindexWord _, ?_⟩
  have hs := implements_reindexWord w
  have hm : KernelColumn.wordMatrix w = M := KernelColumn.wordMatrix_compile _ _
  rw [hm] at hs
  have E : M.mulVec = ⇑e := funext (fun x => LinearMap.toMatrix'_mulVec _ _)
  simpa only [E] using hs

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelBinaryQueries
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.BinaryQuery.chirp_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.halves_swap _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_twice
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

/-- The ordered query product on the physical column has the full normalized
quadratic Fourier-inversion kernel. -/
theorem product_entry {m u : ℕ} (hm : m ≡ 1 [MOD 2]) (y x : Bits (Arity m u)) :
    (List.ofFn (query (u:=u))).prod y x =
      primeTupleKernelRing binaryRoot (halves m u x).1 (halves m u x).2 (halves m u y).1 (halves m u y).2 := by
  let q (j : Fin m) := primeSpectrumQuery binaryRoot (exponent (u:=u) j)
  have distrib (l : List (Module.End ℂ (Paired m u → ℂ))) :
      (l.map (fun z => localize z)).prod = localize l.prod := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.prod_cons, map_mul, ih]
  have eq : (List.ofFn (query (m:=m) (u:=u))).prod = localize (List.ofFn q).prod := by
    have tr := distrib (List.ofFn q)
    rw [List.map_ofFn] at tr
    exact tr
  rw [eq, localize_apply]
  exact congrFun (congrFun (primeSpectrumQuery_prod_matrix (C:=Fin 1) (U:=Fin u) binaryRoot hm)
    (halves m u y)) (halves m u x)

end
end BinaryQuery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelBinaryQueryChart
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The active coordinates and spectators of a binary column query -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BinaryQuery
open OAI.LinearAlgebra.FiniteFourier KernelPass KernelNormalization Matrix
noncomputable section

variable {E : Type} [AddCommGroup E] [Module (ZMod 2) E] {m u : ℕ}

noncomputable def physicalChart (j : Fin (m+1)) (p q : E ≃ ZMod 2 × (Fin u → ZMod 2)) :
    Bits (Arity (m+1) u) ≃ ((Fin 1 → E) × (Fin 1 → E)) × EndpointDigitPairs (Fin 1) (Fin m) (ZMod 2) :=
  (halves (m+1) u).trans (endpointDigitCurry.trans (endpointQueryPhysicalChart j p q))

end
end BinaryQuery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassFrequency
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

theorem pairEntry_mul_self : pairWalsh * pairWalsh = 1 := by
  let e := finTwoArrowEquiv (ZMod 2)
  apply (Matrix.reindexRingEquiv ℚ e).injective
  rw [map_mul, map_one]
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change (∑ b : Fin 2, ∑ c : Fin 2, _) = _
  simp only [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [e, Matrix.reindexRingEquiv, Matrix.reindexAddEquiv, Matrix.reindex, Matrix.submatrix,
      finTwoArrowEquiv, pairWalsh, pairEntry, Matrix.one_apply] <;> simp +decide <;> norm_num

theorem walshMatrix_mul_self (A h : ℕ) : walshMatrix A h * walshMatrix A h = 1 := by
  have hc : columnWalsh A * columnWalsh A = 1 := by
    rw [columnWalsh, ← tensorMatrix_mul (fun _ : Fin A => pairWalsh) (fun _ : Fin A => pairWalsh)]
    simp only [pairEntry_mul_self, tensorMatrix_one]
  rw [walshMatrix, ← tensorMatrix_mul]
  simp only [hc, tensorMatrix_one]

end KernelPass.Plan

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelBinaryQuerySigns
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

theorem swapped_axis (y x : Bits (Arity m u)) :
    walshColumn (Arity m u) (swapHalves m u y) x = (2 : ℂ)⁻¹ ^ (m+u) *
      character (∑ a, ((halves m u x).1 a * (halves m u y).2 a + (halves m u x).2 a * (halves m u y).1 a)) := by
  unfold walshColumn
  rw [axis_character, ← dot_halves, primeSpectrumPair_comm, primeSpectrumPair, halves_swap]
  congr 1
  simpa only [two_mul, Arity] using even_child_normalization (m+u)

theorem product_eq_signed {m u : ℕ} (hm : m ≡ 1 [MOD 2]) :
    (List.ofFn (query (m:=m) (u:=u))).prod =
      chirp m u * (pushAddress (swapHalves m u) * walshColumn (Arity m u)) * chirp m u := by
  ext y x
  rw [product_entry hm, primeTupleKernelRing_eq_fourierPhase, chirp, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have sw (z : Bits (Arity m u)) : y = swapHalves m u z ↔ z = swapHalves m u y := by
    constructor <;> rintro rfl <;> simp
  rw [Matrix.mul_apply]
  simp only [pushAddress, sw, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, if_true]
  rw [swapped_axis]
  simp only [Index, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Nat.one_mul, Nat.cast_ofNat, invOf_eq_inv, Function.comp_apply, phaseBit, character]
  ring

/-- Two local signs and a single wire permutation recover the normalized
Walsh column matrix from the product of the queries. -/
theorem recover {m u : ℕ} (hm : m ≡ 1 [MOD 2]) :
    walshColumn (Arity m u) = pushAddress (swapHalves m u) * chirp m u *
      (List.ofFn (query (m:=m) (u:=u))).prod * chirp m u := by
  rw [product_eq_signed hm]
  simp only [mul_assoc, chirp_sq, mul_one]
  simp only [← mul_assoc, chirp_sq, swap_sq, one_mul]

end
end BinaryQuery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassFactors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.BinaryQuery.chirp_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.halves_swap _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_twice _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable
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

theorem implements_sign (φ : Bits A → ZMod 2) :
    Implements (signPass φ) (diagonal fun v => character (φ v)) := by
  intro h
  ext y x
  let chi (x : Addr A h) := ∑ c, (φ (letterAt (x c) 0) + φ (letterAt (x c) 1))
  have eval : oneRow ((signPass φ).eval h) y x =
      if x = y then (if chi x = 0 then (1 : ℚ) else -1) else 0 := by
    change (if x = y then value (if (∑ c, fun _ : Fin 1 =>
      φ (letterAt (x c) 0) + φ (letterAt (x c) 1)) 0 = 0 then (1,0) else (-1,0)) else 0) = _
    simp only [Finset.sum_apply, chi]
    split_ifs <;> norm_num [value]
  rw [Matrix.map_apply,eval, lift, tensorMatrix_diagonal]
  by_cases e : x = y
  · subst y
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq, ↓reduceIte]
    have E : (∑ t : Fin h × Fin 2, φ ((expose h) x t)) = chi x := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      rfl
    change _ = ∏ t : Fin h × Fin 2, OAI.LinearAlgebra.FiniteFourier.digitPhase binaryRoot (φ ((expose h) x t))
    rw [← OAI.LinearAlgebra.FiniteFourier.digitPhase_sum, E]
    change _ = character (chi x)
    rw [character_if]
    split <;> norm_num
  · have hn : (expose h) y ≠ (expose h) x := fun t => e (Equiv.injective _ t.symm)
    simp [e, hn]

end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelBinaryQueryLift
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

/-- The signs at the endpoints and the exchange of the two halves all use zero
recursive calls. The result supplies the two outer passes around a repaired
product on any number of independent rows. -/
theorem outer_passes (m u : ℕ) :
    ∃ front back : Plan (Arity m u) 1 1,
      front.calls = 0 ∧ back.calls = 0 ∧ Implements front (chirp m u) ∧
      Implements back (pushAddress (swapHalves m u) * chirp m u) := by
  obtain ⟨swap, hc, hi⟩ := reindex_linear (swapHalves m u)
  let sign := signPass (phaseBit (m:=m) (u:=u))
  have correct : Implements sign (chirp m u) := implements_sign phaseBit
  exact ⟨sign, swap.seq sign, rfl, by change swap.calls + 0 = 0; omega, correct, hi.seq correct⟩

/-- Normalized full-width spectral intertwining in the rational physical bank. -/
theorem packed_diagonalizes {m u : ℕ} (h : ℕ) (j : Fin m) :
    (Plan.walshMatrix (Arity m u) h).map (algebraMap ℚ ℂ) * lift h (query (u:=u) j) =
      lift h (Matrix.diagonal fun ω => character (exponent j (halves m u ω))) *
      (Plan.walshMatrix (Arity m u) h).map (algebraMap ℚ ℂ) := by
  rw [← lift_walsh, ← lift_mul, diagonalizes, lift_mul]

end
end BinaryQuery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassRational
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def rationalLift {A : ℕ} (h : ℕ) (M : Local A) := (lift h M).map rationalPart

end
end KernelPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelBinaryQueryRational
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rational query action on the full compiled frequency row -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BinaryQuery
open OAI.LinearAlgebra.FiniteFourier KernelPass KernelNormalization Matrix Finset
noncomputable section

/-- Each paired column contributes two ordinary exponents. Adding the test
over the physical columns computes all the labels for the repair table. -/
noncomputable def test (m u : ℕ) (c : Column (Arity m u)) (j : Fin m) : ZMod 2 :=
  ∑ t : Fin 2, exponent j (halves m u (letterAt c t))

variable {m u h : ℕ}

/-- Tensoring the diagonal signs multiplies their two-bit column contributions. -/
theorem packed_signature (j : Fin m) :
    lift h (diagonal fun ω => character (exponent j (halves m u ω))) =
      (diagonal (fun y : Addr (Arity m u) h => (-1 : ℚ)^((∑ t, test m u (y t)) j).val)).map
        (algebraMap ℚ ℂ) := by
  ext y x
  change (∏ k, diagonal (fun ω => character (exponent j (halves m u ω))) (expose h y k) (expose h x k)) = _
  by_cases e : y = x
  · subst x
    rw [Matrix.map_apply, diagonal_apply_eq]
    simp only [diagonal_apply_eq, character]
    rw [← digitPhase_sum, Fintype.sum_prod_type]
    simp only [Finset.sum_apply, test, digitPhase_apply, map_pow, map_neg, map_one]
    rfl
  · have notEq : expose h y ≠ expose h x := fun d => e ((expose h).injective d)
    obtain ⟨k, hk⟩ := Function.ne_iff.mp notEq
    rw [Matrix.map_apply, diagonal_apply_ne _ e, map_zero]
    exact prod_eq_zero (mem_univ k) (diagonal_apply_ne _ hk)

/-- The rational restriction is exact: it is the conjugate of the rational
sign diagonal by the self-inverse physical Walsh transform. -/
theorem rational_query (j : Fin m) : rationalLift h (query (u:=u) j) =
    Plan.walshMatrix (Arity m u) h *
      diagonal (fun y : Addr (Arity m u) h => (-1 : ℚ)^((∑ t, test m u (y t)) j).val) *
      Plan.walshMatrix (Arity m u) h := by
  let F := Plan.walshMatrix (Arity m u) h
  let D := diagonal (fun y : Addr (Arity m u) h => (-1 : ℚ)^((∑ t, test m u (y t)) j).val)
  let map := algebraMap ℚ ℂ
  have eq := packed_diagonalizes (u:=u) h j
  rw [packed_signature] at eq
  change F.map map * lift h (query (u:=u) j) = D.map map * F.map map at eq
  have FF : F.map map * F.map map = 1 := by
    rw [← Matrix.map_mul, Plan.walshMatrix_mul_self, Matrix.map_one _ (map_zero map) (map_one map)]
  have rat : lift h (query (u:=u) j) = (F*D*F).map map := by
    have z := congrArg (F.map map * ·) eq
    simpa only [Matrix.map_mul, ← mul_assoc, FF, one_mul] using z
  ext y x
  change rationalPart (lift h (query (u:=u) j) y x) = _
  rw [rat, Matrix.map_apply, rationalPart_cast]

theorem rational_diagonalizes (j : Fin m) :
    Plan.walshMatrix (Arity m u) h * rationalLift h (query (u:=u) j) =
      diagonal (fun y : Addr (Arity m u) h => (-1 : ℚ)^((∑ t, test m u (y t)) j).val) *
        Plan.walshMatrix (Arity m u) h := by
  rw [rational_query, ← mul_assoc, ← mul_assoc, Plan.walshMatrix_mul_self, one_mul]

theorem rational_frequency (j : Fin m) (v : Addr (Arity m u) h → ℚ) (y : Addr (Arity m u) h) :
    (Plan.walshMatrix (Arity m u) h *ᵥ (rationalLift h (query (u:=u) j) *ᵥ v)) y =
      (-1 : ℚ)^((∑ t, test m u (y t)) j).val * (Plan.walshMatrix (Arity m u) h *ᵥ v) y := by
  rw [Matrix.mulVec_mulVec, rational_diagonalizes, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

/-- The full repaired product on arbitrary paired widths is conjugate to the
single rational product-of-signs diagonal of the frequency table. -/
theorem product_kernel (m u h : ℕ) :
    (Plan.walshMatrix (Arity m u) h *
      diagonal (fun y : Addr (Arity m u) h => ∏ j : Fin m, (-1 : ℚ)^((∑ c, test m u (y c)) j).val) *
      Plan.walshMatrix (Arity m u) h).map (algebraMap ℚ ℂ) =
        lift h (List.ofFn (query (m:=m) (u:=u))).prod := by
  let F := Plan.walshMatrix (Arity m u) h
  let c := algebraMap ℚ ℂ
  let v (j : Fin m) (y : Addr (Arity m u) h) := (-1 : ℚ)^((∑ t, test m u (y t)) j).val
  let D (l : List (Fin m)) := diagonal (fun y => (l.map (fun j => v j y)).prod)
  have go (l : List (Fin m)) :
      F.map c * lift h (l.map (query (u:=u))).prod = (D l).map c * F.map c := by
    induction l with
    | nil =>
      have done : D [] = 1 := by ext y x; simp [D, Matrix.one_apply]
      simp [done]
    | cons j l ih =>
      have ds : D (j::l) = diagonal (v j) * D l := by
        dsimp only [D]
        rw [diagonal_mul_diagonal]
        rfl
      have eq := packed_diagonalizes (u:=u) h j
      rw [packed_signature] at eq
      change F.map c * lift h (query (u:=u) j) = (diagonal (v j)).map c * F.map c at eq
      simp only [List.map_cons, List.prod_cons, lift_mul, ds, Matrix.map_mul]
      rw [← mul_assoc, eq, mul_assoc, ih, ← mul_assoc]
  have EE : F.map c * F.map c = 1 := by
    rw [← Matrix.map_mul, Plan.walshMatrix_mul_self, Matrix.map_one _ (map_zero c) (map_one c)]
  have endeq := congrArg (F.map c * ·) (go (List.ofFn id))
  have eqD : D (List.ofFn id) = diagonal (fun y => ∏ j, v j y) := by
    simp [D,List.map_ofFn, List.prod_ofFn]
  rw [eqD] at endeq
  simpa only [Matrix.map_mul, ← mul_assoc, EE, one_mul, List.map_ofFn, Function.comp_id, F, c, v]
    using endeq.symm

end
end BinaryQuery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelBinaryQueryTransfer
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The diagonal geometry block is the physical binary query -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BinaryQuery
open OAI.LinearAlgebra.FiniteFourier KernelPass KernelNormalization Matrix
noncomputable section

noncomputable abbrev physical (m u : ℕ) := splitLinear m u

end
end BinaryQuery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassChargedChart
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.BinaryQuery.chirp_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.halves_swap _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_sq _root_.OAI.Computability.NearSquareRoot.BinaryQuery.swap_twice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary linear coordinates of the active kernel and its spectators

The physical coordinates select one distinguished pair and all auxiliary
positions. The paired bases act linearly on that active part. The remaining
distinguished coordinates retain their common order for every query.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BinaryQuery

open OAI.LinearAlgebra.FiniteFourier KernelPass Matrix
noncomputable section

variable {E : Type} [AddCommGroup E] [Module (ZMod 2) E] {m u : ℕ}

noncomputable def active (j : Fin (m+1)) (z : Index (m+1) u → ZMod 2) (c : Fin 1) :
    ZMod 2 × (Fin u → ZMod 2) := (z (c, .inl j), fun a => z (c, .inr a))

/-- The linear map underlying the ordinary physical chart of a binary query. -/
noncomputable def physicalLinear (j : Fin (m+1)) (p q : E ≃ₗ[ZMod 2] ZMod 2 × (Fin u → ZMod 2)) :
    Bits (Arity (m+1) u) ≃ₗ[ZMod 2] ((Fin 1 → E) × (Fin 1 → E)) × EndpointDigitPairs (Fin 1) (Fin m) (ZMod 2) where
  toEquiv := physicalChart j p.toEquiv q.toEquiv
  map_add' x y := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext c
      exact map_add p.symm (active j (halves (m+1) u x).1 c) (active j (halves (m+1) u y).1 c)
    · funext c
      exact map_add q.symm (active j (halves (m+1) u x).2 c) (active j (halves (m+1) u y).2 c)
  map_smul' r x := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext c
      exact map_smul p.symm r (active j (halves (m+1) u x).1 c)
    · funext c
      exact map_smul q.symm r (active j (halves (m+1) u x).2 c)

@[simp] theorem physicalLinear_toEquiv (j : Fin (m+1))
    (p q : E ≃ₗ[ZMod 2] ZMod 2 × (Fin u → ZMod 2)) :
    (physicalLinear j p q).toEquiv = physicalChart j p.toEquiv q.toEquiv := rfl

end
end BinaryQuery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PermutationLayoutCompile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending disjoint position constraints to forward and inverse layout tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PermutationLayout
open IntegerMultiplication.Code Reflections
open ReserveProgram (sweep sweep_poly encodedMoves endpointPair sweep_value)

noncomputable def exchange (v : Pair × Tally) := sweep ([v.1],v.2)

@[fun_prop] theorem poly_exchange : Poly exchange := by
  unfold exchange
  fun_prop

/-- Swap two unary labels wherever they occur in the array. -/
noncomputable def relabel (z : Pair × Table) : Table := polyPush exchange z

@[fun_prop] theorem poly_relabel : Poly relabel :=
  Poly.push ([],[]) [] poly_exchange

noncomputable def adjust (z : (Table × Table) × Pair) : Table × Table :=
  (relabel ((next (z.1.1,z.2.1),z.2.2),z.1.1), relabel ((next (z.1.2,z.2.2),z.2.1),z.1.2))

@[fun_prop] theorem poly_adjust : Poly adjust := by unfold adjust; fun_prop

noncomputable def compile (z : Tally × List (Tally × Tally)) : Table × Table :=
  let base := Iter.lineup z.1
  z.2.foldl (fun s p => adjust (s,p)) (base,base)

noncomputable def Fits (n : ℕ) (t : Table) : Prop := t.length ≤ n ∧ ∀ a ∈ t, a.length ≤ n

theorem next_fits (n : ℕ) (t : Table) (h : Fits n t) (a : Tally) :
    (next (t,a)).length ≤ n := by
  change ((t.drop a.length).headD []).length ≤ n
  cases he : t.drop a.length with
  | nil => simp
  | cons v vs =>
    have mem : v ∈ t.drop a.length := he ▸ List.mem_cons_self
    exact h.2 v (List.mem_of_mem_drop mem)

theorem relabel_fits {n : ℕ} {a b : Tally} (t : Table) (h : Fits n t)
    (ha : a.length ≤ n) (hb : b.length ≤ n) : Fits n (relabel ((a,b),t)) := by
  refine ⟨by simpa [relabel,polyPush] using h.1, ?_⟩
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  have bound := h.2 u hu
  change (bif decide (u.length = a.length) then b else
    bif decide (u.length = b.length) then a else u).length ≤ n
  cases decide (u.length = a.length) <;> cases decide (u.length = b.length) <;> assumption

theorem fold_fits {n : ℕ} (l : List Pair) (s : Table × Table)
    (hs : Fits n s.1 ∧ Fits n s.2)
    (hl : ∀ p ∈ l, p.1.length ≤ n ∧ p.2.length ≤ n) :
    let z := l.foldl (fun st p => adjust (st,p)) s
    Fits n z.1 ∧ Fits n z.2 := by
  induction l generalizing s with
  | nil => exact hs
  | cons p rest ih =>
    have hp := hl p List.mem_cons_self
    exact ih (adjust (s,p)) ⟨relabel_fits s.1 hs.1 (next_fits n s.1 hs.1 p.1) hp.2,
      relabel_fits s.2 hs.2 (next_fits n s.2 hs.2 p.2) hp.1⟩ (fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem volume {n : ℕ} (t : Table) (h : ∀ a ∈ t, a.length ≤ n) :
    size t ≤ (2*n+2)*t.length+1 := by
  induction t with
  | nil => simp
  | cons v vs ih =>
    have hv := h v List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [size_cons,size_tally,List.length_cons,Nat.mul_succ]
    omega

theorem fits_of_size {n : ℕ} (t : Table) (h : size t ≤ n) : Fits n t :=
  ⟨(duration t).le.trans h, fun a ha => (duration a).le.trans ((size_bel ha).le.trans h)⟩

/-- The partial-table preparation itself is a polynomial-time P192 register program. -/
@[fun_prop] theorem compile_poly : Poly compile := by
  have loop : Poly (fun z : List Pair × (Table × Table) => z.1.foldl (fun s p => adjust (s,p)) z.2) := by
    apply Poly.fold_left poly_adjust 8 2
    intro z l hl
    let n := size z
    have hz₁ : size z.2.1 ≤ n := by simp only [n,size_prod]; omega
    have hz₂ : size z.2.2 ≤ n := by simp only [n,size_prod]; omega
    have hz := fold_fits l z.2 ⟨fits_of_size _ hz₁,fits_of_size _ hz₂⟩ (fun p hp => by
      have h := size_bel (hl.subset hp)
      have hh : size p.1 + size p.2 + 1 < size z.1 := h
      have hn : size z.1 ≤ n := by simp only [n,size_prod]; omega
      exact ⟨(duration p.1).le.trans (by omega),(duration p.2).le.trans (by omega)⟩)
    let v := l.foldl (fun s p => adjust (s,p)) z.2
    change Fits n v.1 ∧ Fits n v.2 at hz
    have h1 := (volume v.1 hz.1.2).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hz.1.1) 1)
    have h2 := (volume v.2 hz.2.2).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hz.2.1) 1)
    change size v.1 + size v.2 + 1 ≤ 8*(n+1)^2
    nlinarith
  have line : Poly (fun z : Tally × List Pair => Iter.lineup z.1) := Easy.fst.poly.compose Iter.poly_line
  exact (Easy.snd.poly.pair (line.pair line)).compose loop

theorem relabel_table {k : ℕ} (p : Equiv.Perm (Fin k)) (u v : Fin k) :
    relabel ((tally u.val,tally v.val),table p) = table (p.trans (Equiv.swap u v)) := by
  unfold relabel polyPush table
  rw [List.map_ofFn]
  congr 1
  funext j
  exact sweep_value [(u,v)] (p j)

theorem adjust_tables {k : ℕ} (p : Equiv.Perm (Fin k)) (u : Fin k × Fin k) :
    adjust ((table p,table p.symm),endpointPair u) = (table (impose p u),table (impose p u).symm) := by
  simp only [adjust,endpointPair,next_table]
  apply Prod.ext
  · exact relabel_table p (p u.1) u.2
  · rw [impose_symm]; exact relabel_table ..

theorem fold_tables {k : ℕ} (l : List (Fin k × Fin k)) (p : Equiv.Perm (Fin k)) :
    (l.map endpointPair).foldl (fun s z => adjust (s,z)) (table p,table p.symm) =
      (table (l.foldl impose p),table (l.foldl impose p).symm) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simpa only [List.map_cons,List.foldl_cons,adjust_tables] using ih (impose p a)

/-- Every requested destination reads the prescribed source. Both tables are complete
permutations in increasing destination-address order. -/
theorem compile_valid {k : ℕ} (pairs : List (Fin k × Fin k))
    (hd : (pairs.map Prod.fst).Nodup) (hs : (pairs.map Prod.snd).Nodup) :
    ∃ p : Equiv.Perm (Fin k), (∀ z ∈ pairs, p z.1 = z.2) ∧
      compile (tally k,pairs.map (fun z => (tally z.1.val,tally z.2.val))) =
        (table p,table p.symm) := by
  let idp := Equiv.refl (Fin k)
  refine ⟨pairs.foldl impose idp,hits pairs idp hd hs,?_⟩
  have init : Iter.lineup (tally k) = table idp := Iter.lined k
  unfold compile
  rw [init]
  have f : (fun z : Fin k × Fin k => (tally z.1.val,tally z.2.val)) = endpointPair := by
    funext z
    rfl
  rw [f]
  simpa only [idp,Equiv.refl_symm] using fold_tables pairs idp

end Controlled.PermutationLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PermutationLayoutHeader
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial generation of the prescribed sparse position pairs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PermutationLayout
open IntegerMultiplication IntegerMultiplication.Code

noncomputable abbrev Assignments := List (Tally × Tally)
noncomputable abbrev Inputs := (Tally × Tally) × List Tally × List Tally

@[local fun_prop] theorem ruler_poly {X : Type} [Codec X] : Poly (@ruler X) :=
  (Easy.ruler Easy.identity).poly

noncomputable def times (p : Tally × Tally) : Tally := (p.1.map (fun _ => p.2)).flatten

@[fun_prop] theorem times_poly : Poly times :=
  (Packed.chamber (X := Tally)).compose Easy.flatten.poly

@[simp] theorem times_length (x y : Tally) : (times (x,y)).length = x.length*y.length := by
  simp [times,List.map_const',List.length_flatten]

noncomputable def advanceBy (z : (Tally × Tally) × Tally) : Tally :=
  z.1.1 ++ times (z.2,z.1.2)

@[fun_prop] theorem advanceBy_poly : Poly advanceBy := by unfold advanceBy; fun_prop

noncomputable def scaled (p : (Tally × Tally) × List Tally) : List Tally :=
  polyPush advanceBy p

@[fun_prop] theorem scaled_poly : Poly scaled :=
  Poly.push ([],[]) [] advanceBy_poly

noncomputable def span (x : Inputs) := times (ruler x.2.1 ++ tally 1,x.1.2)

@[fun_prop] theorem span_poly : Poly span := by unfold span; fun_prop

noncomputable def slots (x : Inputs) := scaled ((x.1.1 ++ span x,x.1.2),(Iter.lineup (ruler x.2.1)).reverse)

@[fun_prop] theorem slots_poly : Poly slots := by unfold slots; fun_prop

noncomputable def prefixStart (x : Inputs) : Tally := x.1.1 ++ span x ++ span x

@[fun_prop] theorem prefixStart_poly : Poly prefixStart := by unfold prefixStart; fun_prop

noncomputable def prefixSlots (x : Inputs) :=
  scaled ((prefixStart x,tally 1),Iter.lineup (ruler x.2.2))

@[fun_prop] theorem prefixSlots_poly : Poly prefixSlots := by unfold prefixSlots; fun_prop

/-- Given low reserve, stride, actual targets, and controls in prefix order,
emit the prescribed pairs (prepared address, natural address). All lists and
arithmetic, including construction of the two sparse chunks, are charged. -/
noncomputable def assigned (x : Inputs) : Assignments :=
  zipFair [] [] (slots x,x.2.1) ++ zipFair [] [] (prefixSlots x,x.2.2)

theorem assigned_poly : Poly assigned := by
  have h₁ := (slots_poly.pair (show Poly (fun x : Inputs => x.2.1) by fun_prop)).compose
    (easy_zip ([] : Tally) ([] : Tally)).poly
  have h₂ := (prefixSlots_poly.pair (show Poly (fun x : Inputs => x.2.2) by fun_prop)).compose
    (easy_zip ([] : Tally) ([] : Tally)).poly
  exact (h₁.pair h₂).compose (easy_append Easy.fst Easy.snd).poly

variable {k b c G low : ℕ}

noncomputable def inputs (targets : Fin b → Fin k) (controls : Fin c → Fin k) (G low : ℕ) : Inputs :=
  ((tally low,tally G),List.ofFn (fun i => tally (targets i).val),List.ofFn (fun i => tally (controls i).val))

theorem prefixStart_inputs (targets : Fin b → Fin k) (controls : Fin c → Fin k) :
    (prefixStart (inputs targets controls G low)).length = low + 2*((b+1)*G) := by
  simp [prefixStart,span,inputs,Nat.two_mul]

/-- The unary table producer outputs these exact finite coordinates, in directory order. -/
theorem assigned_inputs (targets : Fin b → Fin k) (controls : Fin c → Fin k)
    (pos : 0<G) (fit : low+2*((b+1)*G)+c ≤ k) :
    assigned (inputs targets controls G low) =
      (pairs targets controls pos fit).map (fun z => (tally z.1.val,tally z.2.val)) := by
  let t := List.ofFn (fun i => tally (targets i).val)
  let u := List.ofFn (fun i => tally (controls i).val)
  let x := inputs targets controls G low
  have ht : (slots x).length = t.length := by simp [slots,scaled,polyPush,x,t,inputs]
  have hu : (prefixSlots x).length = u.length := by simp [prefixSlots,scaled,polyPush,x,u,inputs]
  change zipFair [] [] (slots x,t) ++ zipFair [] [] (prefixSlots x,u) = _
  rw [CRTTable.zipFair_eq_zip _ _ _ _ ht,CRTTable.zipFair_eq_zip _ _ _ _ hu]
  simp only [pairs,List.map_append,List.map_ofFn,Function.comp_def,targetPos,controlPos]
  congr 1
  · apply List.ext_getElem
    · simp [ht,t]
    · intro j h₁ h₂
      simp only [List.getElem_zip,List.getElem_ofFn]
      apply Prod.ext
      · apply List.ext_getElem
        · simp [slots,scaled,polyPush,Iter.lineup,List.getElem_reverse,advanceBy,span,
            x,inputs,targetOffset,← Nat.add_assoc]
          exact Or.inl rfl
        · intros; rfl
      · simp [t]
  · apply List.ext_getElem
    · simp [hu,u]
    · intro j h₁ h₂
      simp only [List.getElem_zip,List.getElem_ofFn]
      apply Prod.ext
      · apply List.ext_getElem
        · simp [prefixSlots,prefixStart,scaled,polyPush,Iter.lineup,advanceBy,span,x,inputs,controlOffset,
            Nat.two_mul,Nat.add_assoc]
          rfl
        · intros; rfl
      · simp [u]

end Controlled.PermutationLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PermutationLayoutDirectory
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Actual forward, inverse, and prefix lookup tables for a physical batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PermutationLayout
open IntegerMultiplication IntegerMultiplication.Code Reflections

/-- Subtract the position of the first prefix bit from each inverse lookup.
Only inputs prescribed to lie inside the prefix are subsequently read. -/
noncomputable def relative (x : Tally × Table) : Table := polyPush (fun p : Tally × Tally => (cutLists p).2) x

@[fun_prop] theorem relative_poly : Poly relative :=
  Poly.push [] [] (easy_cut (Easy.identity (X := Tally × Tally))).sndCompose.poly

/-- The preparation and restoration address permutations and the directory of
local prefix offsets indexed by natural address. -/
noncomputable def directory (x : Tally × Inputs) : (Table × Table) × Table :=
  let out := compile (x.1,assigned x.2)
  (out, relative (prefixStart x.2,out.2))

theorem directory_poly : Poly directory := by
  let X := Tally × Inputs
  have pre : Poly (fun x : X => compile (x.1,assigned x.2)) :=
    ((Easy.fst (X := Tally) (Y := Inputs)).poly.pair (Easy.snd.poly.compose assigned_poly)).compose compile_poly
  exact pre.pair (((Easy.snd.poly.compose prefixStart_poly).pair pre.sndCompose).compose relative_poly)

variable {k b c G low : ℕ} {targets : Fin b → Fin k} {controls : Fin c → Fin k}

theorem directory_spec (ht : Function.Injective targets) (hc : Function.Injective controls)
    (hd : ∀ q j, targets q ≠ controls j) (pos : 0<G) (fit : low+2*((b+1)*G)+c ≤ k) :
    ∃ p : Equiv.Perm (Fin k),
      (∀ q, p (targetPos pos fit q) = targets q) ∧
      (∀ j, p (controlPos fit j) = controls j) ∧
      (∀ j, offset p G low b (controls j) = j.val) ∧
      directory (tally k, inputs targets controls G low) =
        ((table p,table p.symm),List.ofFn fun j => tally (offset p G low b j)) := by
  let cmds := pairs targets controls pos fit
  obtain ⟨p,hp,tableEq⟩ := compile_valid cmds (dest_nodup _ _ _ _) (src_nodup ht hc hd pos fit)
  have targ (q : Fin b) : p (targetPos pos fit q) = targets q :=
    hp (targetPos pos fit q,targets q) (by simp [cmds,pairs]; exact Or.inl ⟨q,rfl,rfl⟩)
  have ctr (j : Fin c) : p (controlPos fit j) = controls j :=
    hp (controlPos fit j,controls j) (by simp [cmds,pairs]; exact Or.inr ⟨j,rfl,rfl⟩)
  refine ⟨p,targ,ctr,?_,?_⟩
  · intro j
    rw [offset,← ctr j,Equiv.symm_apply_apply]
    simp [controlPos, controlOffset]
  · change (compile (tally k,assigned (inputs targets controls G low)),_) = _
    rw [assigned_inputs targets controls pos fit]
    change (compile (tally k,cmds.map ReserveProgram.endpointPair), _) = _
    rw [tableEq]
    congr 1
    simp only [relative,polyPush,table,List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    apply List.ext_getElem
    · simp [cutLists,offset,prefixStart_inputs]
    · intros; rfl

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

/-- Each of the two guarded fields contains one additional sentinel group. -/
noncomputable abbrev maskWidth (p b G low : ℕ) := p + cap b (G-1) 0 + 0 + cap b (G-1) 0 + low

theorem guard_width (b G : ℕ) (pos : 0 < G) : cap b (G-1) 0 = (b+1)*G := by
  simp [cap,width,Nat.sub_add_cancel pos]

theorem maskWidth_eq (p b G low : ℕ) (pos : 0 < G) :
    maskWidth p b G low = p + 2*((b+1)*G) + low := by
  unfold maskWidth
  rw [guard_width b G pos]
  omega

end
end Controlled.PermutationLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PermutationLayoutConjugate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Natural-address action of the conjugated prepared sparse XOR -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PermutationLayout
open IntegerMultiplication IntegerMultiplication.Packed IntegerMultiplication.Adic
open IntegerMultiplication.Code IntegerMultiplication.Loom IntegerMultiplication.Strip
open IntegerMultiplication.Strip.Dims PositionProgram

noncomputable section
variable {p b G low c : ℕ}

theorem forward_bit {k : ℕ} (π : Equiv.Perm (Fin k)) (w : Block 2 k) (j : Fin k) :
    prefixBit (permuteNative π w) j = prefixBit w (π j) := congrFun (permuteNative_bits π w) j

theorem backward_bit {k : ℕ} (π : Equiv.Perm (Fin k)) (w : Block 2 k) (j : Fin k) :
    prefixBit ((permuteNative π).symm w) j = prefixBit w (π.symm j) :=
  congrFun (permuteNative_symm_bits π w) j

variable (pos : 0<G) (fit : low+2*((b+1)*G)+c ≤ maskWidth p b G low)
  (π : Equiv.Perm (Fin (maskWidth p b G low))) (control : Block 2 p → Fin b → Bool)
  (w : Block 2 (maskWidth p b G low))

noncomputable def prefixIndex (pos : 0<G) (fit : low+2*((b+1)*G)+c ≤ maskWidth p b G low) (j : Fin c) : Fin p :=
  ⟨j.val, by rw [maskWidth_eq p b G low pos] at fit; omega⟩

end
end Controlled.PermutationLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGrid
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

noncomputable abbrev Record (k : ℕ) := Dusk.Grain (componentBits k)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPreparedPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common output format for polynomial-time local phase setup -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Grid Dusk Strip Staff Brief Star Carry

variable {J : Type} {s : Regime J} {bits : J → ℕ} {z : J → ℂ}

/-- A local coefficient computed from the header on the setup stacks, in a
single finite record format shared by chirps, dilation pairs and radix phases. -/
noncomputable def Prepared (s : Regime J) (bits : J → ℕ) (z : J → ℂ) : Prop :=
  ∃ v : (j : J) → Grain (bits j + 5), s.Has (fun j ↦ mark (v j)) ∧
    ∀ j, ‖meaning (bits j + 2) (bits j + 5) (v j) - z j‖ ≤ 1 / (2 : ℝ) ^ bits j

end PhaseTable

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

open IntegerMultiplication Axon Net.Walsh SynchronizedPair

variable {k : ℕ}

/-- Executable most-significant-first unpacking of a position in a radix work array. -/
noncomputable def rankBits (r : Fin (2 ^ k)) (i : Fin k) : B :=
  if r.val.testBit i.rev.val then 1 else 0

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionSlotSchedule
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading scalar actions from physical synchronized instruction rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Strip Staff SynchronizedLayers.ScheduleProgram

variable {I X : Type} [Codec X] {s : Regime I} {bits : I → ℕ}

omit [Codec X] in
theorem headD_drop (d : X) (l : List X) (n : ℕ) : (l.drop n).headD d = l[n]?.getD d := by
  simp

/-- Select a row by its unary schedule address, including its orientation bit. -/
theorem headerElement {Y : Type} [Codec Y] {v : I → List Y} {index : I → ℕ} (d : Y)
    (H : s.Has v) (T : Realizes s index) :
    s.Has (fun j ↦ (v j)[index j]?.getD d) := by
  have result := (Regime.Has.pair H T).ez (Iter.facile d)
  simpa only [Iter.pick, Function.comp_def, box, tally_length, headD_drop] using result

/-- Read the selected block field of one synchronized row. Rows too short to
contain that block supply the same idle code as an explicit absent action. -/
theorem readBlockAvailable {r : I → Row X} {b : I → ℕ} (R : s.Has r) (B : Realizes s b) :
    s.Has (fun j ↦ readBlock (r j) (b j)) := by
  have result := headerElement (none : Option X) (R.ez Easy.snd) B
  convert result using 2
  all_goals try with_reducible_and_instances rfl
  rename_i j
  unfold readBlock
  cases (r j).2[b j]? <;> rfl

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRadixAddressTape
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Short-address queries for the synchronized radix layers

A query contains a unary stage index and a most-significant-first address
of its full padded width. The reply gives the bit-reversed address, the
butterfly partner, the binary logarithm of the twiddle denominator in unary,
and its numerator in least-significant-first binary.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.RadixAddressTape

open IntegerMultiplication Code Bits

noncomputable abbrev Query := Tally × Word

/-- Full padded spelling of the P192 binary address, in tape order. -/
noncomputable def faceWord {k : ℕ} (x : Axon.Face k) : Word :=
  (Axon.alpha x).map (fun b => decide (b = 1))

@[simp] theorem length_faceWord {k : ℕ} (x : Axon.Face k) : (faceWord x).length = k := by
  rw [faceWord, List.length_map]
  exact List.length_ofFn

theorem value_map_bits (l : Adic.Raw 2) :
    value (l.map (fun b => decide (b = 1))) = Adic.code l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rcases b with ⟨n, hn⟩
    interval_cases n <;> simp [Adic.code, ih]

end ShortFourier.RadixAddressTape

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedHalfAddressTape
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Swapping the outer half selector with a radix stage bit on tape

A setup query stores the selector, the unary stage index, and the full
most-significant-first address. Its output spells the permuted address in
the same order. Supplying the output to the same query reverses the swap.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.RadixAddressTape

open IntegerMultiplication Code Bits Net.Walsh

noncomputable abbrev HalfQuery := Bool × Query

end ShortFourier.RadixAddressTape

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPlacedPermutationTape
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unary tape queries for a permutation at a borrowing placement

Given the tape evaluator for a local source rank, evaluate the corresponding
physical row and column. Each active coordinate is decoded by integer division
and remainder. The generator preserves unused cells and padded columns.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open IntegerMultiplication Code Strip Staff SynchronizedBorrowing

namespace PlacedPermutationTape

variable {J : Type} {s : Regime J}

/-- Spelling of the two physical source coordinates. -/
noncomputable def coordinates (p : ℕ × ℕ) : Tally × Tally := (tally p.1, tally p.2)

theorem choose {X : Type} [Codec X] {p : J → Prop} [DecidablePred p]
    {f g : J → X} (test : Classified s p) (yes : s.Has f) (no : s.Has g) :
    s.Has (fun j => if p j then f j else g j) := by
  obtain ⟨flag, available, correct⟩ := test
  have selected := (available.pair (no.pair yes)).ez (Easy.ifst Easy.fst Easy.snd)
  convert selected using 1
  all_goals try with_reducible_and_instances rfl
  funext j
  cases h : flag j <;> simp [h, correct j]

/-- A polynomial computation of an arbitrary local rank map gives a polynomial
computation of the corresponding physical source coordinates on every query. -/
theorem placedPermTarget_has {start v a r row col : J → ℕ} {f : J → ℕ → ℕ}
    (S : Realizes s start) (V : Realizes s v) (A : Realizes s a) (R : Realizes s r)
    (Row : Realizes s row) (Col : Realizes s col)
    (F : ∀ t : J → ℕ, Realizes s t → Realizes s (fun j => f j (t j))) :
    s.Has (fun j => coordinates (placedPermTarget (start j) (v j) (a j) (r j)
      (f j) (row j) (col j))) := by
  let raw := fun j => row j * a j + col j
  let z := fun j => if raw j < start j * a j then raw j else raw j - v j * a j
  let c := fun j => 2*r j - a j
  have X : Realizes s raw := (Row.times A).plus Col
  have Z : Realizes s z := X.select (X.minused (V.times A)) (X.below (S.times A))
  have C : Realizes s c := ((Realizes.fix 2).times R).minused A
  have hit {i t : J → ℕ} (I : Realizes s i) (T : Realizes s t) :
      s.Has (fun j => let x := physicalRank (start j) (v j) (a j) (r j) (i j) (f j (t j))
        coordinates (x / a j, x % a j)) := by
    have x := physicalRank_realizes S V A R I (F t T)
    exact Regime.Has.pair (x.dividing A) (x.rem A)
  have idle : s.Has (fun j => coordinates (row j,col j)) := Regime.Has.pair Row Col
  have primary := hit ((X.dividing A).minused S) (X.rem A)
  have spare := hit (Z.dividing C) (A.plus (Z.rem C))
  have rest := choose (Z.below (V.times C)) spare idle
  have inside := choose (X.below (S.times A)) rest
    (choose (X.below ((S.plus V).times A)) primary rest)
  have out := choose (Col.below A) inside idle
  convert out using 1
  all_goals try with_reducible_and_instances rfl
  funext j
  simp only [placedPermTarget, lookupRank, show row j * a j + col j = raw j from rfl,
    show 2 * r j - a j = c j from rfl,
    show (if raw j < start j * a j then raw j else raw j - v j * a j) = z j from rfl]
  by_cases h₁ : raw j < start j * a j <;> by_cases h₂ : raw j < (start j + v j) * a j <;>
    by_cases h₃ : z j < v j * c j <;> by_cases h₄ : col j < a j <;>
    simp [h₁, h₂, h₃, h₄, Nat.not_le.mpr, Nat.le_of_not_gt]

/-- The local rank evaluator may inspect an extra header, such as an opcode and
its radix stage index. All six shape and coordinate fields are unary. -/
noncomputable abbrev Query (H : Type) := H × PlacementTape.Shape × Tally × Tally

end PlacedPermutationTape
end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationTargetTape
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generation of the physical source coordinates for both permutation opcodes

The unary extent supplied by the placement header pays for conversion of the
permuted binary word to a unary rank. Reversal and stage-bit exchange use the
same most-significant-first word convention as the local matrix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open IntegerMultiplication Code Bits Carry Strip Staff RadixAddressTape SynchronizedBorrowing

variable {J : Type} {s : Regime J}

theorem classifiedEq {n : J → ℕ} (N : Realizes s n) (c : ℕ) :
    Classified s (fun j => n j = c) := by
  have z := (Regime.Has.pair (g := fun j => tally (n j)) N
    (Regime.fixed (r := s) (tally c))).ez (Iter.linked (X := Unit) (Y := Unit))
  exact ⟨_, by simpa only [tally_length] using z, fun _ => by simp⟩

/-- Raw fields in order are width, tag, argument, the four placement parameters,
then physical row and column. The machine consumes the full encoded header. -/
noncomputable abbrev OpcodeQuery := PlacedPermutationTape.Query (Tally × Tally × Tally)

end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBlockPermutationQuery
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem packedTarget_realizes {I : Type} {s : Regime I} {low stride start v a r index : I → ℕ}
    {f : I → ℕ → ℕ} (P : Realizes s low) (W : Realizes s stride) (Start : Realizes s start)
    (V : Realizes s v) (A : Realizes s a) (R : Realizes s r) (Q : Realizes s index)
    (F : ∀ t, Realizes s t → Realizes s (fun i => f i (t i))) :
    Realizes s (fun i => packedTarget (low i) (stride i) (start i) (v i) (a i) (r i) (f i) (index i)) := by
  let dest := fun i => placedPermTarget (start i) (v i) (a i) (r i) (f i)
    (FieldSplit.row (low i) (stride i) (index i)) (FieldSplit.col (low i) (stride i) (index i))
  have H : s.Has (fun i => PlacedPermutationTape.coordinates (dest i)) :=
    PlacedPermutationTape.placedPermTarget_has Start V A R (FieldSplit.row_realizes P W Q)
      (FieldSplit.col_realizes P W Q) F
  have Row : Realizes s (fun i => (dest i).1) := H.ez Easy.fst
  have Col : Realizes s (fun i => (dest i).2) := H.ez Easy.snd
  exact FieldSplit.join_realizes P W Row Col

/-- The first field is the product of the lower radices. The two final fields
are the padded width of the selected axis and the requested packed index. -/
noncomputable abbrev PackedQuery := Tally × OpcodeQuery
noncomputable abbrev ValidPackedQuery := {q : PackedQuery // q.2.2.1.2.2.length = 2 ^ q.2.1.1.length}

/-- Spell the field widths, placement, opcode, and packed index as one tape query. -/
noncomputable def packedQuery (low stride start v a k tag arg index : ℕ) : ValidPackedQuery :=
  ⟨(tally low, (tally k, tally tag, tally arg), ((tally start, tally v), (tally a, tally (2^k))),
    tally stride, tally index), by simp⟩

end ShortFourier.BatchWord

namespace BoxFin

open IntegerMultiplication.Code ShortFourier ShortFourier.BatchWord ShortFourier.AxisWord
  SynchronizedBorrowing SynchronizedBlocks Matrix

variable {K L : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid K L box)
  [∀ i, NeZero (modulus box i)] (b : Fin (box.length / 4))

/-- Exact parameters and physical packed input for the block permutation query. -/
noncomputable def blockPermQuery (k : Fin (count b) → ℕ) (t : Fin (count b)) (j : Fin 15) (tag arg : ℕ)
    (x : BlockAddress (BoxAxis box) b) : ValidPackedQuery :=
  let d := blockFieldRadix box b
  let n := Fintype.card (Spectators (fun i => modulus box (axis b i)) (fun i => padding box (axis b i)) t)
  packedQuery (CRT.«prefix» d t) (d t) (first n j) (size n j)
    (modulus box (axis b t)) (k t) tag arg (blockAddressRank hb b x).val

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRoutingProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

omit [Inhabited A] in
theorem hits_poly (eq : Poly (fun p : A × A => decide (p.1=p.2))) : Poly (hits (A := A)) := by
  unfold hits
  simpa only [Bool.cond_decide] using Poly.choose eq (Code.Poly.const [true]) (Code.Poly.const [])

omit [Codec A] [Inhabited A] in
theorem scan_hits (a : A) (l : List A) :
    ((l.flatMap (fun b => hits (a,b))).headD false) = decide (a ∈ l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons]
    by_cases h : a = b
    · subst b; simp [hits]
    · rw [show hits (a,b)=[] by simp [hits,h], List.nil_append,ih]
      simp [h]

theorem contains_poly (eq : Poly (fun p : A × A => decide (p.1=p.2))) :
    Poly (fun p : A × List A => decide (p.1 ∈ p.2)) := by
  have hp := (Poly.push default default (hits_poly eq)).compose (Easy.flatten.compose (Iter.leader false)).poly
  convert hp using 1
  all_goals try with_reducible_and_instances rfl
  funext p
  exact (scan_hits p.1 p.2).symm

theorem idleRow_poly (eq : Poly (fun p : A × A => decide (p.1=p.2))) : Poly (idleRow (A := A)) := by
  have choose := (Easy.exchange.poly.compose (contains_poly eq))
  unfold idleRow
  simpa only [Bool.cond_decide, Prod.fst_swap, Prod.snd_swap] using Poly.choose choose
    (Code.Poly.const []) (show Poly (fun p : List A × A => [p.2]) by fun_prop)

omit [Codec A] [Inhabited A] in
theorem idleRow_filter (used rows : List A) :
    rows.flatMap (fun b => idleRow (used,b)) = rows.filter (fun b => b ∉ used) := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    rw [List.flatMap_cons,ih]
    by_cases h : a ∈ used <;> simp [idleRow,h]

omit [DecidableEq A] [Inhabited A] in
theorem endpoints_poly : Poly (@endpoints A) := by
  exact (Poly.maps _ (show Poly (fun p : A × A => [p.1,p.2]) by fun_prop)).compose Easy.flatten.poly

/-- Construct the routing list for arbitrary encoded cells and active endpoint pairs. -/
theorem complete_poly (eq : Poly (fun p : A × A => decide (p.1=p.2))) :
    Poly (fun p : List A × List (A × A) => complete p.1 p.2) := by
  have used := (Easy.snd (X := List A) (Y := List (A × A))).poly.compose endpoints_poly
  have idle := ((used.pair Easy.fst.poly).compose (Poly.push [] default (idleRow_poly eq))).compose Easy.flatten.poly
  have result := (used.pair idle).compose Easy.append.poly
  convert result using 1
  all_goals try with_reducible_and_instances rfl
  funext p
  unfold complete
  exact congrArg (endpoints p.2 ++ ·) (idleRow_filter _ _).symm

end Generic

theorem tallyEq : Poly (fun p : Tally × Tally => decide (p.1=p.2)) := by
  have h (x y : Tally) : (x=y) ↔ x.length=y.length := List.length_injective.eq_iff.symm
  simpa only [h] using (Iter.linked (X := Unit) (Y := Unit)).poly

noncomputable abbrev Header := Tally × List (Tally × Tally)

/-- Flattened active pairs followed by the physical-order unused cells. -/
noncomputable def encodeRouting (p : Header) : List Tally := complete (Iter.lineup p.1) p.2

@[fun_prop] theorem encodeRouting_poly : Poly encodeRouting :=
  ((Easy.fst.poly.compose Iter.poly_line).pair Easy.snd.poly).compose (complete_poly tallyEq)

/-- A table of physical address pairs, paired with the inverse table in matching order. -/
noncomputable def bothTables (p : Header) : List (Tally × Tally) × List (Tally × Tally) :=
  let cells := encodeRouting p
  let rows := (Iter.lineup (ruler cells)).map (fun j => (j, Iter.pick [] (cells,j)))
  (rows, rows.map Prod.swap)

@[fun_prop] theorem bothTables_poly : Poly bothTables := by
  let read (q : List Tally × Tally) := (q.2, Iter.pick [] q)
  have rd : Poly read := Easy.snd.poly.pair (Iter.facile []).poly
  have rows := (encodeRouting_poly.pair (encodeRouting_poly.compose (Easy.ruler Easy.identity).poly |>.compose Iter.poly_line)).compose
    (Poly.push [] [] rd)
  exact rows.pair (rows.compose (Poly.maps _ Easy.exchange.poly))

noncomputable def encodeAddress {n : ℕ} (x : Fin n) : Tally := tally x.val

theorem encodeAddress_injective (n : ℕ) : Function.Injective (@encodeAddress n) := by
  intro a b h
  exact Fin.ext (by simpa [encodeAddress] using congrArg List.length h)

/-- The unary encoded header consumed by the table builder. -/
noncomputable def header (n : ℕ) (ps : List (Fin n × Fin n)) : Header :=
  (tally n, ps.map (Prod.map encodeAddress encodeAddress))

theorem encodeRouting_correct {n : ℕ} (ps : List (Fin n × Fin n)) (hp : (endpoints ps).Nodup) :
    encodeRouting (header n ps) = List.ofFn (fun i : Fin n => encodeAddress (routing ps hp i)) := by
  have el : Iter.lineup (tally n) = (List.finRange n).map encodeAddress := by
    rw [Iter.lined, List.ofFn_eq_map]; rfl
  change complete (Iter.lineup (tally n)) (ps.map (Prod.map encodeAddress encodeAddress)) = _
  rw [el,map_complete (encodeAddress_injective n)]
  have he := complete_perm (List.finRange n) ps (List.nodup_finRange _) hp (by simp)
  apply List.ext_getElem (by simp [he.length_eq])
  intro i hi hj
  simp only [List.getElem_map,List.getElem_ofFn]
  rfl

/-- The two tables emitted by the physical program encode the forward routing and
its inverse, including on every unused cell. -/
theorem bothTables_correct {n : ℕ} (ps : List (Fin n × Fin n)) (hp : (endpoints ps).Nodup) :
    bothTables (header n ps) =
      (List.ofFn (fun i : Fin n => (encodeAddress i,encodeAddress (routing ps hp i))),
       List.ofFn (fun i : Fin n => (encodeAddress (routing ps hp i),encodeAddress i))) := by
  unfold bothTables
  rw [encodeRouting_correct ps hp]
  have hr : ruler (List.ofFn (fun i : Fin n => encodeAddress (routing ps hp i))) = tally n :=
    List.length_injective (by simp)
  dsimp only
  rw [hr,Iter.lined,List.map_ofFn,List.map_ofFn]
  congr 1 <;> apply congrArg List.ofFn <;> funext i <;> simp only [Function.comp_apply,Iter.entry] <;> rfl

end ShortFourier.RoutingTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchRoutingProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the full routing tables of a borrowing batch from its dimensions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.RoutingTable

open SynchronizedBorrowing IntegerMultiplication Code Staff Strip

/-- Start and size of batch, occupied and Fourier lengths, physical fiber count and row padding. -/
noncomputable abbrev Dimensions := PlacementTape.Shape × Tally × Tally

noncomputable def dimensions (b a c r : ℕ) (j : Fin 15) : Dimensions :=
  (((tally (first b j),tally (size b j)), (tally a,tally r)), tally b,tally c)

noncomputable def input (X : Type) [Codec X] : Regime X := ⟨Code.size,send,Dom.base _⟩

theorem param_p0 {X : Type} [Codec X] (f : X → Tally) (F : Easy f) :
    Realizes (input X) (fun x => (f x).length) := by
  have h : (input X).Has id := (input X).self
  simpa only [Realizes,Function.comp_def,id_eq,recover_tally] using h.ez F

/-- Read an endpoint to put in the active list, from its side and compact pair label. -/
noncomputable def readEndpoint (side : ℕ) (x : Dimensions × Tally) : Tally :=
  let p := x.1.1
  let r := p.2.2.length
  tally (endpointValue p.1.1.length p.1.2.length p.2.1.length x.1.2.2.length r side
    (x.2.length/r) (x.2.length%r))

theorem readEndpoint_poly (side : ℕ) : Poly (readEndpoint side) := by
  let X := Dimensions × Tally
  have S := param_p0 (fun x : X => x.1.1.1.1) (by fun_prop)
  have V := param_p0 (fun x : X => x.1.1.1.2) (by fun_prop)
  have A := param_p0 (fun x : X => x.1.1.2.1) (by fun_prop)
  have R := param_p0 (fun x : X => x.1.1.2.2) (by fun_prop)
  have C := param_p0 (fun x : X => x.1.2.2) (by fun_prop)
  have I := param_p0 (fun x : Dimensions × Tally => x.2) Easy.snd
  have raw := physicalRank_realizes S V A R (I.dividing R) (((Realizes.fix side).times R).plus (I.rem R))
  exact (raw.rem A).plus ((A.plus C).times (raw.dividing A))

noncomputable def prepareHeader (x : Dimensions) : Header :=
  let s := x.1
  (tally (x.2.1.length*(s.2.1.length+x.2.2.length)),
    (Iter.lineup (tally (s.1.2.length*s.2.2.length))).map fun i => (readEndpoint 0 (x,i),readEndpoint 1 (x,i)))

theorem prepareHeader_poly : Poly prepareHeader := by
  have B := param_p0 (fun x : Dimensions => x.2.1) (by fun_prop)
  have A := param_p0 (fun x : Dimensions => x.1.2.1) (by fun_prop)
  have C := param_p0 (fun x : Dimensions => x.2.2) (by fun_prop)
  have V := param_p0 (fun x : Dimensions => x.1.1.2) (by fun_prop)
  have R := param_p0 (fun x : Dimensions => x.1.2.2) (by fun_prop)
  have plen : Poly (fun x : Dimensions => tally (x.1.1.2.length*x.1.2.2.length)) := V.times R
  have slen : Poly (fun x : Dimensions => tally (x.2.1.length*(x.1.2.1.length+x.2.2.length))) :=
    B.times (A.plus C)
  exact slen.pair ((Code.Poly.identity.pair (plen.compose Iter.poly_line)).compose
    (Poly.push default [] ((readEndpoint_poly 0).pair (readEndpoint_poly 1))))

theorem prepareHeader_correct {b a c r : ℕ} (hr : 2*r ≤ 8*a) (har : a ≤ r) (j : Fin 15) :
    prepareHeader (dimensions b a c r j) =
      header (b*(a+c)) (activePairs (batchEndpoints hr har j)) := by
  unfold prepareHeader dimensions header activePairs
  simp only [tally_length,Iter.lined,List.map_ofFn,Function.comp_def,Prod.map_apply]
  congr 1
  apply congrArg List.ofFn
  funext i
  obtain ⟨⟨v,t⟩,rfl⟩ := finProdFinEquiv.surjective i
  have value (u : Fin 2) :
      readEndpoint u.val (dimensions b a c r j, tally (finProdFinEquiv (v,t)).val) =
        encodeAddress (batchEndpoints (c := c) hr har j (u,finProdFinEquiv (v,t))) := by
    unfold readEndpoint dimensions encodeAddress
    simp only [tally_length,batchEndpoints_val]
    change tally (endpointValue _ _ _ _ _ _ ((t.val + r*v.val)/r) ((t.val+r*v.val)%r)) = _
    rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt t.isLt),Nat.div_eq_of_lt t.isLt,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t.isLt]
  exact Prod.ext (value 0) (value 1)

end ShortFourier.RoutingTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchRouteRead
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

/-- Numerical tables supplied to the routing scan. -/
noncomputable def routeTables (i : Fin m) (b : Fin 15) :=
  RoutingTable.bothTables (RoutingTable.prepareHeader
    (RoutingTable.dimensions (fiberCount a c i) (a i) (c i) (2 ^ k i) b))

theorem preparedHeader (i : Fin m) (b : Fin 15) :
    let E := RoutedWalsh.endpoints dilationAddress (batchEmbedding a c k spectator har hborrow i b)
      (blockRank a c spectator i) (pairLabels a c k i b)
    RoutingTable.prepareHeader (RoutingTable.dimensions (fiberCount a c i) (a i) (c i) (2 ^ k i) b) =
      RoutingTable.header (Fintype.card (Address a c)) (RoutingTable.activePairs E) := by
  rw [RoutingTable.prepareHeader_correct (hborrow i) (har i) b]
  unfold RoutingTable.header
  congr 1
  · rw [axisRank_card a c spectator i]
  · simp only [RoutingTable.activePairs, List.map_ofFn]
    apply congrArg List.ofFn
    funext q
    obtain ⟨⟨j,v⟩, rfl⟩ := finProdFinEquiv.surjective q
    apply Prod.ext <;> simp [RoutingTable.encodeAddress, RoutingTable.batchEndpoints_val,
      endpoints_apply]

/-- Both prepared lists, including every idle address and the serialization order. -/
theorem routeTables_eq (i : Fin m) (b : Fin 15) :
    let addr (x : Fin (Fintype.card (Address a c))) := (blockRank a c spectator i)
      ((completeMatching a c k spectator har hborrow he i b) ((interleave he).symm x))
    routeTables a c k i b = (List.ofFn (fun x => (tally x.val,tally (addr x).val)),
      List.ofFn (fun x => (tally (addr x).val,tally x.val))) := by
  let E := RoutedWalsh.endpoints dilationAddress (batchEmbedding a c k spectator har hborrow i b)
    (blockRank a c spectator i) (pairLabels a c k i b)
  let ps := RoutingTable.activePairs E
  have hp := RoutingTable.activePairs_nodup E
  have H (x : Fin (Fintype.card (Address a c))) :
      (blockRank a c spectator i) ((completeMatching a c k spectator har hborrow he i b) ((interleave he).symm x)) =
        RoutingTable.routing ps hp x := by
    unfold completeMatching RoutedWalsh.routeMatching
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    change RoutingTable.routing ps hp (interleave he ((interleave he).symm x)) = _
    rw [Equiv.apply_symm_apply]
  dsimp only
  simp_rw [H]
  rw [routeTables, preparedHeader a c k spectator har hborrow i b]
  exact RoutingTable.bothTables_correct ps hp

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPhysicalRouting
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

namespace ShortFourier.RoutingTable

open IntegerMultiplication Code Staff Strip

noncomputable abbrev Strides := (Tally × Tally) × Tally
noncomputable abbrev Row := Tally × Tally

noncomputable def translated (s : Strides) (t : Row) : Row :=
  let p := s.1.1.length
  let m := s.1.2.length
  let lo := s.2.length
  (tally (FieldSplit.join p m (t.2.length/m) (t.2.length%m)),
    tally (FieldSplit.join lo 2 (t.1.length/2) (t.1.length%2)))

noncomputable def query (X : Type) [Codec X] : Regime X := ⟨Code.size,send,Dom.base _⟩

theorem param_p1 {X : Type} [Codec X] (f : X → Tally) (F : Easy f) :
    Realizes (query X) (fun x => (f x).length) := by
  have h : (query X).Has id := (query X).self
  simpa only [Realizes, Function.comp_def, id_eq, recover_tally] using h.ez F

theorem translated_poly : Poly (fun x : Strides × Row => translated x.1 x.2) := by
  have P := param_p1 (fun x : Strides × Row => x.1.1.1) (by fun_prop)
  have M := param_p1 (fun x : Strides × Row => x.1.1.2) (by fun_prop)
  have L := param_p1 (fun x : Strides × Row => x.1.2) (by fun_prop)
  have S := param_p1 (fun x : Strides × Row => x.2.1) (by fun_prop)
  have T := param_p1 (fun x : Strides × Row => x.2.2) (by fun_prop)
  exact (Regime.Has.pair (FieldSplit.join_realizes P M (T.dividing M) (T.rem M))
    (FieldSplit.join_realizes L (.fix 2) (S.dividing (.fix 2)) (S.rem (.fix 2))))

noncomputable def physicalTables (s : Strides) (d : Dimensions) : List Row × List Row :=
  let rows := (bothTables (prepareHeader d)).1.map (translated s)
  (rows,rows.map Prod.swap)

theorem physicalTables_poly : Poly (fun x : Strides × Dimensions => physicalTables x.1 x.2) := by
  have raw := (Easy.snd (X := Strides) (Y := Dimensions)).poly.compose (prepareHeader_poly.compose bothTables_poly)
  have rows := (Easy.fst.poly.pair raw.fstCompose).compose (Poly.push default default translated_poly)
  exact rows.pair (rows.compose (Poly.maps _ Easy.exchange.poly))

end ShortFourier.RoutingTable

namespace BoxFin

open SynchronizedBlocks ShortFourier IntegerMultiplication IntegerMultiplication.Code

variable {k L : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k L box)
  [∀ i, NeZero (modulus box i)] (j : Fin (box.length/4))

noncomputable def routingStrides (i : Fin (count j)) : RoutingTable.Strides :=
  ((tally (CRT.«prefix» (blockFieldRadix box j) i), tally (blockFieldRadix box j i)),tally (lowRadix j))

theorem translated_row (i : Fin (count j)) (u : Fin 2) (s : Fin (Fintype.card (BlockAddress (BoxAxis box) j)/2))
    (x : BlockAddress (BoxAxis box) j) :
    RoutingTable.translated (routingStrides j i) (tally (2*s.val+u.val),
      tally ((BatchWord.blockRank (blockModulus j) (blockPadding j) (blockSpectators hb j) i) x).val) =
      (tally ((blockAddressRank hb j) x).val,
        tally ((blockAddressRank hb j) ((numberedBits hb j).symm (u,s))).val) := by
  unfold RoutingTable.translated routingStrides
  simp only [tally_length]
  rw [physicalRank_unpeel hb j i x, numberedBits_invert hb j u s]
  congr 2
  unfold FieldSplit.join
  rw [Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt u.isLt, Nat.add_zero, Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt u.isLt]

/-- In packed block order the program emits the full graph of the decoded routing
permutation, in both directions. The enumeration ranges over every physical cell. -/
theorem physicalTables_graph (w : Fin (count j) → ℕ)
    (har : ∀ i, blockModulus j i ≤ 2^(w i))
    (hborrow : ∀ i, 2*2^(w i) ≤ 8*blockModulus j i)
    (he : Even (Fintype.card (BlockAddress (BoxAxis box) j))) (i : Fin (count j)) (b : Fin 15) :
    let a := blockModulus (box := box) j
    let c := blockPadding (box := box) j
    let d := RoutingTable.dimensions (BatchWord.fiberCount a c i) (a i) (c i) (2^w i) b
    let M := BatchWord.completeMatching a c w (blockSpectators hb j) har hborrow he i b
    let rank := blockAddressRank hb j
    let enumerate := (BatchWord.interleave he).symm.trans M
    let route := M.symm.trans (numberedBits hb j).symm
    let rows := List.ofFn (fun z => (tally (rank (enumerate z)).val,tally (rank (route (enumerate z))).val))
    RoutingTable.physicalTables (routingStrides j i) d = (rows,rows.map Prod.swap) := by
  let a := blockModulus (box := box) j
  let c := blockPadding (box := box) j
  let M := BatchWord.completeMatching a c w (blockSpectators hb j) har hborrow he i b
  let E := BatchWord.interleave he
  have H := BatchWord.routeTables_eq a c w (blockSpectators hb j) har hborrow he i b
  suffices Hrows :
      (BatchWord.routeTables a c w i b).1.map (RoutingTable.translated (routingStrides j i)) =
        List.ofFn (fun z => (tally ((blockAddressRank hb j) (M (E.symm z))).val,
          tally ((blockAddressRank hb j) ((numberedBits hb j).symm (E.symm z))).val)) by
    dsimp only [RoutingTable.physicalTables]
    apply congrArg (fun xs : List RoutingTable.Row => (xs,xs.map Prod.swap))
    rw [show (RoutingTable.bothTables (RoutingTable.prepareHeader _)).1 = (BatchWord.routeTables a c w i b).1 from rfl,Hrows]
    apply congrArg List.ofFn
    funext z
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  rw [H,List.map_ofFn]
  apply congrArg List.ofFn
  funext z
  obtain ⟨⟨u,s⟩,rfl⟩ := E.surjective z
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  have hv : (E (u,s)).val = 2*s.val+u.val := Nat.add_comm ..
  rw [hv]
  change RoutingTable.translated _ (_,tally ((BatchWord.blockRank a c (blockSpectators hb j) i) (M (E.symm (E (u,s))))).val) = _
  rw [Equiv.symm_apply_apply]
  exact translated_row hb j i u s (M (u,s))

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

noncomputable def input : Regime PackedQuery := ⟨Code.size,send,Dom.base _⟩

theorem field (f : PackedQuery → Tally) (hf : Easy f) :
    Realizes input (fun z => (f z).length) := by
  have h : input.Has id := input.self
  simpa only [Realizes, Function.comp_def, recover_tally, id_eq] using h.ez hf

noncomputable def setIndex (z : PackedQuery) (i : Tally) : PackedQuery :=
  (z.1, z.2.1, z.2.2.1, z.2.2.2.1, i)

/-- Header, unary volume, and bit width of the block. -/
noncomputable abbrev TableQuery := PackedQuery × Tally × Tally

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridLocalRulers
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extracting a local block field from a phase-table rank

The box header contains unary axis widths and cyclic orders. Its density
bounds each unary padded axis size by twice its order, and every synchronized
block has at most seven axes. Thus local radix products below are produced in
polynomial setup time on these headers.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhaseTable

open IntegerMultiplication Code Carry Staff Strip SynchronizedBlocks BoxFin

variable {I : Type} {s : Regime I}

theorem boundedProduct {xs : I → List Tally} (n : ℕ) (known : s.Has xs) :
    Realizes s (fun i => (((xs i).take n).map List.length).prod) := by
  induction n generalizing xs with
  | zero => simpa using (Realizes.fix (r := s) 1)
  | succ n ih =>
    have head : Realizes s (fun i => ((xs i).headD (tally 1)).length) := by
      simpa only [Realizes, Function.comp_def, Staff.box, recover_tally] using
        known.ez (Iter.leader (tally 1))
    have e : Easy (fun y : List Tally => y.tail) := by
      have h := Easy.listCase (X := Tally) (Y := List Tally) [] Easy.snd
      convert h using 1
      all_goals try with_reducible_and_instances rfl
      funext y
      cases y <;> rfl
    have tail := ih (xs := fun i => (xs i).tail) (known.ez e)
    convert head.times tail using 1
    all_goals try with_reducible_and_instances rfl
    funext i
    cases h : xs i <;> simp

end PhaseTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationDirectoryHeaders
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scalar dimensions for the scheduled block permutation tables

Each group is stored in the CRT tape's low-field-first order. The temporary
unary products inspect at most seven fields, including on malformed input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord.PermHeader

open IntegerMultiplication Code Staff Strip Carry BoxFin SynchronizedBlocks

noncomputable abbrev Axis := Tally × Tally
noncomputable abbrev Block := List Axis
noncomputable abbrev AxisFields := (Tally × Tally) × (Tally × Tally) × (Tally × Tally)

/-- Four through seven axis headers, with any final extra fields in the last block. -/
noncomputable def groups (u : Tally) : List Block := group (BoxProgram.encoded u)

theorem groups_poly : Poly groups := BoxProgram.encoded_poly.compose group_poly

noncomputable def block (box : List (ℕ × ℕ)) (j : Fin (box.length / 4)) : Block :=
  List.ofFn fun i : Fin (count j) => (tally (box.get (axis j i)).1, tally (modulus box (axis j i)))

theorem groups_eq (k : ℕ) : groups (tally k) = List.ofFn (block (CoprimeBox.box k)) := by
  let b := CoprimeBox.box k
  have h : BoxProgram.encoded (tally k) = List.ofFn (fun i : Fin b.length =>
      (tally (b.get i).1, tally (modulus b i))) := by
    apply List.ext_getElem <;> simp [BoxProgram.encoded, b, modulus]
  rw [groups, h, group_eq]
  rfl

noncomputable def input (X : Type) [Codec X] : Regime X := ⟨Code.size,send,Dom.base _⟩

theorem param {X : Type} [Codec X] (f : X → Tally) (h : Poly f) :
    Realizes (input X) (fun x => (f x).length) := by
  change Poly (fun x : X => tally (f x).length)
  simpa only [recover_tally] using h

/-- Product of the first seven padded extents. -/
noncomputable def volume (bs : Block) : Tally := tally ((((bs.map CRTTable.padded).take 7).map List.length).prod)

theorem volume_poly : Poly volume := by
  have hh : (input Block).Has (fun bs => bs.map CRTTable.padded) :=
    Poly.maps _ CRTTable.padded_poly
  exact PhaseTable.boundedProduct 7 hh

noncomputable def width (bs : Block) : Tally := tally (Nat.clog 2 (volume bs).length)

theorem width_poly : Poly width := (Figure.of_spoken (param volume volume_poly)).short_log

/-- Extent of the fields below the distinguished Walsh bit in the first axis. -/
noncomputable def low (bs : Block) : Tally := tally ((CRTTable.padded (bs.headD default)).length / 2)

theorem low_poly : Poly low :=
  (param _ ((Iter.leader (default : Axis)).poly.compose CRTTable.padded_poly)).dividing (.fix 2)

noncomputable def radius (a : Tally) : Tally := tally (2 ^ paddedLog a.length)

theorem radius_poly : Poly radius := by
  have a : Realizes (input Tally) (fun t : Tally => t.length) := param id Poly.identity
  have k : Realizes (input Tally) (fun t : Tally => paddedLog t.length) := paddedLog_poly
  have bound := (Realizes.fix 4).times (a.plus (.fix 1))
  apply ((Figure.natural 2).repeated k).pay ((diameter _ bound).mono ?_)
  intro t
  by_cases h : 0 < t.length
  · have := doubled_pad_lt h
    omega
  · have he : t.length = 0 := by omega
    rw [he]
    decide

/-- Occupied order and padded radix, lower-field stride and Fourier exponent,
then Fourier radius and number of spectator rows. -/
noncomputable def fields (p : Block × Tally) : AxisFields :=
  let a := Iter.pick (default : Axis) p
  let d := CRTTable.padded a
  ((a.2,d),(volume (p.1.take p.2.length), tally (paddedLog a.2.length)),
    (radius a.2, tally ((volume p.1).length / d.length)))

theorem fields_poly : Poly fields := by
  let a := Iter.pick (default : Axis)
  have A : Poly (fun p : Block × Tally => (a p).2) := (Iter.facile _).sndCompose.poly
  have D : Poly (fun p : Block × Tally => CRTTable.padded (a p)) :=
    (Iter.facile _).poly.compose CRTTable.padded_poly
  have take : Poly (fun p : Block × Tally => p.1.take p.2.length) :=
    ((Easy.snd.pair Easy.fst).compose (easy_cut Easy.identity)).fstCompose.poly
  have quot := (param _ (Easy.fst.poly.compose volume_poly)).dividing (param _ D)
  exact (A.pair D).pair (((take.compose volume_poly).pair (A.compose paddedLog_poly)).pair
    ((A.compose radius_poly).pair quot))

variable {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box) (j : Fin (box.length/4))

include hb

theorem radices_eq : (block box j).map CRTTable.padded =
    List.ofFn (fun i : Fin (count j) => tally (blockFieldRadix box j i)) := by
  rw [block, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, CRTTable.padded, modulus, blockFieldRadix, tally_length,
    min_eq_left (CRTTable.axis_half_full hb (List.get_mem box (axis j i)))]

theorem volume_eq : volume (block box j) = tally (blockRadix box j) := by
  rw [volume,radices_eq hb j,List.take_of_length_le (by simpa using (count_bounds j).2)]
  simp [List.map_ofFn,Function.comp_def,Fin.prod_ofFn,blockFieldRadix,blockRadix]

theorem volume_eq_pow : volume (block box j) = tally (2 ^ physicalWidth (box := box) j) := by
  rw [volume_eq hb, blockRadix, Finset.prod_pow_eq_pow_sum]
  rfl

theorem width_eq : width (block box j) = tally (physicalWidth (box := box) j) := by
  simp [width, volume_eq_pow hb j, Nat.clog_pow 2 _ (by decide)]

theorem low_eq : low (block box j) = tally (lowRadix (box := box) j) := by
  let f := firstAxis j
  have hd : (block box j).headD default = (tally (box.get (axis j f)).1, tally (modulus box (axis j f))) := by
    exact Iter.entry _ f _
  have he := firstRadix_eq hb j
  simp only [low, hd, CRTTable.padded, modulus, tally_length, min_eq_left (CRTTable.axis_half_full hb (List.get_mem box (axis j f)))]
  change tally (blockFieldRadix box j f / 2) = _
  rw [he, Nat.mul_div_cancel _ (by decide)]

variable [∀ i, NeZero (modulus box i)]

theorem fields_eq (i : Fin (count j)) : fields (block box j, tally i.val) =
    ((tally (blockModulus j i), tally (blockFieldRadix box j i)),
      (tally (CRT.«prefix» (blockFieldRadix box j) i), tally (paddedLog (blockModulus j i))),
      (tally (2 ^ paddedLog (blockModulus j i)), tally (fiberCount (blockModulus j) (blockPadding j) i))) := by
  let d := blockFieldRadix box j
  have elt := Iter.entry (fun u : Fin (count j) => (tally (box.get (axis j u)).1,
    tally (modulus box (axis j u)))) i (default : Axis)
  have pd : CRTTable.padded (tally (box.get (axis j i)).1, tally (modulus box (axis j i))) =
      tally (d i) := by
    simp only [CRTTable.padded, d, blockFieldRadix, modulus, tally_length,
      min_eq_left (CRTTable.axis_half_full hb (List.get_mem box (axis j i)))]
  have left : volume ((block box j).take i.val) = tally (CRT.«prefix» d i) := by
    have hlen : (((block box j).take i.val).map CRTTable.padded).length ≤ 7 := by
      rw [List.length_map]
      exact (List.length_take_le ..).trans (i.isLt.le.trans (count_bounds j).2)
    rw [volume, List.take_of_length_le hlen]
    simp only [List.map_take, radices_eq hb j, List.map_ofFn, Function.comp_def, tally_length, FieldSplit.prefix_take, d]
  rw [fields]
  change (let a := Iter.pick default (block box j,tally i.val); _) = _
  rw [show Iter.pick default (block box j,tally i.val) = _ from elt]
  simp only [pd,tally_length,left,volume_eq hb j,radius]
  rw [show fiberCount (blockModulus j) (blockPadding j) i = blockRadix box j / d i from
    PhaseTable.blockSpectatorQuotient hb j i]

end ShortFourier.BatchWord.PermHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRoutingBenes
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Beneš input tables for the routed Walsh stages -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.RoutingTable

open IntegerMultiplication Code

/-- Binary fields in the most-significant-first order read by the Beneš compiler. -/
noncomputable def binaryRows (d : Tally) (rows : List Row) : Benes.RawTable :=
  rows.map (fun t => (CRTTable.wordField (d,t.1),CRTTable.wordField (d,t.2)))

theorem binaryRows_poly : Poly (fun x : Tally × List Row => binaryRows x.1 x.2) := by
  have h (get : Row → Tally) (H : Easy get) :
      Poly (fun p : Tally × Row => CRTTable.wordField (p.1,get p.2)) :=
    (Easy.fst.pair (Easy.snd.compose H)).compose CRTTable.wordField_easy |>.poly
  exact Poly.push [] default ((h _ Easy.fst).pair (h _ Easy.snd))

theorem field_val {d : ℕ} (i : Fin (2^d)) :
    CRTTable.wordField (tally d,tally i.val) = List.ofFn (CRTTable.wordEquiv d i) := by
  rw [CRTTable.wordField_eq, CRTTable.ofFn_wordEquiv]
  simp [Bits.short,Nat.mod_eq_of_lt i.isLt]

/-- The order of rows is arbitrary once the list enumerates every source index exactly once. -/
theorem binaryRows_represents {n d : ℕ} {A : Type} (enum : Fin n ≃ A)
    (rank : A ≃ Fin (2^d)) (p : Equiv.Perm A) :
    let e := rank.trans (CRTTable.wordEquiv d)
    Benes.RawRepresents (e.symm.trans (p.trans e))
      (binaryRows (tally d) (List.ofFn fun z =>
        (tally (rank (enum z)).val,tally (rank (p (enum z))).val))) := by
  let e := rank.trans (CRTTable.wordEquiv d)
  refine ⟨List.ofFn (enum.trans e), List.nodup_ofFn.mpr (enum.trans e).injective,
    (fun x => List.mem_ofFn.mpr ((enum.trans e).surjective x)),?_⟩
  rw [binaryRows,List.map_ofFn,List.map_ofFn]
  apply congrArg List.ofFn
  funext z
  simp only [Function.comp_apply,field_val,Equiv.trans_apply]
  change (_,List.ofFn (e (p (enum z)))) = (_,List.ofFn (e (p (e.symm (e (enum z))))))
  rw [Equiv.symm_apply_apply]
  rfl

theorem binaryRows_swap_represents {n d : ℕ} {A : Type} (enum : Fin n ≃ A)
    (rank : A ≃ Fin (2^d)) (p : Equiv.Perm A) :
    let e := rank.trans (CRTTable.wordEquiv d)
    Benes.RawRepresents (e.symm.trans (p.symm.trans e))
      (binaryRows (tally d) ((List.ofFn fun z =>
        (tally (rank (enum z)).val,tally (rank (p (enum z))).val)).map Prod.swap)) := by
  have h := binaryRows_represents (enum.trans p) rank p.symm
  rw [List.map_ofFn]
  simpa only [Function.comp_def,Prod.swap_prod_mk,Equiv.trans_apply,Equiv.symm_apply_apply] using h

/-- Both directions of a physical routed slot, ready for the Beneš compiler. -/
noncomputable def rawRouting (p : (Strides × Dimensions) × Tally) : Benes.RawTable × Benes.RawTable :=
  let t := physicalTables p.1.1 p.1.2
  (binaryRows p.2 t.1,binaryRows p.2 t.2)

theorem both_with_parameter {X Y Z T : Type} [Codec X] [Codec Y] [Codec Z] [Codec T]
    (f : X → Y × Y) (g : Z × Y → T) (hf : Poly f) (hg : Poly g) :
    Poly (fun x : X × Z => (g (x.2,(f x.1).1),g (x.2,(f x.1).2))) := by
  have rows := (Easy.fst (X := X) (Y := Z)).poly.compose hf
  have width := (Easy.snd (X := X) (Y := Z)).poly
  exact ((width.pair rows.fstCompose).compose hg).pair ((width.pair rows.sndCompose).compose hg)

theorem rawRouting_poly : Poly rawRouting :=
  both_with_parameter (fun p : Strides × Dimensions => physicalTables p.1 p.2)
    (fun p : Tally × List Row => binaryRows p.1 p.2) physicalTables_poly binaryRows_poly

end ShortFourier.RoutingTable

namespace BoxFin

open SynchronizedBlocks ShortFourier IntegerMultiplication IntegerMultiplication.Code
variable {k L : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k L box)
  [∀ i, NeZero (modulus box i)] (j : Fin (box.length/4))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
/-- The global compiler's two routed permutations have constructive Beneš raw tables
on every address bit of the block, including the idle and borrowed cells. -/
theorem rawRouting_benes (w : Fin (count j) → ℕ)
    (har : ∀ i, blockModulus j i ≤ 2^(w i))
    (hborrow : ∀ i, 2*2^(w i) ≤ 8*blockModulus j i)
    (he : Even (Fintype.card (BlockAddress (BoxAxis box) j))) (i : Fin (count j)) (b : Fin 15) :
    let a := blockModulus (box := box) j
    let c := blockPadding (box := box) j
    let d := RoutingTable.dimensions (BatchWord.fiberCount a c i) (a i) (c i) (2^w i) b
    let m := BatchWord.completeMatching a c w (blockSpectators hb j) har hborrow he i b
    let perm := m.symm.trans (numberedBits hb j).symm
    let e := (blockBitRank hb j).trans (CRTTable.wordEquiv (physicalWidth j))
    let t := RoutingTable.rawRouting ((routingStrides j i,d), tally (physicalWidth j))
    Benes.RawRepresents (e.symm.trans (perm.trans e)) t.1 ∧
      Benes.RawRepresents (e.symm.trans (perm.symm.trans e)) t.2 := by
  let a := blockModulus (box := box) j
  let c := blockPadding (box := box) j
  let m := BatchWord.completeMatching a c w (blockSpectators hb j) har hborrow he i b
  let enum := (BatchWord.interleave he).symm.trans m
  let perm := m.symm.trans (numberedBits hb j).symm
  have graph := physicalTables_graph hb j w har hborrow he i b
  dsimp only [RoutingTable.rawRouting]
  rw [graph]
  constructor
  · apply RoutingTable.binaryRows_represents (rank := blockBitRank hb j) (p := perm) (enum := enum)
  · apply RoutingTable.binaryRows_swap_represents (rank := blockBitRank hb j) (p := perm) (enum := enum)

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationDirectory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the complete block permutation directory of a directed row -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord.PermDirectory

open IntegerMultiplication Code Strip Staff SynchronizedBorrowing SynchronizedLayers.ScheduleProgram
open PermHeader

noncomputable abbrev BlockInput := Block × Bool × Option SlotDescriptor

noncomputable def input (X : Type) [Codec X] : Regime X := ⟨Code.size,send,Dom.base _⟩

noncomputable abbrev Directed := Bool × Row SlotDescriptor

noncomputable def indexed (gs : List Block) := zipFair [] ([] : Block) (Iter.lineup (ruler gs), gs)

end ShortFourier.BatchWord.PermDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PermutationLayoutPorts
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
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

variable [∀ i, NeZero (modulus box i)]

theorem packedRecord_blockBit (y : Block 2 k) (j : Fin (box.length/4))
    (r : Fin (physicalWidth (box := box) j)) :
    ((packedRecord hb hd (Controlled.flatAddress 2 k y)).2 j) r =
      Controlled.prefixBit y (packedPort hb hd ⟨j,r⟩) := by
  rw [packedRecord_port, ← packedPort_val hb hd]
  simpa using (Controlled.prefixBit_address (Controlled.flatAddress 2 k y) (packedPort hb hd ⟨j,r⟩)).symm

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridDigits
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

/-- A single framed digit initializer, with both widths carried by tape rulers.
The magnitude word is little endian as in the reversed input scan. -/
noncomputable def encodeDigit (args : Bits.Word × Code.Tally × Code.Tally) : Dusk.Pair :=
  (Bits.resize (args.2.2, Code.fill false args.2.1 ++ args.1), Code.fill false args.2.2)

@[fun_prop]
theorem encodeDigit_easy : Code.Easy encodeDigit := by unfold encodeDigit; fun_prop

end FixedPoint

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

noncomputable def qreg (X : Type) [Codec X] : Regime X := ⟨Code.size,send,Dom.base _⟩

end Benes.FieldDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRowMembership
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.ShortFourier.RoutedWalsh.code_kinds _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Provenance and kind of each nonidle scheduled instruction -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedLayers.ScheduleProgram

/-- A live field comes from this block's own word, and its kind equals the row tag. -/
theorem plan_read_spec {X : Type} {n : ℕ} (kind : X → Kind) (w : Fin n → List X) (D : ℕ)
    (r : Row X) (hr : r ∈ plan kind (List.ofFn w,IntegerMultiplication.Code.tally D))
    (i : Fin n) (x : X) (hx : readBlock r i.val = some x) :
    x ∈ w i ∧ kindCode (kind x) = r.1 := by
  rw [plan_eq_schedule] at hr
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
  have hx' : l.action i = some x := by simpa using hx
  have hm : x ∈ (schedule (fun _ => kind) D w).filterMap (fun t => t.action i) :=
    List.mem_filterMap.mpr ⟨l,hl,hx'⟩
  rw [schedule_filterMap] at hm
  exact ⟨List.mem_of_mem_take hm, congrArg kindCode (l.compatible i x hx')⟩

end SynchronizedLayers.ScheduleProgram

namespace ShortFourier.BatchWord

open IntegerMultiplication.Code SynchronizedLayers SynchronizedLayers.ScheduleProgram SynchronizedBlocks

/-- The adjoint branch reverses row order and preserves all local opcode fields. -/
theorem directed_mem {k : ℕ} {dir : Bool} {r : Bool × Row SlotDescriptor}
    (hr : r ∈ directedPlan (dir,tally k)) : r.1 = dir ∧ r.2 ∈ boxPlan (tally k) :=
  orient_mem (w := boxPlan (tally k)) (dir := dir) hr

theorem directed_read_spec {k : ℕ} {dir : Bool} {r : Bool × Row SlotDescriptor}
    (hr : r ∈ directedPlan (dir,tally k)) (i : Fin ((CoprimeBox.box k).length/4))
    {z : SlotDescriptor} (hz : readBlock r.2 i.val = some z) :
    z ∈ localSlots (block (List.ofFn fun t : Fin (count i) => tally (paddedLog (BoxFin.modulus (CoprimeBox.box k) (axis i t))))) ∧
    kindCode (slotKind z) = r.2.1 := by
  have h := (directed_mem hr).2
  rw [boxPlan_eq] at h
  exact plan_read_spec slotKind _ _ r.2 h i z hz

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationCases
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact local cases of an emitted permutation slot -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord

open IntegerMultiplication.Code SynchronizedBlocks SynchronizedLayers SynchronizedLayers.ScheduleProgram AxisWord

/-- Each permutation is either a direct bit permutation from the local transform or
one of the two routes around a placed half-Walsh. The local axis and batch are
the actual typed indices used to generate its descriptor. -/
theorem local_permutation_cases {m : ℕ} (w : Fin m → ℕ) (z : SlotDescriptor)
    (hz : z ∈ localSlots (block (List.ofFn fun i => tally (w i))))
    (hk : slotKind z = .permutation) :
    ∃ (i : Fin m) (b : Fin 15) (op : Inst), op ∈ fixedWord (tally (w i)) ∧
      z.1 = encode (i,b,op) ∧
      ((z.2=[] ∧ (op.1.length=0 ∨ op.1.length=18)) ∨
        (op.1.length=10 ∧ (z.2=tally 1 ∨ z.2=tally 8))) := by
  obtain ⟨d,hd,hz⟩ := List.mem_flatMap.mp hz
  rw [block_eq_typed] at hd
  obtain ⟨⟨i,b,op⟩,hg,rfl⟩ := List.mem_map.mp hd
  obtain ⟨i',_,hi⟩ := List.mem_flatMap.mp hg
  obtain ⟨b',_,hb⟩ := List.mem_flatMap.mp hi
  obtain ⟨x,hx,h⟩ := List.mem_map.mp hb
  cases h
  refine ⟨i,b,op,hx,?_⟩
  by_cases ht : op.1.length = 10
  · rw [show lower (encode (i,b,op)) = microcode.map (fun t => (encode (i,b,op),t)) by simp [lower,encode,ht]] at hz
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hz
    refine ⟨rfl,Or.inr ⟨ht,?_⟩⟩
    simp only [microcode,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h|h|h|h|h|h|h|h <;> subst t <;> simp_all [slotKind,microKind]
  · rw [show lower (encode (i,b,op)) = [(encode (i,b,op),[])] by simp [lower,encode,ht],List.mem_singleton] at hz
    subst z
    refine ⟨rfl,Or.inl ⟨rfl,?_⟩⟩
    by_contra! hn
    simp [slotKind,encode,instructionKind,hn.1,hn.2] at hk
    by_cases h14 : op.1.length = 14 <;> simp [ht,h14] at hk

theorem directed_permutation_cases {k : ℕ} {dir : Bool} {r : Bool × Row SlotDescriptor}
    (hr : r ∈ directedPlan (dir,tally k)) (hperm : r.2.1 = kindCode .permutation)
    (j : Fin ((CoprimeBox.box k).length/4)) {z : SlotDescriptor} (hz : readBlock r.2 j.val = some z) :
    ∃ (i : Fin (count j)) (b : Fin 15) (op : Inst),
      op ∈ fixedWord (tally (expAt (CoprimeBox.box k) j i)) ∧ z.1 = encode (i,b,op) ∧
      ((z.2=[] ∧ (op.1.length=0 ∨ op.1.length=18)) ∨
        (op.1.length=10 ∧ (z.2=tally 1 ∨ z.2=tally 8))) := by
  obtain ⟨hl,hk⟩ := directed_read_spec hr j hz
  exact local_permutation_cases (expAt (CoprimeBox.box k) j) z hl (kindCode_injective (hk.trans hperm))

end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBatchHeader
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical prefix lookups for a selected Fourier batch of raw switch tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader
open IntegerMultiplication IntegerMultiplication.Code

noncomputable abbrev Directory := List (Tally × RawTable)
noncomputable abbrev Positions := List Tally
noncomputable abbrev Context := Directory × Positions
noncomputable abbrev Input := (Bool × Tally) × Context × List Tally

noncomputable def widths (d : Directory) : List Tally := d.map Prod.fst

@[fun_prop] theorem widths_poly : Poly widths := Poly.maps _ Easy.fst.poly

/-- Consult the inverse position table at every natural port of the full selected word,
including the active port (whose value is ignored by the switch queries). -/
noncomputable def row (x : Context × Tally) : BlockPlan RawTable :=
  let r := Iter.pick (([],[]) : Tally × RawTable) (x.1.1,x.2)
  let natural := FieldDirectory.ports (widths x.1.1,x.2)
  (r.2,r.1,polyPush (Iter.pick ([] : Tally)) (x.1.2,natural))

@[fun_prop] theorem row_poly : Poly row := by
  let X := Context × Tally
  have pick := (show Poly (fun x : X => (x.1.1,x.2)) by fun_prop).compose
    (Iter.facile (([],[]) : Tally × RawTable)).poly
  have src := (show Poly (fun x : X => (widths x.1.1,x.2)) by fun_prop).compose FieldDirectory.ports_poly
  have rel := ((show Poly (fun x : X => x.1.2) by fun_prop).pair src).compose
    (Poly.push [] [] (Iter.facile ([] : Tally)).poly)
  exact pick.sndCompose.pair (pick.fstCompose.pair rel)

noncomputable def plan (x : Input) : BatchPlan RawTable :=
  ((x.1.1,x.1.2,[]),polyPush row (x.2.1,x.2.2))

theorem plan_poly : Poly plan := by
  let e : Context := ([],[])
  exact (show Poly (fun x : Input => (x.1.1,x.1.2,([] : List Tally))) by fun_prop).pair
    ((show Poly (fun x : Input => x.2) by fun_prop).compose (Poly.push e [] row_poly))

theorem plan_eq {d b k : ℕ} (w : Fin d → ℕ) (t : Fin d → RawTable) (subset : Fin b → Fin d)
    (port : (q : Fin d) → Fin (w q) → Fin k)
    (natural : ∀ q i, (port q i).val = FieldDirectory.position w q i)
    (relative : Fin k → ℕ) (side : Bool) (j : ℕ) :
    plan ((side,tally j),
      (List.ofFn (fun q => (tally (w q),t q)),List.ofFn fun z => tally (relative z)),
      List.ofFn fun q => tally (subset q).val) =
    makePlan side j [] (fun q => w (subset q)) (fun q => t (subset q))
      (fun q i => relative (port (subset q) i)) := by
  simp only [plan,makePlan,polyPush,List.map_ofFn,Prod.mk.injEq,true_and]
  apply congrArg List.ofFn
  funext q
  simp only [Function.comp_apply,row,Iter.entry,widths,List.map_ofFn,Prod.mk.injEq,true_and]
  rw [show (Prod.fst ∘ fun q => (tally (w q),t q)) = (fun q => tally (w q)) from rfl]
  rw [FieldDirectory.ports_eq]
  simp only [polyPush,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,← natural,Iter.entry]

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationQuery
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the switch bit from the actual relocated physical prefix -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader
open IntegerMultiplication Code Adic Controlled Controlled.PermutationLayout

variable {p b G low c d : ℕ}

theorem listBit {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    Benes.prefixBit (List.ofFn v,tally i.val) = v i := by
  have h : (List.ofFn v)[i.val]?.getD false = v i := by simp
  rw [← List.head?_drop] at h
  unfold Benes.prefixBit
  rw [tally_length]
  cases eq : (List.ofFn v).drop i.val <;> simpa only [eq,List.head?,List.headD,Option.getD] using h

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationPrepared
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The compiled Fourier switch stage on the original physical address -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader
open IntegerMultiplication Code Adic Controlled Controlled.PermutationLayout BoxFin

variable {p b G low c L : ℕ} {box : List (ℕ × ℕ)} [∀ i, NeZero (modulus box i)]

/-- The controls on the target word are literal queries into the represented batch
tables, evaluated on the bits extracted from the prepared prefix. -/
noncomputable def switchControl {d : ℕ} (width : Fin d → ℕ) (t : Fin d → RawTable) (subset : Fin b → Fin d)
    (slot : (q : Fin d) → Fin (width q) → ℕ) (side : Bool) (j : ℕ) (prefixBits : Block 2 p)
    (q : Fin b) : Bool :=
  queryBit (query (width (subset q)) (t (subset q)) side j
    (prefixWordAt (slot (subset q)) (List.ofFn (Controlled.prefixBit prefixBits))))

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationPrepare
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generate both physical address permutations and every switch query from one batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader
open IntegerMultiplication Code Controlled Controlled.PermutationLayout

noncomputable abbrev Staging := (Reflections.Table × Reflections.Table) × BatchPlan RawTable

end Benes.PackedBatchHeader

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

theorem packed_cast {k k' L : ℕ} {box : List (ℕ × ℕ)} [∀ i, NeZero (modulus box i)]
    (ha : BoxShape.Valid k L box) (hb : BoxShape.Valid k' L box) (hd : 4 ≤ box.length)
    (e : k=k') (v : Fin (2^k)) : packedRecord ha hd v =
        packedRecord hb hd (Fin.cast (congrArg (2^·) e) v) := by
  subst k'
  rfl

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationActualPull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a native batched switch through the declared operand width -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader
open IntegerMultiplication Adic Controlled Controlled.PermutationLayout BoxFin

/-- Change only the declared number of address bits; the underlying word and rank stay fixed. -/
noncomputable def castWord {a k : ℕ} (e : a=k) : Block 2 a ≃ Block 2 k := Equiv.cast (congrArg (Block 2) e)

theorem castWord_rank {a k : ℕ} (e : a=k) (y : Block 2 a) :
    flatAddress 2 k (castWord e y) = Fin.cast (congrArg (2^·) e) (flatAddress 2 a y) := by
  cases e
  rfl

variable {k L p b G low : ℕ} {box : List (ℕ × ℕ)} [∀ i, NeZero (modulus box i)]
variable (hb : BoxShape.Valid k L box) (hd : 4 ≤ box.length)

/-- Natural physical ranks read as the fields of the factor box. -/
noncomputable def recordAddress : Block 2 k ≃ PackedAddress Unit (physicalWidth (box:=box)) :=
  (flatAddress 2 k).trans (packedRecord hb hd)

universe u

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit dimensions at a variable-reserve Fourier pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1200000
namespace Benes.PackedBatchHeader

open IntegerMultiplication Code Staff Strip Carry Controlled ShortFourier.BatchWord

noncomputable def params (X : Type) [Codec X] : Regime X := ⟨Code.size,send,Dom.base _⟩

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end


