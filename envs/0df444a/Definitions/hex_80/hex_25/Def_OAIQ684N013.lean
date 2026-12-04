-- Prove2me | Definitions.hex_80.hex_25.Def_OAIQ684N013
-- name    : OAIQ684N013
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:28:24.713188+00:00
-- url     : https://prove2.me/theorems/8025d963-4ba8-5f2f-acc2-7d0b59b63833
-- title:
--   Definitions bundle OAIQ684N013 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 706 declarations of OpenAI's Lean: 265 definitions, 4 inductive types or structures, 2 instances and 435 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Dune.GrainV`, `OAI.Computability.IntegerMultiplication.Dune.Hint`, `OAI.Computability.IntegerMultiplication.Dune.Lexi`, `OAI.Computability.IntegerMultiplication.Dune.interior`, `OAI.Computability.IntegerMultiplication.Garden.Academy`, `OAI.Computability.IntegerMultiplication.Garden.canon`, `OAI.Computability.IntegerMultiplication.Garden.curves`, `OAI.Computability.IntegerMultiplication.Garden.herb`, `OAI.Computability.IntegerMultiplication.Garden.ocean`, `OAI.Computability.IntegerMultiplication.Garden.stream`, `OAI.Computability.IntegerMultiplication.Garden.tide`, `OAI.Computability.IntegerMultiplication.Garden.tuned`, `OAI.Computability.IntegerMultiplication.Lea.Capacity`, `OAI.Computability.IntegerMultiplication.Lea.LongPx`, `OAI.Computability.IntegerMultiplication.Lea.boxes`, `OAI.Computability.IntegerMultiplication.Lea.crop`, `OAI.Computability.IntegerMultiplication.Lea.fluid`, `OAI.Computability.IntegerMultiplication.Lea.parcel`, `OAI.Computability.IntegerMultiplication.Lea.tagK`, `OAI.Computability.IntegerMultiplication.Net.Shuttle.cycle`, `OAI.Computability.IntegerMultiplication.Net.Walsh.manifest`, `OAI.Computability.IntegerMultiplication.Net.Walsh.slip`, `OAI.Computability.IntegerMultiplication.Scale.RoomLine.Sieve`, `OAI.Computability.IntegerMultiplication.Scale.RoomLine.d`, `OAI.Computability.IntegerMultiplication.Scale.beam`, `OAI.Computability.IntegerMultiplication.Scale.parameters`, `OAI.Computability.IntegerMultiplication.Wave.Fx`, `OAI.Computability.IntegerMultiplication.Wave.Layout0`, `OAI.Computability.IntegerMultiplication.Wave.joltB`, `OAI.Computability.IntegerMultiplication.Wave.markFarm`, `OAI.Computability.IntegerMultiplication.Wave.sZ`, `OAI.Computability.IntegerMultiplication.Wave.symB`, `OAI.Computability.IntegerMultiplication.Wave.tablet`, `OAI.Computability.IntegerMultiplication.Wave.writeP`, `OAI.Computability.NearSquareRoot.AffineAddress.headerCount`, `OAI.Computability.NearSquareRoot.BatchFrame.tail`, `OAI.Computability.NearSquareRoot.Benes.FieldDirectory.IDQuery`, `OAI.Computability.NearSquareRoot.Benes.FieldDirectory.activeIDs`, `OAI.Computability.NearSquareRoot.Benes.FieldDirectory.activeRow`, `OAI.Computability.NearSquareRoot.Benes.FieldDirectory.selected` and 229 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `FiniteFourier_PrimeRectangleDiagonal`, `IntegerMultiplication_Dune_Channel`, `IntegerMultiplication_Dune_Gate`, `IntegerMultiplication_Dune_Lace`, `IntegerMultiplication_Dune_Site`, `IntegerMultiplication_Garden_Air`, `IntegerMultiplication_Garden_Burst`, `IntegerMultiplication_Garden_Flurry`, `IntegerMultiplication_Garden_Furrow`, `IntegerMultiplication_Garden_Germ`, `IntegerMultiplication_Garden_Hay`, `IntegerMultiplication_Garden_Walk`, `IntegerMultiplication_Grid_Bond`, `IntegerMultiplication_Halo_Minor`, `IntegerMultiplication_Lea_Crops`, `IntegerMultiplication_Lea_Input`, `IntegerMultiplication_Lea_Pose`, `IntegerMultiplication_Lea_Ruler`, `IntegerMultiplication_Net_Reward`, `IntegerMultiplication_Net_Second`, `IntegerMultiplication_Net_Special`, `IntegerMultiplication_Net_Stamp`, `IntegerMultiplication_Net_Triple`, `IntegerMultiplication_Net_Weight`, `IntegerMultiplication_Param_Axis`, `IntegerMultiplication_Param_Base`, `IntegerMultiplication_Param_Costs`, `IntegerMultiplication_Param_Cut`, `IntegerMultiplication_Param_Payout`, `IntegerMultiplication_Param_Saves`, `IntegerMultiplication_Param_Shape`, `IntegerMultiplication_Param_Space`, `IntegerMultiplication_Scale_Deeds`, `IntegerMultiplication_Scale_Newsroom`, `IntegerMultiplication_Scale_Season`, `IntegerMultiplication_Scale_Stars`, `IntegerMultiplication_Star_Music`, `IntegerMultiplication_Star_Shelf`, `IntegerMultiplication_Star_Stroke`, `IntegerMultiplication_Strip_Rails`, `IntegerMultiplication_Wave_Chart`, `IntegerMultiplication_Wave_Circle`, `IntegerMultiplication_Wave_Frame`, `IntegerMultiplication_Wave_Local`, `IntegerMultiplication_Wave_Numbers`, `IntegerMultiplication_Wave_Ordinal`, `IntegerMultiplication_Wave_Reel`, `IntegerMultiplication_Wave_Ticket`, `IntegerMultiplication_Winds`, `NearSquareRoot_BoxMask`, `NearSquareRoot_BoxMaskHeader`, `NearSquareRoot_BoxMaskStep`, `NearSquareRoot_CRTBalanced`, `NearSquareRoot_CRTControlledFlat`, `NearSquareRoot_CRTControlledMask`, `NearSquareRoot_CRTControlledRow`, `NearSquareRoot_CRTControlledRowControls`, `NearSquareRoot_CRTControlledWordSlots`, `NearSquareRoot_CRTIsomorphism`, `NearSquareRoot_CRTRouting`, `NearSquareRoot_CRTTableArithmetic`, `NearSquareRoot_CRTTableBatch`, `NearSquareRoot_CRTTableBenesCertificate`, `NearSquareRoot_CRTTableBenesQuery`, `NearSquareRoot_CRTTableCoefficients`, `NearSquareRoot_CRTTableControlPacking`, `NearSquareRoot_CRTTableElimination`, `NearSquareRoot_CRTTableInput`, `NearSquareRoot_CRTTableInputRows`, `NearSquareRoot_CRTTableInterval`, `NearSquareRoot_CRTTableInvalid`, `NearSquareRoot_CRTTableLevel`, `NearSquareRoot_CRTTableLevelEntry`, `NearSquareRoot_CRTTableLookup`, `NearSquareRoot_CRTTableMerge`, `NearSquareRoot_CRTTableNativePlan`, `NearSquareRoot_CRTTableNativePlanAction`, `NearSquareRoot_CRTTableNativePlanGeometry`, `NearSquareRoot_CRTTableNativePlanReads`, `NearSquareRoot_CRTTableNativePlanSpec`, `NearSquareRoot_CRTTableNode`, `NearSquareRoot_CRTTableNumericPorts`, `NearSquareRoot_CRTTableObserved`, `NearSquareRoot_CRTTablePackedAddress`, `NearSquareRoot_CRTTablePackedLayer`, `NearSquareRoot_CRTTablePackedRun`, `NearSquareRoot_CRTTablePrefix`, `NearSquareRoot_CRTTablePrefixProgram`, `NearSquareRoot_CRTTablePrepared`, `NearSquareRoot_CRTTableRelocate`, `NearSquareRoot_CRTTableRotation`, `NearSquareRoot_CRTTableSemantics`, `NearSquareRoot_CRTTableStage`, `NearSquareRoot_CRTTableStageHeader`, `NearSquareRoot_CRTTableStageSlots`, `NearSquareRoot_CRTTableSubstitution`, `NearSquareRoot_CRTTableTags`, `NearSquareRoot_CRTTableWeights`, `NearSquareRoot_CRTTableWordPorts`, `NearSquareRoot_InterchangeBatchFrame`, `NearSquareRoot_InterchangeROMAddressAffineClass`, `NearSquareRoot_InterchangeROMAddressAffineEstimate`, `NearSquareRoot_InterchangeROMAddressAffineNative`, `NearSquareRoot_InterchangeROMAddressAffineNativeRows`, `NearSquareRoot_InterchangeROMAddressAffineProject`, `NearSquareRoot_InterchangeROMAddressLanes`, `NearSquareRoot_InterchangeROMAffineLag`, `NearSquareRoot_InterchangeROMBinaryHalo`, `NearSquareRoot_InterchangeROMBinaryHaloMask`, `NearSquareRoot_InterchangeROMBinaryHaloNative`, `NearSquareRoot_InterchangeStageLift`, `NearSquareRoot_InterchangeSupportDomain`, `NearSquareRoot_InterchangeSupportedToken`, `NearSquareRoot_KernelBinaryQueryTransfer`, `NearSquareRoot_PermutationLayoutBatch`, `NearSquareRoot_PermutationLayoutConjugate`, `NearSquareRoot_PermutationLayoutMask`, `NearSquareRoot_PhysicalWalshXorOpcode`, `NearSquareRoot_PrecisionButterfly`, `NearSquareRoot_PrecisionButterflyArray`, `NearSquareRoot_PrecisionButterflyComputed`, `NearSquareRoot_PrecisionButterflyHeader`, `NearSquareRoot_PrecisionButterflyLayer`, `NearSquareRoot_PrecisionButterflyPrepare`, `NearSquareRoot_PrecisionButterflyRun`, `NearSquareRoot_PrecisionGrid`, `NearSquareRoot_PrecisionGridTask`, `NearSquareRoot_SynchronizedBatchDecode`, `NearSquareRoot_SynchronizedBatchPlacement`, `NearSquareRoot_SynchronizedBatchWordSemantics`, `NearSquareRoot_SynchronizedBlockPermutationQuery`, `NearSquareRoot_SynchronizedBlockPermutationTable`, `NearSquareRoot_SynchronizedBoxRow`, `NearSquareRoot_SynchronizedCRTStream`, `NearSquareRoot_SynchronizedControlledWalsh`, `NearSquareRoot_SynchronizedFixedSemantics`, `NearSquareRoot_SynchronizedHalfAddressTape`, `NearSquareRoot_SynchronizedInternalRouting`, `NearSquareRoot_SynchronizedPermutationActiveIDs`, `NearSquareRoot_SynchronizedPermutationActivePorts`, `NearSquareRoot_SynchronizedPermutationActual`, `NearSquareRoot_SynchronizedPermutationActualPull`, `NearSquareRoot_SynchronizedPermutationDirectory`, `NearSquareRoot_SynchronizedPermutationDirectoryCorrect`, `NearSquareRoot_SynchronizedPermutationDirectoryOffsets`, `NearSquareRoot_SynchronizedPermutationDirectoryTicket`, `NearSquareRoot_SynchronizedPermutationNative`, `NearSquareRoot_SynchronizedPermutationPassProgram`, `NearSquareRoot_SynchronizedPermutationPointFinite`, `NearSquareRoot_SynchronizedPermutationPrepare`, `NearSquareRoot_SynchronizedPermutationPrepared`, `NearSquareRoot_SynchronizedPermutationQuery`, `NearSquareRoot_SynchronizedPermutationSeed`, `NearSquareRoot_SynchronizedPermutationSweepDirectory`, `NearSquareRoot_SynchronizedPermutationSweepEffectiveChoice`, `NearSquareRoot_SynchronizedPermutationSweepEffectiveSeed`, `NearSquareRoot_SynchronizedPermutationSweepExecute`, `NearSquareRoot_SynchronizedPermutationSweepGeometry`, `NearSquareRoot_SynchronizedPermutationSweepGeometryRow`, `NearSquareRoot_SynchronizedPermutationTarget`, `NearSquareRoot_SynchronizedPermutationTargetTape`, `NearSquareRoot_SynchronizedPermutationUniversal`, `NearSquareRoot_SynchronizedPermutationUniversalNative`, `NearSquareRoot_SynchronizedRadixAddress`, `NearSquareRoot_SynchronizedRadixAddressTape`, `NearSquareRoot_SynchronizedRadixLayers`, `NearSquareRoot_SynchronizedSlotTable`.
--
--   **Imports.** It imports the published bundles `Def_OAIIntMulTapeModel`, `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002`, `Def_OAIQ684E003`, `Def_OAIQ684E004` and `Def_OAIQ684E006`; the bundles `OAIQ684N005`, `OAIQ684N006`, `OAIQ684N007` and `OAIQ684N008` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N017`, `OAIQ684N018`, `OAIQ684N019`, `OAIQ684N020` and `OAIQ684N021`; the statements `OAI_Computability_NearSquareRoot_EffectiveBoundedTask_Family_left_q684`, `OAI_Computability_NearSquareRoot_EffectiveBoundedTask_Family_pairCalls_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_effectiveChooseResult_q684` and `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_outer_q684`; the proofs of `OAI_Computability_NearSquareRoot_EffectiveBoundedTask_Family_left_q684` and `OAI_Computability_NearSquareRoot_EffectiveBoundedTask_Family_pairCalls_q684`.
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
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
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
import Definitions.hex_dc.hex_68.Def_OAIQ684N005
import Definitions.hex_93.hex_de.Def_OAIQ684N006
import Definitions.hex_1e.hex_49.Def_OAIQ684N007
import Definitions.hex_a5.hex_b2.Def_OAIQ684N008

section
-- module Solutions.OAIQ684N.FiniteFourier_PrimeRectangleDiagonal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ordinary query on the diagonal label blocks -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
namespace BitRoutingGeometry
variable {ℓ L b : ℕ} [Fact ℓ.Prime] (G : BitRoutingGeometry ℓ L b)

/-- On its own label the transfer is the ordinary query power. -/
theorem transfer_self {K : Type*} [CommRing K] [Invertible (ℓ : K)] {ζ : K}
    (hζ : IsPrimitiveRoot ζ ℓ) [PrimeSpectrumOrthogonal hζ] {m : ℕ} (f : ℕ) (a : (ZMod ℓ)ˣ) (j : Fin m) (v : BitLabel L b) :
    G.transfer hζ f a j v v =
      ((primeSpectrumQuery hζ (fun ω : G.RowAddress m f => primeCommonQueryExponents ω j)) ^
        (a : ZMod ℓ).val).toMatrix' := by
  have hd := G.dim_pos
  have hdim : Fintype.card (Unit ⊕ Fin (G.D-1)) = G.D := by simp; omega
  have h := primeCommonKernel_eq_queryPower (C := Fin f) hζ G.form _ _
      (primeCommonLabelMap_pair _ _ _ (G.labelCharts v).pair) j a
  simp only [hdim] at h
  ext x y
  rw [transfer, queryChart, h]
  exact toMatrixEntry_congr _ _ _ _ _ _ _

end BitRoutingGeometry
end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Triple
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

variable {R : Type} [Ring R]

theorem phase_good (h : R) (hc : h + h = 1) :
    (phase (J:=J)).good h := by
  intro e g
  rw [Fintype.sum_sum_type]
  change (∑ c : J,
    Amount.read h (if c ∈ g.val then .half false else .none) *
      Amount.read h (spot e c)) +
      (∑ _ : Fin 1, Amount.read h (.half true) * Amount.read h (.unit false)) +
      (if (phase (J:=J)).near e g then
        Amount.read h (if common e g = 2 then .half true else .half false) else 0) =
    if e = g then _ else _
  simp_rw [half_read, read_spot, dotinc]
  simp only [phase, ← common_symm g e, decide_eq_true_eq,
    Fintype.sum_unique, Amount.read, ite_true, if_true, ite_false, if_false, Bool.false_eq_true,
    mul_one, show (e=g) ↔ common g e = 3 from Eq.comm.trans (max_iff g e).symm]
  generalize he : common g e = n
  have : n ≤ 3 := he ▸ common_le g e
  interval_cases n <;> norm_num [nsmul_eq_mul]
  · rw [two_mul]; abel
  rw [show (3:R) = 2+1 by norm_num, add_mul, two_mul, one_mul, hc]
  abel

end Triple
end Net

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Reward
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.march_len _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.rhythm_len _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.book _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm'' _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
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

theorem binPermission (c : 8 ≤ Fintype.card J) (t u : Triple J) (adj : t=u ∨ phase.near t u = true) :
    Nonempty (License (Triple J) J (ZMod 2) (fun c => c.pull = c.push.transpose) binary t u) := by
  obtain ⟨i,j,d,m⟩ := exterior c t u
  let pid := fun a : Triple J => if a=t then i else j
  have ds : t ≠ u → pid t ≠ pid u := fun q => by simpa [pid,Ne.symm q]
  apply License.byKick (oneIn _) pid ds double
  · intro a h b k
    rw [dot_inc]
    by_cases ab : a=b
    · subst b
      rw [common_self, ite_eq_left rfl]
      decide
    have hc : phase.near a b = true := by
      rcases adj with rfl|x
      · simp_all
      rcases h with rfl|rfl <;> rcases k with rfl|rfl
      all_goals first | contradiction | exact x | exact (phase_near_symm ..).trans x
    have cq : common a b % 2 = 0 := by simpa [phase] using hc
    have cl := common_le a b
    have : common a b = 0 ∨ common a b = 2 := by omega
    rcases this with hv|hv
    · simp [hv,ab]
    rw [hv, ite_eq_right ab]
    decide
  intro a h b k
  have ⟨x,y⟩ := m b k
  unfold oneIn
  dsimp [pid]
  split <;> simp_all

end Net.Triple

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Weight
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.Quarter.bright _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.Quarter.fine _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.Quarter.null _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.Quarter.sing _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.common _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.kernel_at _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.osc_zero _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh

open Finset Matrix Tensor
variable {J : Type} [Fintype J] [DecidableEq J]
omit [DecidableEq J] in
theorem plus (v w : Addr J) :
    weight (v+w)= weight v + weight w + exp2 (v ⬝ᵥ w) := by
  simp [weight, polar, dotProduct, map_sum, Finset.sum_add_distrib]
omit [DecidableEq J] in
theorem both (v w : Addr J) (h : v ⬝ᵥ w = 0) :
    weight (v+w)= weight v + weight w := by rw [plus,h,map_zero,add_zero]
omit [DecidableEq J] in
theorem odd (v : Addr J) (h : v ⬝ᵥ v = 1) : 2*weight v = 2 := by
  have d := plus v v
  rw [add_self,weight_zero,h, show exp2 1=2 by decide, flip_clock] at d
  revert d
  generalize weight v = k
  revert k; decide

theorem independent (t : Finset J) (f : J → Addr J)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → f i ⬝ᵥ f j = 0) :
    weight (∑ i ∈ t, f i) = ∑ i ∈ t, weight (f i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have q (i : J) (hi : i∈s) : f k ⬝ᵥ f i = 0 :=
      h _ (by simp) _ (by simp [hi]) (by rintro rfl; contradiction)
    rw [both _ _ (by rw [dotProduct_sum]; exact sum_eq_zero q), ih]
    exact fun i hi j hj e => h i (by simp [hi]) j (by simp [hj]) e

/- Chart with orthogonal binary push. -/
variable (z : Chart J B) (orth : z.pull = z.push.transpose)

include orth in
theorem song (s : Finset J) (x : Addr J) :
    weight ((∑ i ∈ s, z.ray i) *ᵥ x) =
      ∑ i ∈ s, weight (z.primal i) * digit (z.primal i ⬝ᵥ x) := by
  rw [carve z orth,independent]
  · simp_rw [scaled]
  intro i hi j hj ne
  rw [smul_dotProduct, dotProduct_smul, respects _ orth, ite_eq_right ne, smul_zero, smul_zero]

end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Special
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh
open Matrix Tensor Finset Quarter
variable {J R : Type} [Fintype J] [DecidableEq J] [CommRing R] (c : Quarter R)

omit [DecidableEq J] in
theorem neutral (x : Addr J) : tint 0 x = weight x := by simp [tint]
end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Stamp
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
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

noncomputable def slip (dark : Bool) (q : Addr J) : Stamp J :=
  let k := if dark then -weight q else weight q
  ⟨q, decide (k≠1)⟩

omit [DecidableEq J] in
theorem lists (dark : Bool) (q : Addr J) (hq : q ⬝ᵥ q = 1) :
    bill (slip dark q) =
      fun x => (if dark then -weight q else weight q)*digit (q ⬝ᵥ x) := by
  have e := tick (weight q) (odd q hq)
  rcases e with w|w
  all_goals cases dark <;> simp (config := {decide:=true}) [w,slip]
  all_goals funext _; simp [bill]

noncomputable def manifest (z : Chart J B) (t : Finset J) (d : Bool) :=
  t.toList.map (fun i => slip d (z.primal i))

theorem distinctBill (z : Chart J B) (h : z.pull = z.push.transpose)
    (t : Finset J) (d : Bool) :
    ((manifest z t d).map bill).sum =
      (fun x => if d then - weight ((∑ i∈t, z.ray i) *ᵥ x)
        else weight ((∑ i∈t, z.ray i) *ᵥ x)) := by
  rw [manifest,List.map_map, Finset.sum_map_toList]
  funext x
  simp_rw [song z h, Finset.sum_apply, Function.comp_apply]
  have e i := lists d (z.primal i) (by simpa using respects z h i i)
  simp_rw [e]
  cases d <;> simp [Finset.sum_neg_distrib]

theorem num (z : Chart J B) (t : Finset J) (d : Bool) :
    (manifest z t d).length=t.card := by simp [manifest]

variable (P : T → Mat J B)

omit [DecidableEq T] in
theorem advance (u v : Place T) (a :
    decorated P (fun Z => Z.pull=Z.push.transpose) u v) :
    ∃ l : List (Stamp (S→J)),
      (l.map bill).sum = standing P v - standing P u ∧
        (∀ s∈l, s.v ⬝ᵥ s.v = 1) ∧
        (l.length : ℤ) ≤ Place.allowance (Fintype.card J) u v := by
  obtain ⟨e,f,i,W,h,ma,mb,r⟩ := a
  let z := weave W
  have oz : z.pull=z.push.transpose := by simp [z,weave,Tensor.flip,h]
  let U := canvas i u
  let V := canvas i v
  have rule (w : Place T) (h : material i P W w) (x : Addr (S→J)) :
      standing P w x =
      ∑ j∈canvas i w, weight (z.primal j)*digit (z.primal j ⬝ᵥ x) := by
    rw [standing, h,shade_rays]
    exact song z oz _ _
  have ready (t : Finset (S→J)) (d : Bool) : ∀ s∈manifest z t d, s.v ⬝ᵥ s.v=1 := by
    intro s ss; rcases List.mem_map.mp ss with ⟨a,_,rfl⟩
    simp only [slip, respects z oz,ite_true, if_true] --?
  have sizes : |(V.card:ℤ)-(U.card:ℤ)| ≤ Place.allowance (Fintype.card J) u v := by
    rw [Halo.eval i u e, Halo.eval i v f, Place.allowance]
    split <;> omega
  rcases r with r|r
  · refine ⟨manifest z (V\U) false, ?_, ready _ _, ?_⟩
    · funext x
      change U ⊆ V at r
      rw [distinctBill z oz]
      simp only [Pi.sub_apply,rule _ ma,rule _ mb,song z oz,Bool.false_eq_true,ite_false, if_false]
      exact eq_sub_of_add_eq (Finset.sum_sdiff r)
    apply le_trans _ sizes
    rw [num,card_sdiff_of_subset r,Nat.cast_sub (card_le_card r)]
    exact le_abs_self _
  refine ⟨manifest z (U\V) true, ?_, ready _ _, ?_⟩
  · rw [distinctBill z oz]
    funext x
    simp only [Pi.sub_apply,rule _ ma,rule _ mb,song z oz,ite_true, if_true]
    change -_ = (∑ j∈V, weight (z.primal j)*digit (z.primal j ⬝ᵥ x)) -
      (∑ j∈U, weight (z.primal j)*digit (z.primal j ⬝ᵥ x))
    rw [← neg_sub (∑ j∈U, weight (z.primal j)*digit (z.primal j ⬝ᵥ x))
      (∑ j∈V, weight (z.primal j)*digit (z.primal j ⬝ᵥ x))]
    congr 1
    exact eq_sub_of_add_eq (Finset.sum_sdiff r)
  apply le_trans _ sizes
  rw [num,card_sdiff_of_subset r,Nat.cast_sub (card_le_card r),abs_sub_comm]
  exact le_abs_self _
end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Second
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Shuttle
open Finset Matrix Motif Carnival Tensor _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo Walsh
noncomputable def cycle : Circuit FPclock Mark := net (Triple.phase)

theorem howMany (a b : Mark) (x : Place.road adapt a b) :
    ∃ l : List (Stamp Point),
      (l.map bill).sum = addressPhase b - addressPhase a ∧
        (∀ s∈l, s.v ⬝ᵥ s.v=1) ∧
        (l.length : ℤ) ≤ allow a b := by
  by_cases e : a=b
  · subst a
    exact ⟨[],by simp,by simp,by simp⟩
  let : Nonempty Piece := pieces
  have g : ∀ t u, adapt t u → t≠u := by
    rintro t u n rfl
    simp [adapt, Triple.phase] at n
  have hs := Or.resolve_left
    (Halo.passes Triple.binary (fun Z => Z.pull=Z.push.transpose) adapt
      (Triple.binPermission (by simp [Core])) g a b x) e
  simpa only [addressPhase, Core, allow,Fintype.card_fin,Nat.cast_ofNat] using
    (advance Triple.binary a b hs)

variable {R : Type} [CommRing R]

-- direct exceptional phase calculation (even works without norm assumptions)
theorem splitRay (a : Keys Piece) (z : Addr Point) :
    weight ((1 - proj Triple.binary 0 a) *ᵥ z) - weight ((proj Triple.binary 0 a) *ᵥ z) =
    tint (rayQ a) z := by
  rw [opener, sub_mulVec, one_mulVec,outer_apply]
  unfold tint
  have e : ∀ v : Addr Point, z-v=z+v := by intro v; rw [sub_eq_add_neg,Walsh.neg_eq]
  rw [e, plus,dotProduct_smul, dotProduct_comm z,smul_eq_mul]
  rcases bit_value (rayQ a ⬝ᵥ z) with h|h <;> simp [h]
  abel

theorem profile (w : FPclock) :
    addressPhase (cycle.sink (route w)) - addressPhase (cycle.init w) = tint (witness w) := by
  rw [cycle,sink_net,init_net]
  funext x
  rcases w with a|a|⟨j,p,s⟩
  · change standing Triple.binary (.ybox 3 a) x -
      standing Triple.binary (.opening a) x = tint (rayQ a) x
    simpa [standing, operator] using (splitRay a x)
  · change standing Triple.binary (.box 3 a) x -
      standing Triple.binary (.ybox 0 a) x = tint 0 x
    simp [standing, operator, neutral]
  · have hj : j.val < 3 := j.isLt
    change standing Triple.binary (if j.val < 3 then .full else .clear) x -
      standing Triple.binary (if j.val < 0 then .full else .clear) x = tint 0 x
    simp [hj, standing, operator, neutral]

theorem price :
    ((∑ w : FPclock, cycle.cost (fun _ => allow) w : ℤ) : ℝ) / Fintype.card FPclock <
      (Fintype.card Point : ℝ)^Motif.sigma := by
  rw [volume]
  exact gap (C:=Core⊕Fin 1) (by norm_num [Core]) Triple.phase
end Net.Shuttle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Rails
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
variable {I K : Type} {w : I→ℝ} {input : I→Tree}

-- finite compiled stripe
theorem finite_series (s : Series K) (v : I→K→Tree) (h : Volume w input) (hw : ∀x,1≤w x)
    (g : ∀ k, Carries w input (fun i => v i k)) :
    Carries w input (stackRun (fun _ => s) v) := by
  unfold stackRun
  simp_rw [stripe_simple]
  induction s.explore with
  | nil => exact fixture h hw _
  | cons a l ih => exact (g a).twice ih

end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Bond
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Bits Code Dusk

variable {k : ℕ}

theorem key_P (x y : Coef) : content (plusG (x,y))=content x+content y := by
  unfold content plusG; ext <;> (exact plus_v ..) -- simp no progress

end Grid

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

theorem ringlet (c k:ℕ) :
    Large fun n=> c*budget n^k ≤ n := by
  filter_upwards [beta_grows.eventually (beats (2*c*(2^36)^k) k),eventually_gt_atTop (1:ℕ)] with n hn n_
  have l : 2^beta n ≤ 2*n := by
    unfold beta
    have h := Nat.clog_pos (b:=2) (by decide) n_
    rw [max_eq_right h,
      show Nat.clog 2 n=(Nat.clog 2 n).pred+1 from (Nat.succ_pred_eq_of_pos h).symm,
      pow_succ]
    have t := Nat.pow_pred_clog_lt_self (b:=2) (by decide) n_
    omega
  have s : 2*c*budget n^k ≤ 2*n :=
    calc
      _ ≤ 2*c*(2^36*beta n)^k := by gcongr; exact beyond n
      _ = (2*c*(2^36)^k)*beta n^k := by rw [mul_pow]; ring
      _ ≤ _ := hn.trans l
  nlinarith

end Param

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

theorem full_volume :
    Large fun n=> budget n*load n ≤ 32*n := by
  filter_upwards [ringlet 1 1,eventually_gt_atTop (0:ℕ)] with n hn _
  simp only [pow_one,one_mul] at hn
  have ha : budget n*amount n < n+budget n := rise_lower (budget_p n)
  have h := Nat.mul_le_mul_left (budget n) (load_below n)
  nlinarith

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

/-- factorial envelope: arbitrary fixed multiple and any fixed power, absorbed even into the
smallest axis RAM values; underscores poly setup of s table. -/
theorem room_facts (c k:ℕ) :
    Large fun n=> c*(lanes n+1)^k*(Nat.factorial (lanes n))^k ≤ room n := by
  filter_upwards [cut_large,dim_grows.eventually (eventually_ge_atTop
    (max 2 (c+k+k)))] with n hh hn
  let d := lanes n
  have a : max 2 (c+k+k)≤ d := hn
  have b : d+1 ≤ 2^d := Nat.lt_pow_self (a:=2) (by decide)
  change c*(d+1)^k*(Nat.factorial d)^k ≤ _
  calc
    _ ≤ (2^d)*(2^d)^k*(2^(d^2))^k := by gcongr; omega; exact factor_b _
    _ = 2^(d+d*k+d^2*k) := by rw [← pow_mul,← pow_add,← pow_mul,← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      refine le_trans ?_ ((Nat.pow_le_pow_right (by omega : 0<d) (by decide : 4 ≤ 29)).trans hh.1)
      have A : k ≤ d := by omega
      have B : 2≤d := by omega
      have t := Nat.mul_le_mul_left d A
      have i := Nat.mul_le_mul_left (d^2) A
      have j : d≤d^2 := Nat.le_self_pow (by decide) _
      have s : 2*d^2≤d^2*d := Nat.mul_le_mul_right _ B |>.trans (by rw [mul_comm])
      nlinarith [Nat.mul_le_mul_left (d^3) B]

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Cut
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

theorem level_grow : Tendsto level atTop atTop := by
  refine tendsto_atTop.2 fun b=>?_
  filter_upwards [height_grows.eventually (eventually_ge_atTop (b*giant))] with n h
  exact (Nat.le_div_iff_mul_le giantp).2 h

/-- Packed-selector sparsity denominators dwarf any budget polynomial. -/
theorem contour (c k : ℕ) :
    Large fun n=> c*(budget n+1)^k ≤ 2^chunk n := by
  filter_upwards [budget_grows.eventually (eventually_ge_atTop (c*2^k)),
    level_grow.eventually (eventually_ge_atTop (1:ℕ)),
    level_grow.eventually (beats (2*giant*32*(k+1)) 1)] with n h v b
  have w := budget_p n
  have x : c*(budget n+1)^k ≤ budget n^(k+1) := by
    have p := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega : budget n+1 ≤ 2*budget n) k)
    rw [mul_pow] at p
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (budget n^k) h]
  refine x.trans ?_
  rw [budget_shape,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_one] at b
  change _ ≤ chunk n at b
  refine le_trans ?_ b
  have t : height n ≤ 2*giant*level n := by
    let a:= level n
    have f : height n%giant< giant := Nat.mod_lt _ giantp
    have e : height n%giant+giant*a=height n := Nat.mod_add_div _ _
    change _ ≤ _*a
    have s : giant≤giant*a := Nat.le_mul_of_pos_right giant v
    rw [Nat.mul_assoc]
    omega -- omega nonlinear giant treated constant?
  nlinarith [Nat.mul_le_mul_right (32*(k+1)) t]

theorem safe :
    Large fun n=> ∀ a K, a≤budget n → chunk n≤K → K≤2*chunk n →
      (3*(a*K)+1)*(32*(a-1)) ≤ 2^K := by
  filter_upwards [contour 1024 4] with n h a K g v w
  refine le_trans ?_ (h.trans (Nat.pow_le_pow_right (by decide) v))
  let d := budget n+1
  have p : a≤d := by unfold d; omega
  have q : 1≤d := by unfold d; omega
  have s : chunk n ≤ d := le_trans ((chunk_l n).trans (Nat.le_self_pow (by decide) _ :
    lanes n≤budget n)) (Nat.le_succ _)
  have t : 3*(a*K)+1 ≤ 7*d^2 := by
    have z := Nat.mul_le_mul p (by omega : K≤2*d)
    nlinarith
  have T : 32*(a-1) ≤ 32*d := by omega
  change _ ≤ 1024*d^4
  calc
    _ ≤ (7*d^2)*(32*d) := Nat.mul_le_mul t T
    _ = 224*d^3 := by ring
    _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right q (by decide))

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
theorem fund_gate n :
    fund n ≤ 2^36 * reward n := by
  unfold fund
  rw [Real.rpow_mul (by positivity)]
  let q:ℝ:=lanes n
  have e : q^(32:ℝ)=q^(32:ℕ) := by simpa only [Nat.cast_ofNat] using Real.rpow_natCast q 32
  change (q^(32:ℝ))^alpha ≤ _
  rw [e]
  have z : q^(32:ℕ) ≤ 2^36*(beta n:ℝ) := by unfold q; exact_mod_cast beyond n
  have h : 1≤(2:ℝ)^(36:ℕ) := by norm_num
  have B : 1≤(beta n:ℝ) := by exact_mod_cast (show 1≤beta n from Nat.le_max_left ..)
  calc
    _ ≤ ((2:ℝ)^36*(beta n:ℝ))^alpha := Real.rpow_le_rpow (by positivity) z apos.le
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have w := Real.rpow_le_self_of_one_le h alpha_facts.2.1
      exact mul_le_mul w (Real.rpow_le_rpow_of_exponent_le B alpha_facts.2.2)
        (by positivity) (by norm_num)
end
end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Payout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Hook Haze Earth Net Filter
/- Grid Stage sheer eventually dominated. One specialization. -/

theorem spar :
    Large fun n=> Phase.safe (scouts n) (chunk n) ∧ Phase.safe (scouts n) (border n) ∧
      Phase.safe (faces n) (chunk n) := by
  filter_upwards [safe] with n v
  have a : lanes n≤budget n := Nat.le_self_pow (by decide) _
  exact ⟨v _ _ ((Nat.sub_le ..).trans a) le_rfl (by omega),
    v _ _ ((Nat.sub_le ..).trans a) (border_v n).1 (border_v n).2,
    v _ _ ((face_margin n).1.trans (face_margin n).2) le_rfl (by omega)⟩

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Axis
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- CRT axis parameter stream. Index from 0. Short second from last when >=2.
Tapes use these formulas (not choose/min over relation). -/
namespace Param
open Filter

theorem square_size :
    Large fun n=> (256*lanes n)^2 ≤ room n := by
  filter_upwards [room_facts (256^2) 2] with n v
  refine le_trans ?_ v
  have f := Nat.factorial_pos (lanes n)
  calc
   _ ≤ (256*(lanes n+1))^2 := by gcongr; omega
   _ ≤ _ := by rw [mul_pow]; exact Nat.le_mul_of_pos_right _ (by positivity)

theorem nugget_s :
    Large fun n=> let d:=lanes n; let J:=nugget n; Odd J ∧
      64*d ≤ J ∧ Margin d (room n) (J^2) := by
  filter_upwards [square_size] with n v
  let d := lanes n
  have x := square_ (lanes_pos _) v
  dsimp only at x
  have d₁ : 0<lanes n := lanes_pos n
  have e : nugget n=root_ (lanes n) (room n) :=
    max_eq_right (by omega)
  dsimp only
  rw [e]
  exact x

theorem progression_size :
    Large fun n=> let d := lanes n; 128*d^2*red d (nugget n) ≤ wall n := by
  filter_upwards [nugget_s,room_facts 65536 4] with n h q
  dsimp only at h ⊢
  let d:=lanes n
  let J:=nugget n
  let f := Nat.factorial d
  have t₀ : 1≤f := Nat.factorial_pos _
  have r₀ : 1≤ room n := Nat.pow_pos (by decide)
  have d₁ := lanes_pos n
  have z : J^2≤wall n := Nat.le_trans (Nat.le_of_lt (h.2.2.strict r₀ d₁)) (room_le _)
  have s : (128*d^2*(2*f))^2 ≤ wall n := by
    calc
      _ = 65536*d^4*f^2 := by ring
      _ ≤ 65536*(d+1)^4*f^4 := by gcongr; omega; omega
      _ ≤ wall n := q.trans (room_le _)
  have e := Nat.mul_le_mul s z
  rw [← mul_pow,pow_two] at e -- e both sides?
  unfold red
  change 128*d^2*(2*f*J) ≤ _
  rw [← Nat.mul_assoc]
  exact Nat.mul_self_le_mul_self_iff.mp e

theorem axis_margins :
    Large fun n=> ∀ i < lanes n, Margin (lanes n) (side n i) (moduli n i) ∧ Odd (moduli n i) := by
  filter_upwards [nugget_s,progression_size] with n h q i v
  dsimp only at h q
  rw [sides,moduli]
  split
  · exact ⟨h.2.2,h.1.pow⟩
  · exact ⟨stage_margin (lanes_pos n) (show 1 ≤ red (lanes n) (nugget n) by
      unfold red; have s:= lanes_pos n; have t := Nat.factorial_pos (lanes n)
      have j : 0<nugget n := by unfold nugget; omega
      exact Nat.mul_pos (Nat.mul_pos (by decide) t) j) v q,stage_odd⟩

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Space
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Filter Finset

theorem singular (n) :
    (∑ i : Direction n, axle n i.val) = (lanes n-1)*span_ n+reach n := by
  let d:=lanes n
  let j:=cursor n
  have e (i:Direction n) (h:i∈Finset.univ.erase j): axle n i.val=span_ n := by
    rw [axle,ite_eq_right]
    intro t
    exact (Finset.mem_erase.mp h).1 (Fin.ext (show _ from t))
  have q : (Finset.univ.erase j).card=d-1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin]
  have t := Finset.sum_erase_add (s:=Finset.univ) (fun i:Direction n=> axle n i.val) (mem_univ j)
  rw [sum_congr (g:=fun _=>span_ n) rfl e,sum_const,q,nsmul_eq_mul,show axle n j.val= reach n from ite_eq_left rfl] at t
  exact t.symm

theorem load_r :
    Large fun n=> landscape n=load n := by
  filter_upwards [cut_large] with n h
  unfold landscape load side
  rw [Finset.prod_pow_eq_pow_sum,singular] -- orientation
  congr 1
  have w := lane2 n
  have t := slack_part n
  have e : lanes n=lanes n-1+1 := by omega
  have y : lanes n*span_ n=(lanes n-1)*span_ n+span_ n := by
    conv_lhs => rw [e, Nat.add_mul]; rw [one_mul]
  omega

theorem field_ :
    Large fun n=> load n≤2*modSize n := by
  filter_upwards [axis_margins,load_r] with n h z
  let d:=lanes n
  let D:ℤ:=8*d
  have v := leak (fun i:Direction n=> (side n i.val:ℤ))
    (fun i:Direction n=> (moduli n i.val:ℤ)) D Finset.univ
    (by simp [D,d]; omega) (fun i _=> by positivity) (fun i _=> by
      unfold D
      have y := (h i.val i.isLt).1.above
      change (8*d-2)*side n _ ≤ (8*d)*_ at y
      have x : 2≤8*d := by have t:=lane2 n; unfold d; omega
      exact_mod_cast y)
  simp only [Finset.card_univ,Fintype.card_fin,D] at v
  have e : (8*d:ℤ)-2*d =6*d := by ring
  rw [e] at v
  rw [← z]
  have Q := lane2 n
  have g : (6*d:ℤ) > 0 := by dsimp [d] <;> positivity
  have G : 8*(d:ℤ) ≤ 2*(6*d) := by linarith
  have f := le_trans v (mul_le_mul_of_nonneg_right G (Finset.prod_nonneg (by intros; positivity)))
  rw [show (2:ℤ)*(6*d)*_= (6*d)*(2*modSize n) from ?_] at f -- shape? mul_assoc first rewrites
  unfold landscape
  rw [← Nat.cast_prod] at f
  exact_mod_cast (le_of_mul_le_mul_left f g)
  unfold modSize; push_cast <;> ring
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
theorem mud i :
    ∀ j:Spot (moduli n (i:Direction n)),
    (Fourier.delta (moduli n i) (side n i) j).natAbs ≤ D n i := by
  intro j
  have e := delta_small _ (side n i) j
  have y := (h.grass i).2.2.2
  rw [← Int.natCast_natAbs] at e
  omega

end Season
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Walk
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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
theorem dotS (f g:Fin n→S) :
    whole (dot (List.ofFn f,List.ofFn g))=∑ i:Fin n,whole (f i)*whole (g i) := by
  rw [dot,waveV,lockS,List.map_ofFn,Signed.summing]
  simp only [Function.comp_def,timeV]
theorem fireValue {p a:ℤ} (u v:Fin n→ℤ) {p0:S} {z:F} {l:List S}
    (i : Lines l u) (h : Lines z.1 v)
    (q : whole p0=p) (s : whole z.2=a) :
    whole (fire (z,p0,l))=p*a+∑ j:Fin n,u j*v j := by
  obtain ⟨f,t,x⟩:=i.issued
  obtain ⟨g,r,y⟩:=h.issued
  simp only [fire,plus_v,timeV,q,s]
  simp only [t,r,dotS,x,y]

theorem glow {p:Plan} {x:Scene n} {k} (h:shown p x k)
    {v:F} {q: Notes n} (t:frame v q) (e : trim k (act x q)):
    frame (light (p,v)) (act x q) := by
  obtain ⟨⟨f,v_,Q,Y⟩,a,b⟩ := h
  obtain ⟨j,s⟩ := t
  unfold light
  dsimp only
  rw [b,v_]; unfold polyPush; dsimp only; rw [List.map_ofFn,List.map_ofFn]
  refine ⟨⟨fun i=> _,rfl,fun i=> ?_⟩,?_⟩
  · dsimp only [Function.comp_apply]
    have eq i : whole (fire (v,f i))= (act x q).1 i :=
      fireValue (x.square i) q.1 (Q i) j (Y i) s
    rw [t_small,eq]
    rw [eq]; exact e.1 i
  dsimp only
  rw [t_small,timeV,s,a]; rfl
  rw [timeV,a,s]
  exact e.2

-- iteration
theorem imprint {p:Plan} {x:Scene n} {k} (h:shown p x k)
    {v:F} {q:Notes n} (t:frame v q) (m:ℕ)
    (e: ∀ i < m,trim k ((act x)^[i+1] q)) :
    frame (orbit (tally m,p,v)) ((act x)^[m] q) := by
  induction m with
  | zero=> exact t
  | succ m ih=>
    have tc := ih (fun i h=>e i (by omega))
    unfold orbit at *
    dsimp only at *
    rw [tally_length] at tc ⊢
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact glow h tc (by simpa [Function.iterate_succ_apply'] using (e m (by omega)))
end Garden

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Air
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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
noncomputable abbrev stream (h:Realizes r n) := _root_.OAI.Computability.IntegerMultiplication.Staff.signal n h
noncomputable abbrev ocean (h:Realizes r n) := landing n h n h
noncomputable abbrev tide (h:Realizes r n) := _root_.OAI.Computability.IntegerMultiplication.Staff.signal (tick n) (ocean r n h)
structure Academy (x:(i:I)→Scene (n i)) : Prop where
  ray : Signed (stream r n h) (casts n (fun i=>(x i).ray))
  seal_ : Signed r (fun i=>(x i).end_)
  table_: Signed (tide r n h) (scales n fun i=>(x i).square)
variable {r n} {h}
namespace Academy
variable (x:(i:I)→Scene (n i)) (G:Academy r n h x)
include G
theorem prepare (K:Realizes r k) :
    ∃ p:I→Plan,r.Has p ∧ ∀ i,shown (p i) (x i) (k i) := by
  obtain ⟨⟨v,H,e⟩,⟨y,V,t⟩,⟨u,Q,g⟩⟩:=G
  let A (z:Local_ n) (i:Fin (tick n z)):= u ⟨z,i⟩
  let b (i:Local_ n): Brick:= (v i,List.ofFn (A i))
  have U : (stream r n h).Has b :=
    H.pair (harvest _ (ocean r n h) _ Q)
  have p := (harvest n h (fun i a=> b ⟨i,a⟩) U).pair (V.pair (f:=fun i=> tally (k i)) K)
  refine ⟨_,p,fun i=>⟨⟨_,rfl,?_,?_⟩, t _,rfl⟩⟩
  · intro j
    exact ⟨_,rfl,fun c=> g _⟩
  exact fun _=> e _
end Academy
theorem ecology (V:(i:I)→ List S) (q:r.Has V)
    (x:(i:I)→ Fin (n i)→ℤ) (t:∀ i,Lines (V i) (x i)):
    Signed (stream r n h) (casts n x) := by
  have Q : (stream r n h).Has (V ∘ earth n) :=
    sendRoof n h (send ∘ V) q
  have p : (stream r n h).Has (fun i:Local_ n=> tally i.2.val) := floor_ n h
  have T:= (Q.pair p).ez (Iter.facile Z0)
  refine ⟨_,T,fun z=>?_⟩
  obtain ⟨v,H,e⟩:= (t z.1).issued
  dsimp only [Function.comp_apply,earth]
  rw [H,Iter.entry,e]

variable (x:(i:I)→Scene (n i)) (q:(i:I)→Notes (n i))
variable (G:Academy r n h x) (u:Signed r (fun i=>(q i).2))
variable (T:Signed (stream r n h) (casts n (fun i=>(q i).1)))
variable (K:Realizes r k) (M:Realizes r m)
include G u T K M
/-- header exports orbit answers under polynomial unary axis dimension and bit width,
requiring proof each intermediate result fits the supplied bit width. -/
theorem export_ (e:∀ i,∀ j < m i, trim (k i) ((act (x i))^[j+1] (q i))) :
    let v (i:I):= (act (x i))^[m i] (q i)
    Signed (stream r n h) (casts n (fun i=>(v i).1)) ∧ Signed r (fun i=>(v i).2) := by
  obtain ⟨p,H,Q⟩:=G.prepare k x K
  obtain ⟨f,y,t⟩:=T
  obtain ⟨g,P,d⟩:=u
  let L (i:I):F:=(List.ofFn fun a=> f ⟨i,a⟩,g i)
  have hp : ∀ i,frame (L i) (q i) :=
    fun i=>⟨⟨_,rfl,fun _=> t _⟩,d i⟩
  have D : r.Has L :=
    (harvest n h _ y).pair P
  have i:= (Regime.Has.pair (g:=fun i:I=> tally (m i)) M (H.pair D)).thenDo polyOrbit
  have A i:= imprint (Q i) (hp i) (m i) (e i)
  exact ⟨ecology _ (i.ez Easy.fst) _ (fun i=>(A i).1),
    ⟨_,i.ez Easy.snd,fun i=>(A i).2⟩⟩
end Garden

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Germ
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local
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
theorem jewel_coins (D:ℕ) (i:ℤ) :
    Fourier.coef D i=(jewel D i:ℕ)/(4:ℝ)^D := by
  unfold coef jewel
  split
  · next h=>
    have p : i.natAbs≤D := by simp only [mem_rad] at h; omega
    rw [ite_eq_right (Nat.not_lt.mpr p)]
  · next h=>
    have p : D < i.natAbs := by simp only [mem_rad] at h; omega
    simp [p]

variable {s:ℕ} (t D:ℕ) [NeZero s]
noncomputable def curves (l:ℕ) (i j : Spot s):ℤ :=
  ∑ a∈nhood l, if wrap s (rep i+a)=j then bends_ t D i a else 0

noncomputable def herb (l:ℕ) (j:Spot s) : Scene s where
  ray i:=begins t D i j*baseline t D s -- check order
  end_:=baseline t D s
  square i k:= -(curves t D l i k)
noncomputable def canon (l k:ℕ) (j:Spot s) :=
  (act (herb t D l j))^[k] (first t D j)

theorem curves_apply (l) (i:Spot s) (f:Spot s→ℤ) :
    ∑ j:Spot s, curves t D l i j * f j =
    ∑ a∈nhood l,bends_ t D i a*f (wrap s (rep i+a)) := by
  unfold curves; simp_rw [sum_mul]
  rw [sum_comm]
  simp

variable (v:∀ i:Spot s,(delta s t i).natAbs ≤D)
include v
omit [NeZero s] in
theorem begins_eq (ht:0<t) (i j:Spot s):
    ((begins t D i j):ℝ)=(baseline t D s:ℝ)*start s t D i j := by
  rw [beginCast t D]; unfold start; split
  · unfold factor; rw [jewel_coins]; simp only [mul_one]
    unfold baseline; rw [Int.cast_mul,Int.cast_natCast,← leftr t D i,Int.cast_mul,Int.cast_natCast]
    have w:(t:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ht
    have p : (value_ t D i:ℝ) ≠0 := by exact_mod_cast Nat.ne_of_gt (jewel_pos _ _ (v i))
    change (4:ℝ)^D*(left t D i:ℝ)=(t:ℝ)*((value_ t D i:ℝ)* (left t D i:ℝ))*(1/((t:ℝ)*((value_ t D i:ℝ)/4^D)))
    field
  · simp

omit [NeZero s] in
theorem bendsCast (i:Spot s) (a:ℤ):
    ((bends_ t D i a):ℝ)=(baseline t D s:ℝ)*ratio t D (delta s t i) a := by
  unfold ratio baseline bends_
  rw [jewel_coins,jewel_coins,← leftr t D i]
  push_cast
  have p : (value_ t D i:ℝ) ≠0 := by exact_mod_cast Nat.ne_of_gt (jewel_pos _ _ (v i))
  unfold value_ at *
  field

theorem canon_results (ht:0<t) l k (j:Spot s):
    (canon t D l k j).2=baseline t D s ^ k ∧
    ∀ i:Spot s, ((canon t D l k j).1 i:ℝ) = (baseline t D s :ℝ)^(k+1)*mixTable t D (nhood l) k i j := by
  induction k with
  | zero=> exact ⟨by simp [canon,first],fun i=> by simpa [canon,first,mixTable] using begins_eq t D v ht i j⟩
  | succ k ih=>
    have eq : canon t D l (k+1) j = act (herb t D l j) (canon t D l k j) := by rw [canon,Function.iterate_succ_apply']; rfl
    rw [eq]
    refine ⟨by rw [act,herb,ih.1,pow_succ'],fun i=>?_⟩
    unfold act herb; dsimp only
    simp only [neg_mul,Finset.sum_neg_distrib,curves_apply]
    rw [ih.1,Int.cast_add,Int.cast_mul,Int.cast_mul,begins_eq t D v ht]
    push_cast
    rw [mixTable]
    simp_rw [ih.2,bendsCast t D v,mul_sub]
    let u:= (baseline t D s:ℝ)
    have W: ∀ a:ℤ,u*ratio t D (delta s t i) a*
        (u^(k+1)*mixTable t D (nhood l) k (wrap s (rep i+a)) j)=
        u^(k+1+1)*(ratio t D (delta s t i) a*mixTable t D (nhood l) k (wrap s (rep i+a)) j) := fun a=> by ring
    dsimp [u] at W
    simp_rw [W,← Finset.mul_sum]
    ring

end
end Garden

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Flurry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local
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
-- curriculum cost
theorem defend (l) (j:Spot s) {v:Notes s} {k} (u:Shield v k) :
    Shield (act (herb t D l j) v) (k+solar D s t l) := by
  let P:= preset D s t
  let Q:= solar D s t l
  have v₀ : 1≤(2:ℤ)^P := one_le_pow₀ (by decide)
  let R : ℤ:= 2^P
  have p : P≤Q := by unfold Q solar P; omega
  have C : (2*(2*l+1):ℤ) ≤ (2:ℤ)^(2*l+2) := by
    have t := Nat.lt_pow_self (a:=2) (n:=2*l+1) (by decide)
    have I : 2*(2*l+1) ≤ (2:ℕ)^(2*l+1)*2 := by omega
    rw [← pow_succ] at I
    exact_mod_cast I
  have hp: (nhood l).card ≤ 2*l+1 :=
    (Finset.card_le_card (Finset.erase_subset 0 (rad l))).trans (by rw [rad_card])
  constructor
  · intro i
    change |begins t D i j * baseline t D _ * v.2 + ∑ j:Spot s, -curves t D l i j * v.1 j| ≤ _
    simp only [neg_mul,sum_neg_distrib,curves_apply]
    apply (abs_add_le _ _).trans
    have v1: |begins t D i j * baseline t D s * v.2| ≤ R*R*2^k := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (firstHold ..) (baseHold ..) (abs_nonneg _) (by unfold R; positivity))
        u.2 (abs_nonneg _) (by unfold R; positivity)
    have v2: ∀ a:ℤ,|bends_ t D i a * v.1 (wrap s (rep i+a))| ≤ R*R*2^k := by
      intro a
      rw [abs_mul]
      have e:|bends_ t D i a|≤R := bentHold ..
      have t := mul_le_mul e (u.1 (wrap s (rep i+a))) (abs_nonneg _) (by unfold R; positivity)
      unfold R at *; calc
       _ ≤ _ := t
       _ ≤ _ := by gcongr; apply le_mul_of_one_le_right <;> first|positivity|exact v₀
    have v3:= (abs_sum_le_sum_abs (fun a=> bends_ t D i a*v.1 (wrap s (rep i+a))) (nhood l)).trans
      (sum_le_sum fun a _=>v2 a)
    rw [abs_neg]
    apply (add_le_add v1 v3).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    have E: 1+((nhood l).card:ℤ) ≤ (2:ℤ)^(2*l+2) :=
      le_trans (by have t : ((nhood l).card:ℤ) ≤ 2*l+1 := by exact_mod_cast hp
                   omega) C -- whitespace
    calc
     _ = (1+(nhood l).card:ℤ)*(R*R*2^k) := by ring
     _ ≤ (2:ℤ)^(2*l+2)*(R*R*2^k) := by gcongr
     _ ≤ _ := by
       unfold R; rw [← pow_add,← pow_add,← pow_add]
       unfold solar P
       apply pow_le_pow_right₀ (by decide : 1≤(2:ℤ))
       omega
  · change |baseline t D s*v.2| ≤ _
    rw [abs_mul]
    apply (mul_le_mul (baseHold ..) u.2 (abs_nonneg _) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide) (by unfold solar; omega)

theorem canon_hat (l k) (j:Spot s) :
    Shield (canon t D l k j) (preset D s t+k*solar D s t l) := by
  induction k with
  | zero=> simp [canon,first,Shield,firstHold,one_le_pow₀ (a:=(2:ℤ)) (by norm_num)]
  | succ k ih=>
    rw [canon,Function.iterate_succ_apply',Nat.add_mul,Nat.one_mul,← Nat.add_assoc]
    exact defend t D _ _ ih

theorem schoolbook (l k:ℕ) (j:Spot s) (a:ℕ) (q:a<k):
    trim (goal_ D s t l k) (canon t D l (a+1) j) := by
  have A:=canon_hat t D l (a+1) j
  let P:=preset D s t
  let V:=solar D s t l
  let w:=P+(a+1)*V
  have t_ : w < goal_ D s t l k := by
    unfold w goal_
    have j:=Nat.mul_le_mul_right V q
    have p : P≤V := by unfold V P solar; omega
    change P+(a+1)*V < V*(k+2)+1
    nlinarith
  have X : (2:ℤ)^w < 2^goal_ D s t l k := by gcongr; norm_num
  have z (n:ℤ) (h: |n| ≤ (2:ℤ)^w) : n.natAbs < 2^goal_ D s t l k := by
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h.trans_lt X
  exact ⟨fun i=> z _ (A.1 i), z _ A.2⟩
end
end Garden

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Star_Music
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Star
open Code Brief Carry Staff Strip
variable {J : Type} {r:Regime J}
theorem natB (k:ℕ) : Blot r (fun _=>(k:ℝ)) := Blot.natural (.natural k)
theorem plusOne :
    Blot r (fun _=>(1:ℝ)) := by simpa using (natB (r:=r) 1)
theorem minusOne :
    Blot r (fun _=> (-1:ℝ)) := plusOne.minus

theorem arc_master (x:J→ℝ) (h:Blot r x) (n:J→ℕ)
    (t:Realizes r n) :
    Blot r (fun i=>arc (x i) (n i)) := by
  let s:=signal n t
  let p:= Sigma.fst (β:=fun i=>Fin (n i))
  let j (i:Across n) := i.2.val
  have z: Realizes s j := floor_ n t
  let k (i:Across n) := 2*j i+1
  have q : Realizes s k := (Realizes.times (.fix 2) z).plus (.fix 1)
  have P := (h.extend n t).power q
  apply Blot.sums n t
  exact ((minusOne.power z).times P).ratio (Blot.natural (Figure.of_spoken q)) (fun i=> by positivity)

theorem atlas (n:J→ℕ) (t:Realizes r n) :
    Blot r (fun i=>polestar (n i)) := by
  have P := arc_master (fun i:J=> (2:ℝ)⁻¹) (((by norm_num; exact (natB (r:=r) 2) : Blot r (fun _=> ((2:ℕ):ℝ))).invpos
    (fun i=>by norm_num))) n t
  have Q := arc_master _ ((natB (r:=r) 3).invpos (by norm_num)) n t
  have H := (natB (r:=r) 4).times (P.adding Q)
  norm_num1 at *
  simpa only [polestar, one_div] using H

variable (x:J→ℝ) (h:Blot r x) (n:J→ℕ) (v:Realizes r n)
include h v
open Complex

theorem motor_rule :
    Curve r (fun i=> emotor (x i) (n i)) := by
  let s:=signal n v
  let j (i:Across n) := i.2.val
  have z: Realizes s j := floor_ n v
  let l (i:Across n) := x i.1 ^ j i
  have t : Blot s l := (h.extend n v).power z
  have T := t.ratio (Blot.natural (Figure.fact z)) (fun i=>by
    exact_mod_cast (Nat.factorial_pos (j i)))
  have q := (Curve.real T).mul (Curve.oddity z)
  apply Curve.sums
  have eq (t:ℝ) (n:ℕ) : ((↑t:ℂ)*I)^n/Nat.factorial n=
      (↑(t^n/Nat.factorial n:ℝ):ℂ)*I^n := by rw [mul_pow]; push_cast <;> ring
  simp_rw [eq]
  exact q
theorem critical :
    Curve r (fun i=> needle (n i) (x i)) := by
  have p := ((atlas n v).times h).ratio (natB 16) (by norm_num)
  norm_num1 at p
  exact (motor_rule (fun i=>inclination (n i) (x i)) p n v).fixedPower 32
theorem sailRule (d:J→ℕ) (c:Realizes r d) :
    Blot r (fun i=>sail (n i) (d i) (x i)) := by
  have P := h.ratio (natB 2) (by norm_num)
  norm_num1 at P
  have w := critical (fun i=> x i/2) P n v
  exact (minusOne.maximum (w.1.minimum plusOne)).power (Realizes.times (.fix 2) c)

end Star

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Star_Stroke
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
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
theorem court (x:J→ℝ) (h:Blot r x) :
    ∃ t:J→S, r.Has t ∧ ∀ i, |(Grid.whole (t i):ℝ)-x i| ≤ 1 := by
  obtain ⟨a,p,v,y⟩:=h.ticket
  -- use truncate theorem
  refine ⟨_,p.thenDo Brief.quotientP,fun i=>?_⟩
  rw [← y]
  change |(Grid.whole (Brief.sq (a i)):ℝ)-_/_|≤1
  obtain e : a i=((a i).1,(a i).2):= rfl
  exact Brief.sq_close _ _ (v i)
theorem film (x:J→ℂ) (h:Curve r x) (n:J→ℕ) (p:Realizes r n) :
    ∃ z:J→ Grid.Coef,r.Has z ∧ ∀ i, ‖Grid.toC (Grid.content (z i)) - x i*2^n i‖ ≤ 2 := by
  have q : Curve r (fun i=>(2:ℂ)^n i) := by
    have T : Curve r (fun i=>((↑(((2:ℕ)^n i:ℕ):ℝ)):ℂ)) :=
      Curve.real (Blot.natural ((Figure.natural 2).repeated p))
    push_cast at T; exact T
  obtain ⟨A,P⟩:=h.mul q
  obtain ⟨t,g,v⟩:=court _ A
  obtain ⟨s,u,e⟩:=court _ P
  refine ⟨_,g.pair u,fun i=>?_⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  specialize v i; specialize e i
  rw [Complex.sub_re,Complex.sub_im]
  have a (x:Cell) : (toC x).re=(x.re:ℝ) ∧ (toC x).im=(x.im:ℝ) := by simp [toC]
  rw [(a _).1,(a _).2]
  change |((whole (t i)):ℝ)-_|+|((whole (s i)):ℝ)-_|≤ 2
  exact add_le_add v e |>.trans (by norm_num)
variable (x:J→ℂ) (n k:J→ℕ)
variable (p:Realizes r n) (w: Realizes r k)
include p w
theorem stroke (h:Curve r x) (v:∀ i, ‖x i‖*2^n i + 2 < 2^k i):
    ∃ b : (i:J)→Grain (k i), Satisfactory k r b ∧
      ∀ i, ‖meaning (n i) (k i) (b i) - x i‖ ≤ 2*drop_ (n i) := by
  obtain ⟨f,t,e⟩:=film _ h _ p
  have H i :
      ‖toC (content (f i))‖ < 2^k i := by
    have u := norm_add_le (toC (content (f i)) - x i*2^n i) (x i*2^n i)
    rw [sub_add_cancel,norm_mul,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num] at u
    exact u.trans_lt (by linarith [e i,v i])
  have p i := Grid.short _ (Grid.into _) (H i)
  let q (i:J):Grain (k i):=wrapMap (k i) (content (f i))
  have g i : focus (k i+1) (content (f i)) := by
    specialize p i
    have T : (2:ℤ)^k i ≤ (2:ℤ)^(k i+1) := by gcongr; norm_num; omega
    exact ⟨p.1.trans_le T,p.2.trans_le T⟩
  have j (i:J) : Dusk.mark (q i) =
      Grid.spell (Grid.fit (tally (k i+1),f i)) := by rw [spellG _ (fit_r ..),fit_small _ _ (g i)]
  refine ⟨q,?_,fun i=>?_⟩
  · unfold Satisfactory
    simp_rw [j]
    exact ((Regime.Has.pair (g:=fun i=>tally (k i+1)) (w.plus (.fix 1)) t).ez
      (Grid.fit_easy.compose Grid.spell_easy))
  unfold meaning q; rw [recovers _ (p i)]
  rw [show toC (content (f i))/(2:ℂ)^n i-x i=(toC (content (f i))-x i*(2:ℂ)^n i)/ (2:ℂ)^n i from by
    rw [sub_div,mul_div_cancel_right₀ _ (by norm_num)]]
  rw [norm_div,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  have C :(2:ℝ)*drop_ (n i)=2/(2:ℝ)^n i := by unfold drop_; rw [one_div,inv_pow,div_eq_mul_inv]
  rw [C]
  exact div_le_div_of_nonneg_right (e i) (by positivity)
end Star

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Star_Shelf
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.ofFn_wordEquiv _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Star
open Code Brief Staff Strip Carry Axon Dusk Grid IntegerMultiplication.Fourier
-- source fraction positive via construction
variable {J:Type} (r:Regime J)
variable (frac w k :J→ℕ)
variable (p:Realizes r frac) (u:Realizes r w) (v:Realizes r k)
variable (guard_ : ∀ i,(2:ℝ)*2^frac i+2 < 2^w i)
include p u guard_
variable {r}
theorem direction {a b:J→ℕ} (x:Figure r a) (y:Figure r b) (t:∀ i,0<b i) (e:∀ i,a i ≤ b i) :
    ∃ B:(i:J)→Grain (w i), Satisfactory w r B ∧
      ∀ i, ‖meaning (frac i) (w i) (B i)-Fourier.phase (b i) ((a i:ℕ):ℤ)‖ ≤ 3*drop_ (frac i) := by
  let f (i:J):ℝ := (a i:ℝ)/ (b i:ℝ)
  have q : Blot r f := (Blot.natural x).ratio (Blot.natural y) (fun i=> by exact_mod_cast t i)
  have d i : |f i| ≤ 1 := by
    unfold f
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by exact_mod_cast t i)).2 (by exact_mod_cast e i)
  let n i := 34+frac i
  have T:Realizes r n := Realizes.plus (.fix 34) p
  let g i := needle (n i) (f i)
  have U i : ‖g i-Fourier.phase (b i) ((a i:ℕ):ℤ)‖≤ drop_ (frac i) := by
    unfold g Fourier.phase
    push_cast
    apply (tip (n:=n i) (by unfold n; omega) (d i)).trans
    unfold n drop_
    rw [pow_add,← mul_assoc]
    norm_num
  have h i : ‖g i‖≤2 := by
    let A:= Fourier.phase (b i) ((a i:ℕ):ℤ)
    have Q:=norm_add_le (g i-A) A
    rw [sub_add_cancel,phase_norm] at Q
    linarith only [Q,U i,drop1 (frac i)] -- A local def
  obtain ⟨z,o,H⟩ := stroke g frac w p u (critical _ q _ T)
    (fun i=> by apply lt_of_le_of_lt ?_ (guard_ i); gcongr; exact h i)
  refine ⟨z,o,fun i=>?_⟩
  let A:= Fourier.phase (b i) ((a i:ℕ):ℤ)
  let X:=meaning (frac i) (w i) (z i)
  rw [show X - A=(X-g i)+(g i-A) from by ring]
  calc
    _ ≤ ‖X-g i‖+‖g i-A‖ := norm_add_le _ _
    _ ≤ _ := by linarith only [H i,U i]

include v
theorem shelving (Q : Realizes r (fun i=>2^k i)) :
    ∃ B:(i:J)→ℕ→ Grain (w i),
      r.Has (fun i=>Grid.telex (frac i) (k i) (B i)) ∧
      ∀ (i:J) (g:Fin (2^k i)), ‖meaning (frac i) (w i) (B i g)-Axon.R (k i) (g.val:ℕ)‖≤
        3*drop_ (frac i) := by
  classical
  let n (i:J):=2^k i
  let E := _root_.OAI.Computability.IntegerMultiplication.Staff.signal n Q
  let X := Across n
  let a : X→J := Sigma.fst
  have t := floor_ n Q
  let V {s:J→ℕ} (h:Realizes r s) : Realizes E (s ∘ a) := landing n Q s h
  let z (i:X):=i.2.val
  let t':Realizes E z:=t
  obtain ⟨b,t,e⟩ := direction (frac ∘ a) (w ∘ a) (V p) (V u) (fun i=>guard_ (a i))
    (Figure.of_spoken t') (Figure.of_spoken (V Q)) (fun i=>pow_pos (by decide) _) (fun i=>i.2.isLt.le)
  let B (i:J) (l:ℕ) : Grain (w i) := if h:l<n i then b ⟨i,⟨l,h⟩⟩ else 0
  have q (i:J) (l : Fin (n i)) : B i l= b ⟨i,l⟩ := by unfold B; simp
  refine ⟨B,?_,fun i g=>?_⟩
  · unfold telex
    apply harvest n Q
    have A := (Figure.of_spoken t').phrase_ (V v) (fun i=>i.2.isLt)
    have H := A.pair (Strip.Regime.Has.pair (g:=fun i=> tally (frac (a i))) (V p) t)
    convert H using 1
    all_goals try with_reducible_and_instances rfl
    funext ⟨i,c⟩
    exact congrArg (fun y=> (Bits.phrase (k i) c.val,tally (frac i),mark y)) (q i c)
  rw [q]; exact e ⟨i,g⟩
end Star

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Winds
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Fourier.off_zero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Star
open Code Staff Strip Carry IntegerMultiplication.Fourier Brief Dusk Grid
variable {X:Type} {r:Regime X} {s t:X→ ℕ} [∀ i,NeZero (t i)] [∀ i,NeZero (s i)]
variable (k:(i:X)→ Spot (t i))
variable (S:Figure r s) (T:Figure r t)
variable (K:Figure r (fun i=>(k i).val)) (l:X→ℤ) (L:Signed r l)
include S T K
include L

-- windows arbitrary indices. n chosen frac+35+2P where all s,t ≤2^P. require working.
omit L
variable (j:(i:X)→Spot (s i))
variable (J:Figure r (fun i=>(j i).val))
variable (D frac w P : X→ℕ) (d:Realizes r D) (p:Realizes r frac) (W:Realizes r w) (E:Realizes r P)
variable (h:∀ i,D i ≤ 2^(2*(P i))) (e : ∀ i, (2:ℝ)^frac i+2 < 2^w i)
include J d p W E h e
theorem winds :
    ∃ f:(i:X)→ Grain (w i), Satisfactory w r f ∧ ∀ i,
      ‖meaning (frac i) (w i) (f i)-win (D i) (k i) (j i)‖ ≤ 3*drop_ (frac i) := by
  let a i : ℝ := (((t i:ℤ)*rep (j i)-(s i:ℤ)*rep (k i):ℤ):ℝ)/((s i*t i:ℕ):ℝ)
  let n i:=35+2*(P i)+frac i
  let v (i:X):ℂ:= sail (n i) (D i) (a i)
  let A i:= t i*(j i).val; let B i:= s i*(k i).val
  have eq i : a i= ((A i:ℝ) -(B i:ℝ))/((s i:ℝ)*t i):= by
    unfold a A B rep; push_cast; rfl
  have Z i : 0 < s i:=Nat.pos_of_ne_zero (NeZero.ne _)
  have X0 i : 0<t i:=Nat.pos_of_ne_zero (NeZero.ne _)
  let C := Blot.natural (T.multiplied J)
  have A0:Blot r a := by
    -- undo orientation
    have V := ((Blot.natural (T.multiplied J)).sub (Blot.natural (S.multiplied K))).ratio
      ((Blot.natural S).times (Blot.natural T)) (fun i=>by
        exact_mod_cast Nat.mul_pos (Z i) (X0 i))
    simpa only [a,rep,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_mul] using V
  have N : Realizes r n :=
    ((Realizes.fix 35).plus (Realizes.times (.fix 2) E)).plus p
  have R : Curve r v := Curve.real (sailRule a A0 _ N _ d)
  have t₀ i : ‖v i‖ ≤ 1 := by simpa only [v,Complex.norm_real,Real.norm_eq_abs] using sail_bound (n i) (D i) (a i)
  obtain ⟨f,q,H⟩ := stroke _ frac w p W R (fun i=> lt_of_le_of_lt (by
    have e := mul_le_mul_of_nonneg_right (t₀ i) (show 0≤(2:ℝ)^frac i by positivity); linarith) (e i))
  refine ⟨f,q,fun i=>?_⟩
  have ai : |a i| ≤ 1 := by
    rw [eq,abs_div]
    have e (s:ℕ) [NeZero s] : (0:ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
    have Te := mul_pos (e (s i)) (e (t i))
    rw [abs_of_pos Te]
    apply (div_le_one Te).2
    have c : (A i:ℝ) ≤ (s i:ℝ)*t i := by
      unfold A; push_cast
      rw [mul_comm]; gcongr; exact_mod_cast (j i).isLt.le
    have c' : (B i:ℝ) ≤ (s i:ℝ)*t i := by
      unfold B; push_cast; gcongr; exact_mod_cast (k i).isLt.le
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (A i),Nat.cast_nonneg (α:=ℝ) (B i)]
  have h0 : (4:ℕ)≤n i := by unfold n; omega
  have Q : ‖v i-win (D i) (k i) (j i)‖ ≤ drop_ (frac i) := by
    unfold win v; rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply (sails h0 ai (D i)).trans
    have F : (D i:ℝ) ≤ (2:ℝ)^(2*P i) := by exact_mod_cast h i
    unfold n drop_
    calc
     _ ≤ (2*(2:ℝ)^(2*P i))*(2^34*(1/2)^(35+2*P i+frac i)) := by gcongr
     _ = _ := by
       rw [pow_add,pow_add]
       have v₀: (2:ℝ)^(2*P i)*(1/2)^(2*P i)=1:= by rw [← mul_pow]; simp
       have e : (2*(2:ℝ)^(2*P i))*(2^34*(((1/2)^35*(1/2)^(2*P i))*(1/2)^frac i)) =
         (2*2^34*(1/2)^35)*((2:ℝ)^(2*P i)*(1/2)^(2*P i))*((1/2)^frac i) := by ring
       rw [e,v₀]; norm_num
  have mh:= norm_add_le (meaning (frac i) (w i) (f i)-v i)
    (v i-win (D i) (k i) (j i))
  rw [sub_add_sub_cancel] at mh
  linarith [H i]
end Star

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Hay
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass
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
theorem ferryS {a:I→ℤ} (h:Signed r a) :
    Signed (_root_.OAI.Computability.IntegerMultiplication.Staff.signal n p) (fun i:Across n=> a i.1) := by
  obtain ⟨f,t,v⟩:=h
  exact ⟨f ∘ Sigma.fst,sendRoof n p _ t,fun i=>v _⟩
theorem binom {k:I→ℕ} (h:Figure r k) :
    Figure r (fun i=>Nat.choose (n i) (k i)) := by
  let c i := min (k i) (n i)
  have C:=Figure.of_spoken p
  have V : Figure r c := by
    simpa [c,min_def_lt] using h.variant C (h.compare_ C)
  let u:Realizes r c:= V.pay ((diameter n p).mono (fun i=> Nat.min_le_right ..))
  let T:Classified r (fun i=>n i<k i):= C.compare_ h
  have B:= (Figure.fact p).quotients ((Figure.fact u).multiplied (Figure.fact (p.minused u)))
  have t:= Figure.variant (Figure.natural 0) B T
  have eq i : Nat.choose (n i) (k i) = (if n i < k i then 0 else Nat.factorial (n i) / (Nat.factorial (c i)*Nat.factorial (n i-c i))) := by
    split
    · next h=> exact Nat.choose_eq_zero_of_lt h
    · next h => simp only [c,min_eq_left (Nat.le_of_not_lt h)]
                exact Nat.choose_eq_factorial_div_factorial (by omega)
  simp_rw [eq]
  exact t
variable {D s t l:I→ℕ}
variable [∀ i,NeZero (s i)]
variable (d:Realizes r D) (S:Realizes r s) (T:Realizes r t) (L:Realizes r l)

omit p
include d
theorem jewel_f {x:I→ℤ} (h: Signed r x) :
    Figure r (fun i=>jewel (D i) (x i)) := by
  let c:=Figure.of_spoken d
  have m:Realizes r (fun i=>2*D i) := Realizes.times (.fix 2) d
  have q:= (h.adding (Signed.up c)).toNat
  exact Figure.variant (.natural 0) (binom _ m q) (c.compare_ h.down)
omit d
variable {i:(j:I)→Spot (s j)}
variable (x:Figure r (fun j=>(i j).val))
include S T x

omit [∀ (i : I), NeZero (s i)] in
theorem collar :
    Signed r (fun j=>delta (s j) (t j) (i j)) :=
  ((Signed.up (Figure.of_spoken S)).multiplying (Signed.up (pointS S T x))).subtraction
    ((Signed.up (Figure.of_spoken T)).multiplying (Signed.up x))
include d
omit [∀ (i : I), NeZero (s i)] in
theorem valuated : Figure r (fun j=>value_ (t j) (D j) (i j)) :=
  jewel_f d (collar S T x)

omit x
theorem multiplies :
    Signed r (fun i=>blocks (s:=s i) (t i) (D i)) := by
  unfold blocks
  apply (fun a=> (Signed.sums s S _ a).2) -- use lift
  let d_:Across s→I:=Sigma.fst
  let R {b} (v:Realizes r b) := landing s S _ v
  have hs : ∀ v:Across s,NeZero ((s ∘ d_) v):= fun v=> inferInstanceAs (NeZero (s v.1))
  exact Signed.up (valuated (i:=fun i:Across s=> i.2) (s:= s ∘ d_) (R d) (R S) (R T)
    (Figure.of_spoken (floor_ s S)))
theorem multiplier :
    Signed r (fun i=>baseline (t i) (D i) (s i)) :=
  (Signed.up (Figure.of_spoken T)).multiplying (multiplies d S T)

include x
theorem leftism :
    Signed r (fun j=>left (t j) (D j) (i j)) := by
  unfold left
  apply (fun z=> (Signed.sums s S _ z).2)
  let z_:Across s→I:=Sigma.fst
  let R {b} (v:Realizes r b) := landing s S _ v
  have y := Figure.of_spoken (floor_ s S)
  have x0 := ferryF s S x
  let c:(i_:Across s)→ Spot ((s ∘ z_) i_) := Sigma.snd
  have hs : ∀ v:Across s,NeZero ((s ∘ at_ s) v):=fun v=> inferInstanceAs (NeZero (s v.1))
  have h:=Signed.up (valuated (i:=c) (R d) (R S) (R T) y)
  have Z (v:Across s) : (v.2 = i v.1) = (v.2.val = (i v.1).val) := propext (Fin.ext_iff)
  change Signed _ (fun v:Across s=> if v.2=i v.1 then 1 else (value_ (t v.1) (D v.1) v.2:ℤ))
  have e (v:Across s) (i0:ℤ) : (if v.2=i v.1 then 1 else i0)=(if v.2.val=(i v.1).val then 1 else i0) := by congr 1; exact Z v
  simp_rw [e]
  exact Signed.choose (.fixed 1) h (ident y x0)

variable {j:(v:I)→Spot (s v)}
variable (q:Figure r (fun v=>(j v).val))
include q
theorem beginnings :
    Signed r (fun v=>begins (t v) (D v) (i v) (j v)) := by
  let H:= ((Signed.fixed 4).power d).multiplying (leftism d S T x)
  change Signed r (fun v=> if i v=j v then _ else _)
  have Z (v:I) : (if i v=j v then (4:ℤ)^D v*left (t v) (D v) (i v) else 0) =
      (if (i v).val=(j v).val then (4:ℤ)^D v*left (t v) (D v) (i v) else 0) := by
    congr 1
    exact propext Fin.ext_iff
  simp_rw [Z]
  exact Signed.choose H (.fixed 0) (ident x q)

end Garden

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Furrow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Garden
open Code Brief Carry Grid IntegerMultiplication.Fourier Staff Strip Finset
theorem identS {I:Type} {r : Regime I} {a b:I→ℤ} (p:Signed r a) (q:Signed r b):
    Classified r (fun i=>a i=b i) := by
  obtain ⟨f,T,F⟩:=p.ordered q; obtain ⟨g,Q,G⟩:=q.ordered p
  refine ⟨_,(T.pair Q).ez (Easy.finite (fun p:Bool×Bool=>!(p.1||p.2))),?_⟩
  intro i; simp only [Bool.not_eq_true',Bool.or_eq_false_iff]; simp only [← Bool.not_eq_true,← F,← G]
  omega

/-- Finite-set iterators through range enumerator. replace nhood. -/
theorem circle (l:ℕ) (f:ℤ→ℤ) :
    ∑ x∈nhood l,f x = ∑ i:Fin (2*l+1),if Fourier.offset l i.val=0 then 0 else f (offset l i.val) := by
  let g(x:ℤ):= if x=0 then (0:ℤ) else f x
  have A : ∑ x∈nhood l,g x=∑ x∈rad l,g x := by
    have h:= Finset.add_sum_erase (s:=rad l) (f:=g)
      (show 0∈rad l by simp)
    simp [g,nhood]
  have e : ∑ x∈nhood l,f x=∑ x∈nhood l,g x :=
    Finset.sum_congr rfl fun y h=> by unfold g; rw [ ite_eq_right (mem_erase.mp h).1]
  change _ = ∑ i:Fin (2*l+1), g (offset l i.val)
  rw [e,A,← sum_offset]
  exact (Fin.sum_univ_eq_sum_range ..).symm

variable {I:Type} {r:Regime I}
variable {D s t l m:I→ℕ} [∀ i,NeZero (s i)]
variable (d:Realizes r D) (S:Realizes r s) (T:Realizes r t) (L: Realizes r l) (M:Realizes r m)
variable {i j:(q:I)→Spot (s q)}
variable (p:Figure r (fun x=>(i x).val)) (q:Figure r (fun x=>(j x).val))
include S T d p
theorem smearing {a:I→ℤ} (y:Signed r a) :
    Signed r (fun x => bends_ (t x) (D x) (i x) (a x)) := by
  let t0:= Signed.up (Figure.of_spoken T)
  have j:= Signed.up (jewel_f d ((Garden.collar S T p).subtraction (t0.multiplying y)))
  exact (t0.multiplying (Garden.leftism d S T p)).multiplying j
include q L
theorem turning :
    Signed r (fun x=> curves (t x) (D x) (l x) (i x) (j x)) := by
  unfold curves
  simp_rw [circle]
  let n x := 2*l x+1
  let c:Realizes r n:= (Realizes.times (.fix 2) L).plus (.fix 1)
  apply (fun y=> (Signed.sums n c _ y).1)
  let z := (Sigma.fst:Across n→ I)
  let lift {m:I→ℕ}(h:Realizes r m):Realizes (_root_.OAI.Computability.IntegerMultiplication.Staff.signal n c) (m ∘ z) := landing n c _ h
  let i' (x:Across n) := i x.1
  let P:= ferryF n c p
  let Q:= ferryF n c q
  let h:= Figure.of_spoken (floor_ n c)
  let H:Signed (_root_.OAI.Computability.IntegerMultiplication.Staff.signal n c) (fun i=> Fourier.offset (l i.1) (i.2.val)) :=
    (Signed.up h).subtraction (Signed.up (Figure.of_spoken (lift L)))
  have hs : ∀ i:Across n,NeZero ((s ∘ z) i):= fun v=> inferInstanceAs (NeZero (s v.1))
  let V := smearing (i:=fun i:Across n=> i' i) (s:=s ∘ z) (lift d) (lift S) (lift T) P H
  let X := ((Signed.up P).adding H).pin (Figure.of_spoken (lift S))
  have e (v:Across n) : (if Fourier.wrap (s v.1) (rep (i v.1)+offset (l v.1) v.2.val) = j v.1 then bends_ (t v.1) (D v.1) (i v.1) (offset (l v.1) v.2.val) else 0)=
      (if (Fourier.wrap (s v.1) (rep (i v.1)+offset (l v.1) v.2.val)).val= (j v.1).val then bends_ (t v.1) (D v.1) (i v.1) (offset (l v.1) v.2.val) else 0) := by congr 1; exact propext Fin.ext_iff
  simp_rw [e]
  exact Signed.choose (.fixed 0) (V.choose (.fixed 0) (ident X Q)) (identS H (.fixed 0))

omit p
theorem bouquet :
    Academy r s S (fun x=> herb (t x) (D x) (l x) (j x)) := by
  let u:= stream r s S
  let lift {f}(h:Realizes r f) : Realizes u (fun i:Local_ s=>f i.1) := landing s S _ h
  have hs : ∀ i:Local_ s,NeZero ((fun i:Local_ s=>s i.1) i) :=fun v=> inferInstanceAs (NeZero (s v.1))
  have P:= ferryF s S q
  have H:= Figure.of_spoken (floor_ s S)
  let J:= beginnings (i:=fun i:Local_ s=>i.2) (s:=fun i=>s i.1)
    (lift d) (lift S) (lift T) H P
  have Z := multiplier d S T
  refine ⟨J.multiplying (ferryS s S Z),Z,?_⟩
  let h:=ocean r s S
  let raise {f}(n:Realizes u f) : Realizes (tide r s S) (fun i:Wide s=> f i.1):=landing (tick s) h f n
  have hs' : ∀ x:Wide s,NeZero ((fun i:Wide s=>s i.1.1) x):=fun v=>inferInstanceAs (NeZero (s v.1.1))
  exact (turning (s:=fun i:Wide s=>s i.1.1) (i:=fun i=>i.1.2) (j:=fun i=>i.2)
    (raise (lift d)) (raise (lift S)) (raise (lift T)) (raise (lift L))
    (ferryF (tick s) h H) (Figure.of_spoken (floor_ (tick s) h))).negative

include M

theorem conducting :
    Signed (stream r s S) (casts s (fun i=> (canon (t i) (D i) (l i) (m i) (j i)).1)) := by
  let k i:= goal_ (D i) (s i) (t i) (l i) (m i)
  let V i:= first (t i) (D i) (j i)
  let u:= stream r s S
  let lift {f}(h:Realizes r f) : Realizes u (fun i:Local_ s=>f i.1) := landing s S _ h
  have hs : ∀ i:Local_ s,NeZero ((fun i:Local_ s=>s i.1) i) :=fun v=> inferInstanceAs (NeZero (s v.1))
  let x i:=herb (t i) (D i) (l i) (j i)
  let P:= export_ k m x V (bouquet d S T L q) (.fixed 1)
    (beginnings (s:=fun i:Local_ s=>s i.1) (i:=fun i=>i.2)
      (lift d) (lift S) (lift T) (Figure.of_spoken (floor_ s S)) (ferryF s S q))
    (ruledWidth d S T L M) M (fun i k=> schoolbook (t i) (D i) (l i) (m i) (j i) k)
  exact P.1

include p
theorem individual :
    Signed r (fun x=> (canon (t x) (D x) (l x) (m x) (j x)).1 (i x)) := by
  obtain ⟨v,N,e⟩:= conducting d S T L M q
  have H := harvest s S (fun i a=> v ⟨i,a⟩) N
  have V := p.pay ((diameter s S).mono (fun x=>(i x).isLt.le))
  let W := (H.pair (f:=fun x=> tally (i x).val) V).ez (Iter.facile Z0)
  exact ⟨_,W,fun x=> by rw [Iter.entry]; exact e _⟩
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
open Code Brief IntegerMultiplication.Star Carry Grid IntegerMultiplication.Fourier Staff Strip Dusk
open scoped BigOperators Real

variable {I:Type} {r:Regime I} {D s t l m F W:I→ℕ}
variable [∀ i,NeZero (s i)] [∀ i,NeZero (t i)]
variable (d:Realizes r D) (S:Realizes r s) (T:Realizes r t) (L:Realizes r l) (M:Realizes r m)
variable {i j:(x:I)→Spot (s x)}
variable (p:Figure r (fun x=>(i x).val)) (q:Figure r (fun x=>(j x).val))
variable (v:∀ i0:I,∀ i:Spot (s i0),(delta (s i0) (t i0) i).natAbs ≤ D i0)
variable (F_:Realizes r F) (W0:Realizes r W)
include d S T M L p q v
noncomputable abbrev tuned (i j:(x:I)→Spot (s x)) (x:I):ℝ :=
  mixTable (t x) (D x) (nhood (l x)) (m x) (i x) (j x)

theorem inked : Blot r (tuned (D:=D) (t:=t) (m:=m) (l:=l) i j) := by
  let x(x:I):ℤ:= baseline (t x) (D x) (s x)
  let a(i_:I):ℤ:= (canon (t i_) (D i_) (l i_) (m i_) (j i_)).1 (i i_)
  have P:=individual (r:=r) d S T L M p q
  have H:= (multiplier d S T).power (M.plus (.fix 1))
  have ht i:0<t i:=Nat.pos_of_ne_zero (NeZero.ne _)
  have hx i:0<x i:=baseline_p (t i) (D i) (v i) (ht i)
  have hv i:0<(x i)^(m i+1):= pow_pos (hx i) _
  have e (u:I): (0:ℝ)<((((x u)^(m u+1):ℤ)):ℝ) := by exact_mod_cast hv u
  have W := (Blot.integer P).ratio (Blot.integer H) e
  have g (u:I):
      tuned (D:=D) (t:=t) (m:=m) (l:=l) i j u=(a u:ℝ)/(((x u)^(m u+1):ℤ):ℝ) := by
    rw [eq_div_iff (e u).ne']
    have r := (canon_results (t u) (D u) (v u) (ht u) (l u) (m u) (j u)).2 (i u)
    push_cast; exact (mul_comm ..).trans r.symm
  have G : (tuned (D:=D) (t:=t) (m:=m) (l:=l) i j)=(fun u=>(a u:ℝ)/(((x u)^(m u+1):ℤ):ℝ)) := funext g
  rw [G]; exact W

include F_ W0
theorem sheeting (u : Bool)
    (h:∀ x:I,(‖tuned (D:=D) (s:=s) (t:=t) (l:=l) (m:=m) i j x‖) *2^F x + 2 < 2^W x) :
    ∃ b : (x:I)→Grain (W x), Satisfactory W r b ∧ ∀ x,
      ‖meaning (F x) (W x) (b x) - climate u
        (mixTable (t x) (D x) (nhood (l x)) (m x) (i x) (j x)) (s x)‖ ≤
        2*Star.drop_ (F x) := by
  let f x:=tuned (D:=D) (s:=s) (t:=t) (l:=l) (m:=m) i j x
  let g x:=climate u (f x) (s x)
  have Q:Blot r f:= inked d S T L M p q v
  have t (i:I) : (0:ℝ) < s i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (s i))
  have G:Curve r g := by
    cases u with
    | false=> exact Curve.real Q
    | true=>exact Curve.real (Q.ratio (Blot.natural (Figure.of_spoken S)) t)
  apply Star.stroke g F W F_ W0 G
  intro x
  have Z: (1:ℝ) ≤ s x := by
    have p := t x
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne (s x)))
  have V : ‖g x‖≤‖f x‖ := by
    cases u with
    | true=>
      change ‖(↑(f x/(s x:ℝ)):ℂ)‖≤_
      rw [Complex.norm_real,norm_div,Real.norm_of_nonneg (show 0≤(s x:ℝ) by positivity)]
      exact div_le_self (norm_nonneg _) Z
    | false=> exact Complex.norm_real _ |>.le
  apply lt_of_le_of_lt ?_ (h x); change _ ≤ ‖f x‖*2^F x+2; gcongr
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
variable (Q:RoomLine r n i)
noncomputable abbrev d (x:I) := D (n x) (i x)
include Q

open IntegerMultiplication.Fourier
omit Q in
theorem headroom (x:I) : (2:ℝ)^Scale.F (n x)+2 < 2^Scale.W (n x) := by
  apply lt_of_le_of_lt _ (model _)
  have h : (1:ℝ)≤Scale.hi (n x) 1000:=hi1 _ _
  gcongr; linarith [mul_le_mul_of_nonneg_right h (show 0≤(2:ℝ)^Scale.F (n x) by positivity)]

noncomputable abbrev Sieve (a:I):Spot (s i a)→Spot (s i a)→ℝ := mixTable (t i a) (d i a) (nhood (Scale.J (n a))) (Scale.K (n a))
end RoomLine
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Newsroom
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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

theorem desk (q:Calendar r n) :
    ∃ B:(i:I)→ℕ→Grain (W (n i)),
      r.Has (fun i=>Grid.telex (F (n i)) (span_ (n i)) (B i)) ∧
      ∀ (i:I) (g:Fin (wall (n i))), ‖meaning (F (n i)) (W (n i)) (B i g)-Axon.R (span_ (n i)) (g.val:ℕ)‖ ≤ err (n i) := by
  obtain ⟨B,H,u⟩:=Star.shelving (frac:=F ∘ n) (w:=W ∘ n) (k:=ell ∘ n)
    (q.fraction n) (q.format n) (q.guide.tensorSize _) (fun i=> lt_of_le_of_lt
      (show (2:ℝ)*2^F (n i)+2 ≤ hi (n i) 1000*2^F (n i)+2 by
        have h: 2≤hi (n i) 1000 := (way (n i)).trans (hi_mono _ (by decide))
        gcongr)
      (model _)) q.localRoom
  exact ⟨B,H,fun i g=>(u i g).trans (round_n _)⟩

open RoomLine
variable {n} (a:(i:I)→Direction (n i))
variable (Q:RoomLine r n a)

-- generalized gather of assignment with supplied estimates per entry
variable (v m : I→ℕ) (V:Realizes r v) (M:Realizes r m)


theorem herb_ {Z:I→Type} {C:Type} [Codec C] (f:(i:I)→Z i→C)
    (P:(i:I)→Fin (v i)→Fin (m i)→Z i→Prop)
    (h :
      let R:= _root_.OAI.Computability.IntegerMultiplication.Staff.signal v V
      let m₁:=m ∘ (Sigma.fst:Across v →I)
      let M₁:Realizes R m₁:=landing v V m M
      let K:=Across m₁
      let H:=_root_.OAI.Computability.IntegerMultiplication.Staff.signal m₁ M₁
      ∃ x : (i:K)→ Z i.1.1,H.Has (fun i=> f i.1.1 (x i)) ∧ ∀ i:K,P i.1.1 i.1.2 i.2 (x i)):
    ∃ x:(i:I)→Fin (v i)→Fin (m i)→Z i,
      r.Has (fun i=>List.ofFn (fun j:Fin (v i)=> List.ofFn (fun k:Fin (m i)=> f i (x i j k)))) ∧
        ∀ i j k,P i j k (x i j k) := by
  obtain ⟨g,H,e⟩:=h
  let a : Across v→ℕ:= m ∘ Sigma.fst
  let s:= landing v V m M
  let w i j k:=g ⟨⟨i,j⟩,k⟩
  have U := harvest a s (fun i j=> f i.1 (g ⟨i,j⟩)) H
  refine ⟨w,harvest v V (fun i j=> List.ofFn (fun k:Fin (m i)=> f i (w i j k))) U,fun i j k=>e ⟨⟨i,j⟩,k⟩⟩
theorem chorale (P:(i:I)→ Fin (v i)→Fin (m i)→ ord n i→Prop)
    (y:
      let R:= _root_.OAI.Computability.IntegerMultiplication.Staff.signal v V
      let m₁:=m ∘ (Sigma.fst:Across v →I)
      let M₁:Realizes R m₁:=landing v V m M
      let K:=Across m₁
      let H:=_root_.OAI.Computability.IntegerMultiplication.Staff.signal m₁ M₁
      ∃ f:(k:K)→ ord n k.1.1,
        H.Has (fun i:K=> Dusk.mark (f i)) ∧ (∀ i:K,P i.1.1 i.1.2 i.2 (f i))) :
    ∃ B:(i:I)→ Chart (n:=n) v m i,
      r.Has (Dossier v m B) ∧ ∀ i j k,P i j k (B i j k) :=
  herb_ v m V M (Z:=fun i=>ord n i) (fun _=>Dusk.mark) P y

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

variable {r:Regime I} (q:Calendar r n)
noncomputable abbrev parameters := q.royalty n
noncomputable abbrev beam := _root_.OAI.Computability.IntegerMultiplication.Staff.signal (hub n) (parameters n q)
include q
theorem space :
    RoomLine (beam n q) (n ∘ pos_ n) (fun i:Across (hub n)=>i.2) :=
  ⟨q.levels n (hub n) (parameters n q),floor_ _ _⟩

end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Minor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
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
theorem sMount (x:Land n):
    blush i (strand (criterion n) (Mounting n false) (blush i x))=
      strand (criterion n) (Mounting n i) x := by
  classical
  cases i
  · rfl -- cond false on etc
  funext z
  unfold strand blush
  simp only [Function.comp_apply,wist,Bool.cond_true,map_sum,map_mul,map_prod]
  apply sum_congr rfl; intro y _
  congr 1
  · apply prod_congr rfl; intro j _
    unfold Mounting mounting kernel; simp only [Bool.cond_true,Bool.cond_false,Echo.conjugate,neg_neg,neg_mul]
  simp

end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Ordinal
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair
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

theorem adoption (s:Series A)(t:Series B)(c:Adopt s t) (a:A):
    (s.index a).val=(t.index (c.cast a)).val := by
  let f : Fin t.count := t.index (c.cast a)
  obtain ⟨m,v⟩:=f
  -- better get equality at s index a in route
  let j:=s.index a
  let k:=t.index (c.cast a)
  let w:Fin t.count:=⟨j.val,by rw [← c.cost]; exact j.isLt⟩
  have e: (t.tab t.index)[w.val]'(by rw [Series.card]; exact w.isLt)=k := by
    simp only [c.route (t.index)]
    rw [s.get _ j]
    unfold j; simp [k]
  rw [t.get _ w] at e
  rw [Equiv.apply_symm_apply] at e
  exact congrArg Fin.val e

theorem rank_ (s:Series A)(t:Series B)(c:Adopt s t) (a:B):
    (s.index (c.cast.symm a)).val=(t.index a).val:= by
  simpa only [Equiv.apply_symm_apply] using adoption _ _ c (c.cast.symm a)
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Chart
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Cap Echo Well Bureau Carry Moira Staff Brief
variable {I:Type}(n:I→ℕ)(h:∀i,Season (n i))(a:(i:I)→Direction (n i))(u:Bool)
include h
omit h
variable {r:Regime I}(g:Guide r n)(e:Realizes r (fun i=> (a i).val))
include g e

-- base or actual controls from header. lift Realizes a into varying u.
section
variable {R:I→ℕ} -- none
open Finset
theorem base_ (v:Bool):
    let s: (i:I)→Cap.Bounds (lanes (n i)) := fun i=> if v then criterion (n i) else modulus (n i)
    Figure r (fun i=> Cap.base (s i) (a i)):= by
  unfold Cap.base
  let d:= lanes ∘ n
  let w:=g.spread n
  apply (Cap.lists d w _ _).1
  let k : Across d→I:=Sigma.fst
  have G:=g.abroad n w
  have x:=floor_ d w
  have y:= landing d w _ e
  let t : Across d→ℕ:= fun i=>i.2.val
  cases v
  · exact (G.size_ (n ∘ k) x).variant (.natural 1) (Realizes.below x y)
  exact (G.length_ (n ∘ k) x).variant (.natural 1) (Realizes.below x y)
end

end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Numbers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Dims Adic Code Bits Axon Cap Loom Staff Brief Carry Echo
variable {I:Type}{r:Regime I}{A:I→Type}
noncomputable section
variable (s:(i:I)→Series (A i))(k:I→ℕ)
variable (v:∀ i,(s i).count=2^k i)(h:Realizes r k)
include v h
theorem marks :
    Strip.Trace r s (fun i a=>send (markNum s k i a)) := by
  let t i : Adopt (s i) (line 2 (k i)):=
    (((s i).native.thenDo (Halo.reels (v i))).thenDo (noir (k i)).back)
  have u:= (Curtain.aims (s:=fun i=> line 2 (k i)) (fun i x=>least x) (Curtain.issues k h) recolor recolorE.poly).via t
  suffices q: (fun i=> (fun a=>send (recolor (least a))) ∘ (t i).cast)=fun i a=> send (markNum s k i a) by rw [← q]; exact u
  funext i a; apply congrArg send
  apply Bits.word_inject
  · rw [markNum,Bits.short_length]
    simp only [recolor,List.length_map,length']
  · rw [markNum,Bits.value_short,spectral]
    have p : ((s i).index a).val<2^k i := by rw [← v i]; exact ((s i).index a).isLt
    rw [Nat.mod_eq_of_lt p]
    let b := (t i).cast a
    change Adic.number b=((s i).index a).val
    rw [← Axon.bright]
    change ((noir (k i)).cast b).val=_
    change ((noir (k i)).cast ((noir (k i)).cast.symm _)).val=_
    rw [Equiv.apply_symm_apply]; rfl

end
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Local
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Adic Cap Loom Staff Brief Carry Echo Well Moira Bureau
variable {I:Type}(n:I→ℕ)(h:∀i,Season (n i))(a:(i:I)→Direction (n i))
variable {r:Regime I}
  (A:Realizes r (fun i=>(a i).val))
noncomputable abbrev symB(i:I):Bits.Word:=
  Bits.short (ν n i) (Cap.coefficient (modulus (n i)) (a i))
include h
omit h
include A
omit A

noncomputable abbrev writeP (i:I): NoteHead:=(Bits.short (ν n i+1) (n i),Code.tally (a i).val,symB n a i)
noncomputable abbrev tablet(i:I):Tree:=send (writeP n a i)
theorem ok : Dom (Scale.P ∘ n) (fun i=> (tablet n a i).count):= by
  refine ((Dom.const _ 16).mul (Dom.base (Scale.P ∘ n))).mono ?_
  intro i
  have g:0<P (n i):=budget_p _
  have t: (a i).val ≤ P (n i):=
    (a i).isLt.le.trans (Nat.le_self_pow (by decide) _)
  change Code.size (writeP n a i)≤16*(P (n i))
  simp only [writeP,size_prod,size_tally,tally_length,Bits.size_word,Bits.short_length,symB,ν]
  omega
noncomputable abbrev joltB:Regime I :=
  ⟨Scale.P ∘ n, tablet n a, ok n a⟩
theorem joltH :(joltB n a).Has (writeP n a):= Regime.self
theorem guideQ : Guide (joltB n a) n :=
  ⟨topic ∘ n,(joltH n a).ez Easy.fst,fun _i=>topic_v _⟩
theorem digitQ : Realizes (joltB n a) (fun i=> (a i).val):=(joltH n a).ez Easy.snd.fstCompose
theorem joltQ : (joltB n a).Has (symB n a) :=(joltH n a).ez Easy.snd.sndCompose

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
open Param Scale Halo Strip Code Dims Adic Cap Loom Staff Brief Carry Echo Well Moira Bureau
variable {I:Type}(n:I→ℕ)(h:∀i,Season (n i))(a:(i:I)→Direction (n i))
noncomputable section
include h
noncomputable abbrev sZ(i:I):=modulus (n i) (a i)

end
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Circle
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau
open Atoll
variable {X:Type}[Codec X]
variable {n m:ℕ}(e:n ≤ m)
-- wrap proof get by actual cut
variable (a:ℕ)(x:Fin m→X)
include e

omit [Codec X] in
theorem spin_l(p:0<n):
    spin ((Code.tally n,Code.tally (a%n)),List.ofFn x)=List.ofFn (x ∘ Atoll.slide e a):= by
  unfold spin cutLists; dsimp
  rw [tally_length]
  let t:=x ∘ glue e
  have g:(List.ofFn x).take n=List.ofFn t:=by
    apply List.ext_getElem (by simp [e])
    intro i h v; simp [t,glue]
  rw [g,roundW a _ p]
  refine List.ext_getElem (by simp; omega) ?_
  intro i h v
  by_cases P:i<n
  · simp (disch := simp [P]) only [List.getElem_append_left,List.getElem_ofFn]
    change _=x (Atoll.slide e a _)
    unfold Atoll.slide; rw [dite_eq_left P];rfl
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.getElem_drop,List.length_ofFn,List.getElem_ofFn,Function.comp_apply]
  unfold Atoll.slide; rw [dite_eq_right P]
  congr 2; omega

end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Frame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau
variable {I:Type}
  (n:I→ℕ)
  {r:Regime I}
  (h:∀ i,Season (n i))
  (a:(i:I)→Direction (n i))
  (A:Realizes r (fun i=>(a i).val))
variable (x:(i:I)→ Cone.Farm (n i))
noncomputable section
noncomputable abbrev markFarm (i:I):= Dusk.mark ∘ x i
noncomputable abbrev Layout0:=SpeakN n true (markFarm n x)

end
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
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau
open Atoll
variable {I J : Type}
  (n:I→ℕ)
  {r:Regime I}
  (h:∀ i,Season (n i))
variable (k i:ℕ)
variable {A:Type}
variable {p q:I→Tree}
variable (u:Bool)
noncomputable section
variable (x:(i:I)→ Cone.Farm (n i))
noncomputable abbrev Fx i:=Cone.Farm (n i)
end
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dune
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau Atoll Wave
variable {I:Type}
  (n:I→ℕ)
  {r:Regime I}
  (h:∀ i,Season (n i))
include h
theorem samples(i:I):(bot (criterion (n i))).count=load (n i) := by
  rw [Series.total,Cap.card,show Cap.space (criterion (n i))=load _ from (h i).volume]
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Channel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dune
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau Atoll Wave
variable {X:Type}[Codec X]

variable {Y:Type}(s:Series Y)(l:Y→Bool)(x:Y→X)
variable (y:Y→X)
omit [Codec X] in
theorem gatherV (a:X)(h:∀ i,l i=false→y i=x i):
    gather_ a (s.tab l,(s.explore.filter l).map x,s.tab y)=s.tab x := by
  let v:=s.tab fun i=>(l i,x i)
  have q : (s.tab (fun i=>(l i,x i))).map Prod.fst = s.tab l:=by rw [Series.map_tab];rfl
  unfold gather_; change lock _ _ _ (Ribbon.dress _ (s.tab l, _),_)=_
  rw [← moment,← q]
  rw [Ribbon.frame,Series.map_tab,paired]
  apply congrArg (s.tab)
  funext i
  cases e:l i <;> simp [Ribbon.keep,e,collect,h i]
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Lace
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dune
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau Atoll Wave Dusk
variable {I:Type}
  (n:I→ℕ)
  {r:Regime I}
  (h:∀ i,Season (n i))
variable (z:(i:I)→ Cone.Farm (n i))
noncomputable section

noncomputable abbrev interior(i:I):=Atoll.flag (modulus (n i)) (criterion (n i))
theorem bush i: Atoll.firstLayout n z i=send ((fullF n i).tab (Wave.markFarm n z i)):=stripe_eq' ..

theorem W (i:I)(t:Tri (n i)):
    size (Dusk.mark (z i t))≤ 40000*P (n i):= by
  rw [Dusk.volume]
  have g:=near_ (n i); have t:1≤P (n i):=budget_p _
  omega
end
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Gate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dune
open Compass Param Scale Halo Strip Code Cap Echo IntegerMultiplication.Fourier Atoll Wave Dusk Cone Phase Net Bureau Brief
variable {I J A L:Type}(n:I→ℕ)(h:∀ i,Season (n i))
variable [Fintype J][DecidableEq J][Fintype A](d:Guild J A L Motif.sigma)(v:Series A)

variable (z:Faculty n)
  (P:z.quality n)
-- exact mapping
noncomputable abbrev Hint n:= Fin (Cap.space (modulus n))
noncomputable abbrev GrainV n:=Hint n→G n
variable (x y:(i:I)→GrainV (n i))
noncomputable section
noncomputable abbrev Lexi(i:I):= send (List.ofFn (Dusk.mark ∘ x i))
-- include P
end
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Crops
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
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
variable {k:ℕ}
noncomputable def parcel (x:Fin k→Word) := (List.ofFn x).flatten
noncomputable abbrev Capacity (p:ℕ)(x:Fin k→Word):Prop:=∀i,(x i).length=p
theorem roundtrip (x:Fin k→Word)(h:Capacity p x): value (parcel x)=score (radix p) (value ∘ x) := by
  induction k with
  | zero=> simp [score,parcel]
  | succ k ih=>
    let v:= fun (i:Fin k)=>x i.succ
    change value (List.ofFn _).flatten=∑ i:Fin (k+1), _
    rw [List.ofFn_succ,List.flatten_cons,value_append,h,Fin.sum_univ_succ,show (0:Fin (k+1)).val=0 from rfl,pow_zero,one_mul]
    rw [show (List.ofFn v).flatten=parcel v from rfl,ih v (fun _=>h _)]
    change _= value (x 0) + ∑ i:Fin k,(radix p)^(i.val+1)*value (v i)
    simp_rw [pow_succ']
    unfold score
    rw [mul_sum]
    simp only [Function.comp_apply]; unfold radix
    congr 1
    exact sum_congr rfl (fun i _=>by ring)

-- coefficient existence by chopping
theorem ice (x: Word) (u : x.length=k*p):
    ∃ f:Fin k→Word, Capacity p f ∧ parcel f=x := by
  induction k generalizing x with
  | zero=> refine ⟨Fin.elim0,fun j=>j.elim0,by simpa [parcel] using List.length_eq_zero_iff.mp (by simpa using u) |>.symm⟩
  | succ k ih=>
    have v:p≤x.length:=by rw [u,Nat.add_mul];omega
    let y:=x.drop p
    obtain ⟨f,t,q⟩:=ih y (by unfold y; simp; rw [u,Nat.add_mul]; omega)
    refine ⟨Fin.cons (x.take p) f,?_ ,?_⟩
    · intro i
      exact Fin.cases (by simp [v]) (fun i=>by simpa using t i) i
    unfold parcel; rw [List.ofFn_succ]
    simp_rw [Fin.cons_zero,Fin.cons_succ]; rw [List.flatten_cons, show (List.ofFn f).flatten= parcel f from rfl,q]
    exact List.take_append_drop _ x
variable (k)
noncomputable def crop (x:Word) :Fin k→Word:= Classical.choose (ice p (sized (k*p) x) (sized_length ..))
theorem crop_ (x:Word):
    Capacity p (crop p k x) ∧ parcel (crop p k x)=sized (k*p) x :=
  Classical.choose_spec (ice p (sized (k*p) x) (sized_length ..))
theorem scoreV (x:Word)(e:x.length≤ k*p):
    score (radix p) (value ∘ crop p k x)=value x:= by
  have t: value x<2^(k*p):=(value_lt x).trans_le (Nat.pow_le_pow_right (by decide) e)
  rw [← roundtrip _ _ (crop_ ..).1,(crop_ ..).2,sized_low,Nat.mod_eq_of_lt t]
theorem emptyCrop (x:Word)(v:ℕ)(e:x.length≤ p*v)(g:x.length≤ k*p) (i:Fin k)(h:v ≤ i.val):
    value (crop p k x i)=0:= by
  let f:= value ∘ crop p k x
  have u:= Finset.single_le_sum (f:=fun j:Fin k=> (radix p)^j.val*f j) (s:=univ)
    (fun j _=>Nat.zero_le _) (mem_univ i)
  change _≤ score (radix p) f at u; unfold f at u; rw [scoreV _ _ _ g] at u
  by_contra! W
  have V : 1≤ value (crop p k x i):=Nat.pos_of_ne_zero W
  have C : 2^x.length ≤ (radix p)^i.val := by unfold radix; rw [← pow_mul]; gcongr <;> first | decide | omega | exact e.trans (Nat.mul_le_mul_left p h)
  exact Nat.not_lt_of_ge (le_trans C ((Nat.le_mul_of_pos_right _ V).trans u)) (value_lt x)

end Lea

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
noncomputable def fluid (b:ℕ) : G n:= Grid.wrapMap (W n) (raw n b)
theorem portrays (b:ℕ)(q:b<2^P n):
    look n (fluid n b)=(b:ℂ):= by
  have t: Grid.focus (W n) (raw n b):= by
    unfold Grid.focus Grid.tiny
    simp only [Int.abs_natCast]
    exact ⟨by exact_mod_cast counts n b q,by rw [abs_zero]; exact pow_pos (by norm_num) _⟩
  unfold look meaning fluid
  rw [Grid.recovers _ t]
  suffices e : toC (raw n b)=(b:ℂ)*2^Scale.F n by rw [e,mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))]
  simp [toC,raw]

end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Ruler
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Param Scale Dune Cone Halo Echo Code Strip Brief Carry Staff Bureau Cap
variable {n:ℕ}(h:Season n)
noncomputable abbrev boxes n:= Cap.space (Echo.modulus n)
include h
omit h in
theorem widthX :
    n ≤ ton (fun (_:Unit)=>n) () :=
  (budget_times n).trans (by
    unfold ton Scale.P; rw [mul_comm]; gcongr; change Param.amount n ≤ load n;have h:= load_above n; omega)

variable {I:Type}{r:Regime I}(n:I→ℕ)(g:Guide r n)
omit h
include g
theorem boxes_cook :
    Figure r (boxes ∘ n):= by
  unfold boxes Cap.space
  let d:= lanes ∘ n
  let k:=g.spread n
  exact (Cap.lists d k (fun i j=>moduli (n i) j.val)
    ((g.abroad n k).size_ (n ∘ (Sigma.fst:Across d→I)) (floor_ d k))).1
omit g

variable (v:∀i,Season (n i))
include v
noncomputable abbrev tagK:=boxes ∘ n
noncomputable abbrev LongPx(i:I):= tagK n i * budgetK n i
end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Input
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Param Scale Code Strip Bureau Cap Echo Dusk Cone Brief Dune Staff Carry Bits
noncomputable section
-- msb
variable {I:Type}(n:I→ℕ)(h:∀ i,Season (n i))(x:I→Word)(hx:∀ i,(x i).length=n i)

include h hx

-- data transfer
variable {Z:Type}[Codec Z]
omit hx h [Codec Z] in
theorem repeat_ (x:Z)(a:ℕ):List.replicate a x=List.ofFn (fun (_:Fin a)=>x):= by
  apply List.ext_getElem (by simp); intro; simp
omit hx h in
theorem maskLock {X Y Z:Type}[Codec X][Codec Y][Codec Z]{m:ℕ}(x:X)(y:Y)(g:X×Y→Z)(t:Fin m→X)(p:Y):
    lock g x y (List.ofFn t,List.replicate m p)= List.ofFn (fun a=>g (t a,p)):= by
  have e {Z:Type}(q:Fin m→Z): (Series.natural m).tab q=List.ofFn q:=by
    change (List.finRange m).map _=_
    apply List.ext_getElem (by simp); intro; simp
  rw [repeat_,← e,← e,← e,paired]
end
end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxMaskStep
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem replicatePart (r : Input → Tally) (w : Input → List Bool)
    (hr : Easy (fun x => (r x, w x))) (hlen : ∀ p, (r p).length ≤ p.1.1.length + p.1.2.length)
    (hword : ∀ p, (w p).length = p.2.length) :
    Carries (fun p : Input => (budget p : ℝ)) send
      (fun p => send (List.replicate (r p).length (w p)).flatten) := by
  have hpos : ∀ p : Input, (1:ℝ) ≤ budget p := by
    intro p
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) : 1 ≤ budget p)
  have init := Carries.func (y := id) hpos sourceVolume _ hr
  have gen := Code.generate.on (fun p : Input => (r p,w p))
  have step := (Sized.natural gen).adapts hpos 3 (by
    intro p
    change (((r p).length+1) * size (w p) : ℕ) + (1 : ℝ) ≤ _
    exact_mod_cast (show ((r p).length+1)*size (w p)+1 ≤ 3 * budget p from by
      rw [size_word, hword]; unfold budget
      nlinarith [Nat.mul_le_mul_right (2 * p.2.length + 1) (hlen p)]))
  have mid := init.sequence step
  exact mid.chain (Carries.func mid.budget mid.out List.flatten Easy.flatten)

/-- Output-sensitive expansion of an inner validity mask along one axis. -/
theorem task : Computes budget applyAxis := by
  have h₁ := replicatePart (fun p => p.1.1) Prod.snd (by fun_prop) (by intro p; omega) (by simp)
  have h₂ := replicatePart (fun p => p.1.2) (fun p => p.2.map (fun _ => false))
    (by fun_prop) (by intro p; omega) (by simp)
  have h := h₁.twice h₂
  let parts (p : Input) := ((List.replicate p.1.1.length p.2).flatten,
    (List.replicate p.1.2.length (p.2.map fun _ => false)).flatten)
  change Carries _ send (fun p => send (parts p)) at h
  have u := h.chain (Carries.func (y := parts) h.budget h.out (fun p : List Bool × List Bool => p.1 ++ p.2) Easy.append)
  change Code.Task budget send (fun p : Input => send (applyAxis p))
  simpa only [Nat.ceil_natCast, List.map_const', repeat_false, parts, applyAxis] using u.runs.release

end BoxMaskStep

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTIsomorphism
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

variable (a : Fin d → ℕ) (h : Pairwise (fun i j => (a i).Coprime (a j)))

include h in
theorem prefix_mul_weight (i : Fin d) : («prefix» a i : ZMod (a i)) * weight a i = 1 :=
  ZMod.coe_mul_inv_eq_one _ (prefix_coprime a h i)

include h in
theorem weight_mul_prefix (i : Fin d) : weight a i * («prefix» a i : ZMod (a i)) = 1 := by
  rw [mul_comm, prefix_mul_weight a h]

include h in
noncomputable def scaleAxis (i : Fin d) : ZMod (a i) ≃+ ZMod (a i) where
  toFun x := weight a i * x
  invFun x := («prefix» a i : ZMod (a i)) * x
  left_inv x := by dsimp only; rw [← mul_assoc, prefix_mul_weight a h, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, weight_mul_prefix a h, one_mul]
  map_add' _ _ := mul_add _ _ _

/-- The scaled CRT coordinate map, as an additive equivalence of cyclic convolution groups. -/
noncomputable def scaled : ZMod (∏ i, a i) ≃+ (∀ i, ZMod (a i)) :=
  (ZMod.prodEquivPi a h).toAddEquiv.trans (AddEquiv.piCongrRight (scaleAxis a h))

end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

/-- Starting with the axis directory, generate one validity bit for each physical
record in tape order, in time linear in the length of that output bit stream. -/
theorem task : Task (fun x : {xs : List Counts // ∀ p ∈ xs, 2 ≤ total p} => (expand x.val).length)
    (fun x => send (header x.val)) (fun x => send (expand x.val)) := by
  let D (xs : List Counts) (_ : Unit) := legal xs
  let tag (_ : Unit) (p : Counts) := send (encodeCounts p)
  let out (xs : List Counts) (_ : Unit) := send (expand xs)
  let StepInput := {s : Counts × List Counts × Unit // D (s.1::s.2.1) s.2.2}
  have hs := BoxMaskStep.task.on (fun i : StepInput => (encodeCounts i.val.1, expand i.val.2.1))
  have next (i : StepInput) : BoxMaskStep.applyAxis (encodeCounts i.val.1, expand i.val.2.1) = expand (i.val.1::i.val.2.1) := by
    obtain ⟨⟨⟨a,b⟩, xs, u⟩, h⟩ := i
    simp [BoxMaskStep.applyAxis, encodeCounts, expand]
  have fold := Task.foldRight (D := D) (p := tag) (f := out)
    (seed := fun _ => send ([true] : List Bool)) (b := fun _ => 0)
    (a := fun p xs _ => stepCost p xs)
    (fun _ _ _ hd a ha => hd a (List.mem_cons_of_mem _ ha)) Task.self
    (hs.conform (fun _ => rfl) (fun _ => rfl) (fun i => congrArg send (next i)))
  let Input := {xs : List Counts // ∀ p ∈ xs, 2 ≤ total p}
  let lift (x : Input) : {s : List Counts × Unit // D s.1 s.2} := ⟨(x.val, ()), x.property⟩
  have push : Easy (fun t : List (Tally × Tally) => (t, [true])) := by fun_prop
  have eq (xs : List Counts) : Task.forest (tag ()) xs = send (header xs) := by
    rw [← Task.forest_send (header xs), header, Task.forest_map]
  have apply := fold.on lift
  simp only [lift, tag, out, Nat.zero_add] at apply
  have input (xs : List Counts) : Task.forest (fun p => send (encodeCounts p)) xs = send (header xs) := eq xs
  simp only [input] at apply
  refine ((push.on fun x : Input => header x.val).compose apply).bound 41 (fun x => ?_)
  change size (header x.val) + Task.foldCost (fun p xs => stepCost p xs + size (encodeCounts p)) x.val + 1 ≤ _
  have h₁ := size_header _ x.property
  have h₂ := cost_fold _ x.property
  omega

end BoxMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxMaskHeader
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physically constructing the local validity counts in tape order

The full axes share the padded ceiling `span k`. A tally cut computes each
unused count. The optional remainder axis is fully occupied. Reversing the
result gives the slowest-first directory consumed by the mask generator.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxMaskHeader

open IntegerMultiplication.Code BoxScale BoxParameterTask CoprimeBox

/-- Directory with a pair of unary counts `(valid, unused)` for each axis. -/
noncomputable def encoded (t : Tally) : List (Tally × Tally) :=
  (BoxOrder.shape (box t.length)).map fun p => (tally p.1, tally p.2)

end BoxMaskHeader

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

/-- Original digits are recovered by the inverse map of the *left child alone*. An
invalid left address gives the identity tables. -/
noncomputable def mergeOffset [∀ i, NeZero (a i)] {l : Finset (Fin d)} (p : BlockPerm a E l)
    (x : Address a E) (i : Fin d) : ZMod (a i) :=
  if ∀ j ∈ l, (p.perm.symm x j).isLeft then
    weight a i * ((∑ j ∈ l, CRT.prefix a j *
      ((p.perm.symm x j).elim ZMod.val (fun _ => 0)) : ℕ) : ZMod (a i))
  else 0

theorem mergeOffset_reads [∀ i, NeZero (a i)] {l : Finset (Fin d)} (p : BlockPerm a E l)
    (x y : Address a E) (h : Agrees l x y) : mergeOffset p x = mergeOffset p y := by
  funext i
  have e := p.inverseReads _ _ h
  unfold mergeOffset
  have hg : (∀ j ∈ l, (p.perm.symm x j).isLeft) ↔ (∀ j ∈ l, (p.perm.symm y j).isLeft) := by
    constructor <;> intro h j hj
    · rw [← e j hj]; exact h j hj
    · rw [e j hj]; exact h j hj
  apply if_congr hg _ rfl
  congr 2
  exact Finset.sum_congr rfl fun j hj => by rw [e j hj]

/-- Parent execution consists of the two independent child permutations followed by one
layer of conditional rotations. -/
noncomputable def merge [∀ i, NeZero (a i)] {l r : Finset (Fin d)} (p : BlockPerm a E l)
    (q : BlockPerm a E r) (hd : Disjoint l r) : BlockPerm a E (l ∪ r) := by
  let kids := p.parallel q hd
  let cross := shear hd (mergeOffset p) (mergeOffset_reads p)
  exact {
    perm := kids.perm.trans cross.perm
    outside := fun x i hi => (cross.outside _ _ hi).trans (kids.outside x i hi)
    reads := fun x y h => cross.reads _ _ (kids.reads x y h)
    inverseReads := fun x y h => kids.inverseReads _ _ (cross.inverseReads x y h)
  }


/-- The permutation on the valid part of one interval, allowing arbitrary spectators. -/
noncomputable def Computes {s : Finset (Fin d)} (p : BlockPerm a E s) : Prop :=
  ∀ (x : Address a E) (t : ∀ j, ZMod (a j)), (∀ j ∈ s, x j = Sum.inl (t j)) →
    ∀ i ∈ s, p.perm x i = Sum.inl
      (t i + weight a i * (partialRank a (s.filter (· < i)) t : ZMod (a i)))

theorem computes_leaf {s : Finset (Fin d)} (hs : s.card ≤ 1) :
    Computes (identityBlock s : BlockPerm a E s) := by
  intro x t h i hi
  have empty : s.filter (· < i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj, hji⟩ := Finset.mem_filter.mp hj
    exact hji.ne (Finset.card_le_one.mp hs j hj i hi)
  simpa [identityBlock, empty, partialRank] using h i hi

/-- The table generator may recover the left address from either the original child output
or the parallel pair of child outputs. The computed translation has exactly the rank weight
of the left interval. -/
theorem mergeOffset_eq [∀ i, NeZero (a i)] {l r : Finset (Fin d)} (p : BlockPerm a E l)
    (q : BlockPerm a E r) (hd : Disjoint l r) (x : Address a E) (t : ∀ j, ZMod (a j))
    (hx : ∀ j ∈ l, x j = Sum.inl (t j)) (i : Fin d) :
    mergeOffset p ((p.parallel q hd).perm x) i =
      weight a i * (partialRank a l t : ZMod (a i)) := by
  rw [mergeOffset_reads p _ _ (parallel_left p q hd x)]
  simp only [mergeOffset, Equiv.symm_apply_apply]
  have hv : ∀ j ∈ l, (x j).isLeft = true := fun j hj => by simp [hx j hj]
  rw [ite_eq_left_iff.mpr (fun h => (h hv).elim)]
  congr 2
  exact Finset.sum_congr rfl fun j hj => by rw [hx j hj]; rfl

/-- Correctness of one balanced CRT merge. The order hypothesis expresses adjacency
of the two children in the mixed-radix digit order. -/
theorem computes_merge [∀ i, NeZero (a i)] {l r : Finset (Fin d)} (p : BlockPerm a E l)
    (q : BlockPerm a E r) (hd : Disjoint l r) (order : ∀ j ∈ l, ∀ i ∈ r, j < i)
    (hp : Computes p) (hq : Computes q) : Computes (merge p q hd) := by
  intro x t hx i hi
  have xl : ∀ j ∈ l, x j = Sum.inl (t j) := fun j hj => hx j (Finset.mem_union_left _ hj)
  have xr : ∀ j ∈ r, x j = Sum.inl (t j) := fun j hj => hx j (Finset.mem_union_right _ hj)
  let u := (p.parallel q hd).perm x
  change (if i ∈ r then translate (mergeOffset p u i) (u i) else u i) = _
  by_cases hr : i ∈ r
  · have hl : l.filter (· < i) = l := Finset.filter_true_of_mem fun j hj => order j hj i hr
    have hsum : partialRank a ((l ∪ r).filter (· < i)) t =
        partialRank a l t + partialRank a (r.filter (· < i)) t := by
      rw [Finset.filter_union, hl, partialRank, Finset.sum_union]
      · rfl
      · exact hd.mono_right (Finset.filter_subset ..)
    dsimp only [u]
    rw [ite_eq_left hr, parallel_right p q hd x i hr, hq x t xr i hr, mergeOffset_eq p q hd x t xl,
      hsum, Nat.cast_add, mul_add]
    simp only [translate, Equiv.sumCongr_apply, Sum.map_inl, Equiv.coe_addRight]
    congr 1
    abel
  · have hl := (Finset.mem_union.mp hi).resolve_right hr
    have hempty : r.filter (· < i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hj, hji⟩ := Finset.mem_filter.mp hj
      exact (order i hl j hj).not_gt hji
    dsimp only [u]
    rw [ite_eq_right hr, parallel_left p q hd x i hl, hp x t xl i hl, Finset.filter_union, hempty,
      Finset.union_empty]

end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTBalanced
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembly of the padded CRT routing tree -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRT
open CRTTree

variable {d : ℕ} {a : Fin d → ℕ} {E : Fin d → Type} [∀ i, NeZero (a i)]

/-- At most one controlled merge per depth. The two recursive calls are on disjoint
sets of axes. The returned program includes inverses on every padding address. -/
noncomputable def build : (depth : ℕ) → (xs : List (Fin d)) → xs.Pairwise (· < ·) →
    xs.length ≤ 2 ^ depth → {p : BlockPerm a E xs.toFinset // Computes p}
  | 0, xs, _, h => ⟨identityBlock _, computes_leaf (xs.toFinset_card_le.trans (by simpa using h))⟩
  | depth+1, xs, sorted, size => by
    have hs := List.pairwise_append.mp (show (left xs ++ right xs).Pairwise (· < ·) by simpa)
    have ord : ∀ j ∈ (left xs).toFinset, ∀ i ∈ (right xs).toFinset, j < i := by
      simpa only [List.mem_toFinset] using hs.2.2
    have dis : Disjoint (left xs).toFinset (right xs).toFinset :=
      Finset.disjoint_left.mpr fun i hi hj => (lt_irrefl i) (ord i hi i hj)
    have cap : xs.length ≤ 2 * 2 ^ depth := by simpa only [pow_succ, mul_comm] using size
    have sizeL := length_le_of_mem_children cap (show left xs ∈ children xs by simp [children])
    have sizeR := length_le_of_mem_children cap (show right xs ∈ children xs by simp [children])
    let l := build depth (left xs) hs.1 sizeL
    let r := build depth (right xs) hs.2.1 sizeR
    have hu : xs.toFinset = (left xs).toFinset ∪ (right xs).toFinset := by
      rw [← List.toFinset_append, append_halves]
    rw [hu]
    exact ⟨merge l.val r.val dis, computes_merge _ _ dis ord l.property r.property⟩

/-- The realized full-box equivalence, at a depth fixed by the number of axes. -/
noncomputable def paddedPermutation (a : Fin d → ℕ) (E : Fin d → Type) [∀ i, NeZero (a i)] :
    Equiv.Perm (Address a E) :=
  (build (a := a) (E := E) (Nat.clog 2 d) (List.finRange d) (List.sortedLT_finRange d).pairwise
    (by simpa using Nat.le_pow_clog (by decide : 1 < 2) d)).val.perm

end CRT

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

variable {H L i : ℕ}

theorem walk_first (t : Turn) (p : Plate H L i) : (walk t p).1 = p.1 := by
  cases h : t.wing <;> simp [walk,h]

theorem cruise_first (o : List Turn) (p : Plate H L i) : (cruise o p).1 = p.1 := by
  induction o generalizing p with
  | nil => rfl
  | cons t o ih => exact (ih _).trans (walk_first _ _)

theorem ideal_first (p : Plate H L i) : (ideal p).1 = p.1 := rfl

attribute [local irreducible] Packed.order

theorem repair_first (p : Plate H L i) : (repair p).1 = p.1 := by
  have e := cruise_first Packed.order ((cruise Packed.order).symm p)
  rw [Equiv.apply_symm_apply] at e
  rw [repair, Equiv.trans_apply, ideal_first]
  exact e.symm

noncomputable def rowRepair (c : Queue H L i) := onRow repair repair_first c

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

/-- Toggle the one addressed bit per segment using Boolean XOR. -/
noncomputable def maskTarget {H L i : ℕ} (b : Fin i → Bool) (y : Queue H L i) : Queue H L i :=
  (y.1, fun j => ((y.2.1 j).1, (y.2.1 j).2.1,
    maskDigit (Bool.xor (title (y.2.1 j).2.2) (b j))), y.2.2)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledWordSlots
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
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

lemma segmentsLE_succ {H i : ℕ} (s : Fin (i+1) → Seg 0 H) :
    segmentsLE s = segmentsLE (fun j => s j.succ) ++ littleSeg (s 0) := by
  simp only [segmentsLE, List.ofFn_succ, List.flatten_cons, List.reverse_append]
  rw [furrow_word, Packed.guard, tile_most]
  change _ ++ ((([] : Raw 2) ++ most (s 0).2.1) ++ [(s 0).2.2]).reverse = _
  simp [littleSeg]

lemma segmentsLE_length {H i : ℕ} (s : Fin i → Seg 0 H) :
    (segmentsLE s).length = i*(H+1) := by
  induction i with
  | zero => simp [segmentsLE]
  | succ i ih =>
    rw [segmentsLE_succ, List.length_append, ih]
    simp [littleSeg, Nat.succ_mul]

lemma segmentsLE_slot {H i : ℕ} (s : Fin i → Seg 0 H) (k : Fin i) (d : Fin (H+1)) :
    (segmentsLE s)[k.val * (H+1) + d.val]? = (littleSeg (s k.rev))[d.val]? := by
  induction i with
  | zero => exact Fin.elim0 k
  | succ i ih =>
    induction k using Fin.lastCases with
    | last =>
      rw [segmentsLE_succ, List.getElem?_append_right (by rw [segmentsLE_length]; simp),
        segmentsLE_length]
      simp
    | cast j =>
      have h : j.val * (H+1) + d.val < i * (H+1) := calc
        _ < j.val * (H+1) + (H+1) := Nat.add_lt_add_left d.isLt _
        _ = (j.val+1)*(H+1) := (Nat.succ_mul ..).symm
        _ ≤ i*(H+1) := Nat.mul_le_mul_right _ j.isLt
      rw [segmentsLE_succ, List.getElem?_append_left (by rw [segmentsLE_length]; exact h),
        Fin.rev_castSucc]
      exact ih _ j

lemma badge_partsLE {H i : ℕ} (v : Queue H 0 i) :
    badge v = segmentsLE v.2.1 ++ (most ((flag H).cast v.1)).reverse := by
  rw [badge, least, labels, Packed.rows]
  change (_ ++ _ ++ ([] : Raw 2)).reverse = _
  simp only [List.append_nil, List.reverse_append]
  rfl

lemma badge_segment {H i : ℕ} (v : Queue H 0 i) (k : Fin i) (d : Fin (H+1)) :
    (badge v)[k.val*(H+1) + d.val]? = (littleSeg (v.2.1 k.rev))[d.val]? := by
  rw [badge_partsLE, List.getElem?_append_left ?_, segmentsLE_slot]
  rw [segmentsLE_length]
  calc
    _ < k.val*(H+1) + (H+1) := Nat.add_lt_add_left d.isLt _
    _ = (k.val+1)*(H+1) := (Nat.succ_mul ..).symm
    _ ≤ i*(H+1) := Nat.mul_le_mul_right _ k.isLt

/-- The complete little-endian lookup, including the unaffected high chunk
and out-of-range addresses. A stride `G > 0` is obtained with `H = G-1`. -/
theorem badge_maskTarget_slot {H i : ℕ} (b : Fin i → Bool) (y : Queue H 0 i) (n : ℕ) :
    (badge (maskTarget b y))[n]? =
      if h : n / (H+1) < i ∧ n % (H+1) = 0 then
        (badge y)[n]?.map (fun a => maskDigit (Bool.xor (title a) (b (⟨n/(H+1),h.1⟩ : Fin i).rev)))
      else (badge y)[n]? := by
  by_cases hj : n / (H+1) < i
  · let j : Fin i := ⟨n/(H+1),hj⟩
    let d : Fin (H+1) := ⟨n%(H+1),Nat.mod_lt _ (by omega)⟩
    have hn : n = j.val*(H+1)+d.val := by
      dsimp [j,d]
      exact (Nat.div_add_mod' n (H+1)).symm
    have atSlot (v : Queue H 0 i) : (badge v)[n]? = (littleSeg (v.2.1 j.rev))[d.val]? := by
      conv_lhs => rw [hn]
      exact badge_segment v j d
    rw [atSlot, atSlot]
    by_cases hd : n%(H+1) = 0
    · rw [dite_eq_left ⟨hj,hd⟩]
      simp [littleSeg, d, hd, maskTarget, j]
    · rw [dite_eq_right (fun h => hd h.2)]
      cases e : d.val with
      | zero => exact (hd e).elim
      | succ d => rfl
  · rw [dite_eq_right (fun h => hj h.1)]
    have hn : i*(H+1) ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp (Nat.le_of_not_gt hj)
    have tail (v : Queue H 0 i) : (badge v)[n]? =
        (most ((flag H).cast v.1)).reverse[n-i*(H+1)]? := by
      rw [badge_partsLE, List.getElem?_append_right (by rwa [segmentsLE_length]), segmentsLE_length]
    exact (tail (maskTarget b y)).trans (tail y).symm

/-- The Boolean mask acting on the first physical binary block. -/
noncomputable def maskBlock {H i : ℕ} (b : Fin i → Bool)
    (y : Block 2 (cap i H 0)) : Block 2 (cap i H 0) :=
  (package H 0 i).cast (maskTarget b ((package H 0 i).cast.symm y))

/-- Lookup on an actual flat P192 block. The segment of the virtual control
word is selected by reversing the physical group number. -/
theorem least_maskBlock {H i : ℕ} (b : Fin i → Bool) (v : Block 2 (cap i H 0)) (n : ℕ) :
    (least (maskBlock b v))[n]? =
      if h : n / (H+1) < i ∧ n % (H+1) = 0 then
        (least v)[n]?.map (fun a => maskDigit (Bool.xor (title a) (b (⟨n/(H+1),h.1⟩ : Fin i).rev)))
      else (least v)[n]? := by
  simpa only [maskBlock, badge, Equiv.apply_symm_apply] using
    badge_maskTarget_slot b ((package H 0 i).cast.symm v) n


end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlat
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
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

/-- Concatenate five binary fields in MSB order, in the physical stock order. -/
noncomputable def flatSpan (p h g s : ℕ) : Adopt (stock 2 (field 2 p) (field 2 g) (field 2 s) h)
    (line 2 (p+h+g+h+s)) :=
  let a := tile 2 h s
  let b := ((Adopt.same _).split a).thenDo (tile 2 g (h+s))
  let c := ((Adopt.same _).split b).thenDo (tile 2 h (g+(h+s)))
  (((Adopt.same _).split c).thenDo (tile 2 p (h+(g+(h+s))))).thenDo
    (castN 2 _ _ (by omega))

theorem flatSpan_most {p h g s : ℕ} (a : SpanKey (field 2 p) (field 2 g) (field 2 s) (Block 2 h)) :
    most ((flatSpan p h g s).cast a) =
      most a.1 ++ most a.2.1 ++ most a.2.2.1 ++ most a.2.2.2.1 ++ most a.2.2.2.2 := by
  change most ((castN 2 _ _ _).cast ((tile 2 _ _).cast (a.1,(tile 2 _ _).cast
    (a.2.1,(tile 2 _ _).cast (a.2.2.1,(tile 2 h s).cast a.2.2.2)))) ) = _
  rw [castN_most, tile_most, tile_most, tile_most, show a.2.2.2 = (a.2.2.2.1, a.2.2.2.2) from rfl,
    tile_most]
  simp only [List.append_assoc]

theorem flatSpan_least {p h g s : ℕ} (a : SpanKey (field 2 p) (field 2 g) (field 2 s) (Block 2 h)) :
    least ((flatSpan p h g s).cast a) =
      least a.2.2.2.2 ++ least a.2.2.2.1 ++ least a.2.2.1 ++ least a.2.1 ++ least a.1 := by
  simp only [least, flatSpan_most, List.reverse_append, List.append_assoc]

/-- Apply a masked XOR to the first active slice of one flat binary address. -/
noncomputable def flatMask {H i : ℕ} (p g s : ℕ) (b : Block 2 p → Fin i → Bool)
    (y : Block 2 (p+cap i H 0+g+cap i H 0+s)) : Block 2 (p+cap i H 0+g+cap i H 0+s) :=
  let view := flatSpan p (cap i H 0) g s
  let a := view.cast.symm y
  view.cast (a.1,maskBlock (b a.1) a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2)

theorem flatMask_parts {H i : ℕ} (p g s : ℕ) (b : Block 2 p → Fin i → Bool)
    (y : Block 2 (p+cap i H 0+g+cap i H 0+s)) :
    let a := (flatSpan p (cap i H 0) g s).cast.symm y
    least (flatMask p g s b y) = least a.2.2.2.2 ++ least a.2.2.2.1 ++ least a.2.2.1 ++
      least (maskBlock (b a.1) a.2.1) ++ least a.1 := flatSpan_least _

/-- Coordinates below and above the target slice are copied. Inside the slice the
guarded XOR acts at local offsets `j*(H+1)` using segment `j.rev`. -/
theorem flatMask_slot {H i : ℕ} (p g s : ℕ) (b : Block 2 p → Fin i → Bool)
    (y : Block 2 (p+cap i H 0+g+cap i H 0+s)) (n : ℕ) :
    let a := (flatSpan p (cap i H 0) g s).cast.symm y
    let start := s + cap i H 0 + g
    let localBit := n-start
    (least (flatMask p g s b y))[n]? =
      if h : start ≤ n ∧ localBit / (H+1) < i ∧ localBit % (H+1) = 0 then
        (least y)[n]?.map (fun d => maskDigit (Bool.xor (title d)
           (b a.1 (⟨localBit/(H+1),h.2.1⟩ : Fin i).rev)))
      else (least y)[n]? := by
  let v := flatSpan p (cap i H 0) g s
  let a := v.cast.symm y
  let low := least a.2.2.2.2 ++ least a.2.2.2.1 ++ least a.2.2.1
  let u := a.2.1
  have lowLen : low.length = s + cap i H 0 + g := by simp [low, Nat.add_assoc]
  have inp : least y = low ++ (least u ++ least a.1) := by
    have e := flatSpan_least a
    change least (v.cast (v.cast.symm y)) = _ at e
    rw [Equiv.apply_symm_apply] at e
    simpa only [low, u, List.append_assoc] using e
  have out : least (flatMask p g s b y) = low ++ (least (maskBlock (b a.1) u) ++ least a.1) := by
    simpa only [low, u, List.append_assoc] using flatMask_parts p g s b y
  dsimp only
  rw [inp,out]
  by_cases hlow : n < low.length
  · rw [dite_eq_right (fun h => (Nat.not_le_of_gt (lowLen ▸ hlow)) h.1)]
    simp only [List.getElem?_append_left hlow]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hlow), List.getElem?_append_right (Nat.le_of_not_gt hlow)]
    rw [lowLen]
    let m := n-(s+cap i H 0+g)
    have hstart : s+cap i H 0+g ≤ n := by omega
    by_cases hmid : m < cap i H 0
    · rw [List.getElem?_append_left (l₁:=least (maskBlock (b a.1) u)) (by simpa only [length'] using hmid),
        List.getElem?_append_left (l₁:=least u) (by simpa only [length'] using hmid), least_maskBlock]
      split_ifs <;> first | rfl | contradiction | tauto
    · have hq : ¬ m/(H+1) < i := by
        intro h
        have lt := (Nat.div_lt_iff_lt_mul (by omega : 0 < H+1)).mp h
        have bound : i*(H+1) ≤ cap i H 0 := by simp [cap,width,Nat.succ_mul]
        exact hmid (lt.trans_le bound)
      rw [dite_eq_right (fun h => hq h.2.1)]
      change (least (maskBlock (b a.1) u) ++ least a.1)[m]? = (least u ++ least a.1)[m]?
      rw [List.getElem?_append_right (by simpa only [length'] using Nat.le_of_not_gt hmid),
        List.getElem?_append_right (by simpa only [length'] using Nat.le_of_not_gt hmid)]
      simp only [length']

theorem flatPrefixPort_bit (p h g s : ℕ) (y : Block 2 (p+h+g+h+s)) (j : Fin p) :
    prefixBit ((flatSpan p h g s).cast.symm y).1 j = prefixBit y (flatPrefixPort p h g s j) := by
  let v := flatSpan p h g s
  let a := v.cast.symm y
  let low := least a.2.2.2.2 ++ least a.2.2.2.1 ++ least a.2.2.1 ++ least a.2.1
  have hl : low.length = s+h+g+h := by simp [low, Nat.add_assoc]
  have e := flatSpan_least a
  change least (v.cast (v.cast.symm y)) = low ++ least a.1 at e
  rw [Equiv.apply_symm_apply] at e
  have read : (least y)[(flatPrefixPort p h g s j).val]? = (least a.1)[j.val]? := by
    rw [e,List.getElem?_append_right (by dsimp [flatPrefixPort]; omega), hl]
    simp [flatPrefixPort]
  have hsrc : j.val < (least a.1).length := by simp
  have habs : (flatPrefixPort p h g s j).val < (least y).length := by
    simp
  rw [List.getElem?_eq_getElem habs, List.getElem?_eq_getElem hsrc] at read
  exact congrArg title (Option.some.inj read).symm

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledRowControls
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source controls in rows with a fixed high prefix

Each row header contains the global header and the little-endian bits of the
fixed prefix. Within a row, selectors read the complete original source word,
including both the active low prefix and the fixed high prefix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code
open IntegerMultiplication.Packed IntegerMultiplication.Strip IntegerMultiplication.Loom

noncomputable section

variable {X : Type} {r : Regime X}

noncomputable def fixedMark (A : X → ℕ) (x : X) (a : Block 2 (A x)) := send (List.ofFn (prefixBit a))

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableArithmetic
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem mem_candidates (x a u : Tally) : u ∈ candidates (x,a) ↔
    u.length < a.length ∧ x.length * u.length % a.length = 1 % a.length := by
  have lineup (v : Tally) : v ∈ Iter.lineup a ↔ v.length < a.length := by
    simp only [Iter.lineup, List.mem_ofFn]
    constructor
    · rintro ⟨j,rfl⟩
      simp
    · intro h
      exact ⟨⟨v.length,h⟩,recover_tally v⟩
  simp only [candidates, polyPush, ← List.flatMap_def, List.mem_flatMap]
  constructor
  · rintro ⟨v,hv,h⟩
    by_cases test : inverseTest ((x,a),v) = true
    · simp only [accept,test,Bool.cond_true,List.mem_singleton] at h
      subst v
      exact ⟨(lineup u).mp hv, by simpa [inverseTest] using test⟩
    · simp [accept, Bool.eq_false_iff.mpr test] at h
  · rintro ⟨hu,h⟩
    refine ⟨u,(lineup u).mpr hu,?_⟩
    have test : inverseTest ((x,a),u) = true := by simpa [inverseTest] using h
    simp [accept, test]

theorem inverse_spec (x a : Tally) (ha : 0 < a.length) (h : x.length.Coprime a.length) :
    (inverse (x,a)).length < a.length ∧
      x.length * (inverse (x,a)).length % a.length = 1 % a.length := by
  obtain ⟨u,hu,he⟩ := Nat.exists_mul_mod_eq_of_coprime 1 h ha.ne'
  have hm : tally u ∈ candidates (x,a) := (mem_candidates x a _).mpr (by simpa using And.intro hu he)
  cases hl : candidates (x,a) with
  | nil => simp [hl] at hm
  | cons v vs =>
    have hv : v ∈ candidates (x,a) := by simp [hl]
    simpa [inverse,hl] using (mem_candidates x a v).mp hv

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableInputRows
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

/-- On well-formed packets, all three fields of every emitted row are obtained
from the same axis index. -/
theorem rawRows_eq (controls targets : List (Tally × Tally)) (v : List Tally)
    (cs : List (List Tally)) (hv : v.length = controls.length)
    (hc : cs.length = controls.length + targets.length) :
    rawRows (controls, targets, v, cs) =
      ((((controls ++ targets).map Prod.snd).zip
        (v ++ List.replicate targets.length ([] : Tally))).zip cs).map
          (fun s => (s.1.1, s.1.2, s.2)) := by
  simp only [rawRows, starts, lock]
  rw [zipFair_eq_zip [] [] _ _ (by simp [hv])]
  rw [zipFair_eq_zip ([], []) [] _ _ (by simp [hv, hc])]
  simp

theorem rawRows_length (controls targets : List (Tally × Tally)) (v : List Tally)
    (cs : List (List Tally)) (hv : v.length = controls.length)
    (hc : cs.length = controls.length + targets.length) :
    (rawRows (controls, targets, v, cs)).length = controls.length + targets.length := by
  rw [rawRows_eq _ _ _ _ hv hc]
  simp [hv, hc]

theorem rawRows_get_control (controls targets : List (Tally × Tally)) (v : List Tally)
    (cs : List (List Tally)) (hv : v.length = controls.length)
    (hc : cs.length = controls.length + targets.length) (i : Fin controls.length) :
    (rawRows (controls, targets, v, cs))[i.val]'(by
      rw [rawRows_length _ _ _ _ hv hc]; omega) =
      (controls[i.val].2, v[i.val]'(by omega), cs[i.val]'(by omega)) := by
  simp only [rawRows_eq _ _ _ _ hv hc, List.getElem_map, List.getElem_zip]
  rw [List.getElem_append_left i.isLt, List.getElem_append_left (by omega : i.val < v.length)]

theorem rawRows_get_target (controls targets : List (Tally × Tally)) (v : List Tally)
    (cs : List (List Tally)) (hv : v.length = controls.length)
    (hc : cs.length = controls.length + targets.length) (i : Fin targets.length) :
    (rawRows (controls, targets, v, cs))[controls.length + i.val]'(by
      rw [rawRows_length _ _ _ _ hv hc]; omega) =
      (targets[i.val].2, [], cs[controls.length + i.val]'(by omega)) := by
  simp only [rawRows_eq _ _ _ _ hv hc, List.getElem_map, List.getElem_zip]
  rw [List.getElem_append_right (by omega : controls.length ≤ controls.length + i.val),
    List.getElem_append_right (by omega : v.length ≤ controls.length + i.val)]
  simp

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableInput
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

noncomputable def fieldStep (p : ParseState × ControlAxis) : ParseState :=
  let parts := cutLists (p.2.1, p.1.1)
  let v := fieldDecode (p.2.2, parts.1)
  (parts.2, (p.1.2.1 && decide (parts.1.length = p.2.1.length)) &&
    Iter.small (v, p.2.2), v :: p.1.2.2)

/-- Descriptors in stream order. The second output stores coordinates in that order. -/
noncomputable def parseControl (i : List ControlAxis × List Bool) : Bool × List Tally :=
  let s := i.1.foldl (fun s a => fieldStep (s, a)) (i.2, true, [])
  (s.2.1 && decide (s.1.length = 0), s.2.2.reverse)

theorem fieldsFold_correct
    (fs : List (ControlAxis × List Bool)) (width : ∀ x ∈ fs, x.2.length = x.1.1.length)
    (suffix : List Bool) (ok : Bool) (out : List Tally) :
    (fs.map Prod.fst).foldl (fun s a => fieldStep (s, a))
        ((fs.map Prod.snd).flatten ++ suffix, ok, out) =
      (suffix, ok && fs.all (fun x => decide (bitValue x.2 < x.1.2.length)),
        (fs.map (fun x => fieldDecode (x.1.2, x.2))).reverse ++ out) := by
  induction fs generalizing ok out with
  | nil => simp
  | cons x fs ih =>
    have hx := width x (by simp)
    have ht := ih (fun z hz => width z (by simp [hz]))
    have e : Iter.small (fieldDecode (x.1.2, x.2), x.1.2) = decide (bitValue x.2 < x.1.2.length) := by
      simp [Iter.small, min_lt_iff]
    have hstep : fieldStep ((x.2 ++ ((fs.map Prod.snd).flatten ++ suffix), ok, out), x.1) =
        ((fs.map Prod.snd).flatten ++ suffix, ok && decide (bitValue x.2 < x.1.2.length),
          fieldDecode (x.1.2, x.2) :: out) := by
      simp [fieldStep, cutLists, ← hx, e]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.foldl_cons, hstep, ht,
      List.all_cons, Bool.and_assoc, List.reverse_cons, List.singleton_append]

/-- On an actual concatenation of whole fields the flag tests every modulus.
The parser returns the exact coordinate whenever that field is valid. -/
theorem parseControl_correct (fs : List (ControlAxis × List Bool))
    (width : ∀ x ∈ fs, x.2.length = x.1.1.length) :
    parseControl (fs.map Prod.fst, (fs.map Prod.snd).flatten) =
      (fs.all (fun x => decide (bitValue x.2 < x.1.2.length)),
        fs.map (fun x => fieldDecode (x.1.2, x.2))) := by
  simpa [parseControl] using congrArg
    (fun s : ParseState => (s.2.1 && decide (s.1.length = 0), s.2.2.reverse))
    (fieldsFold_correct fs width [] true [])

/-- Ascending axis order for the triangular solve. Axis 1 varies fastest in
the address, so its field is at the low end of the MSF stream. -/
noncomputable def ascendingControl (i : List ControlAxis × List Bool) : Bool × List Tally :=
  let z := parseControl (i.1.reverse, i.2)
  (z.1, z.2.reverse)

theorem ascendingControl_correct (fs : List (ControlAxis × List Bool))
    (width : ∀ x ∈ fs, x.2.length = x.1.1.length) :
    ascendingControl (fs.map Prod.fst, (fs.reverse.map Prod.snd).flatten) =
      (fs.all (fun x => decide (bitValue x.2 < x.1.2.length)),
        fs.map (fun x => fieldDecode (x.1.2, x.2))) := by
  have h := parseControl_correct fs.reverse (fun x hx => width x (by simpa using hx))
  unfold ascendingControl
  rw [← List.map_reverse, h]
  simp

/-- Left and right descriptors in ascending axis order, one coefficient queue
per axis, and the raw MSF string for this node's complete control setting. -/
noncomputable abbrev ControlPacket :=
  List ControlAxis × List ControlAxis × List (List Tally) × List Bool

/-- Prepare the rows for triangular substitution. The flag is false for an
invalid control; the target-table generator then selects identity rotations. -/
noncomputable def prepareRows (i : ControlPacket) : Bool × List (Tally × Tally × List Tally) :=
  let parsed := ascendingControl (i.1, i.2.2.2)
  (parsed.1, rawRows (i.1, i.2.1, parsed.2, i.2.2.1))

/-- The exact rows and flag for a control setting encoded by whole fields.
This also identifies the clipped residuals produced on out-of-range settings. -/
theorem prepareRows_correct (fs : List (ControlAxis × List Bool)) (targets : List ControlAxis)
    (cs : List (List Tally)) (width : ∀ x ∈ fs, x.2.length = x.1.1.length) :
    prepareRows (fs.map Prod.fst, targets, cs, (fs.reverse.map Prod.snd).flatten) =
      (fs.all (fun x => decide (bitValue x.2 < x.1.2.length)),
        rawRows (fs.map Prod.fst, targets, fs.map (fun x => fieldDecode (x.1.2,x.2)), cs)) := by
  simp only [prepareRows, ascendingControl_correct fs width]

/-- On the occupied part of the control cube, every initial residual is the
exact decoded coordinate and all target residuals are zero. -/
theorem prepareRows_valid (fs : List (ControlAxis × List Bool)) (targets : List ControlAxis)
    (cs : List (List Tally)) (width : ∀ x ∈ fs, x.2.length = x.1.1.length)
    (valid : ∀ x ∈ fs, bitValue x.2 < x.1.2.length) :
    prepareRows (fs.map Prod.fst, targets, cs, (fs.reverse.map Prod.snd).flatten) =
      (true, rawRows (fs.map Prod.fst, targets, fs.map (fun x => tally (bitValue x.2)), cs)) := by
  rw [prepareRows_correct _ _ _ width]
  have h : fs.all (fun x => decide (bitValue x.2 < x.1.2.length)) = true := by
    simpa using valid
  rw [h]
  have hm : fs.map (fun x => fieldDecode (x.1.2,x.2)) = fs.map (fun x => tally (bitValue x.2)) := by
    apply List.map_congr_left
    intro x hx
    simp [fieldDecode, Nat.min_eq_right (valid x hx).le]
  rw [hm]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableBatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

noncomputable abbrev LevelInput := Bool × List LevelBlock × List Bool
noncomputable abbrev LocalControl := List ControlAxis × List ControlAxis × List Bool
noncomputable abbrev SliceState := List Bool × List LocalControl

theorem leftRuler_easy : Easy leftRuler := by
  unfold leftRuler
  fun_prop

noncomputable def sliceStep (p : SliceState × LevelBlock) : SliceState :=
  let seg := cutLists (leftRuler p.2, p.1.1)
  (seg.2, (p.2.1, p.2.2, seg.1) :: p.1.2)

/-- Supply the local control word to each node in increasing axis order. -/
noncomputable def splitNodes (p : List LevelBlock × List Bool) : List LocalControl :=
  (p.1.reverse.foldl (fun s b => sliceStep (s,b)) (p.2, [])).2

theorem sliceFold_correct (segs : List (LevelBlock × List Bool))
    (width : ∀ s ∈ segs, s.2.length = (leftRuler s.1).length)
    (tail : List Bool) (saved : List LocalControl) :
    (segs.map Prod.fst).foldl (fun s b => sliceStep (s,b)) ((segs.map Prod.snd).flatten ++ tail,saved) =
      (tail,(segs.map (fun s => (s.1.1, s.1.2, s.2))).reverse ++ saved) := by
  induction segs generalizing saved with
  | nil => simp
  | cons s segs ih =>
    have hw := width s (by simp)
    have ht := ih (fun z hz => width z (by simp [hz]))
    have hstep : sliceStep ((s.2 ++ ((segs.map Prod.snd).flatten ++ tail), saved), s.1) =
        ((segs.map Prod.snd).flatten ++ tail, (s.1.1,s.1.2,s.2)::saved) := by
      simp [sliceStep, cutLists, ← hw]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.foldl_cons,
      hstep, ht, List.reverse_cons, List.singleton_append]

theorem splitNodes_correct (segs : List (LevelBlock × List Bool))
    (width : ∀ s ∈ segs, s.2.length = (leftRuler s.1).length) :
    splitNodes (segs.map Prod.fst, (segs.reverse.map Prod.snd).flatten) =
      segs.map (fun s => (s.1.1,s.1.2,s.2)) := by
  have h := congrArg Prod.snd (sliceFold_correct segs.reverse
    (fun s hs => width s (by simpa using hs)) [] [])
  simpa [splitNodes] using h

/-- Run the same table constructor at every node with its own slice. -/
noncomputable def batchTables {Y : Type} (f : (Bool × LocalControl) → Y) (i : LevelInput) : List Y :=
  polyPush f (i.1,splitNodes i.2)

theorem batchTables_correct {Y : Type} (f : (Bool × LocalControl) → Y) (inverse : Bool)
    (segs : List (LevelBlock × List Bool))
    (width : ∀ s ∈ segs, s.2.length = (leftRuler s.1).length) :
    batchTables f (inverse,segs.map Prod.fst,(segs.reverse.map Prod.snd).flatten) =
      segs.map (fun s => f (inverse,s.1.1,s.1.2,s.2)) := by
  simp only [batchTables, polyPush, splitNodes_correct _ width, List.map_map, Function.comp_def]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableCoefficients
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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


/-- The bounded-window inverse decodes to the scaled coefficient used by the router. -/
theorem window_inverse_eq_weight_mul {d : ℕ} (a : Fin d → ℕ)
    (ha : Pairwise (fun i j => (a i).Coprime (a j))) {i j : Fin d} (hji : j ≤ i)
    {u : ℕ} (hu : u * (((List.ofFn a).take i.val).drop j.val).prod ≡ 1 [MOD a i]) :
    (u : ZMod (a i)) = weight a i * («prefix» a j : ZMod (a i)) := by
  have h := window_inverse_prefix _ (show j.val ≤ i.val from hji) hu
  rw [take_ofFn_prod_prefix a i, take_ofFn_prod_prefix a j] at h
  have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Nat.cast_mul] at hc
  rw [← hc, mul_left_comm, weight_mul_prefix a ha, mul_one]

end CRT

namespace CRTTable
open IntegerMultiplication.Code


theorem residue_correct
    (m : Tally) (l : List Tally) (hm : 0 < m.length) :
    (residue (m,l)).length ≡ (l.map List.length).prod [MOD m.length] := by
  have he (v z : Tally) :
      (accumulate ((m,v),z)).2.length ≡ v.length*z.length [MOD m.length] := by
    simp [accumulate,cutLists,mulMod_length,Nat.min_eq_right (Nat.mod_lt _ hm).le,Nat.ModEq]
  have aux (s : Tally) (q : List Tally) :
      (q.foldl (fun v z => accumulate (v,z)) (m,s)).2.length ≡
        s.length * (q.map List.length).prod [MOD m.length] := by
    induction q generalizing s with
    | nil => simp [Nat.ModEq]
    | cons y q ih =>
      change (q.foldl _ (m,(accumulate ((m,s),y)).2)).2.length ≡ _ [MOD _]
      exact (ih _).trans (by simpa [mul_assoc] using (he s y).mul_right (q.map List.length).prod)
  simpa [residue] using aux (tally 1) l

/-- Read the length of a coefficient in the encoded, ascending triangular array. -/
noncomputable def coefficientAt (axes : List Tally) (i j : ℕ) : ℕ :=
  (((coefficients axes)[i]?.getD [])[j]?.getD []).length

theorem coefficientAt_eq (axes : List Tally) {i j : ℕ}
    (hi : i < axes.length) (hj : j < i) :
    coefficientAt axes i j =
      (inverse (residue (axes[i], (axes.take i).drop j),axes[i])).length := by
  unfold coefficientAt
  rw [List.getElem?_eq_getElem (l := coefficients axes) (i := i) (by simpa using hi)]
  simp only [Option.getD_some,coefficients_row axes i hi]
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp [Iter.lineup]

/-- Each serialized coefficient is a bounded inverse of the intervening radices. -/
theorem coefficientAt_window
    (axes : List Tally) (hcop : (axes.map List.length).Pairwise Nat.Coprime)
    {i j : ℕ} (hi : i < axes.length) (hj : j < i) (hm : 0 < axes[i].length) :
    coefficientAt axes i j < axes[i].length ∧
    coefficientAt axes i j *
        (((axes.map List.length).take i).drop j).prod ≡ 1 [MOD axes[i].length] := by
  rw [coefficientAt_eq axes hi hj]
  let v := residue (axes[i],(axes.take i).drop j)
  have hv : v.length ≡ (((axes.map List.length).take i).drop j).prod [MOD axes[i].length] := by
    simpa only [List.map_drop, List.map_take] using residue_correct axes[i] ((axes.take i).drop j) hm
  have hcop' : ((((axes.map List.length).take i).drop j).prod).Coprime axes[i].length := by
    rw [List.getElem_map_rev List.length (h := hi)]
    exact (CRT.window_coprime (axes.map List.length) hcop (j := j) (by simpa using hi : i < (axes.map List.length).length))
  have ⟨hbound,hs⟩ := inverse_spec v axes[i] hm (show v.length.Coprime axes[i].length from hv.gcd_eq.trans hcop')
  refine ⟨hbound,?_⟩
  exact (hv.symm.mul_left _).trans (by simpa only [Nat.ModEq,Nat.mul_comm] using hs)

/-- On the serialized axes, the physical row entry has the exact scaled
residue value used by the abstract CRT permutation. -/
theorem coefficientAt_weight
    {d : ℕ} (a : Fin d → ℕ) (hcop : Pairwise (fun i j => (a i).Coprime (a j)))
    {i j : Fin d} (hji : j < i) (hm : 0 < a i) :
    (coefficientAt (List.ofFn (fun t => tally (a t))) i.val j.val : ZMod (a i)) =
      CRT.weight a i * (CRT.«prefix» a j : ZMod (a i)) := by
  let axes := List.ofFn (fun t => tally (a t))
  have ha : axes.map List.length = List.ofFn a := by simp [axes,Function.comp_def]
  have hi : i.val < axes.length := by simp [axes]
  have hm' : axes[i.val].length = a i := by simp [axes]
  have hc : (axes.map List.length).Pairwise Nat.Coprime := by
    rw [ha,List.pairwise_iff_getElem]
    intro s t hs ht hst
    change _ < (List.ofFn a).length at hs ht
    simp only [List.getElem_ofFn]
    apply hcop
    intro e
    exact hst.ne (congrArg Fin.val e)
  have hw := (coefficientAt_window axes hc hi hji (hm' ▸ hm)).2
  rw [ha,hm'] at hw
  exact CRT.window_inverse_eq_weight_mul a hcop hji.le hw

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

noncomputable def advanceRow (p : Tally × Row) : Row :=
  (p.2.1, residualStep (p.2.2.1, p.2.2.2.headD [], p.1, p.2.1), p.2.2.2.tail)

noncomputable def eliminate (rows : List Row) : List Row :=
  rows.tail.map (fun r => advanceRow ((rows.headD ([],[],[])).2.1, r))

noncomputable def residuals (p : Tally × List Row) : List Row := ride eliminate p

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableRotation
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem rotateEntry_length (s a j : Tally) :
    (rotateEntry ((s,a),j)).length =
      if j.length < a.length then (j.length+s.length)%a.length else j.length := by
  by_cases h : j.length < a.length <;> simp [rotateEntry, Iter.small, h]

theorem rotation_entry (s a L : Tally) (j : Fin L.length) :
    ((rotation (s,a,L))[j.val]'(by simp)).length =
      if j.val < a.length then (j.val+s.length)%a.length else j.val := by
  simp [rotation,polyPush,Iter.lineup,rotateEntry_length]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableNode
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical table generation for a controlled CRT tree join

One invocation consumes a direction bit, two lists of axis descriptors, and
the supplied control bits in MSF field order. It writes one full lookup table
per target axis. Both checking the control and solving its triangular system
are charged to the fixed polynomial-time stack program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication.Code

noncomputable def initialPacket (q : NodeQuery) : ControlPacket :=
  (q.2.1, q.2.2.1, coefficients ((q.2.1 ++ q.2.2.1).map Prod.snd), q.2.2.2)

/-- An invalid control emits identity tables. The elimination starts the right
rows at zero, giving the negative shift, which the forward join must negate. -/
noncomputable def chooseShift (s : (Bool × Bool) × Descriptor × Row) : Tally :=
  bif s.1.1 then
    bif s.1.2 then s.2.2.2.1 else inverseOffset (s.2.2.2.1,s.2.1.2)
  else []

noncomputable def emitAxis (s : (Bool × Bool) × Descriptor × Row) : List Tally :=
  rotation (chooseShift s, s.2.1.2, padded s.2.1)

noncomputable def targetRows (q : NodeQuery) : List Row :=
  residuals (ruler q.2.1, (prepareRows (initialPacket q)).2)

/-- A true direction bit selects the inverse permutation. Each list in the
result enumerates the images of all padded coordinates in increasing order. -/
noncomputable def nodeTables (q : NodeQuery) : List (List Tally) :=
  polyPush emitAxis (((prepareRows (initialPacket q)).1, q.1),
    zipFair ([],[]) ([],[],[]) (q.2.2.1, targetRows q))

theorem emitAxis_entry (s : (Bool × Bool) × Descriptor × Row)
    (j : Fin (padded s.2.1).length) :
    ((emitAxis s)[j.val]'(by simp [emitAxis])).length =
      if j.val < s.2.1.2.length then (j.val + (chooseShift s).length)%s.2.1.2.length
      else j.val := rotation_entry ..

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableLevel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Constructing the balanced CRT level on stacks

The program halves the number of axes in every interval using a unary ruler.
It stops subdividing once the number of nodes reaches the number of axes.
This keeps setup polynomial on every binary tape input even when the caller
supplies a depth past the last meaningful level.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication IntegerMultiplication.Code

noncomputable def halves (xs : List ControlAxis) : LevelBlock :=
  cutLists ((Carry.half (ruler xs)).1, xs)

theorem halves_easy : Easy halves :=
  easy_cut (((Easy.ruler Easy.identity).compose Carry.halfCost).fstCompose.pair Easy.identity)

theorem halves_eq (xs : List ControlAxis) :
    halves xs = (CRTTree.left xs,CRTTree.right xs) := by
  simp [halves, Carry.half_v, cutLists, CRTTree.left, CRTTree.right]

noncomputable def descend (nodes : List (List ControlAxis)) : List (List ControlAxis) :=
  nodes.flatMap CRTTree.children

theorem descend_easy : Easy descend := by
  have h := halves_easy.compose (show Easy (fun p : LevelBlock => [p.1,p.2]) by fun_prop)
  have he : (fun a : List ControlAxis => [(halves a).1,(halves a).2]) = CRTTree.children := by
    funext a
    rw [halves_eq]
    rfl
  rw [he] at h
  exact h.mapping.compose Easy.flatten

theorem descend_length (nodes : List (List ControlAxis)) :
    (descend nodes).length = 2 * nodes.length := by
  induction nodes with
  | nil => rfl
  | cons h t ih =>
    change (CRTTree.children h ++ descend t).length = _
    simp [CRTTree.children, ih, Nat.mul_add]

theorem descend_flatten (nodes : List (List ControlAxis)) :
    (descend nodes).flatten = nodes.flatten := by
  induction nodes with
  | nil => rfl
  | cons h t ih =>
    change (CRTTree.children h ++ descend t).flatten = _
    simp [CRTTree.children, ih, ← List.append_assoc]

theorem nestedSize (nodes : List (List ControlAxis)) :
    size nodes = size nodes.flatten + 2 * nodes.length := by
  induction nodes with
  | nil => rfl
  | cons x t ih =>
    simp only [size_cons, List.flatten_cons, List.length_cons, ih]
    have := size_append_right x t.flatten
    omega

noncomputable def splitUntil (p : Tally × List (List ControlAxis)) :=
  bif Iter.small (p.2,p.1) then descend p.2 else p.2

theorem splitUntil_poly : Poly splitUntil :=
  Poly.choose (Easy.exchange.compose Iter.small_easy).poly
    (Easy.snd.compose descend_easy).poly Easy.snd.poly

theorem splitUntil_size (cap : Tally) (nodes : List (List ControlAxis)) :
    size (splitUntil (cap,nodes)) ≤ 2 * size cap + size nodes := by
  by_cases h : nodes.length < cap.length
  · simp only [splitUntil, Iter.small, h, decide_true, Bool.cond_true, nestedSize,
      descend_flatten, descend_length, size_tally]
    omega
  · simp [splitUntil, Iter.small, h]

noncomputable def atDepth (p : Tally × List ControlAxis) :=
  ((fun nodes => splitUntil (ruler p.2,nodes))^[p.1.length]) [p.2]

theorem atDepth_poly : Poly atDepth := by
  have h := Poly.bounder splitUntil splitUntil_poly 2 splitUntil_size
  have he : Poly (fun p : Tally × List ControlAxis => (p.1,ruler p.2,[p.2])) :=
    (show Easy (fun p : Tally × List ControlAxis => (p.1,ruler p.2,[p.2])) by fun_prop).poly
  exact he.compose h

theorem level_node_count (xs : List ControlAxis) (t : ℕ) :
    (CRTTree.level t xs).length = 2^t := by
  induction t with
  | zero => simp [CRTTree.level]
  | succ t ih =>
    change (descend (CRTTree.level t xs)).length = _
    rw [descend_length, ih, pow_succ']

theorem atDepth_eq (xs : List ControlAxis) (n : ℕ) (hn : n ≤ Nat.clog 2 xs.length) :
    ((fun nodes => splitUntil (ruler xs,nodes))^[n]) [xs] = CRTTree.level n xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h := Nat.pow_lt_of_lt_clog (b := 2) (by omega : n < Nat.clog 2 xs.length)
    simp [splitUntil, Iter.small, level_node_count, h, descend, CRTTree.level]

/-- Left control and right target descriptors in the order used by the batch
table constructor. -/
noncomputable def levelBlocks (p : Tally × List ControlAxis) : List LevelBlock :=
  (atDepth p).map halves

theorem levelBlocks_poly : Poly levelBlocks :=
  atDepth_poly.compose (Poly.maps halves halves_easy.poly)

theorem levelBlocks_eq (xs : List ControlAxis) (n : ℕ) (hn : n ≤ Nat.clog 2 xs.length) :
    levelBlocks (tally n,xs) =
      (CRTTree.level n xs).map (fun node => (CRTTree.left node,CRTTree.right node)) := by
  simp only [levelBlocks, atDepth, tally_length, atDepth_eq xs n hn]
  exact congrArg (fun f => (CRTTree.level n xs).map f) (funext halves_eq)

/-- Tables for the entire depth. Every target table is a list of unary output
indices indexed by padded input coordinates. -/
noncomputable def levelTables (p : Bool × Tally × List ControlAxis × List Bool) : List (List (List Tally)) :=
  batchTables nodeTables (p.1,levelBlocks (p.2.1,p.2.2.1),p.2.2.2)

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableControlPacking
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing a complete CRT control setting at one depth

Axis lists run from the least to most significant axis. A control header
concatenates the selected axis fields in the opposite order, keeping the
bits of each individual MSF field in their original order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication.Code

variable {α : Type*}

noncomputable def segment (desc : α → ControlAxis) (bits : α → List Bool)
    (node : List α) : LevelBlock × List Bool :=
  (((CRTTree.left node).map desc,(CRTTree.right node).map desc),packFields bits (CRTTree.left node))

theorem packedSegments (bits : α → List Bool) (desc : α → ControlAxis) (nodes : List (List α)) :
    (((nodes.map (segment desc bits)).reverse).map Prod.snd).flatten =
      packFields bits (nodes.flatMap CRTTree.left) := by
  induction nodes with
  | nil => simp [packFields]
  | cons node nodes ih =>
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.flatten_append,
      ih, List.flatMap_cons]
    simp [segment, packFields]

/-- The compiled level solver called with the packed fields returns one table
bundle per balanced-tree node, with its actual local left-child bits. -/
theorem levelTables_packed (n : ℕ) (axes : List α) (hn : n ≤ Nat.clog 2 axes.length)
    (desc : α → ControlAxis) (bits : α → List Bool) (inv : Bool)
    (width : ∀ i ∈ axes, (bits i).length = (desc i).1.length) :
    levelTables (inv,tally n,axes.map desc,packedControl n axes bits) =
      (CRTTree.level n axes).map (fun z =>
        nodeTables (inv,(CRTTree.left z).map desc,(CRTTree.right z).map desc,
          packFields bits (CRTTree.left z))) := by
  let segs := (CRTTree.level n axes).map (segment desc bits)
  have shape : segs.map Prod.fst =
      (CRTTree.level n (axes.map desc)).map (fun z => (CRTTree.left z,CRTTree.right z)) := by
    simp [segs, segment, CRTTree.level_map, List.map_map, Function.comp_def, CRTTree.left, CRTTree.right]
  have sizes : ∀ s ∈ segs, s.2.length = (leftRuler s.1).length := by
    intro s hs
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
    simp only [segment, packFields_length, leftRuler_length, List.map_map, Function.comp_def]
    exact congrArg List.sum <| List.map_congr_left fun i h =>
      width i ((CRTTree.infix_of_mem_level hz).sublist.subset (List.mem_of_mem_take h))
  have packed : (segs.reverse.map Prod.snd).flatten = packedControl n axes bits :=
    packedSegments bits desc _
  rw [levelTables, levelBlocks_eq _ _ (by simpa using hn), ← shape, ← packed,
    batchTables_correct _ _ _ sizes]
  simp [segs, segment, List.map_map, Function.comp_def]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableInvalid
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Identity tables on invalid CRT controls and padded target cells -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication IntegerMultiplication.Code

theorem descriptors_zipFair {A B : Type} (a : A) (b : B) (xs : List A) (ys : List B) :
    (zipFair a b (xs,ys)).map Prod.fst = xs := by
  simp [zipFair, zipSafe, cutLists, List.map_fst_zip, Nat.add_comm xs.length ys.length]

theorem zeroRotation (a L : Tally) : rotation ([],a,L) = Iter.lineup L := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have h : j < L.length := by simpa using hj'
    have hv := rotation_entry [] a L ⟨j,h⟩
    suffices ht : ((rotation ([],a,L))[j]).length = j by
      rw [← recover_tally ((rotation ([],a,L))[j]), ht]
      simp [Iter.lineup]
    by_cases hj : j < a.length
    · simpa [hj, Nat.mod_eq_of_lt] using hv
    · simpa [hj] using hv

/-- The raw control word consists of whole fields in decreasing axis order.
If any field represents a padded value, both forward and inverse queries
emit the identity permutation on every target axis, including its padding. -/
theorem nodeTables_invalid (fs : List (ControlAxis × List Bool)) (targets : List ControlAxis)
    (direction : Bool) (width : ∀ x ∈ fs, x.2.length = x.1.1.length)
    (invalid : ∃ x ∈ fs, x.1.2.length ≤ bitValue x.2) :
    nodeTables (direction, fs.map Prod.fst, targets, (fs.reverse.map Prod.snd).flatten) =
      targets.map (fun d => Iter.lineup (padded d)) := by
  let q : NodeQuery := (direction, fs.map Prod.fst, targets, (fs.reverse.map Prod.snd).flatten)
  have flag : (prepareRows (initialPacket q)).1 = false := by
    unfold q initialPacket
    rw [prepareRows_correct _ _ _ width]
    simpa using invalid
  let rows := zipFair ([],[]) ([],[],[]) (targets,targetRows q)
  change (rows.map (fun s => emitAxis (((prepareRows (initialPacket q)).1,direction),s))) = _
  rw [flag]
  have h : (fun s : Descriptor × Row => emitAxis ((false,direction),s)) =
      (fun d : Descriptor => Iter.lineup (padded d)) ∘ Prod.fst := by
    funext s
    exact zeroRotation _ _
  rw [h, ← List.map_map, descriptors_zipFair]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableSemantics
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of CRT table elimination

The residual of a control row is its decoded digit plus contributions from the
still-pending columns. The first residual is the pivot. Eliminating the column
subtracts the same pivot times each row's own coefficient, modulo that row's
modulus. Target rows initialized at zero then contain the negative offsets.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication.Code

/-- The unit diagonal of the triangular system is implicit. The stored
coefficients give the contribution from digits preceding the row. -/
noncomputable def Encodes (prior : List Tally) : List Row → List Tally → Prop
  | [], [] => True
  | r :: rs, x :: xs =>
      r.2.1.length < r.1.length ∧ x.length < r.1.length ∧
      r.2.1.length ≡ x.length + rowDot prior r.2.2 [MOD r.1.length] ∧
      Encodes (prior ++ [x]) rs xs
  | _, _ => False

/-- Construct the triangular-system invariant from the individual row formulas,
using exactly the earlier digits in their original order. -/
theorem encodes_of_get (prior : List Tally) (rows : List Row) (digits : List Tally)
    (hlen : rows.length = digits.length)
    (h : ∀ (j : ℕ) (hr : j < rows.length) (hx : j < digits.length),
      let r := rows[j]
      let x := digits[j]
      r.2.1.length < r.1.length ∧ x.length < r.1.length ∧
      r.2.1.length ≡ x.length + rowDot (prior ++ digits.take j) r.2.2 [MOD r.1.length]) :
    Encodes prior rows digits := by
  induction rows generalizing prior digits with
  | nil =>
    cases digits with
    | nil => trivial
    | cons => simp at hlen
  | cons r rs ih =>
    cases digits with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨hv, hx, he⟩ := h 0 (by simp) (by simp)
      refine ⟨hv, hx, ?_, ih (prior ++ [x]) xs (by simpa using hlen) ?_⟩
      · simpa using he
      · intro j hj h'
        have hh := h j.succ (Nat.succ_lt_succ hj) (Nat.succ_lt_succ h')
        dsimp only at hh ⊢
        simpa only [List.getElem_cons_succ, List.take_succ_cons, List.append_assoc,
          List.cons_append, List.nil_append] using hh

theorem advance_cancel (u : Tally) (r : Row) (hm : 0 < r.1.length) :
    (advanceRow (u,r)).2.1.length + u.length * (r.2.2.headD []).length ≡
      r.2.1.length [MOD r.1.length] := by
  let a := r.1.length
  let v := r.2.1.length
  let t := u.length * (r.2.2.headD []).length
  change (residualStep (_,_,_,_)).length + t ≡ v [MOD a]
  simp only [residualStep, tally_length, Nat.mul_comm (r.2.2.headD []).length]
  change (v % a + a - t % a) % a + t ≡ v [MOD a]
  have hlt : t % a < a := Nat.mod_lt t hm
  calc
    _ ≡ (v % a + a - t % a) + t % a [MOD a] :=
      (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _).symm
    _ = v % a + a := Nat.sub_add_cancel (by omega)
    _ ≡ v [MOD a] := by simp [Nat.ModEq]

theorem consume_column (u : Tally) (prior : List Tally) {rs : List Row} {xs : List Tally}
    (h : Encodes (u :: prior) rs xs) :
    Encodes prior (rs.map (fun r => advanceRow (u,r))) xs := by
  induction rs generalizing prior xs with
  | nil => cases xs <;> exact h
  | cons r rs ih =>
    cases xs with
    | nil => exact False.elim h
    | cons x xs =>
      obtain ⟨hv, hx, he, htail⟩ := h
      have hm : 0 < r.1.length := by omega
      have hsub := (advance_cancel u r hm).trans he
      refine ⟨?_, hx, ?_, ih (prior ++ [x]) htail⟩
      · change (residualStep (_,_,_,_)).length < _
        simp only [residualStep, tally_length]
        exact Nat.mod_lt _ hm
      · apply Nat.ModEq.add_right_cancel' (u.length * (r.2.2.headD []).length)
        simpa only [rowDot, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, advanceRow] using hsub

/-- Subtract one entire recovered prefix from a target row, in column order. -/
noncomputable def reduceRow (xs : List Tally) (r : Row) : Row :=
  xs.foldl (fun s x => advanceRow (x,s)) r

/-- After all the controls have been consumed, only the updated target rows remain. -/
theorem residuals_encoded {controls targets : List Row} {xs : List Tally} (t : Tally)
    (ht : t.length = xs.length) (h : Encodes [] controls xs) :
    residuals (t, controls ++ targets) = targets.map (reduceRow xs) := by
  rw [residuals, ride_t, ht]
  clear ht t
  induction xs generalizing controls targets with
  | nil =>
    cases controls with
    | nil => simp [show reduceRow [] = id from rfl]
    | cons => exact False.elim h
  | cons x xs ih =>
    cases controls with
    | nil => exact False.elim h
    | cons r rs =>
      obtain ⟨hv, hx, he, htail⟩ := h
      have hp : r.2.1.length = x.length :=
        (show r.2.1.length ≡ x.length [MOD r.1.length] by simpa [rowDot] using he).eq_of_lt_of_lt hv hx
      have hx' : r.2.1 = x := (recover_tally r.2.1).symm.trans (hp ▸ recover_tally x)
      have hs := consume_column x [] htail
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [List.cons_append, eliminate, List.tail_cons, List.headD_cons, hx', List.map_append]
      rw [ih hs]
      simp only [List.map_map]
      rfl

@[simp] theorem reduceRow_modulus (xs : List Tally) (r : Row) : (reduceRow xs r).1 = r.1 := by
  induction xs generalizing r with
  | nil => rfl
  | cons u xs ih => exact ih (advanceRow (u,r))

theorem reduceRow_value_lt (xs : List Tally) (r : Row) (hv : r.2.1.length < r.1.length) :
    (reduceRow xs r).2.1.length < r.1.length := by
  induction xs generalizing r with
  | nil => exact hv
  | cons u xs ih =>
    apply ih (advanceRow (u,r))
    change (residualStep (_,_,_,_)).length < r.1.length
    simp only [residualStep, tally_length]
    exact Nat.mod_lt _ (by omega)

/-- Congruence for an arbitrary target row, including a nonzero initial value. -/
theorem reduceRow_cancel (xs : List Tally) (r : Row) (hm : 0 < r.1.length) :
    (reduceRow xs r).2.1.length + rowDot xs r.2.2 ≡ r.2.1.length [MOD r.1.length] := by
  induction xs generalizing r with
  | nil => exact (Nat.add_zero _).symm ▸ Nat.ModEq.refl _
  | cons u xs ih =>
    have h := (ih (advanceRow (u,r)) hm).add_right (u.length * (r.2.2.headD []).length)
    change (reduceRow xs (advanceRow (u,r))).2.1.length + rowDot (u :: xs) r.2.2 ≡ r.2.1.length [MOD r.1.length]
    rw [rowDot, Nat.add_comm (u.length * _), ← Nat.add_assoc]
    exact h.trans (advance_cancel u r hm)

/-- A target accumulator initialized at zero computes the additive inverse of
the rotation required by the CRT merge. -/
theorem reduceRow_negative (xs : List Tally) (a : Tally) (cs : List Tally) (ha : 0 < a.length) :
    (((reduceRow xs (a,[],cs)).2.1.length : ℕ) : ZMod a.length) =
      -((rowDot xs cs : ℕ) : ZMod a.length) := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (reduceRow_cancel xs (a,[],cs) ha)
  exact eq_neg_of_add_eq_zero_left (by simpa only [Nat.cast_add, List.length_nil, Nat.cast_zero] using h)

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableSubstitution
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # CRT offsets from the physically prepared rows

The program below is the row initializer followed by the triangular elimination
program. Its input consists of a descriptor for each axis, the observed residues
on the left child, and the coefficient table calculated from the axis moduli.
The correctness statement specifies each returned right-hand residue modulo
the target modulus.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication.Code
open scoped BigOperators

/-- Contribution of the first `k` digits to the scaled residue on local axis `i`. -/
noncomputable def contribution (xs : List Tally) (axes : List Tally) (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (xs[j]?.getD []).length * coefficientAt axes i j

theorem rowDot_get (xs cs : List Tally) :
    rowDot xs cs = ∑ j ∈ Finset.range xs.length,
      (xs[j]?.getD []).length * (cs[j]?.getD []).length := by
  induction xs generalizing cs with
  | nil => simp [rowDot]
  | cons x xs ih =>
    rw [rowDot, List.length_cons, Finset.sum_range_succ', ih]
    cases cs <;> simp [Nat.add_comm]

/-- The coefficient reader and physical coefficient queues agree even if
only a prefix of the queue is consumed at this level of the merge tree. -/
theorem rowDot_coefficients_take (xs axes : List Tally) (i k : ℕ)
    (hi : i < axes.length) (hk : k ≤ xs.length) :
    rowDot (xs.take k) ((coefficients axes)[i]'(by simpa using hi)) =
      contribution xs axes i k := by
  rw [rowDot_get, contribution, List.length_take, Nat.min_eq_left hk]
  apply Finset.sum_congr rfl
  intro j hj
  rw [List.getElem?_take_of_lt (Finset.mem_range.mp hj)]
  simp only [coefficientAt, List.getElem?_eq_getElem (show i < (coefficients axes).length by
    simpa using hi), Option.getD_some]

/-- Standard mixed-radix data for one local node, with the left child first. -/
noncomputable abbrev localAxes (l r : List (Tally × Tally)) := (l ++ r).map Prod.snd

noncomputable abbrev initializedRows (l r : List (Tally × Tally)) (v : List Tally) :=
  rawRows (l, r, v, coefficients (localAxes l r))

/-- Conditions on valid original digits `xs` and the left-child output `v`. -/
noncomputable def Observed (l r : List (Tally × Tally)) (v xs : List Tally) : Prop :=
  v.length = l.length ∧ xs.length = l.length ∧
    ∀ j : Fin l.length,
      let m := l[j.val].2.length
      (v[j.val]?.getD []).length < m ∧ (xs[j.val]?.getD []).length < m ∧
        (v[j.val]?.getD []).length ≡
          (xs[j.val]?.getD []).length + contribution xs (localAxes l r) j.val j.val [MOD m]

theorem encodes_initialized (l r : List (Tally × Tally)) (v xs : List Tally)
    (h : Observed l r v xs) :
    Encodes [] ((initializedRows l r v).take l.length) xs := by
  obtain ⟨hv,hx,hs⟩ := h
  have hc : (coefficients (localAxes l r)).length = l.length + r.length := by simp
  have hl := rawRows_length l r v _ hv hc
  have htake : ((initializedRows l r v).take l.length).length = l.length := by
    simp only [List.length_take, hl, Nat.min_eq_left (Nat.le_add_right ..)]
  apply encodes_of_get _ _ _ (htake.trans hx.symm)
  intro j hj hjx
  have hjl : j < l.length := by omega
  have hja : j < (localAxes l r).length := by simp; omega
  have hq := hs ⟨j,hjl⟩
  simp only [List.getElem?_eq_getElem (show j < v.length by omega),
    List.getElem?_eq_getElem hjx, Option.getD_some] at hq
  simp only [List.getElem_take, rawRows_get_control l r v _ hv hc ⟨j,hjl⟩, List.nil_append,
    rowDot_coefficients_take xs (localAxes l r) j j hja hjx.le]
  exact hq

/-- The actual right-child output after elimination at one complete control
setting. The unary offset is canonical in the target modulus and represents
the negative weighted sum of the recovered left digits. -/
theorem substitution_targets (l r : List (Tally × Tally)) (v xs : List Tally)
    (h : Observed l r v xs) (hm : ∀ i : Fin r.length, 0 < r[i.val].2.length) :
    let out := residuals (ruler l, initializedRows l r v)
    out.length = r.length ∧
      ∀ i : Fin r.length,
        let m := r[i.val].2
        let acc := out[i.val]?.getD ([], [], [])
        acc.1 = m ∧ acc.2.1.length < m.length ∧
          (acc.2.1.length : ZMod m.length) =
            -(contribution xs (localAxes l r) (l.length + i.val) l.length : ℕ) := by
  dsimp only
  have hv := h.1
  have hx := h.2.1
  let rows := initializedRows l r v
  have hc : (coefficients (localAxes l r)).length = l.length + r.length := by simp
  have hl : rows.length = l.length + r.length := rawRows_length _ _ _ _ hv hc
  have hout : residuals (ruler l, rows) = (rows.drop l.length).map (reduceRow xs) := by
    conv_lhs => rw [← List.take_append_drop l.length rows]
    exact residuals_encoded _ (by simpa using hx.symm) (encodes_initialized l r v xs h)
  change (residuals (ruler l, rows)).length = _ ∧ _
  rw [hout]
  refine ⟨by simp [hl], ?_⟩
  intro i
  let pos := l.length + i.val
  have hloc : pos < (localAxes l r).length := by simp [pos]
  have hri : i.val < (rows.drop l.length).length := by simp [hl]
  have hentry := rawRows_get_target l r v (coefficients (localAxes l r)) hv hc i
  change rows[pos]'(by unfold pos; omega) = _ at hentry
  have ho : ((rows.drop l.length).map (reduceRow xs))[i.val]?.getD ([], [], []) =
      reduceRow xs (r[i.val].2, [], (coefficients (localAxes l r))[pos]'(by simpa using hloc)) := by
    simp only [List.getElem?_eq_getElem (by simpa using hri :
      i.val < ((rows.drop l.length).map (reduceRow xs)).length),
      Option.getD_some, List.getElem_map, List.getElem_drop]
    exact congrArg (reduceRow xs) hentry
  rw [ho]
  refine ⟨reduceRow_modulus .., reduceRow_value_lt _ _ (hm i), ?_⟩
  rw [reduceRow_negative _ _ _ (hm i)]
  congr 2
  have he := rowDot_coefficients_take xs (localAxes l r) pos l.length hloc hx.ge
  simpa [show xs.take l.length = xs by simp [← hx]] using he

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableLookup
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Entries of the forward and inverse CRT node tables

These identities read the operational lookup tables produced by the stack
program on packed control bits. A valid target is translated in its residue
ring, with the sign selected by the direction bit. Every padding position
keeps its own index.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication IntegerMultiplication.Code

theorem cast_inverseOffset (s a : Tally) (ha : 0 < a.length) :
    ((inverseOffset (s,a)).length : ZMod a.length) = -(s.length : ZMod a.length) := by
  rw [inverseOffset_length, Nat.cast_sub (Nat.mod_lt _ ha).le,
    ZMod.natCast_self, zero_sub]
  exact congrArg Neg.neg ((ZMod.natCast_eq_natCast_iff ..).2 (Nat.mod_modEq ..))

theorem chooseShift_cast (inv : Bool) (d : Descriptor) (s : Row)
    (hm : 0 < d.2.length) (delta : ZMod d.2.length)
    (hs : (s.2.1.length : ZMod d.2.length) = -delta) :
    ((chooseShift ((true,inv),d,s)).length : ZMod d.2.length) =
      bif inv then -delta else delta := by
  cases inv with
  | false =>
    change ((inverseOffset (s.2.1,d.2)).length : ZMod d.2.length) = delta
    rw [cast_inverseOffset _ _ hm, hs, neg_neg]
  | true => exact hs

/-- The real tape query consists of two descriptor lists and the MSF fields
in decreasing axis order. Here `true` requests the inverse translation. -/
noncomputable abbrev fieldQuery (inv : Bool) (fs : List (ControlAxis × List Bool)) (r : List Descriptor) :
    NodeQuery := (inv, fs.map Prod.fst, r, (fs.reverse.map Prod.snd).flatten)

theorem nodeTables_valid (inv : Bool) (fs : List (ControlAxis × List Bool))
    (r : List Descriptor) (xs : List Tally)
    (width : ∀ f ∈ fs, f.2.length = f.1.1.length)
    (valid : ∀ f ∈ fs, bitValue f.2 < f.1.2.length)
    (h : Observed (fs.map Prod.fst) r (fs.map (fun f => tally (bitValue f.2))) xs)
    (hm : ∀ i : Fin r.length, 0 < r[i.val].2.length) :
    let tabs := nodeTables (fieldQuery inv fs r)
    tabs.length = r.length ∧ ∀ i : Fin r.length,
      let tab := tabs[i.val]?.getD []
      let m := r[i.val].2.length
      let delta := (contribution xs (localAxes (fs.map Prod.fst) r)
        (fs.length + i.val) fs.length : ZMod m)
      tab.length = (padded r[i.val]).length ∧
        ∀ j : Fin (padded r[i.val]).length, (tab[j.val]?.getD []).length =
          if j.val < m then ((j.val : ZMod m) + (bif inv then -delta else delta)).val
          else j.val := by
  let l := fs.map Prod.fst
  let v := fs.map (fun f => tally (bitValue f.2))
  let q := fieldQuery inv fs r
  let rs := residuals (ruler l, initializedRows l r v)
  have hp : prepareRows (initialPacket q) = (true, initializedRows l r v) :=
    prepareRows_valid fs r _ width valid
  have rows : targetRows q = rs := by unfold targetRows; rw [hp]
  obtain ⟨hlen,hr⟩ := substitution_targets l r v xs h hm
  change rs.length = r.length at hlen
  have htab : nodeTables q = (r.zip rs).map (fun p => emitAxis ((true,inv),p)) := by
    unfold nodeTables polyPush
    rw [rows, hp, zipFair_eq_zip _ _ _ _ hlen.symm]
  change (nodeTables q).length = _ ∧ _
  rw [htab]
  refine ⟨by simp [hlen], ?_⟩
  intro i
  have hi : i.val < rs.length := by simp [hlen]
  let d := r[i.val]
  let s := rs[i.val]
  let delta := (contribution xs (localAxes l r) (l.length + i.val) l.length : ZMod d.2.length)
  have hs : (s.2.1.length : ZMod d.2.length) = -delta := by
    have hentry := (hr i).2.2
    change (((rs[i.val]?.getD ([],[],[])).2.1.length : ℕ) : ZMod d.2.length) = _ at hentry
    simpa only [List.getElem?_eq_getElem hi, Option.getD_some] using hentry
  have hg : ((r.zip rs).map (fun p => emitAxis ((true,inv),p)))[i.val]?.getD [] =
      emitAxis ((true,inv),d,s) := by
    have ht : i.val < ((r.zip rs).map (fun p => emitAxis ((true,inv),p))).length := by simp [hlen]
    rw [List.getElem?_eq_getElem ht, Option.getD_some, List.getElem_map, List.getElem_zip]
  dsimp only
  rw [hg]
  refine ⟨rotation_length .., ?_⟩
  intro j
  let payload := ((true,inv),d,s)
  change ((emitAxis payload)[j.val]?.getD []).length = _
  have hj : j.val < (emitAxis payload).length := by
    change j.val < (rotation _).length
    rw [rotation_length]
    exact j.isLt
  rw [List.getElem?_eq_getElem hj, Option.getD_some, emitAxis_entry payload j]
  change (if j.val < d.2.length then
      (j.val + (chooseShift payload).length) % d.2.length else j.val) = _
  split_ifs with hjm
  · have eq := chooseShift_cast inv d s (hm i) delta hs
    rw [← ZMod.val_natCast, Nat.cast_add, eq]
    simp only [delta,l,List.length_map]
  · rfl

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableInterval
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # CRT coefficients within a consecutive block

A node of the balanced routing tree can generate its coefficients from its own
moduli. The modular fold for a column uses exactly the same interval of radices
as the fold for its global column, hence the two bounded inverses coincide.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication.Code

/-- Row and column positions are local on the left and absolute on the right. -/
theorem coefficientAt_interval (axes : List Tally)
    (hcop : (axes.map List.length).Pairwise Nat.Coprime)
    (k b : ℕ) {i j : ℕ} (hrow : i < b) (hi : k + i < axes.length)
    (hj : j < i) (hm : 0 < axes[k + i].length) :
    coefficientAt ((axes.drop k).take b) i j = coefficientAt axes (k + i) (k + j) := by
  let block := (axes.drop k).take b
  have hlocal : i < block.length := by
    simp only [block, List.length_take, List.length_drop]
    omega
  have hmod : block[i].length = axes[k + i].length := by
    simp [block]
  have hc : (block.map List.length).Pairwise Nat.Coprime := by
    simpa only [block, List.map_take, List.map_drop] using hcop.drop.take
  have h := coefficientAt_window block hc hlocal hj (hmod ▸ hm)
  have g := coefficientAt_window axes hcop hi (Nat.add_lt_add_left hj k) hm
  rw [hmod] at h
  have he : (((block.map List.length).take i).drop j) =
      (((axes.map List.length).take (k+i)).drop (k+j)) := by
    rw [show block.map List.length = ((axes.map List.length).drop k).take b by
      simp [block]]
    exact window_slice _ hrow.le
  rw [he] at h
  have hunit : ((((axes.map List.length).take (k+i)).drop (k+j)).prod).Coprime axes[k+i].length :=
    Nat.coprime_of_mul_modEq_one (coefficientAt axes (k+i) (k+j)) (by rw [Nat.mul_comm]; exact g.2)
  exact (Nat.ModEq.cancel_right_of_coprime hunit.symm (h.2.trans g.2.symm)).eq_of_lt_of_lt h.1 g.1

/-- For serialized axes sliced at a node of width `b`, the decoded coefficient
still uses the global place-value weight of the target axis. -/
theorem coefficientAt_interval_weight {d : ℕ} (a : Fin d → ℕ)
    (hcop : Pairwise (fun i j => (a i).Coprime (a j))) (k b : ℕ) {i j : ℕ}
    (hrow : i < b) (hi : k + i < d) (hj : j < i) (hm : 0 < a ⟨k + i, hi⟩) :
    (coefficientAt (((List.ofFn (fun t => tally (a t))).drop k).take b) i j :
        ZMod (a ⟨k + i, hi⟩)) =
      CRT.weight a ⟨k + i, hi⟩ * (CRT.«prefix» a ⟨k + j, by omega⟩ : ZMod (a ⟨k + i, hi⟩)) := by
  let axes := List.ofFn (fun t => tally (a t))
  have ha : axes.map List.length = List.ofFn a := by simp [axes, Function.comp_def]
  have hc : (axes.map List.length).Pairwise Nat.Coprime := by
    rw [ha, List.pairwise_iff_getElem]
    intro s t hs ht hst
    simp only [List.getElem_ofFn]
    apply hcop
    exact fun e => hst.ne (congrArg Fin.val e)
  have hlen : k + i < axes.length := by simpa [axes] using hi
  have hpos : 0 < axes[k + i].length := by simpa [axes] using hm
  rw [coefficientAt_interval axes hc k b hrow hlen hj hpos]
  exact coefficientAt_weight a hcop (i := ⟨k + i, hi⟩) (j := ⟨k + j, by omega⟩)
    (show k + j < k + i by omega) hm

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableWeights
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # CRT offsets read from a generated triangular table

The substitution loop consumes one row coefficient for each left-child
digit. Its row can also contain later coefficients for other axes in the
same node. The sum formed from precisely the consumed entries is the scaled
left-child rank defining the abstract rotation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication.Code

variable {d : ℕ} (a : Fin d → ℕ)

/-- A row with the scaled prefix coefficients evaluates to the scaled
partial mixed-radix rank. Only the entries indexed by the control list
affect the result, even if the row has a longer coefficient queue. -/
theorem rowDot_eq_weight (i : Fin d) (t : Fin d → ℕ)
    (js : List (Fin d)) (cs : List Tally) (hj : js.Nodup)
    (hc : ∀ (k : ℕ) (hk : k < js.length),
      (((cs[k]?.getD []).length : ℕ) : ZMod (a i)) =
        CRT.weight a i * (CRT.«prefix» a js[k] : ZMod (a i))) :
    (rowDot (js.map (fun j => tally (t j))) cs : ZMod (a i)) =
      CRT.weight a i * ((∑ j ∈ js.toFinset, CRT.«prefix» a j * t j : ℕ) : ZMod (a i)) := by
  induction js generalizing cs with
  | nil => simp [rowDot]
  | cons j js ih =>
    have hn : j ∉ js.toFinset := by simpa using (List.nodup_cons.mp hj).1
    have h₀ : (((cs.headD []).length : ℕ) : ZMod (a i)) =
        CRT.weight a i * (CRT.«prefix» a j : ZMod (a i)) := by
      have h := hc 0 (by simp)
      cases cs <;> exact h
    have ht := ih cs.tail (List.nodup_cons.mp hj).2 (fun k hk => by
      have h := hc (k + 1) (by simpa using hk)
      cases cs <;> exact h)
    simp only [List.map_cons, rowDot, tally_length, List.toFinset_cons, Finset.sum_insert hn,
      Nat.cast_add, Nat.cast_mul, h₀, ht, mul_add]
    ring

/-- A node builds its table from just the consecutive local moduli. The physical
queue of coefficients for target axis `base + i` starts with precisely the
global coefficients of the control prefix. -/
theorem rowDot_interval_weight (hcop : Pairwise (fun i j => (a i).Coprime (a j)))
    (base width i : ℕ) (hrow : i < width) (hi : base + i < d)
    (hm : 0 < a ⟨base + i, hi⟩) (js : List (Fin d)) (t : Fin d → ℕ)
    (hlen : js.length ≤ i) (hpos : ∀ (k : ℕ) (hk : k < js.length), js[k].val = base + k) :
    let block := ((List.ofFn (fun j => tally (a j))).drop base).take width
    (rowDot (js.map (fun j => tally (t j))) ((coefficients block)[i]?.getD []) :
      ZMod (a ⟨base + i, hi⟩)) = CRT.weight a ⟨base + i, hi⟩ *
        ((∑ j ∈ js.toFinset, CRT.«prefix» a j * t j : ℕ) : ZMod (a ⟨base + i, hi⟩)) := by
  dsimp only
  apply rowDot_eq_weight
  · apply List.nodup_iff_injective_getElem.mpr
    intro u v he
    apply Fin.ext
    have hv := congrArg Fin.val he
    change js[u.val].val = js[v.val].val at hv
    rw [hpos u u.isLt, hpos v v.isLt] at hv
    omega
  · intro k hk
    have hki : k < i := hk.trans_le hlen
    have he : js[k] = (⟨base + k, by omega⟩ : Fin d) := Fin.ext (hpos k hk)
    rw [he]
    exact coefficientAt_interval_weight a hcop base width hrow hi hki hm

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableObserved
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Triangular substitution on the observed left-child output

The local row number and the column number are relative to the beginning of
the node. Their moduli and rank weights come from the same positions in the
global axis list. This identifies the substitution equations with the
coordinates actually produced by the left child's CRT permutation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication.Code

variable {d : ℕ} (a : Fin d → ℕ)

/-- Every prefix contribution formed by the local coefficient generator is the
weighted rank of exactly that prefix of the control list. The row index may
belong to either child. -/
theorem contribution_eq_partialRank
    (hcop : Pairwise (fun i j => (a i).Coprime (a j))) (base : ℕ)
    (js rs : List (Fin d)) (hpos : ∀ (u : ℕ) (hu : u < (js ++ rs).length),
      (js ++ rs)[u].val = base + u)
    (t : ∀ j, ZMod (a j)) (i : Fin (js ++ rs).length) (k : ℕ)
    (hk : k ≤ js.length) (hki : k ≤ i.val) (hm : 0 < a (js ++ rs)[i.val]) :
    (contribution (js.map (fun j => tally (t j).val)) ((js ++ rs).map (fun j => tally (a j)))
      i.val k : ZMod (a (js ++ rs)[i.val])) = CRT.weight a (js ++ rs)[i.val] *
        ((CRT.partialRank a (js.take k).toFinset t : ℕ) : ZMod (a (js ++ rs)[i.val])) := by
  let node := js ++ rs
  let block := (js ++ rs).map (fun j => tally (a j))
  have hi : i.val < block.length := by simpa only [block, List.length_map] using i.isLt
  have hb : base + i.val < d := by rw [← hpos _ i.isLt]; exact (js ++ rs)[i.val].isLt
  have he : (js ++ rs)[i.val] = (⟨base + i.val, hb⟩ : Fin d) := Fin.ext (hpos _ _)
  have hp (u : ℕ) (hu : u < (js.take k).length) : (js.take k)[u].val = base + u := by
    have hull : u < js.length := by
      simp only [List.length_take] at hu
      omega
    rw [List.getElem_take]
    exact (congrArg Fin.val (List.getElem_append_left (bs := rs) hull)).symm.trans
      (hpos u (by simp; omega))
  have hdot := rowDot_interval_weight a hcop base node.length i.val i.isLt hb (he ▸ hm)
    (js.take k) (fun j => (t j).val) (by simp; omega) hp
  have hl : block = ((List.ofFn (fun j => tally (a j))).drop base).take node.length :=
    axisSlice a node base hpos
  dsimp only at hdot
  rw [← hl, List.getElem?_eq_getElem (by simpa using hi), Option.getD_some, List.map_take] at hdot
  rw [← rowDot_coefficients_take _ _ _ _ hi (by simpa using hk)]
  rw [he]
  exact hdot

/-- The control field decoder can supply the residues present at any address
`y` agreeing with the child output. Spectator and target axes need no
validity hypotheses. -/
theorem observed_of_computes [∀ j, NeZero (a j)] {E : Fin d → Type}
    (hcop : Pairwise (fun i j => (a i).Coprime (a j))) (base : ℕ)
    (js rs : List (Fin d)) (hpos : ∀ (u : ℕ) (hu : u < (js ++ rs).length),
      (js ++ rs)[u].val = base + u)
    (width : Fin d → Tally) (p : CRT.BlockPerm a E js.toFinset) (hp : CRT.Computes p)
    (x y : CRT.Address a E) (t : ∀ j, ZMod (a j))
    (hvalid : ∀ j ∈ js.toFinset, x j = Sum.inl (t j))
    (hview : CRT.Agrees js.toFinset y (p.perm x)) :
    Observed (js.map (fun j => (width j, tally (a j)))) (rs.map (fun j => (width j, tally (a j))))
      (js.map (fun j => tally ((y j).elim ZMod.val (fun _ => 0))))
      (js.map (fun j => tally (t j).val)) := by
  refine ⟨by simp, by simp, ?_⟩
  intro i
  have hi : i.val < js.length := by simpa using i.isLt
  let u := js[i.val]
  have hu : u ∈ js.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
  have hglobal : ∀ (k : ℕ) (hk : k < js.length), js[k].val = base + k := by
    intro k hk
    exact (congrArg Fin.val (List.getElem_append_left (bs := rs) hk)).symm.trans
      (hpos k (by simp; omega))
  have hy : y u = Sum.inl (t u + CRT.weight a u *
      (CRT.partialRank a (js.toFinset.filter (· < u)) t : ZMod (a u))) :=
    (hview u hu).trans (hp x t hvalid u hu)
  let s : Fin (js ++ rs).length := ⟨i.val, by simp; omega⟩
  have hv : 0 < a u := Nat.pos_of_ne_zero (NeZero.ne _)
  have hc := contribution_eq_partialRank a hcop base js rs hpos t s i.val hi.le le_rfl
    (by simpa only [s, List.getElem_append_left (bs := rs) hi] using hv)
  have hpre := axisPrefix js base hglobal (⟨i.val,hi⟩ : Fin js.length)
  simp only [s, hpre] at hc
  have hueq : (js ++ rs)[i.val] = u := List.getElem_append_left hi
  rw [hueq] at hc
  simp only [List.getElem_map, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some, tally_length, localAxes, ← List.map_append, List.map_map, Function.comp_def]
  change _ < a u ∧ _ < a u ∧ _ ≡ _ [MOD a u]
  rw [hy]
  simp only [Sum.elim_inl]
  refine ⟨ZMod.val_lt _, ZMod.val_lt _, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val]
  exact congrArg (t u + ·) hc.symm

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableTags
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Validity flags during padded CRT routing

Rotating the valid interval of an axis preserves the distinction between
residues and padding, for all settings of the other axes. This invariant
persists through inverse routing, so the test for a valid left child can
read the current control coordinate on each axis.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRT

variable {d : ℕ} {a : Fin d → ℕ} {E : Fin d → Type}

variable [∀ i, NeZero (a i)]

theorem PreservesTags.merge {l r : Finset (Fin d)} {p : BlockPerm a E l} {q : BlockPerm a E r}
    (hp : PreservesTags p) (hq : PreservesTags q) (hd : Disjoint l r) :
    PreservesTags (merge p q hd) :=
  fun x i => (preservesTags_shear hd (mergeOffset p) (mergeOffset_reads p) ((p.parallel q hd).perm x) i).trans
    (hp.parallel hq hd x i)

omit [∀ i, NeZero (a i)] in
theorem preservesTags_cast {l r : Finset (Fin d)} (h : l = r)
    (s : {p : BlockPerm a E r // Computes p}) (hs : PreservesTags s.val) :
    PreservesTags ((congrArg (fun t => {p : BlockPerm a E t // Computes p}) h).mpr s).val := by
  cases h
  exact hs

theorem build_preservesTags (depth : ℕ) (xs : List (Fin d)) (hs : xs.Pairwise (· < ·))
    (hc : xs.length ≤ 2^depth) : PreservesTags (build (a := a) (E := E) depth xs hs hc).val := by
  induction depth generalizing xs with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [build.eq_2]
    have h : xs.toFinset = (CRTTree.left xs).toFinset ∪ (CRTTree.right xs).toFinset := by
      rw [← List.toFinset_append, CRTTree.append_halves]
    apply preservesTags_cast h
    exact (ih _ _ _).merge (ih _ _ _) _

/-- A padded datum on any control axis forces the abstract join's offset to zero
at every target. The inverse join consequently subtracts zero as well. -/
theorem mergeOffset_zero_of_padding {l : Finset (Fin d)} {p : BlockPerm a E l}
    (hp : PreservesTags p) (x : Address a E) (h : ∃ j ∈ l, (x j).isLeft = false) (i : Fin d) :
    mergeOffset p x i = 0 := by
  obtain ⟨j, hj, hx⟩ := h
  apply ite_eq_right
  intro hall
  have hy := hall j hj
  rw [hp.inverse, hx] at hy
  contradiction

end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableMerge
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.ofFn_wordEquiv _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Identifying generated tables with a CRT merge

On an occupied control address the data passed to the table generator are
the MSF coordinate fields after the two child permutations. This theorem
identifies the entries of its actual output lists with the corresponding
rotation in the full padded CRT machine model.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication IntegerMultiplication.Code

variable {d : ℕ} (a : Fin d → ℕ) {E : Fin d → Type}

noncomputable def axisDescriptor (w : Fin d → ℕ) (j : Fin d) : Descriptor :=
  (tally (w j), tally (a j))

/-- Fixed-width, most-significant-first control field for a valid residue.
The value on the unused summand is irrelevant under the validity hypothesis. -/
noncomputable def field (w : Fin d → ℕ) (y : CRT.Address a E) (j : Fin d) :
    ControlAxis × List Bool :=
  (axisDescriptor a w j, (Bits.phrase (w j) (magnitude (y j))).reverse)

theorem field_value [∀ j, NeZero (a j)] (w : Fin d → ℕ)
    (hw : ∀ j, a j ≤ 2^w j) (y : CRT.Address a E) (j : Fin d) :
    bitValue (field a w y j).2 = magnitude (y j) := by
  simp only [field, endianness, List.reverse_reverse]
  exact Bits.value_phrase ((magnitude_lt (y j)).trans_le (hw j))

/-- The queried bit string concatenates the current left-child coordinate
fields in descending axis order. -/
noncomputable def mergeQuery (w : Fin d → ℕ) (js rs : List (Fin d)) (y : CRT.Address a E)
    (inverse : Bool) : NodeQuery :=
  (inverse, js.map (axisDescriptor a w), rs.map (axisDescriptor a w),
    ((js.map (field a w y)).reverse.map Prod.snd).flatten)

theorem contribution_mergeOffset [∀ j, NeZero (a j)]
    (hcop : Pairwise (fun i j => (a i).Coprime (a j))) (base : ℕ)
    (js rs : List (Fin d)) (hpos : ∀ (u : ℕ) (hu : u < (js ++ rs).length),
      (js ++ rs)[u].val = base + u)
    (p : CRT.BlockPerm a E js.toFinset) (q : CRT.BlockPerm a E rs.toFinset)
    (hd : Disjoint js.toFinset rs.toFinset) (x : CRT.Address a E)
    (t : ∀ j, ZMod (a j)) (hx : ∀ j ∈ js.toFinset, x j = Sum.inl (t j))
    (i : Fin rs.length) :
    (contribution (js.map (fun j => tally (t j).val)) ((js ++ rs).map (fun j => tally (a j)))
      (js.length+i.val) js.length : ZMod (a rs[i.val])) =
      CRT.mergeOffset p ((p.parallel q hd).perm x) rs[i.val] := by
  let u : Fin (js ++ rs).length := ⟨js.length+i.val, by simp⟩
  let c := contribution (js.map (fun j => tally (t j).val))
    ((js ++ rs).map (fun j => tally (a j))) (js.length+i.val) js.length
  let claim (v : Fin d) := (c : ZMod (a v)) = CRT.weight a v * (CRT.partialRank a js.toFinset t : ZMod (a v))
  have hc : claim ((js ++ rs)[u.val]) := by
    have h := contribution_eq_partialRank a hcop base js rs hpos t u js.length le_rfl
      (by dsimp [u]; omega) (Nat.pos_of_ne_zero (NeZero.ne _))
    simpa only [List.take_length] using h
  have index : (js ++ rs)[u.val] = rs[i.val] := by simp [u, List.getElem_append_right]
  rw [CRT.mergeOffset_eq p q hd x t hx]
  change claim rs[i.val]
  rwa [index] at hc

/-- The natural coordinate stored at each occupied table address is precisely
the abstract child-merge rotation (or its inverse). Every padding address is
fixed. Only the *left* original child is required to be occupied.

The width inequalities describe a half-full axis. The upper inequality
follows from `axis_half_full` in every valid box. -/
theorem nodeTables_merge [∀ j, NeZero (a j)] (w : Fin d → ℕ)
    (hwidth : ∀ j, a j ≤ 2^w j) (hdense : ∀ j, 2^w j ≤ 2*a j)
    (hcop : Pairwise (fun i j => (a i).Coprime (a j))) (base : ℕ)
    (js rs : List (Fin d)) (hpos : ∀ (u : ℕ) (hu : u < (js ++ rs).length),
      (js ++ rs)[u].val = base + u)
    (p : CRT.BlockPerm a E js.toFinset) (hp : CRT.Computes p)
    (q : CRT.BlockPerm a E rs.toFinset) (hd : Disjoint js.toFinset rs.toFinset)
    (x : CRT.Address a E) (t : ∀ j, ZMod (a j))
    (hx : ∀ j ∈ js.toFinset, x j = Sum.inl (t j)) (inv : Bool) :
    let y := (p.parallel q hd).perm x
    let tables := nodeTables (mergeQuery a w js rs y inv)
    tables.length = rs.length ∧ ∀ i : Fin rs.length,
      let g := rs[i.val]
      let tab := tables[i.val]?.getD []
      let offset := CRT.mergeOffset p y g
      tab.length = 2^(w g) ∧ ∀ j : Fin (2^(w g)),
        (tab[j.val]?.getD []).length =
          if j.val < a g then ((j.val : ZMod (a g)) + (bif inv then -offset else offset)).val
          else j.val := by
  let y := (p.parallel q hd).perm x
  let fs := js.map (field a w y)
  let targets := rs.map (axisDescriptor a w)
  let xs := js.map (fun j => tally (t j).val)
  have view : CRT.Agrees js.toFinset y (p.perm x) := by
    intro j hj
    exact q.outside _ _ (fun hr => Finset.disjoint_left.mp hd hj hr)
  have wfs : ∀ f ∈ fs, f.2.length = f.1.1.length := by
    intro f hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
    simp [field, axisDescriptor, Bits.phrase_length]
  have vfs : ∀ f ∈ fs, bitValue f.2 < f.1.2.length := by
    intro f hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
    rw [field_value a w hwidth]
    simpa only [field, axisDescriptor, tally_length] using magnitude_lt (y j)
  have fstfs : fs.map Prod.fst = js.map (axisDescriptor a w) := by
    simp [fs, field, List.map_map]
  have vmap : fs.map (fun f => tally (bitValue f.2)) =
      js.map (fun j => tally (magnitude (y j))) := by
    simp only [fs, List.map_map, Function.comp_def, field_value a w hwidth]
  have obs : Observed (fs.map Prod.fst) targets (fs.map (fun f => tally (bitValue f.2))) xs := by
    rw [fstfs, vmap]
    exact observed_of_computes a hcop base js rs hpos (fun j => tally (w j)) p hp x y t hx view
  have hm : ∀ i : Fin targets.length, 0 < targets[i.val].2.length := by
    intro i
    simp only [targets, List.getElem_map, axisDescriptor, tally_length]
    exact Nat.pos_of_ne_zero (NeZero.ne _)
  have packet : fieldQuery inv fs targets = mergeQuery a w js rs y inv := by
    simp only [fieldQuery, mergeQuery, fstfs, targets, fs]
  obtain ⟨count, entries⟩ := nodeTables_valid inv fs targets xs wfs vfs obs hm
  rw [packet] at count entries
  refine ⟨by simpa [targets] using count, ?_⟩
  intro i
  have e := entries (⟨i.val, by simp [targets]⟩ : Fin targets.length)
  have hpad : (padded (axisDescriptor a w rs[i.val])).length = 2^w rs[i.val] := by
    simp [padded, axisDescriptor, min_eq_left (hdense _)]
  have haxes : localAxes (fs.map Prod.fst) targets = (js ++ rs).map (fun j => tally (a j)) := by
    change ((fs.map Prod.fst ++ targets).map Prod.snd) = _
    rw [fstfs]
    simp [targets, List.map_append, List.map_map, Function.comp_def, axisDescriptor]
  have hlen : fs.length = js.length := by simp [fs]
  have ep : (padded (targets[i.val]'(by simp [targets]))).length = 2^w rs[i.val] := by
    rw [show (targets[i.val]'(by simp [targets])) = axisDescriptor a w rs[i.val] from List.getElem_map _]
    exact hpad
  refine ⟨e.1.trans ep, ?_⟩
  intro j
  have v := e.2 (⟨j.val, by rw [ep]; exact j.isLt⟩ : Fin (padded (targets[i.val]'(by simp [targets]))).length)
  have hδ := contribution_mergeOffset a hcop base js rs hpos p q hd x t hx i
  change (contribution xs _ _ _ : ZMod _) = CRT.mergeOffset p y _ at hδ
  let entry (m c : ℕ) := if j.val < m then
    ((j.val : ZMod m) + (bif inv then -(c : ZMod m) else c)).val else j.val
  change _ = entry (targets[i.val]'(by simp [targets])).2.length
    (contribution xs (localAxes (fs.map Prod.fst) targets) (fs.length + i.val) fs.length) at v
  have hm' : (targets[i.val]'(by simp [targets])).2.length = a rs[i.val] := by
    simp [targets, axisDescriptor]
  rw [hm', hlen, haxes] at v
  dsimp only [entry] at v
  rw [hδ] at v
  exact v

noncomputable def fullField (w : Fin d → ℕ) (pad : ∀ j, E j → Fin (2^w j - a j))
    (y : CRT.Address a E) (j : Fin d) : ControlAxis × List Bool :=
  (axisDescriptor a w j, (Bits.phrase (w j) (coordinate (pad j) (y j))).reverse)

/-- Query string with both occupied and padding coordinates represented by
their actual positions in the padded array. -/
noncomputable def paddedMergeQuery (w : Fin d → ℕ) (pad : ∀ j, E j → Fin (2^w j - a j))
    (js rs : List (Fin d)) (y : CRT.Address a E) (inverse : Bool) : NodeQuery :=
  fieldQuery inverse (js.map (fullField a w pad y)) (rs.map (axisDescriptor a w))

/-- The compiled tables agree with each arithmetic join at every address,
including invalid controls and padded target coordinates. The two tag
invariants are provided by `CRT.build_preservesTags` for the balanced tree. -/
theorem nodeTables_paddedMerge [∀ j, NeZero (a j)] (w : Fin d → ℕ)
    (pad : ∀ j, E j → Fin (2^w j - a j))
    (hwidth : ∀ j, a j ≤ 2^w j) (hdense : ∀ j, 2^w j ≤ 2*a j)
    (hcop : Pairwise (fun i j => (a i).Coprime (a j))) (base : ℕ)
    (js rs : List (Fin d)) (hpos : ∀ (u : ℕ) (hu : u < (js ++ rs).length),
      (js ++ rs)[u].val = base + u)
    (p : CRT.BlockPerm a E js.toFinset) (hp : CRT.Computes p) (tp : CRT.PreservesTags p)
    (q : CRT.BlockPerm a E rs.toFinset) (tq : CRT.PreservesTags q)
    (hd : Disjoint js.toFinset rs.toFinset) (y : CRT.Address a E) (inv : Bool) :
    let tables := nodeTables (paddedMergeQuery a w pad js rs y inv)
    tables.length = rs.length ∧ ∀ i : Fin rs.length,
      let g := rs[i.val]
      let tab := tables[i.val]?.getD []
      let offset := CRT.mergeOffset p y g
      tab.length = 2^(w g) ∧ ∀ j : Fin (2^(w g)),
        (tab[j.val]?.getD []).length =
          if j.val < a g then ((j.val : ZMod (a g)) + (bif inv then -offset else offset)).val
          else j.val := by
  classical
  by_cases valid : ∀ j ∈ js.toFinset, (y j).isLeft = true
  · let x := (p.parallel q hd).perm.symm y
    let t (j : Fin d) := (x j).elim id (fun _ => 0)
    have hx : ∀ j ∈ js.toFinset, x j = Sum.inl (t j) := by
      intro j hj
      have htag : (x j).isLeft = true := ((tp.parallel tq hd).inverse y j).trans (valid j hj)
      cases h : x j with
      | inl v => simp [t, h]
      | inr v => simp [h] at htag
    have fields : js.map (fullField a w pad y) = js.map (field a w y) := by
      apply List.map_congr_left
      intro j hj
      have htag := valid j (by simpa using hj)
      cases h : y j with
      | inl v => simp [fullField, field, coordinate, magnitude, h]
      | inr v => simp [h] at htag
    have packet : paddedMergeQuery a w pad js rs y inv = mergeQuery a w js rs y inv := by
      rw [paddedMergeQuery, fields]
      simp [fieldQuery, mergeQuery, field, List.map_map, Function.comp_def]
    rw [packet]
    have cert := nodeTables_merge a w hwidth hdense hcop base js rs hpos p hp q hd x t hx inv
    simpa only [x, Equiv.apply_symm_apply] using cert
  · have bad : ∃ j ∈ js.toFinset, (y j).isLeft = false := by
      push Not at valid
      obtain ⟨j,hj,hb⟩ := valid
      exact ⟨j,hj,Bool.eq_false_iff.mpr hb⟩
    let fs := js.map (fullField a w pad y)
    let targets := rs.map (axisDescriptor a w)
    have hwidths : ∀ f ∈ fs, f.2.length = f.1.1.length := by
      intro f hf
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
      simp [fullField, axisDescriptor, Bits.phrase_length]
    have invalid : ∃ f ∈ fs, f.1.2.length ≤ bitValue f.2 := by
      obtain ⟨j,hj,htag⟩ := bad
      refine ⟨_, List.mem_map_of_mem (f := fullField a w pad y) (by simpa using hj), ?_⟩
      simp only [fullField, axisDescriptor, tally_length, endianness, List.reverse_reverse,
        Bits.value_phrase (coordinate_lt (pad j) (hwidth j) (y j))]
      cases h : y j with
      | inl v => simp [h] at htag
      | inr v => exact Nat.le_add_right _ _
    have cert := nodeTables_invalid fs targets inv hwidths invalid
    change nodeTables (paddedMergeQuery a w pad js rs y inv) = _ at cert
    dsimp only
    rw [cert]
    refine ⟨by simp [targets], ?_⟩
    intro i
    let g := rs[i.val]
    have ht : (padded (axisDescriptor a w g)).length = 2^w g := by
      simp [padded, axisDescriptor, min_eq_left (hdense _)]
    have table : ((targets.map (fun d => Iter.lineup (padded d)))[i.val]?.getD []) =
        Iter.lineup (padded (axisDescriptor a w g)) := by
      simp [targets, g, i.isLt]
    rw [table]
    refine ⟨by simpa [Iter.lineup] using ht, ?_⟩
    intro j
    have hj : j.val < (padded (axisDescriptor a w g)).length := by rw [ht]; exact j.isLt
    have actual : (((Iter.lineup (padded (axisDescriptor a w g)))[j.val]?.getD [])).length =
        j.val := by simp [Iter.lineup, hj]
    rw [actual, CRT.mergeOffset_zero_of_padding tp y bad]
    by_cases hv : j.val < a g
    · simp [g, hv, ZMod.val_natCast, Nat.mod_eq_of_lt hv]
    · simp [g, hv]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableLevelEntry
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.ofFn_wordEquiv _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the correct shear value from a packed whole-level CRT table -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication IntegerMultiplication.Code

variable {d : ℕ} (a w : Fin d → ℕ) {E : Fin d → Type}
  (pad : ∀ g, E g → Fin (2^w g - a g))

noncomputable def descriptor (g : Fin d) : ControlAxis := (tally (w g), tally (a g))

/-- The complete control string read by the stack program for this level in
the actual padded array. It includes every left-axis field across the level. -/
noncomputable def levelQuery (n : ℕ) (y : CRT.Address a E) (inv : Bool) :=
  (inv,tally n,(List.finRange d).map (descriptor a w),
    packedControl n (List.finRange d) (addressField a w pad y))

theorem packedNodeQuery (y : CRT.Address a E) (inv : Bool) (l r : List (Fin d)) :
    (inv,l.map (descriptor a w),r.map (descriptor a w),packFields (addressField a w pad y) l)
      = paddedMergeQuery a w pad l r y inv := by
  unfold paddedMergeQuery fieldQuery packFields
  simp only [List.flatMap_def, List.map_reverse, List.map_map, Function.comp_def]
  rfl

theorem levelTables_lookup (n : ℕ) (hn : n ≤ Nat.clog 2 d)
    (j : Fin (CRTTree.level n (List.finRange d)).length) (y : CRT.Address a E)
    (inv : Bool) :
    let node := (CRTTree.level n (List.finRange d))[j.val]
    ((levelTables (levelQuery a w pad n y inv))[j.val]?.getD []) =
      nodeTables (paddedMergeQuery a w pad (CRTTree.left node) (CRTTree.right node) y inv) := by
  have bound : n ≤ Nat.clog 2 (List.finRange d).length := by simpa using hn
  have width (i : Fin d) (_ : i ∈ List.finRange d) :
      (addressField a w pad y i).length = (descriptor a w i).1.length := by
    simp [addressField, descriptor, Bits.phrase_length]
  have h := levelTables_packed n (List.finRange d) bound (descriptor a w)
    (addressField a w pad y) inv width
  unfold levelQuery
  rw [h]
  simpa only [List.getElem?_map, List.getElem?_eq_getElem j.isLt, Option.map_some,
    Option.getD_some] using congrArg nodeTables (packedNodeQuery a w pad y inv
      (CRTTree.left ((CRTTree.level n (List.finRange d))[j.val]))
      (CRTTree.right ((CRTTree.level n (List.finRange d))[j.val])))

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableBenesQuery
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # CRT queries for the block Beneš switch compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication.Code

/-- Node number and target number, followed by direction, depth and the
complete ordered box descriptors. A batch fixes this tag and varies only
the external control bits. -/
noncomputable abbrev TargetTag := (Tally × Tally) × Bool × Tally × List ControlAxis

noncomputable def targetDescriptor (t : TargetTag) : ControlAxis :=
  let nodes := levelBlocks t.2.2
  let node := Iter.pick ([],[]) (nodes,t.1.1)
  Iter.pick ([],[]) (node.2,t.1.2)

noncomputable def selectTarget (p : (Tally × Tally) × List (List (List Tally))) : List Tally :=
  Iter.pick [] (Iter.pick [] (p.2,p.1.1),p.1.2)

theorem selectTarget_eq (t : List (List (List Tally))) (j i : ℕ) :
    selectTarget ((tally j,tally i),t) = ((t[j]?.getD [])[i]?).getD [] := by
  simp [selectTarget,Iter.pick,List.headD_eq_head?_getD,List.head?_drop]

/-- Direct polynomial-time input to the block compiler. The two entries of
every output row are equally wide MSF words. -/
noncomputable def targetWordRows (p : TargetTag × List Bool) : Benes.RawTable :=
  wordRows ((targetDescriptor p.1).1,
    selectTarget (p.1.1,levelTables (p.1.2.1,p.1.2.2.1,p.1.2.2.2,p.2)))

variable {d : ℕ} (a w : Fin d → ℕ) {E : Fin d → Type}
  (pad : ∀ g, E g → Fin (2^w g-a g))

noncomputable def tagAt (n j i : ℕ) (inv : Bool) : TargetTag :=
  ((tally j,tally i),inv,tally n,(List.finRange d).map (descriptor a w))

theorem targetDescriptor_at (n : ℕ) (hn : n ≤ Nat.clog 2 d)
    (j : Fin (CRTTree.level n (List.finRange d)).length)
    (i : Fin (CRTTree.right ((CRTTree.level n (List.finRange d))[j.val])).length)
    (inv : Bool) :
    targetDescriptor (tagAt a w n j.val i.val inv) =
      descriptor a w ((CRTTree.right ((CRTTree.level n (List.finRange d))[j.val]))[i.val]) := by
  let nodes := CRTTree.level n (List.finRange d)
  let desc := descriptor a w
  let block (z : List (Fin d)) := ((CRTTree.left z).map desc,(CRTTree.right z).map desc)
  have blocks : levelBlocks (tally n,(List.finRange d).map desc) = nodes.map block := by
    rw [levelBlocks_eq _ n (by simpa using hn), CRTTree.level_map]
    simp [nodes,block, List.map_map, Function.comp_def, CRTTree.left, CRTTree.right]
  change Iter.pick ([],[]) ((Iter.pick ([],[])
    (levelBlocks (tally n,(List.finRange d).map desc),tally j.val)).2,tally i.val) = _
  rw [blocks, Iter.search (nodes.map block) ([],[]) j.val (by simp [nodes]), List.getElem_map]
  change Iter.pick ([],[]) ((CRTTree.right nodes[j.val]).map desc,tally i.val) = _
  rw [Iter.search _ _ _ (by simp only [List.length_map]; exact i.isLt), List.getElem_map]

theorem targetWordRows_at (n : ℕ) (hn : n ≤ Nat.clog 2 d)
    (j : Fin (CRTTree.level n (List.finRange d)).length)
    (i : Fin (CRTTree.right ((CRTTree.level n (List.finRange d))[j.val])).length)
    (y : CRT.Address a E) (inv : Bool) :
    let g := (CRTTree.right ((CRTTree.level n (List.finRange d))[j.val]))[i.val]
    let bits := packedControl n (List.finRange d) (addressField a w pad y)
    let all := levelTables (levelQuery a w pad n y inv)
    targetWordRows (tagAt a w n j.val i.val inv,bits) =
      wordRows (tally (w g),((all[j.val]?.getD [])[i.val]?).getD []) := by
  dsimp only
  rw [targetWordRows, targetDescriptor_at a w n hn j i inv]
  exact congrArg (fun t => wordRows (tally _, t)) (selectTarget_eq _ _ _)

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableStage
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.Stage.length_layers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One internal node of the balanced CRT permutation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

namespace Stage

variable {d : ℕ} (s : Stage d)

variable (a : Fin d → ℕ) (E : Fin d → Type) [∀ i, NeZero (a i)]

/-- The left child returned by the original balanced constructor. -/
noncomputable def left : CRT.BlockPerm a E (CRTTree.left s.node).toFinset :=
  (CRT.build s.remaining _ (List.pairwise_append.mp s.order_halves).1
    (s.childCapacity (by simp [CRTTree.children]))).val

/-- The right child returned by the original balanced constructor. -/
noncomputable def right : CRT.BlockPerm a E (CRTTree.right s.node).toFinset :=
  (CRT.build s.remaining _ (List.pairwise_append.mp s.order_halves).2.1
    (s.childCapacity (by simp [CRTTree.children]))).val

theorem left_computes : CRT.Computes (s.left a E) := (CRT.build _ _ _ _).property

theorem left_preservesTags : CRT.PreservesTags (s.left a E) := CRT.build_preservesTags _ _ _ _

end Stage
end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableWordPorts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Natural port permutations of a padded CRT axis -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

variable {d : ℕ} (a w : Fin d → ℕ) {E : Fin d → Type}
  (pad : ∀ g, E g → Fin (2^w g - a g)) [∀ j, NeZero (a j)]

/-- The complete content of a single target's table, as a permutation of
all fixed-width binary ports, for the gate indexed by the serial schedule. -/
theorem levelTables_portPerm (hwidth : ∀ j, a j ≤ 2^w j)
    (hdense : ∀ j, 2^w j ≤ 2*a j) (hcop : Pairwise (fun i j => (a i).Coprime (a j)))
    (n : ℕ) (hn : n < Nat.clog 2 d) (j : Fin (CRTTree.level n (List.finRange d)).length)
    (y : CRT.Address a E) (inv : Bool) :
    let s := Stage.atLevel d n hn j
    ∀ i : Fin (CRTTree.right s.node).length,
      let g := (CRTTree.right s.node)[i.val]
      let δ := CRT.mergeOffset (s.left a E) y g
      let π := portPerm (hwidth g) (bif inv then -δ else δ)
      let all := levelTables (levelQuery a w pad n y inv)
      let tab := ((all[j.val]?.getD [])[i.val]?).getD []
      tab.length = 2^w g ∧ ∀ u : Fin (2^w g), (tab[u.val]?.getD []).length = (π u).val := by
  intro s i
  obtain ⟨base,hpos⟩ := level_node_consecutive (List.getElem_mem j.isLt)
  have h := (nodeTables_paddedMerge a w pad hwidth hdense hcop base _ _ hpos
    (s.left a E) (s.left_computes a E) (s.left_preservesTags a E) (s.right a E)
    (CRT.build_preservesTags _ _ _ _) s.disjoint y inv).2 i
  dsimp only
  rw [levelTables_lookup a w pad n hn.le j y inv]
  refine ⟨h.1, fun u => ?_⟩
  exact (h.2 u).trans (addInside_val (hwidth _) _ u).symm

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableBenesCertificate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of CRT word tables supplied to the Beneš compiler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

variable {d : ℕ} (a w : Fin d → ℕ) {E : Fin d → Type}
  (pad : ∀ g, E g → Fin (2^w g - a g)) [∀ j, NeZero (a j)]

/-- The encoded program queried at a fixed external setting supplies the
complete duplicate-free graph of this controlled binary port permutation.
This is the table invariant used by the verified Beneš switch compiler. -/
theorem targetWordRows_represents (hwidth : ∀ j, a j ≤ 2^w j)
    (hdense : ∀ j, 2^w j ≤ 2*a j) (hcop : Pairwise (fun i j => (a i).Coprime (a j)))
    (n : ℕ) (hn : n < Nat.clog 2 d) (j : Fin (CRTTree.level n (List.finRange d)).length)
    (y : CRT.Address a E) (inv : Bool) :
    let s := Stage.atLevel d n hn j
    ∀ i : Fin (CRTTree.right s.node).length,
      let g := (CRTTree.right s.node)[i.val]
      let δ := CRT.mergeOffset (s.left a E) y g
      let π := portPerm (hwidth g) (bif inv then -δ else δ)
      let e := wordEquiv (w g)
      let bits := packedControl n (List.finRange d) (addressField a w pad y)
      Benes.RawRepresents (e.symm.trans (π.trans e))
        (targetWordRows (tagAt a w n j.val i.val inv,bits)) := by
  intro s i
  dsimp only
  rw [targetWordRows_at a w pad n hn.le j i y inv]
  obtain ⟨hlen,entries⟩ := levelTables_portPerm a w pad hwidth hdense hcop n hn j y inv i
  apply wordRows_represents _ _ _ hlen
  intro u
  simpa only [List.getElem?_eq_getElem (by rw [hlen]; exact u.isLt), Option.getD_some] using entries u

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePackedAddress
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete CRT address as external coordinates and target word fields -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

variable {d : ℕ} (a w : Fin d → ℕ) [∀ j, NeZero (a j)] (hwidth : ∀ j, a j ≤ 2^w j)

/-- Split a full padded address into its external coordinates and exactly one
fixed-width MSF target word for each (node, right-child position). -/
noncomputable def packAddress (n : ℕ) : ((g : Fin d) → AxisValue a w g) ≃ Packed a w n :=
  let order := fieldOrder d n
  (((Equiv.piCongrLeft (AxisValue a w) order).symm.trans
    (Equiv.sumPiEquivProdPi (fun v => AxisValue a w (order v)))).trans
      ((Equiv.refl (ExternalValues a w n)).prodCongr
        (Equiv.piCongrRight fun b : TargetIndex d n =>
          (axisNumber (hwidth (targetAxis d n b))).trans (wordEquiv (w (targetAxis d n b))))))

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePackedLayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conjugating a whole padded CRT level to controlled permutations of words

Each target's port permutation is determined by the external coordinates.
Zeros in the target fields give one complete padded address representing
any such control setting. Correctness of the physical table on all ports
and correctness on the current address then identify the simultaneous action.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

variable {d : ℕ} (a w : Fin d → ℕ) [∀ i, NeZero (a i)] (hwidth : ∀ g, a g ≤ 2^w g)

/-- Canonical complete address with the supplied external setting. -/
noncomputable def representative (n : ℕ) (x : ExternalValues a w n) :
    CRT.Address a (AxisPadding a w) :=
  (packAddress a w hwidth n).symm (x, fun b => wordEquiv (w (targetAxis d n b)) 0)

theorem representative_external (n : ℕ) (x : ExternalValues a w n) (g : ExternalAxis d n) :
    representative a w hwidth n x g.val = x g := by
  exact congrArg (fun z : Packed a w n => z.1 g)
    ((packAddress a w hwidth n).apply_symm_apply (x, fun b => wordEquiv (w (targetAxis d n b)) 0))

/-- The binary port permutation for one target of a level at one fixed
external setting. -/
noncomputable def blockPerm (n : ℕ) (hn : n < Nat.clog 2 d)
    (inv : Bool) (x : ExternalValues a w n) (b : TargetIndex d n) :
    Equiv.Perm (Benes.Word (w (targetAxis d n b))) :=
  let s := Stage.atLevel d n hn b.1
  let g := targetAxis d n b
  let δ := CRT.mergeOffset (s.left a (AxisPadding a w)) (representative a w hwidth n x) g
  let e := wordEquiv (w g)
  e.symm.trans ((portPerm (hwidth g) (bif inv then -δ else δ)).trans e)

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePackedRun
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The compiled Beneš switches execute a packed CRT shear row -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

variable {d : ℕ} (a w : Fin d → ℕ) [∀ j, NeZero (a j)] (hwidth : ∀ j, a j ≤ 2^w j)

/-- Actual raw bit tables for one external setting of one depth. The program
receives the selected external bits in the same order as the packed header. -/
noncomputable def packedTables (n : ℕ) (inv : Bool)
    (e : ExternalValues a w n) (b : TargetIndex d n) : Benes.RawTable :=
  let y := representative a w hwidth n e
  targetWordRows (tagAt a w n b.1.val b.2.val inv,
    packedControl n (List.finRange d) (addressField a w (fun _ => id) y))

theorem packedTables_represents (hdense : ∀ j, 2^w j ≤ 2*a j)
    (hcop : Pairwise (fun i j => (a i).Coprime (a j)))
    (n : ℕ) (hn : n < Nat.clog 2 d) (inv : Bool) (e : ExternalValues a w n)
    (b : TargetIndex d n) :
    Benes.RawRepresents (blockPerm a w hwidth n hn inv e b)
      (packedTables a w hwidth n inv e b) := by
  exact targetWordRows_represents a w (fun _ => id) hwidth hdense hcop n hn b.1
    (representative a w hwidth n e) inv b.2

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePrefix
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Projecting the CRT controls from the most-significant-first prefix -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication IntegerMultiplication.Code

variable {α : Type*}

/-- Unary prefix coordinates for a collection of control fields, emitted
from the highest selected axis to the lowest. -/
noncomputable def selectionPositions (width : α → ℕ) (pos : (i : α) → Fin (width i) → ℕ)
    (selected : List α) : List Tally :=
  selected.reverse.flatMap fun i => List.ofFn fun k => tally (pos i k)

/-- Positions consumed by the external-control reader at a balanced-tree depth. -/
noncomputable def levelPositions [DecidableEq α] (width : α → ℕ) (axes : List α) (n : ℕ) : List Tally :=
  selectionPositions width (fieldPosition width axes) (CRTTree.controls n axes)

/-- This applies to any prepared layout: only the selected axis fields need
to be recoverable at the given prefix coordinates. -/
theorem prefixBits_selectionPositions (width : α → ℕ) (pos : (i : α) → Fin (width i) → ℕ)
    (selected : List α) (z : List Bool) (bits : α → List Bool)
    (h : ∀ i ∈ selected, List.ofFn (Benes.prefixWordAt (pos i) z) = bits i) :
    Benes.prefixBits (z,selectionPositions width pos selected) = packFields bits selected := by
  unfold Benes.prefixBits selectionPositions packFields
  rw [List.map_flatMap]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  rw [List.map_ofFn]
  exact h i (by simpa using hi)

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePrefixProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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

/-- The width of one field paired with its absolute MSF offset. -/
noncomputable def locate (p : List ControlAxis × Tally) : ControlAxis :=
  ((Iter.pick ([],[]) p).1, (((cutLists (()::p.2,p.1)).2).map Prod.fst).flatten)

theorem locate_easy : Easy locate := by
  have tail : Easy (fun p : List ControlAxis × Tally => (cutLists (()::p.2,p.1)).2) :=
    (easy_cut (g := fun p : List ControlAxis × Tally => (()::p.2,p.1)) (by fun_prop)).sndCompose
  exact (Iter.facile ([],[])).fstCompose.pair (tail.compose Easy.fst.mapping |>.compose Easy.flatten)

noncomputable def located (xs : List ControlAxis) : List ControlAxis :=
  polyPush locate (xs, Iter.lineup (ruler xs))

theorem located_poly : Poly located :=
  (Poly.identity.pair ((Easy.ruler Easy.identity).poly.compose Iter.poly_line)).compose
    (Poly.push [] [] locate_easy.poly)

noncomputable def positionRow (d : ControlAxis) : List Tally :=
  polyPush (fun p : Tally × Tally => p.1 ++ p.2) (d.2,Iter.lineup d.1)

theorem positionRow_poly : Poly positionRow :=
  (Easy.snd.poly.pair (Easy.fst.poly.compose Iter.poly_line)).compose
    (Poly.push [] [] (show Easy (fun p : Tally × Tally => p.1 ++ p.2) by fun_prop).poly)

/-- One row per padded axis in increasing significance, with positions in
MSF order inside each row. -/
noncomputable def positionFields (xs : List ControlAxis) : List (List Tally) :=
  (located xs).map positionRow

theorem positionFields_poly : Poly positionFields :=
  located_poly.compose (Poly.maps positionRow positionRow_poly)

/-- Absolute positions read for the external setting at the requested level,
from the most significant selected field to the least significant one. -/
noncomputable def externalPositions (q : Tally × List ControlAxis) : List Tally :=
  (((levelBlocks (q.1,located q.2)).map Prod.fst).flatten.reverse.map positionRow).flatten

theorem externalPositions_poly : Poly externalPositions :=
  (((Easy.fst.poly.pair (Easy.snd.poly.compose located_poly)).compose levelBlocks_poly).compose
    (Easy.fst.mapping.compose Easy.flatten |>.compose Easy.reverse).poly).compose
      ((Poly.maps positionRow positionRow_poly).compose Easy.flatten.poly)

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableStageSlots
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Enumerating the target blocks of a CRT stage on the coded machine -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication.Code

noncomputable def indexed {X : Type} (blank : X) (xs : List X) : List (Tally × X) :=
  zipFair [] blank (Iter.lineup (ruler xs),xs)

theorem indexed_poly {X : Type} [Codec X] (blank : X) : Poly (indexed blank) := by
  exact (((Easy.ruler (Easy.identity (X := List X))).poly.compose Iter.poly_line).pair Poly.identity).compose
    (easy_zip [] blank).poly

noncomputable def ids (xs : List ControlAxis) : List ControlAxis :=
  (Iter.lineup (ruler xs)).map (fun j => (j,([] : Tally)))

theorem ids_poly : Poly ids := by
  exact ((Easy.ruler (Easy.identity (X := List ControlAxis))).poly.compose Iter.poly_line).compose
    (Poly.maps _ (show Poly (fun j : Tally => (j,([] : Tally))) by fun_prop))

noncomputable abbrev Slot := (Tally × Tally) × Tally

noncomputable def nodeSlots (s : Tally × LevelBlock) : List Slot :=
  polyPush (fun p : Tally × (Tally × ControlAxis) => ((p.1,p.2.1),p.2.2.1))
    (s.1,indexed ([],[]) s.2.2)

/-- Enumerate node, target offset within that node, and global axis number.
Every number in the output is represented by an actual unary index. -/
noncomputable def targetListing (p : Tally × List ControlAxis) : List Slot :=
  (indexed ([],[]) (levelBlocks (p.1,ids p.2))).flatMap nodeSlots

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableStageHeader
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical generation of complete batch headers for CRT switch layers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication.Code

/-- Switch direction and bit rank, followed by CRT direction, depth, and
the full width/modulus field directory. -/
noncomputable abbrev HeaderSeed := (Bool × Tally) × Bool × Tally × List ControlAxis
noncomputable abbrev HeaderFields := (Bool × Tally × List ControlAxis) × List (List Tally)

noncomputable def blockHeader (s : HeaderFields × Slot) : Benes.BlockPlan TargetTag :=
  let field := Iter.pick [] (s.1.2,s.2.2)
  ((s.2.1,s.1.1),ruler field,field)

/-- Emit the actual batch encoding from the box and the two stage
indices. This program computes all target tags, supplies their exact widths
and natural bit positions, and writes the full external-control position list. -/
noncomputable def stageHeader (p : HeaderSeed) : Benes.BatchPlan TargetTag :=
  ((p.1.1,p.1.2,externalPositions p.2.2),
    polyPush blockHeader ((p.2,positionFields p.2.2.2),targetListing p.2.2))

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableNumericPorts
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a CRT axis word from its global record number

The arithmetic record index places the first axis at the low end. The
prefix reader numbers bits from the high end, including inside each axis.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

open IntegerMultiplication

/-- Local word ports count down from the highest bit of the radix digit. -/
theorem wordEquiv_testBit {d : ℕ} (x : Fin (2^d)) (i : Fin d) :
    wordEquiv d x i = x.val.testBit (d-1-i.val) := by
  have h := BoxFin.value_bit (Bits.phrase d x.val) (d-1-i.val)
    (by have := i.isLt; simp only [Bits.phrase_length]; omega)
  rw [Bits.value_phrase x.isLt] at h
  change (Bits.phrase d x.val).reverse[i.val]'(by simp [Bits.phrase_length]) = _
  rw [List.getElem_reverse, h]
  simp [Bits.phrase_length]

variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)

variable [∀ g, NeZero (BoxFin.modulus box g)]

/-- Every bit read from an individual CRT field equals the corresponding
bit of the original flat record address. -/
theorem boxRecord_port (t : Fin (2^k)) (b : Fin box.length) (i : Fin (axisWidth box b)) :
    wordEquiv (axisWidth box b) (axisNumber (portFits hb b)
      ((BoxFin.recordIndex hb).symm t b)) i =
      t.val.testBit (k-1-fieldPosition (axisWidth box) (List.finRange box.length) b i) := by
  rw [wordEquiv_testBit, fieldPosition_lsb hb]
  refine (congrArg (fun z : Fin (2 ^ axisWidth box b) => z.val.testBit (axisWidth box b-1-i.val))
    (axisNumber_boxField hb b ((BoxFin.recordIndex hb).symm t b))).trans ?_
  have hi : i.val < (box.get b).1 := i.isLt
  have hq : axisWidth box b-1-i.val < (box.get b).1 := by unfold axisWidth; omega
  simpa only [Equiv.apply_symm_apply] using
    BoxFin.testBit_field hb ((BoxFin.recordIndex hb).symm t) b hq

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRadixLayers
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.twiceR _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.length_faceWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The normalized power-of-two Fourier axis as a word of synchronized primitive layers. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open IntegerMultiplication IntegerMultiplication.Axon Matrix SynchronizedPair

noncomputable section

noncomputable def bitReversal (k : ℕ) : Equiv.Perm (Face k) :=
  Function.Involutive.toPerm refl_ fun x => by
    funext i
    simp [refl_]

noncomputable def reversalPerm (k : ℕ) : Equiv.Perm (Fin (2^k)) :=
  (localE k).symm.trans ((bitReversal k).trans (localE k))

end

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGrid
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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

/-- Actual unsigned-word/sign operations executed by the encoded record product. -/
noncomputable def multiply (k : ℕ) (x y : Record k) : Record k :=
  Grid.launch (x, Code.tally (fractionBits k), Dusk.mark y)

theorem multiply_encoding (k : ℕ) (x y : Record k) :
    Grid.adjust (Dusk.mark x, Code.tally (fractionBits k), Dusk.mark y) =
      Dusk.mark (multiply k x y) :=
  Grid.inject _ _

/-- Number of tape symbols in the encoded input or output record. -/
theorem record_size (k : ℕ) (x : Record k) :
    Code.size (Dusk.mark x) = 384 * k + 23 := by
  rw [Dusk.volume, componentBits]
  omega

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRadixAddress
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Fourier.off_zero _root_.OAI.Computability.IntegerMultiplication.Fourier.win_bound _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.twiceR _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.length_faceWord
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

theorem testBit_bold (x : Face k) (i : Fin k) :
    (bold x).testBit i.rev.val = decide (x i = 1) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [born, Fin.rev_zero, Fin.val_last, Nat.testBit_two_pow_mul_add _ (vellum _) _]
      rcases bit_value (crest x) with he | he <;> change _ = decide (crest x = 1) <;>
        simp [he, pin]
      decide
    · rw [born, Fin.rev_succ, Fin.val_castSucc, Nat.testBit_two_pow_mul_add _ (vellum _) _,
        ite_eq_left j.rev.isLt]
      exact ih (stem x) j

theorem rankBits_localV (x : Face k) : rankBits (localV x) = x := by
  funext i
  change (if (bold x).testBit i.rev.val then _ else _) = _
  rw [testBit_bold]
  rcases bit_value (x i) with h | h <;> simp [h]

theorem rankBits_eq (r : Fin (2 ^ k)) : rankBits r = (localE k).symm r := by
  obtain ⟨x, rfl⟩ := (localE k).surjective r
  rw [Equiv.symm_apply_apply]
  exact rankBits_localV x

@[simp] theorem localV_rankBits (r : Fin (2 ^ k)) : localV (rankBits r) = r := by
  change localE k (rankBits r) = r
  rw [rankBits_eq, Equiv.apply_symm_apply]

/-- Pack the input address in reverse bit order, retaining all width-`k` zeros. -/
noncomputable def reverseRank (r : Fin (2 ^ k)) : Fin (2 ^ k) := localV (refl_ (rankBits r))

theorem reverseRank_eq (r : Fin (2 ^ k)) : reverseRank r = reversalPerm k r := by
  unfold reverseRank
  rw [rankBits_eq]
  rfl

theorem rankBits_partner (i : Fin k) (r : Fin (2 ^ k)) (j : Fin k) :
    rankBits (partnerRank i r) j =
      if j = i then 1 - rankBits r j else rankBits r j := by
  simp only [rankBits, partnerRank, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : i = j
  · subst j
    cases r.val.testBit i.rev.val <;> simp
  · have hn : i.rev.val ≠ j.rev.val := fun he ↦ h (Fin.rev_injective (Fin.ext he))
    simp only [decide_eq_false hn, Bool.xor_false, ite_eq_right (Ne.symm h)]

/-- Copy a supplied bit into one position of the physical rank. -/
noncomputable def withBit (i : Fin k) (r : Fin (2 ^ k)) (b : B) : Fin (2 ^ k) :=
  if rankBits r i = b then r else partnerRank i r

theorem rankBits_withBit (i : Fin k) (r : Fin (2 ^ k)) (b : B) (j : Fin k) :
    rankBits (withBit i r b) j = if j = i then b else rankBits r j := by
  by_cases hi : j = i
  · subst j
    simp only [↓reduceIte]
    by_cases he : rankBits r i = b
    · simp [withBit, he]
    rw [withBit, ite_eq_right he, rankBits_partner, ite_eq_left rfl]
    rcases bit_value (rankBits r i) with hx | hx <;> rcases bit_value b with hb | hb <;> simp_all
  · by_cases he : rankBits r i = b <;> simp [withBit, he, rankBits_partner, hi]

/-- Exchange the outer half selector with the physical rank's stage bit.
This is its own inverse and uses one bit test and at most one XOR. -/
noncomputable def swapHalf (i : Fin k) : Equiv.Perm (B × Fin (2 ^ k)) :=
  Function.Involutive.toPerm (fun x ↦ (rankBits x.2 i, withBit i x.2 x.1)) (by
    intro x
    apply Prod.ext
    · exact (rankBits_withBit i x.2 x.1 i).trans (ite_eq_left rfl)
    · apply ((Function.LeftInverse.injective (fun r ↦ localV_rankBits (k := k) r)) :
        Function.Injective (rankBits (k := k)))
      funext j
      change rankBits (withBit i (withBit i x.2 x.1) (rankBits x.2 i)) j = rankBits x.2 j
      by_cases h : j = i <;> simp [rankBits_withBit, h])

@[simp] theorem swapHalf_apply (i : Fin k) (b : B) (r : Fin (2 ^ k)) :
    swapHalf i (b, r) = (rankBits r i, withBit i r b) := rfl

end ShortFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedControlledWalsh
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lowering an internal radix butterfly controlled by the half bit

Each of the three Walsh rounds acts on the designated radix bit, simultaneously
in both halves. All the control is in the three diagonal tables. On the active
half these tables contain just ones and on the idle half they use fixed eighth
roots of unity selected by the value of the radix bit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier

open IntegerMultiplication IntegerMultiplication.Axon SynchronizedPair Matrix

noncomputable section

variable {k : ℕ}

/-- Rank-indexed phase table. The second half selects the two phase constants
using the designated physical address bit. -/
noncomputable def controlledPhase (i : Fin k) (a b : Fin 6) : Fin (2^k) ⊕ Fin (2^k) → ℂ :=
  Sum.elim (fun _ => 1) fun x => if rankBits x i = 0 then identityTable a else identityTable b

theorem controlledPhase_norm (i : Fin k) (a b : Fin 6) (x : Fin (2^k) ⊕ Fin (2^k)) :
    ‖controlledPhase i a b x‖ = 1 := by
  cases x <;> simp [controlledPhase, apply_ite Norm.norm, identityTable_norm]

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

/-- Scalar entry for any phase instruction in matrix-product orientation.
The default coefficient is one at all the non-phase instructions. -/
noncomputable def slotPhase (a k : ℕ) [NeZero a] (tag arg : ℕ) (x : Ambient k) : ℂ :=
  let z := calibratedMultiplier a (2^k)
  match tag with
  | 1 => bitPhase arg (fun i => Sum.elim (fun y => Fourier.phase (2^(k-i.val)) (twiddleNumerator i y)) (fun _ => 1)) x
  | 4 => fiberEntries (OuterChirp.bluestein.entry (a := a)) 1 x
  | 5 => fiberEntries (fun _ : Fin a => 1) (-1) x
  | 6 => fiberEntries (fun _ : Fin a => -1) 1 x
  | 7 => fiberEntries (OuterChirp.periodic.entry (a := a)) 1 x
  | 8 => fiberEntries (chirpSpectrum a) 1 x
  | 9 => fiberEntries (OuterChirp.reflected.entry (a := a)) 1 x
  | 11 => physicalDilationPhase z 0 1 x
  | 12 => physicalDilationPhase z 2 3 x
  | 13 => physicalDilationPhase z 4 5 x
  | 15 => bitPhase arg (fun i => controlledPhase i 0 1) x
  | 16 => bitPhase arg (fun i => controlledPhase i 2 3) x
  | 17 => bitPhase arg (fun i => controlledPhase i 4 5) x
  | _ => 1

theorem slotPhase_norm (a k : ℕ) [NeZero a] (tag arg : ℕ) (x : Ambient k) :
    ‖slotPhase a k tag arg x‖ = 1 := by
  have hc (t : ℝ) : ‖phase t‖ = 1 := by simp [phase, Complex.norm_exp]
  have ho (kind : OuterChirp) (i : Fin a) : ‖kind.entry i‖ = 1 := by
    cases kind <;> simp [OuterChirp.entry, bluesteinDiagonal, chirp, hc]
  have hz (i : Fin (2^k)) := (calibratedMultiplier_lt_half (NeZero.pos a) i).le
  unfold slotPhase
  dsimp only
  split
  · apply bitPhase_norm
    intro i j
    cases j <;> simp [Fourier.phase_norm]
  · exact fiberEntry_norm (ho _) norm_one _
  · exact fiberEntry_norm (fun _ => norm_one) (by simp) _
  · exact fiberEntry_norm (fun _ => by simp) norm_one _
  · exact fiberEntry_norm (ho _) norm_one _
  · exact fiberEntry_norm chirpSpectrum_norm norm_one _
  · exact fiberEntry_norm (ho _) norm_one _
  · exact physicalDilationPhase_norm _ hz _ _ _
  · exact physicalDilationPhase_norm _ hz _ _ _
  · exact physicalDilationPhase_norm _ hz _ _ _
  · exact bitPhase_norm _ _ (fun i j => controlledPhase_norm i _ _ j) _
  · exact bitPhase_norm _ _ (fun i j => controlledPhase_norm i _ _ j) _
  · exact bitPhase_norm _ _ (fun i j => controlledPhase_norm i _ _ j) _
  · exact norm_one

end
end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedInternalRouting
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

/-- Route the radix bit to the outer half selector in the doubled address layout. -/
noncomputable def internalRoute (i : Fin k) : Equiv.Perm (Fin (2 ^ k) ⊕ Fin (2 ^ k)) :=
  dilationAddress.trans ((swapHalf i).trans dilationAddress.symm)

theorem internalRoute_address (i : Fin k) (x : Fin (2 ^ k) ⊕ Fin (2 ^ k)) :
    dilationAddress (internalRoute i x) =
      (rankBits (dilationAddress x).2 i, withBit i (dilationAddress x).2 (dilationAddress x).1) := by
  change dilationAddress (dilationAddress.symm ((swapHalf i) (dilationAddress x))) = _
  exact dilationAddress.apply_symm_apply _

/-- Both directions of the conjugating permutation use exactly the same query. -/
@[simp] theorem internalRoute_symm (i : Fin k) : (internalRoute i).symm = internalRoute i := by
  ext x
  rfl

end ShortFourier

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

/-- Bit reversal in the primary half; the other half keeps its address. -/
noncomputable def reverseLeft (k : ℕ) : Equiv.Perm (Ambient k) :=
  (reversalPerm k).sumCongr (Equiv.refl _)

/-- Malformed radix-bit addresses leave the routes unchanged. -/
noncomputable def routeAt (k arg : ℕ) : Equiv.Perm (Ambient k) :=
  if h : arg < k then internalRoute ⟨arg,h⟩ else Equiv.refl _

noncomputable def fixedBase (a k : ℕ) [NeZero a] (tag arg : ℕ) : Slot (Ambient k) :=
  if tag = 0 then .permutation (reverseLeft k) else
  if tag = 10 then .walsh else
  if tag = 18 then .permutation (routeAt k arg) else
    .phase (slotPhase a k tag arg) (slotPhase_norm _ _ _ _)

/-- Read an instruction directly as a permutation, a unit phase table, or
the Walsh butterfly on the designated selector. -/
noncomputable def fixedSlot (a k : ℕ) [NeZero a] (x : Inst) : Slot (Ambient k) :=
  orient (fixedBase a k x.1.length x.2.1.length) x.2.2

theorem fixedSlot_kind (a k : ℕ) [NeZero a] (x : Inst) :
    (fixedSlot a k x).kind =
      if x.1.length = 0 then .permutation else
      if x.1.length = 10 then .walsh else
      if x.1.length = 18 then .permutation else .diagonal := by
  have orient_kind {A : Type} (s : Slot A) (b : Bool) : (orient s b).kind = s.kind := by
    cases b <;> cases s <;> rfl
  simp only [fixedSlot, orient_kind, fixedBase]
  split_ifs <;> rfl

end
end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchWordSemantics
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

/-- The gate is placed in every workspace in its batch; the physical address
is given by the supplied spectator-rank equivalence. -/
noncomputable def gateMatrix (g : Fin m × Fin 15 × Inst) : Matrix (∀ i, BlockAxis a c i) (∀ i, BlockAxis a c i) ℂ :=
  let i := g.1
  let b := g.2.1
  let x := g.2.2
  let e := axisLayout a c spectator i
  let u := auxiliaryLayout (har i)
  let v := (fixedSlot (a i) (k i) x).matrix dilationAddress
  (batchMatrix (b := Fintype.card (Spectators a c i)) (c := c i) (hborrow i) b
    (v.submatrix u.symm u.symm)).submatrix e e

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchPlacement
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

/-- The instruction kernel places its local matrix in exactly these workspaces. -/
theorem gateMatrix_placed (i : Fin m) (b : Fin 15) (x : Inst) :
    gateMatrix a c k spectator har hborrow (i,b,x) =
      placeHom (batchEmbedding a c k spectator har hborrow i b) ((fixedSlot (a i) (k i) x).matrix dilationAddress) :=
  placeHom_relabel _ _ _ _

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBatchDecode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem fixedSlot_walsh {a k : ℕ} [NeZero a] (x : Inst) :
    fixedSlot a k x = .walsh ↔ x.1.length = 10 := by
  have eq (s : Slot (Ambient k)) : s = .walsh ↔ s.kind = .walsh := by
    cases s <;> simp [Slot.kind]
  rw [eq, fixedSlot_kind]
  split_ifs <;> simp_all

variable {m : ℕ} (a c k : Fin m → ℕ) [∀ i, NeZero (a i)]
  (spectator : ∀ i, Spectators a c i ≃ Fin (Fintype.card (Spectators a c i)))
  (har : ∀ i, a i ≤ 2 ^ k i) (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * a i)
  (bits : Address a c ≃ Fin 2 × Fin (Fintype.card (Address a c)/2)) (he : Even (Fintype.card (Address a c)))

noncomputable def atMicro (g : Fin m × Fin 15 × Inst) (t : Tally) : Slot (Address a c) :=
  if t.length = 0 then direct (batchEmbedding a c k spectator har hborrow g.1 g.2.1) (fixedSlot (a g.1) (k g.1) g.2.2)
  else (walshSlots a c k spectator har hborrow bits he g.1 g.2.1)[t.length - 1]?.getD .walsh

/-- Interpret the literal axis, batch, instruction and microinstruction fields.
Malformed axis or batch fields use an identity permutation. -/
noncomputable def decodeSlot (z : SlotDescriptor) : Slot (Address a c) :=
  if hi : z.1.1.length < m then
    if hb : z.1.2.1.length < 15 then
      atMicro a c k spectator har hborrow bits he (⟨z.1.1.length,hi⟩,⟨z.1.2.1.length,hb⟩,z.1.2.2) z.2
    else .permutation (Equiv.refl _)
  else .permutation (Equiv.refl _)

theorem decode_encode (g : Fin m × Fin 15 × Inst) (t : Tally) :
    decodeSlot a c k spectator har hborrow bits he (encode g,t) =
      atMicro a c k spectator har hborrow bits he g t := by
  rcases g with ⟨i,b,x⟩
  simp [decodeSlot, encode, i.isLt, b.isLt]

/-- One complete lowering computes its requested placed matrix. -/
theorem decode_lower_prod (g : Fin m × Fin 15 × Inst) :
    ((lower (encode g)).map (fun r => (decodeSlot a c k spectator har hborrow bits he r).matrix bits)).prod =
      gateMatrix a c k spectator har hborrow g := by
  rcases g with ⟨i,b,x⟩
  rw [gateMatrix_placed]
  by_cases hx : x.1.length = 10
  · have hgate : fixedSlot (a i) (k i) x = .walsh := (fixedSlot_walsh x).2 hx
    have hL : lower (encode (i,b,x)) = microcode.map (fun t => (encode (i,b,x),t)) := by
      simp [lower, encode, hx]
    rw [hL, hgate, List.map_map]
    simp only [Function.comp_def, decode_encode]
    change ((walshSlots a c k spectator har hborrow bits he i b).map (Slot.matrix bits)).prod = _
    exact RoutedWalsh.routingCode_prod ..
  · have hL : lower (encode (i,b,x)) = [(encode (i,b,x),[])] := by simp [lower, encode, hx]
    rw [hL]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, decode_encode]
    exact direct_matrix _ _ _ _ (fun h => hx ((fixedSlot_walsh x).1 h))

/-- Outward and return permutation descriptors use the same complete table. -/
theorem decode_routes (g : Fin m × Fin 15 × Inst) :
    let p := (completeMatching a c k spectator har hborrow he g.1 g.2.1).symm.trans bits.symm
    decodeSlot a c k spectator har hborrow bits he (encode g,tally 1) = .permutation p ∧
    decodeSlot a c k spectator har hborrow bits he (encode g,tally 8) = .permutation p.symm := by
  simp only [decode_encode]
  exact ⟨rfl,rfl⟩

/-- A direct permutation descriptor is the actual lifted local permutation. -/
theorem decode_direct_permutation (g : Fin m × Fin 15 × Inst)
    (p : Equiv.Perm (Ambient (k g.1))) (hp : fixedSlot (a g.1) (k g.1) g.2.2 = .permutation p) :
    decodeSlot a c k spectator har hborrow bits he (encode g,[]) =
      .permutation (placedSlotPermutation (batchEmbedding a c k spectator har hborrow g.1 g.2.1) p) := by
  rw [decode_encode]
  change direct _ (fixedSlot _ _ _) = _
  rw [hp]
  rfl

/-- A direct descriptor is itself the placed gate. -/
theorem decode_direct_matrix (g : Fin m × Fin 15 × Inst) (h : g.2.2.1.length ≠ 10) :
    (decodeSlot a c k spectator har hborrow bits he (encode g,[])).matrix bits =
      gateMatrix a c k spectator har hborrow g := by
  have H := decode_lower_prod a c k spectator har hborrow bits he g
  have hl : lower (encode g) = [(encode g,[])] := by simp [lower, encode, h]
  simpa only [hl, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using H

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRadixAddressTape
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Morse.twiceR _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.CRTTable.ofFn_wordEquiv _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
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

@[simp] theorem digit_faceWord {k : ℕ} (x : Axon.Face k) (j : Fin k) :
    (faceWord x)[j.val]'(by rw [length_faceWord]; exact j.isLt) = decide (x j = 1) := by
  simp only [faceWord, List.getElem_map]
  have len : (Axon.alpha x).length = k := List.length_ofFn
  have hj : j.val < (Axon.alpha x).length := by rw [len]; exact j.isLt
  have h : (Axon.alpha x)[j.val]'hj = (x j : Fin 2) := List.getElem_ofFn _
  rw [h]
  rfl

theorem reverse_faceWord {k : ℕ} (x : Axon.Face k) :
    (faceWord x).reverse = faceWord (Axon.refl_ x) := by
  simp [faceWord, Axon.alpha_refl]

theorem value_faceWord {k : ℕ} (x : Axon.Face k) :
    value (faceWord x).reverse = Axon.bold x := by
  simpa [faceWord, List.map_reverse] using value_map_bits (Axon.alpha x).reverse

variable {k : ℕ}

/-- A physical address in tape order, including its leading zeros. -/
noncomputable def address (r : Fin (2 ^ k)) : Word := faceWord (rankBits r)

@[simp] theorem length_address (r : Fin (2^k)) : (address r).length = k :=
  length_faceWord _

theorem address_value (r : Fin (2^k)) : value (address r).reverse = r.val :=
  (value_faceWord _).trans (congrArg Fin.val (localV_rankBits r))

/-- Agreement with the padded binary word used by the P192 arithmetic routines. -/
theorem address_eq_phrase (r : Fin (2^k)) : address r = (phrase k r.val).reverse := by
  have h : (address r).reverse = phrase k r.val :=
    word_inject _ _ (by simp [phrase_length]) ((address_value r).trans (value_phrase r.isLt).symm)
  simpa only [List.reverse_reverse] using congrArg List.reverse h

theorem address_reverse (r : Fin (2^k)) :
    (address r).reverse = address (reverseRank r) := by
  simp only [address, reverseRank, rankBits_localV, reverse_faceWord]

end ShortFourier.RadixAddressTape

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedHalfAddressTape
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

/-- Split before the selected bit and exchange its value with the supplied selector. -/
noncomputable def halfReply (q : HalfQuery) : Bool × Word :=
  let parts := cutLists q.2
  (parts.2.headD false, parts.1 ++ q.1 :: parts.2.tail)

theorem easy_halfReply : Easy halfReply := by
  have tail : Easy (fun l : Word ↦ l.tail) := by
    suffices eq : (fun l : Word ↦ l.tail) = (fun l ↦
        List.casesOn (motive := fun _ ↦ Word) l [] (fun _ s ↦ s)) from
      eq ▸ Easy.listCase [] Easy.snd
    funext l; cases l <;> rfl
  have parts := easy_cut (Easy.snd (X := Bool) (Y := Query))
  have bit := parts.sndCompose.compose (Iter.leader false)
  have word := easy_append parts.fstCompose
    ((Easy.fst.pair (parts.sndCompose.compose tail)).compose Easy.cons)
  exact bit.pair word

variable {k : ℕ}

theorem address_withBit (i : Fin k) (r : Fin (2 ^ k)) (b : B) :
    (address r).set i.val (decide (b = 1)) = address (withBit i r b) := by
  apply List.ext_getElem (by simp)
  intro j _ hj
  let a : Fin k := ⟨j, by simpa using hj⟩
  rw [List.getElem_set]
  change (if i.val = a.val then _ else (address r)[a.val]) =
    (address (withBit i r b))[a.val]
  have hd (u : Fin (2 ^ k)) :
      (address u)[a.val]'(by simp) = decide (rankBits u a = 1) := digit_faceWord _ _
  simp only [hd, rankBits_withBit]
  by_cases he : a = i
  · simp [he]
  · have hn : i.val ≠ a.val := fun h ↦ he (Fin.ext h.symm)
    simp [he, hn]

/-- Link the list operation to the physical rank and selector used by the
butterfly permutation, including the MSF position of the bit. -/
theorem halfReply_rank (i : Fin k) (b : B) (r : Fin (2^k)) :
    halfReply (decide (b = 1), tally i.val, address r) =
      let t := swapHalf i (b, r)
      (decide (t.1 = 1), address t.2) := by
  have hi : i.val < (address r).length := by simp
  simp only [halfReply, cutLists, tally_length, List.drop_eq_getElem_cons hi, List.headD_cons,
    List.tail_cons, swapHalf_apply]
  have hword := address_withBit i r b
  rw [List.set_eq_take_append_cons_drop, ite_eq_left hi] at hword
  exact Prod.ext (digit_faceWord _ _) hword

end ShortFourier.RadixAddressTape

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationTarget
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.ofFn_wordEquiv _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical source queries for the two routed permutation opcodes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.AxisWord

open Matrix IntegerMultiplication Code Bits RadixAddressTape
variable {k a b c : ℕ}

/-- Action of the permutation opcodes on the flat index of the two Fourier
halves. The adjoint has the same query because both operations are involutions. -/
noncomputable def permutationTarget (k tag arg t : ℕ) : ℕ :=
  if tag = 0 then
    if t < 2^k then value (phrase k t).reverse else t
  else if tag = 18 ∧ arg < k then
    let z := halfReply (decide (2^k ≤ t), tally arg, (phrase k (t % 2^k)).reverse)
    (if z.1 then 2^k else 0) + value z.2.reverse
  else t

@[simp] theorem reverseLeft_inv (k : ℕ) : (reverseLeft k).symm = reverseLeft k := by
  ext x
  cases x <;> rfl

@[simp] theorem routeAt_inv (k arg : ℕ) : (routeAt k arg).symm = routeAt k arg := by
  unfold routeAt
  split <;> simp

theorem word_reverseRank (x : Fin (2^k)) :
    value (phrase k x.val).reverse = (reversalPerm k x).val := by
  rw [← address_eq_phrase]
  have h := address_value (reverseRank x)
  rw [← address_reverse, List.reverse_reverse, reverseRank_eq] at h
  exact h

theorem permutationTarget_reverse (arg : ℕ) (x : Ambient k) :
    permutationTarget k 0 arg (finSumFinEquiv x).val = (finSumFinEquiv (reverseLeft k x)).val := by
  cases x with
  | inl x => simp [permutationTarget, x.isLt, reverseLeft, word_reverseRank]
  | inr x => simp [permutationTarget, reverseLeft]

theorem halfRank (x : Ambient k) :
    (finSumFinEquiv x).val =
      (if (dilationAddress x).1 = 1 then 2^k else 0) + (dilationAddress x).2.val := by
  cases x <;> simp [dilationAddress, Nat.add_comm]

theorem queryBit (x : Ambient k) :
    decide (2^k ≤ (finSumFinEquiv x).val) = decide ((dilationAddress x).1 = 1) := by
  cases x with
  | inl x => simp [dilationAddress, Nat.not_le_of_gt x.isLt]
  | inr x => simp [dilationAddress]

theorem queryBits (x : Ambient k) :
    (phrase k ((finSumFinEquiv x).val % 2^k)).reverse = address (dilationAddress x).2 := by
  cases x <;> rename_i x <;>
    simp [dilationAddress, address_eq_phrase, Nat.mod_eq_of_lt x.isLt]

theorem permutationTarget_route (arg : ℕ) (x : Ambient k) :
    permutationTarget k 18 arg (finSumFinEquiv x).val = (finSumFinEquiv (routeAt k arg x)).val := by
  by_cases h : arg < k
  · let i : Fin k := ⟨arg,h⟩
    simp only [permutationTarget, show (18 : ℕ) ≠ 0 by decide, ↓reduceIte, h, and_self, routeAt, dite_eq_left]
    rw [queryBit, queryBits, halfRank, internalRoute_address]
    generalize dilationAddress x = d
    rcases d with ⟨bit, idx⟩
    have desc := halfReply_rank i bit idx
    change halfReply (_, tally arg, address idx) = _ at desc
    erw [desc]
    simp [address_value, i]
    rfl
  · simp [permutationTarget, routeAt, h]

/-- A typed permutation decoded from a valid permutation tag, independent of
its direction flag. The default covers unused tags in numerical queries. -/
noncomputable def opcodePermutation (k tag arg : ℕ) : Equiv.Perm (Ambient k) :=
  if tag = 0 then reverseLeft k else if tag = 18 then routeAt k arg else Equiv.refl _

theorem opcodePermutation_rank (tag arg : ℕ) (x : Ambient k) :
    permutationTarget k tag arg (finSumFinEquiv x).val =
      (finSumFinEquiv (opcodePermutation k tag arg x)).val := by
  by_cases h : tag = 0
  · subst tag
    simpa [opcodePermutation] using permutationTarget_reverse arg x
  by_cases h' : tag = 18
  · subst tag
    simpa [opcodePermutation] using permutationTarget_route arg x
  simp [opcodePermutation, permutationTarget, h, h']

theorem fixedSlot_permutation (a k : ℕ) [NeZero a] (x : Inst)
    (ht : x.1.length = 0 ∨ x.1.length = 18) :
    fixedSlot a k x = Slot.permutation (opcodePermutation k x.1.length x.2.1.length) := by
  rcases x with ⟨tag,arg,dir⟩
  change tag.length = 0 ∨ tag.length = 18 at ht
  rcases ht with h | h
  · cases dir <;> simp only [fixedSlot, fixedBase, opcodePermutation, h, ↓reduceIte]
    · rfl
    · change Slot.permutation (reverseLeft k).symm = _
      rw [reverseLeft_inv]
  · cases dir <;> simp only [fixedSlot, fixedBase, opcodePermutation, h, ↓reduceIte]
    · rfl
    · change Slot.permutation (routeAt k arg.length).symm = _
      rw [routeAt_inv]
      rfl

theorem placedOpcode_matrix [NeZero a] (har : a ≤ 2^k) (hr : 2*2^k ≤ 8*a)
    (j : Fin 15) (x : Inst) (ht : x.1.length = 0 ∨ x.1.length = 18) :
    batchMatrix (b := b) (c := c) hr j
        (((fixedSlot a k x).matrix dilationAddress).submatrix (auxiliaryLayout har).symm (auxiliaryLayout har).symm) =
      (placedPermutation hr j (borrowedPermutation har (opcodePermutation k x.1.length x.2.1.length))).toPEquiv.toMatrix := by
  rw [fixedSlot_permutation a k x ht]
  exact placedHalfPermutation_matrix har hr j _

theorem placedOpcode_coordinates (ha : 0 < a) (har : a ≤ 2^k) (hr : 2*2^k ≤ 8*a)
    (j : Fin 15) (tag arg : ℕ) (p : Fin b × (Fin a ⊕ Fin c)) :
    cellCoordinates (placedPermutation hr j (borrowedPermutation har (opcodePermutation k tag arg)) p) =
      placedPermTarget (SynchronizedBorrowing.first b j) (SynchronizedBorrowing.size b j) a (2^k)
        (permutationTarget k tag arg) (cellCoordinates p).1 (cellCoordinates p).2 :=
  placedPermutation_coordinates ha har hr j _ _ (borrowedPermutation_rank har _ _ (opcodePermutation_rank tag arg)) p

end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationTargetTape
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.ofFn_wordEquiv _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem wordValue {w : J → Word} (W : s.Has w) {budget : J → ℕ}
    (B : Realizes s budget) (h : ∀ j, value (w j) ≤ budget j) :
    Realizes s (fun j => value (w j)) :=
  (show Figure s (fun j => value (w j)) from ⟨w,W,fun _ => rfl⟩).pay ((diameter _ B).mono h)

theorem halfLength (flag : Bool) (i : Tally) (w : Word) :
    (halfReply (flag,i,w)).2.length ≤ w.length + 1 := by
  simp only [halfReply, cutLists, List.length_append, List.length_take, List.length_cons,
    List.length_tail, List.length_drop]
  omega

/-- Evaluate either opcode on arbitrary numerical inputs. The padding extent is
already available in unary, while the reversal and swap work on binary words. -/
theorem permutationTarget_realizes {k tag arg t : J → ℕ}
    (K : Realizes s k) (R : Realizes s (fun j => 2 ^ k j))
    (Tag : Realizes s tag) (Arg : Realizes s arg) (T : Realizes s t) :
    Realizes s (fun j => permutationTarget (k j) (tag j) (arg j) (t j)) := by
  let w := fun j => (short (k j) (t j)).reverse
  have W : s.Has w := ((Figure.of_spoken T).write K).ez Easy.reverse
  have low := wordValue W R (fun j => by simpa [w, short_length] using (value_lt (w j)).le)
  have smaller := (Regime.Has.pair (g := fun j => tally (t j)) (f := fun j => tally (2^k j)) T R).ez
    ((Iter.small_easy (X := Unit) (Y := Unit)).compose Iter.negate)
  have selector : s.Has (fun j => decide (2 ^ k j ≤ t j)) := by
    convert smaller using 1
    all_goals try with_reducible_and_instances rfl
    funext j
    by_cases h : t j < 2 ^ k j <;> simp [Iter.small, h, Nat.not_le.mpr, Nat.le_of_not_gt]
  let z := fun j => halfReply (decide (2 ^ k j ≤ t j), tally (arg j), w j)
  have Z : s.Has z := (selector.pair (Regime.Has.pair (g := fun j => tally (arg j)) Arg W)).ez easy_halfReply
  have zdigits : s.Has (fun j => (z j).2.reverse) := (Z.ez Easy.snd).ez Easy.reverse
  have number := wordValue zdigits (R.plus R) (fun j => by
    have h := halfLength (decide (2 ^ k j ≤ t j)) (tally (arg j)) (w j)
    have len : (z j).2.reverse.length ≤ k j + 1 := by simpa [z, w, short_length] using h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) len
    calc
      _ ≤ 2^(z j).2.reverse.length := (value_lt _).le
      _ ≤ 2^(k j + 1) := hpow
      _ = _ := by simp [pow_succ, Nat.mul_two])
  have half := R.select (Realizes.fix 0) (Classified.learn _ (Z.ez Easy.fst))
  have routed := (half.plus number).select T (Arg.below K)
  have result := (low.select T (T.below R)).select (routed.select T (classifiedEq Tag 18))
    (classifiedEq Tag 0)
  convert result using 1
  all_goals try with_reducible_and_instances rfl
  funext j
  by_cases h₀ : tag j = 0 <;> by_cases h₁ : tag j = 18 <;>
    by_cases h₂ : arg j < k j <;> by_cases h₃ : t j < 2 ^ k j <;>
    simp [permutationTarget, z, w, short, h₀, h₁, h₂, h₃, Nat.mod_eq_of_lt]
  rfl

end ShortFourier.AxisWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBlockPermutationQuery
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

noncomputable def packedReply (z : PackedQuery) : Tally :=
  let q := z.2
  tally (packedTarget z.1.length q.2.2.1.length q.2.1.1.1.length q.2.1.1.2.length
    q.2.1.2.1.length q.2.1.2.2.length
    (permutationTarget q.1.1.length q.1.2.1.length q.1.2.2.length) q.2.2.2.length)

theorem packedReply_query (low stride start v a k tag arg index : ℕ) :
    packedReply (packedQuery low stride start v a k tag arg index).val =
      tally (packedTarget low stride start v a (2^k) (permutationTarget k tag arg) index) := by
  simp [packedReply, packedQuery]

variable {m : ℕ} (a c k : Fin m → ℕ) [∀ i, NeZero (a i)]
    (spectator : ∀ i, Spectators a c i ≃ Fin (Fintype.card (Spectators a c i)))
    (har : ∀ i, a i ≤ 2 ^ k i) (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * a i)

/-- Physical address permutation of a single axis-tagged, batch-tagged instruction. -/
noncomputable def opcodeSource (i : Fin m) (j : Fin 15) (tag arg : ℕ) :
    Equiv.Perm (Address a c) :=
  let e := axisLayout a c spectator i
  let route := placedPermutation (hborrow i) j (borrowedPermutation (har i) (opcodePermutation (k i) tag arg))
  (e.trans route).trans e.symm

/-- The decoded gate matrix is the permutation of the actual block addresses. -/
theorem gateMatrix_permutation (i : Fin m) (j : Fin 15) (op : Inst)
    (ht : op.1.length = 0 ∨ op.1.length = 18) :
    gateMatrix a c k spectator har hborrow (i,j,op) =
      (opcodeSource a c k spectator har hborrow i j op.1.length op.2.1.length).toPEquiv.toMatrix := by
  rw [gateMatrix, placedOpcode_matrix (har i) (hborrow i) j op ht]
  ext x y
  simp only [submatrix_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff,
    opcodeSource, Equiv.trans_apply, Equiv.symm_apply_eq]

end ShortFourier.BatchWord

namespace BoxFin

open IntegerMultiplication.Code ShortFourier ShortFourier.BatchWord ShortFourier.AxisWord
  SynchronizedBorrowing SynchronizedBlocks Matrix

variable {K L : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid K L box)
  [∀ i, NeZero (modulus box i)] (b : Fin (box.length / 4))

/-- The literal tape output is the packed source rank of the actual block permutation. -/
theorem blockPermQuery_correct (k : Fin (count b) → ℕ)
    (har : ∀ i, modulus box (axis b i) ≤ 2 ^ k i)
    (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * modulus box (axis b i))
    (t : Fin (count b)) (j : Fin 15) (tag arg : ℕ) (x : BlockAddress (BoxAxis box) b) :
    let a := fun i => modulus box (axis b i)
    let c := fun i => padding box (axis b i)
    packedReply (blockPermQuery hb b k t j tag arg x).val =
      tally (blockAddressRank hb b (opcodeSource a c k (blockSpectators hb b) har hborrow t j tag arg x)).val := by
  dsimp only
  rw [blockPermQuery, packedReply_query]
  apply congrArg tally
  symm
  unfold opcodeSource
  simp only [Equiv.trans_apply]
  rw [blockAxisLayout_inverse]
  obtain ⟨hrow,hcol⟩ := blockAxisLayout_fields hb b t x
  let u := axisLayout (fun i => modulus box (axis b i)) (fun i => padding box (axis b i)) (blockSpectators hb b) t x
  have h := placedOpcode_coordinates (NeZero.pos _) (har t) (hborrow t) j tag arg u
  change FieldSplit.join _ _ (cellCoordinates _).1 (cellCoordinates _).2 = _
  rw [h]
  simp only [packedTarget, cellCoordinates, u, hrow, hcol]

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBlockPermutationTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

/-- Interpret the supplied unary radius as the width of the radix computation.
For a power of two its ceiling logarithm recovers the opcode width. -/
noncomputable def extentReply (z : PackedQuery) : Tally :=
  let q := z.2
  let r := q.2.1.2.2.length
  tally (packedTarget z.1.length q.2.2.1.length q.2.1.1.1.length q.2.1.1.2.length
    q.2.1.2.1.length r (permutationTarget (Nat.clog 2 r) q.1.2.1.length q.1.2.2.length) q.2.2.2.length)

/-- Total polynomial stack program for one lookup, over arbitrary raw headers. -/
theorem extentReply_poly : Poly extentReply := by
  let r (z : PackedQuery) := z.2.2.1.2.2.length
  have R : Realizes input r := field _ (show Easy (fun z : PackedQuery => z.2.2.1.2.2) by fun_prop)
  have K := (Figure.of_spoken R).short_log
  have bound : Realizes input (fun z => 2 * (r z + 1)) := (Realizes.fix 2).times (R.plus (.fix 1))
  have pow : Realizes input (fun z => 2 ^ Nat.clog 2 (r z)) :=
    ((Figure.natural 2).repeated K).pay ((diameter _ bound).mono (fun z => rounded_radius (r z)))
  exact packedTarget_realizes (s := input)
    (field (fun z => z.1) (by fun_prop)) (field (fun z => z.2.2.2.1) (by fun_prop))
    (field (fun z => z.2.2.1.1.1) (by fun_prop)) (field (fun z => z.2.2.1.1.2) (by fun_prop))
    (field (fun z => z.2.2.1.2.1) (by fun_prop)) R (field (fun z => z.2.2.2.2) (by fun_prop))
    (fun _ => permutationTarget_realizes K pow (field (fun z => z.2.1.2.1) (by fun_prop))
      (field (fun z => z.2.1.2.2) (by fun_prop)))

theorem extentReply_valid (q : ValidPackedQuery) : extentReply q.val = packedReply q.val := by
  simp only [extentReply, packedReply, q.property, Nat.clog_pow 2 _ (by decide)]

/-- Full source table in packed address order, with one unary rank per cell. -/
noncomputable def sourceTable (q : TableQuery) : List Tally :=
  (Iter.lineup q.2.1).map fun i => extentReply (setIndex q.1 i)

theorem sourceTable_poly : Poly sourceTable := by
  have update : Easy (fun z : PackedQuery × Tally => setIndex z.1 z.2) := by
    unfold setIndex
    fun_prop
  have h := ((Easy.fst (X := PackedQuery) (Y := Tally × Tally)).poly.pair
    ((Easy.snd.compose Easy.fst).poly.compose Iter.poly_line)).compose
      (Poly.push default [] (update.poly.compose extentReply_poly))
  exact h

/-- Spelling of the full table as paired binary input and output port labels. -/
noncomputable def portTable (q : TableQuery) : Benes.RawTable := CRTTable.wordRows (q.2.2, sourceTable q)

theorem portTable_poly : Poly portTable :=
  ((Easy.snd.poly.sndCompose).pair sourceTable_poly).compose CRTTable.wordRows_poly

@[simp] theorem sourceTable_length (q : TableQuery) : (sourceTable q).length = q.2.1.length := by
  simp [sourceTable]

theorem sourceTable_get (q : TableQuery) (i : ℕ) (hi : i < q.2.1.length) :
    (sourceTable q)[i]'(by simpa using hi) = extentReply (setIndex q.1 (tally i)) := by
  simp [sourceTable, Iter.lineup]

/-- The full identity table for an idle block, with charged volume and width. -/
noncomputable def idlePortTable (q : Tally × Tally) : Benes.RawTable := CRTTable.wordRows (q.2, Iter.lineup q.1)

theorem idlePortTable_poly : Poly idlePortTable :=
  (Easy.snd.poly.pair (Easy.fst.poly.compose Iter.poly_line)).compose CRTTable.wordRows_poly

theorem idlePortTable_represents (w : ℕ) :
    Benes.RawRepresents (Equiv.refl (Fin w → Bool)) (idlePortTable (tally (2^w), tally w)) := by
  have H := CRTTable.wordRows_represents w (Iter.lineup (tally (2^w))) (Equiv.refl _)
    (by simp) (by intro i; simp [Iter.lineup])
  simpa [idlePortTable] using H

/-- These are source queries and destination queries at once: reversal and
the exchange with a stage bit are involutions, as are their placed copies. -/
theorem opcodeSource_inv {m : ℕ} (a c k : Fin m → ℕ) [∀ i, NeZero (a i)]
    (spectator : ∀ i, Spectators a c i ≃ Fin (Fintype.card (Spectators a c i)))
    (har : ∀ i, a i ≤ 2 ^ k i) (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * a i)
    (i : Fin m) (j : Fin 15) (tag arg : ℕ) :
    (opcodeSource a c k spectator har hborrow i j tag arg).symm =
      opcodeSource a c k spectator har hborrow i j tag arg := by
  have U : (opcodePermutation (k i) tag arg).symm = opcodePermutation (k i) tag arg := by
    unfold opcodePermutation
    split_ifs <;> simp
  let u := borrowedPermutation (har i) (opcodePermutation (k i) tag arg)
  have V : u.symm = u := by
    apply Equiv.ext
    intro t
    change auxiliaryLayout (har i) ((opcodePermutation (k i) tag arg).symm ((auxiliaryLayout (har i)).symm t)) = _
    rw [U]
    rfl
  have W : (placedPermutation (b := fiberCount a c i) (c := c i) (hborrow i) j u).symm =
      placedPermutation (hborrow i) j u := by
    rw [placedPermutation, Equiv.Perm.viaFintypeEmbedding, Equiv.Perm.extendDomain_symm, Equiv.prodCongr_symm, V]
    rfl
  let e := axisLayout a c spectator i
  change ((e.trans (placedPermutation _ j u)).trans e.symm).symm = _
  apply Equiv.ext
  intro t
  change e.symm ((placedPermutation (hborrow i) j u).symm (e t)) = e.symm ((placedPermutation _ j u) (e t))
  rw [W]

/-- The literal direct opcode decodes to the permutation used by the complete
port table. This also identifies the slot constructor for dispatcher proofs. -/
theorem decode_opcodeSource {m : ℕ} (a c k : Fin m → ℕ) [∀ i, NeZero (a i)]
    (spectator : ∀ i, Spectators a c i ≃ Fin (Fintype.card (Spectators a c i)))
    (har : ∀ i, a i ≤ 2 ^ k i) (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * a i)
    (bits : Address a c ≃ Fin 2 × Fin (Fintype.card (Address a c)/2)) (he : Even (Fintype.card (Address a c)))
    (i : Fin m) (j : Fin 15) (op : Inst) (ht : op.1.length = 0 ∨ op.1.length = 18) :
    decodeSlot a c k spectator har hborrow bits he (encode (i,j,op),[]) =
      .permutation (opcodeSource a c k spectator har hborrow i j op.1.length op.2.1.length) := by
  let p := opcodePermutation (k i) op.1.length op.2.1.length
  have P := decode_direct_permutation a c k spectator har hborrow bits he (i,j,op) p
    (fixedSlot_permutation (a i) (k i) op ht)
  have M := decode_direct_matrix a c k spectator har hborrow bits he (i,j,op)
    (by change op.1.length ≠ 10; omega)
  rw [P,gateMatrix_permutation a c k spectator har hborrow i j op ht] at M
  rw [P]
  apply congrArg Slot.permutation
  apply Equiv.ext
  intro t
  exact Option.some.inj (congrArg (fun z : PEquiv _ _ => z t) (PEquiv.toMatrix_injective (α := ℂ) M))

end ShortFourier.BatchWord

namespace BoxFin

open IntegerMultiplication.Code ShortFourier ShortFourier.BatchWord ShortFourier.AxisWord SynchronizedBlocks
open SynchronizedBorrowing

variable {K L : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid K L box)
    [∀ i, NeZero (modulus box i)] (b : Fin (box.length / 4))

/-- Scalar header, enumeration length and Beneš port width for one direct block permutation. -/
noncomputable def directTableQuery (k : Fin (count b) → ℕ) (t : Fin (count b)) (j : Fin 15) (tag arg : ℕ) : TableQuery :=
  let n := fiberCount (blockModulus b) (blockPadding b) t
  let d := blockFieldRadix box b
  ((packedQuery (CRT.«prefix» d t) (d t) (first n j) (size n j) (blockModulus b t) (k t) tag arg 0).val,
    tally (2 ^ physicalWidth (box := box) b), tally (physicalWidth (box := box) b))

/-- The generated full unary table contains the physical source of every port. -/
theorem directTable_entry (k : Fin (count b) → ℕ) (har : ∀ i, blockModulus b i ≤ 2 ^ k i)
    (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * blockModulus b i)
    (t : Fin (count b)) (j : Fin 15) (tag arg : ℕ) (x : BlockAddress (BoxAxis box) b) :
    let q := directTableQuery (box := box) b k t j tag arg
    let e := blockBitRank hb b
    (sourceTable q)[(e x).val]? =
      some (tally (e (opcodeSource (blockModulus b) (blockPadding b) k (blockSpectators hb b)
        har hborrow t j tag arg x)).val) := by
  let q := directTableQuery (box := box) b k t j tag arg
  let e := blockBitRank hb b
  have hlen : q.2.1.length = 2 ^ physicalWidth (box := box) b := by simp [q, directTableQuery]
  have hi := (e x).isLt
  have h : (e x).val < q.2.1.length := by simpa only [hlen] using hi
  dsimp only
  rw [List.getElem?_eq_getElem (by rw [sourceTable_length]; exact h), sourceTable_get q _ h]
  change some (extentReply (blockPermQuery hb b k t j tag arg x).val) = _
  rw [extentReply_valid, blockPermQuery_correct hb b k har hborrow]
  rfl

/-- The full source table generated from scalar fields is a duplicate-free
Beneš graph of the block permutation in physical binary address order. -/
theorem directTable_represents (k : Fin (count b) → ℕ) (har : ∀ i, blockModulus b i ≤ 2 ^ k i)
    (hborrow : ∀ i, 2 * 2 ^ k i ≤ 8 * blockModulus b i)
    (t : Fin (count b)) (j : Fin 15) (tag arg : ℕ) :
    let e := (blockBitRank hb b).trans (CRTTable.wordEquiv (physicalWidth b))
    let p := opcodeSource (blockModulus b) (blockPadding b) k (blockSpectators hb b) har hborrow t j tag arg
    Benes.RawRepresents (e.symm.trans (p.trans e))
      (portTable (directTableQuery (box := box) b k t j tag arg)) := by
  let e := blockBitRank hb b
  let w := physicalWidth (box := box) b
  let p := opcodeSource (blockModulus b) (blockPadding b) k (blockSpectators hb b) har hborrow t j tag arg
  let q := directTableQuery (box := box) b k t j tag arg
  have hlen : (sourceTable q).length = 2^w := by simp [q, w, directTableQuery]
  let π := e.symm.trans (p.trans e)
  have h := CRTTable.wordRows_represents w (sourceTable q) π hlen (by
    intro i
    have hentry := directTable_entry hb b k har hborrow t j tag arg (e.symm i)
    change (sourceTable q)[(e (e.symm i)).val]? = some (tally (π i).val) at hentry
    rw [e.apply_symm_apply, List.getElem?_eq_getElem (by rw [hlen]; exact i.isLt)] at hentry
    simpa using congrArg List.length (Option.some.inj hentry))
  exact h

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationDirectory
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

noncomputable abbrev Summary := Tally × Tally × Tally
noncomputable abbrev Live := Summary × AxisFields × Bool × SlotDescriptor
noncomputable abbrev Entry := Tally × Benes.RawTable
noncomputable abbrev Query := Bool × Tally × Tally

theorem num {X : Type} [Codec X] (f : X → Tally) (F : Poly f) :
    Realizes (input X) (fun x => (f x).length) := by
  change Poly (fun x => tally (f x).length)
  simpa only [recover_tally] using F

/-- The dimensions of an actual batch, computed also on a malformed batch field
by reduction modulo the fifteen labels. -/
noncomputable def measures (p : Tally × Tally) : Tally × Tally :=
  let b : Fin 15 := ⟨p.2.length % 15,Nat.mod_lt _ (by decide)⟩
  (tally (first p.1.length b), tally (SynchronizedBorrowing.size p.1.length b))

theorem measures_poly : Poly measures := by
  have B := num (fun p : Tally × Tally => p.1) Easy.fst.poly
  have J := (num (fun p : Tally × Tally => p.2) Easy.snd.poly).rem (.fix 15)
  let b (p : Tally × Tally) : Fin 15 := ⟨p.2.length % 15,Nat.mod_lt _ (by decide)⟩
  exact (Regime.Has.pair (first_realizes (batch := b) B J) (size_realizes (batch := b) B J))

noncomputable def summary (g : Block) : Summary := (width g, volume g, low g)

theorem summary_poly : Poly summary := width_poly.pair (volume_poly.pair low_poly)

noncomputable def unaryPadding (f : AxisFields) : Tally := tally (f.1.2.length - f.1.1.length)

theorem padding_poly : Poly unaryPadding :=
  (num (fun f : AxisFields => f.1.2) (by fun_prop)).minused (num (fun f : AxisFields => f.1.1) (by fun_prop))

/-- All scalar header fields needed for either the direct or the routed opcode.
The same borrowing extent is used on both sides. -/
noncomputable def seeds (p : Live) : TableQuery × ((RoutingTable.Strides × RoutingTable.Dimensions) × Tally) :=
  let g := p.1
  let f := p.2.1
  let z := p.2.2.2
  let b := measures (f.2.2.2,z.1.2.1)
  let shape := (b,f.1.1,f.2.2.1)
  (((f.2.1.1,(f.2.1.2,z.1.2.2.1,z.1.2.2.2.1),shape,f.1.2,[]),g.2.1,g.1),
    (((f.2.1.1,f.1.2),g.2.2),(shape,f.2.2.2,unaryPadding f)),g.1)

theorem seeds_poly : Poly seeds := by
  have H : Poly (fun p : Live => measures (p.2.1.2.2.2,p.2.2.2.1.2.1)) :=
    (show Easy _ by fun_prop).poly.compose measures_poly
  have H' : Poly (fun p : Live => unaryPadding p.2.1) := (show Easy _ by fun_prop).poly.compose padding_poly
  let pack (q : Live × (Tally × Tally) × Tally) : TableQuery × ((RoutingTable.Strides × RoutingTable.Dimensions) × Tally) :=
    let g := q.1.1
    let f := q.1.2.1
    let z := q.1.2.2.2
    let shape := (q.2.1,f.1.1,f.2.2.1)
    (((f.2.1.1,(f.2.1.2,z.1.2.2.1,z.1.2.2.2.1),shape,f.1.2,[]),g.2.1,g.1),
      (((f.2.1.1,f.1.2),g.2.2),(shape,f.2.2.2,q.2.2)),g.1)
  have F : Easy pack := by unfold pack; fun_prop
  exact (Poly.identity.pair (H.pair H')).compose F.poly

/-- For a forward row the matrix reads from its permutation, hence the table
sends to the inverse. Adjoint rows exchange the directed routing tables. -/
noncomputable def liveTable (p : Live) : Benes.RawTable :=
  let z := p.2.2.2
  let h := seeds p
  if z.2.length = 0 then portTable h.1
  else
    let t := RoutingTable.rawRouting h.2
    if z.2.length = 1 then bif p.2.2.1 then t.1 else t.2
    else bif p.2.2.1 then t.2 else t.1

theorem micro_test (n : ℕ) : Poly (fun p : Live => decide (p.2.2.2.2.length = n)) := by
  have E := (show Easy (fun p : Live => (p.2.2.2.2,tally n)) by fun_prop).compose
    (Iter.linked (X := Unit) (Y := Unit))
  simpa using E.poly

theorem liveTable_poly : Poly liveTable := by
  have direct := seeds_poly.fstCompose.compose portTable_poly
  have both := seeds_poly.sndCompose.compose RoutingTable.rawRouting_poly
  have d : Poly (fun p : Live => p.2.2.1) := by fun_prop
  have P := Poly.choose (micro_test 0) direct (Poly.choose (micro_test 1)
    (Poly.choose d both.fstCompose both.sndCompose) (Poly.choose d both.sndCompose both.fstCompose))
  change Poly (fun p => liveTable p)
  simpa only [liveTable,Bool.cond_decide] using P

/-- The local block query receives an optional slot from the physical row.
Unset fields emit the identity graph on the full charged block volume. -/
noncomputable def blockEntry (p : BlockInput) : Entry :=
  (width p.1, match p.2.2 with
    | some z => liveTable (summary p.1,fields (p.1,z.1.1),p.2.1,z)
    | none => idlePortTable (volume p.1,width p.1))

theorem blockEntry_poly : Poly blockEntry := by
  have Z : Easy (fun o : Option SlotDescriptor => o.elim default id) := PhaseTable.easyOption default id Easy.identity
  let z (p : BlockInput) := p.2.2.elim default id
  have V : Poly z := (show Easy (fun p : BlockInput => p.2.2) by fun_prop).poly.compose Z.poly
  have G := (Easy.fst (X := Block) (Y := Bool × Option SlotDescriptor)).poly
  have D : Poly (fun p : BlockInput => p.2.1) := by fun_prop
  have F := (G.pair V.fstCompose.fstCompose).compose fields_poly
  have active := ((G.compose summary_poly).pair (F.pair (D.pair V))).compose liveTable_poly
  have idle := ((G.compose volume_poly).pair (G.compose width_poly)).compose idlePortTable_poly
  have sel : Poly (fun p : BlockInput => p.2.2.elim false (fun _ => true)) :=
    (show Easy (fun p : BlockInput => p.2.2) by fun_prop).poly.compose
      (PhaseTable.easyOption false (fun _ => true) (Easy.const _)).poly
  have P := (G.compose width_poly).pair (Poly.choose sel active idle)
  convert P using 1
  all_goals try with_reducible_and_instances rfl
  funext p
  cases h : p.2.2 <;> simp [blockEntry,h,z]

/-- Prepare one block, bypassing other row kinds with the identity. -/
noncomputable def fromRow (p : Directed × (Tally × Block)) : Entry :=
  blockEntry (p.2.2,p.1.1,if p.1.2.1 = (false,false) then readBlock p.1.2 p.2.1.length else none)

theorem fromRow_poly : Poly fromRow := by
  let h := input (Directed × (Tally × Block))
  have H : h.Has (fun p => p.1.2) := (show Poly (fun p : Directed × (Tally × Block) => p.1.2) by fun_prop)
  have I := num (fun p : Directed × (Tally × Block) => p.2.1) (by fun_prop)
  have R := PhaseTable.readBlockAvailable H I
  have B : Easy (fun c : Bool × Bool => decide (c = (false,false))) := Easy.finite _
  have test : Poly (fun p : Directed × (Tally × Block) => decide (p.1.2.1 = (false,false))) :=
    (show Easy _ by fun_prop).poly.compose B.poly
  have read : Poly (fun p : Directed × (Tally × Block) =>
      if p.1.2.1 = (false,false) then readBlock p.1.2 p.2.1.length else none) := by
    simpa only [Bool.cond_decide] using Poly.choose test R (Code.Poly.const (none : Option SlotDescriptor))
  exact ((show Poly (fun p : Directed × (Tally × Block) => p.2.2) by fun_prop).pair
    ((show Poly (fun p : Directed × (Tally × Block) => p.1.1) by fun_prop).pair read)).compose blockEntry_poly

theorem indexed_poly : Poly indexed :=
  (((Easy.ruler (Easy.identity (X := List Block))).poly.compose Iter.poly_line).pair Poly.identity).compose
    (easy_zip [] ([] : Block)).poly

/-- The low-block-first directory for the selected directed schedule index. -/
noncomputable def directory (q : Query) : List Entry :=
  let r := Iter.pick (default : Directed) (directedPlan (q.1,q.2.1),q.2.2)
  (indexed (groups q.2.1)).map fun g => fromRow (r,g)

theorem directory_poly : Poly directory := by
  have R := ((show Easy (fun q : Query => (q.1,q.2.1)) by fun_prop).poly.compose directedPlan_poly).pair
    (show Poly (fun q : Query => q.2.2) by fun_prop)
  have T := R.compose (Iter.facile (default : Directed)).poly
  have S := (show Poly (fun q : Query => q.2.1) by fun_prop).compose (groups_poly.compose indexed_poly)
  exact (T.pair S).compose (Poly.push default default fromRow_poly)

theorem directory_entry {k : ℕ} (dir : Bool) (s : Fin (directedPlan (dir,tally k)).length)
    (b : Fin ((CoprimeBox.box k).length/4)) :
    let r := (directedPlan (dir,tally k))[s.val]
    (directory (dir,tally k,tally s.val))[b.val]? =
      some (fromRow (r,tally b.val, PermHeader.block (CoprimeBox.box k) b)) := by
  unfold directory
  simp only [Iter.search _ _ _ s.isLt, groups_eq, indexed]
  rw [CRTTable.zipFair_eq_zip]
  rotate_left
  · simp
  rw [List.getElem?_eq_getElem (by simp)]
  simp [Iter.lineup]

/-- All row kinds use the same ordered physical block widths. -/
theorem directory_widths (q : Query) : (directory q).map Prod.fst = (groups q.2.1).map width := by
  unfold directory indexed
  rw [CRTTable.zipFair_eq_zip _ _ _ _ (by simp)]
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_map,List.getElem_zip]
    rfl

end ShortFourier.BatchWord.PermDirectory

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

namespace ShortFourier.BatchWord.PermHeader

open IntegerMultiplication Code Staff Strip Finset BoxFin SynchronizedBlocks

variable {k l : ℕ} {b : List (ℕ × ℕ)} (hb : BoxShape.Valid k l b) (hd : 4 ≤ b.length)
  (j : Fin (b.length/4))

variable [∀ i, NeZero (modulus b i)]

/-- The widths in the actual directed row's permutation directory are exactly
the bit widths needed by the controlled-switch plan. -/
theorem rowWidths {k L : ℕ} (valid : BoxShape.Valid k L (CoprimeBox.box k)) (dir : Bool) (stage : Tally) :
    (PermDirectory.directory (dir,tally k,stage)).map Prod.fst =
      List.ofFn (fun j => tally (physicalWidth (box := CoprimeBox.box k) j)) := by
  rw [PermDirectory.directory_widths, groups_eq,List.map_ofFn]
  simp only [Function.comp_def,width_eq valid]

end ShortFourier.BatchWord.PermHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationActivePorts
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

noncomputable def selectedRows :=
  batch ((List.ofFn (fun u => tally (w u)), tally j), List.ofFn (fun q => tally (sel q).val))

theorem selectedRows_eq (wide : ∀ q, j < w (sel q)) :
    selectedRows w sel j = List.ofFn fun q =>
      ([tally (targetBank w total sel j wide q).val],
        (rest w j (sel q)).map (fun r => tally (position w (sel q) r))) := by
  unfold selectedRows
  rw [show (List.ofFn fun q => tally (sel q).val) = (List.ofFn sel).map (fun x => tally x.val)
    by simp [Function.comp_def], batch_eq,List.map_ofFn]
  apply congrArg List.ofFn
  funext q
  change split (tally j,List.ofFn (fun i => tally (position w (sel q) i))) = _
  rw [split_active _ _ (by simpa using wide q)]
  simp only [targetBank,finitePort_val,List.getElem_ofFn,Prod.mk.injEq,true_and]
  rw [← List.eraseIdx_eq_take_drop_succ,List.ofFn_eq_map,List.eraseIdx_map]
  rfl

theorem batch_targets (wide : ∀ q, j < w (sel q)) :
    ((selectedRows w sel j).map Prod.fst).flatten =
      List.ofFn (fun q => tally (targetBank w total sel j wide q).val) := by
  rw [selectedRows_eq w total sel j wide]
  simp only [List.ofFn_eq_map,List.map_map]
  induction List.finRange b with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem batch_controls (wide : ∀ q, j < w (sel q)) :
    ((selectedRows w sel j).map Prod.snd).flatten =
      List.ofFn (fun i => tally (controlBank w total sel j i).val) := by
  rw [selectedRows_eq w total sel j wide]
  have image : List.ofFn (fun i => tally (controlBank w total sel j i).val) =
      (remaining w sel j).map (fun z => tally (finitePort w total z).val) := by
    rw [← List.ofFn_get (remaining w sel j),List.map_ofFn]
    rfl
  rw [image]
  simp [remaining,List.sigma,List.flatMap,List.ofFn_eq_map,Function.comp_def]

end Benes.FieldDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableNativePlanGeometry
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Distinct natural bit ports for a physical CRT subbatch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable.Native
open IntegerMultiplication Code Benes.FieldDirectory

noncomputable section

theorem externalSlots_eq {d : ℕ} (w : Fin d → ℕ) (n : ℕ) :
    levelPositions w (List.finRange d) n =
      (externalSlots w n).map fun p => tally (fieldPosition w (List.finRange d) p.1 p.2) := by
  simp [levelPositions,selectionPositions,externalSlots,List.sigma,List.map_flatMap,List.ofFn_eq_map,
    List.map_map,Function.comp_def]

end
end CRTTable.Native

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableRelocate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transporting a CRT header to a prepared prefix and a selected batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication.Code

noncomputable def remapPositions (x : List Tally × List Tally) : List Tally :=
  polyPush (Iter.pick ([] : Tally)) x

theorem remapPositions_poly : Poly remapPositions :=
  Poly.push [] [] (Iter.facile ([] : Tally)).poly

noncomputable def remapBlock (p : List Tally × Benes.BlockPlan TargetTag) : Benes.BlockPlan TargetTag :=
  (p.2.1,p.2.2.1,remapPositions (p.1,p.2.2.2))

theorem remapBlock_poly : Poly remapBlock := by
  let X := List Tally × Benes.BlockPlan TargetTag
  have f := (show Poly (fun p : X => (p.1,p.2.2.2)) by fun_prop).compose remapPositions_poly
  exact (show Poly (fun p : X => p.2.1) by fun_prop).pair
    ((show Poly (fun p : X => p.2.2.1) by fun_prop).pair f)

noncomputable def emptyBlock : Benes.BlockPlan TargetTag := ((([],[]),false,[],[]),[],[])

/-- The first list supplies new bit locations indexed by natural bit position.
The second supplies natural block numbers in the order of the prepared slots.
All reads and writes operate on the serialized tables. -/
noncomputable def relocate (p : Benes.BatchPlan TargetTag × List Tally × List Tally) : Benes.BatchPlan TargetTag :=
  let chosen := polyPush (Iter.pick emptyBlock) (p.1.2,p.2.2)
  ((p.1.1.1,p.1.1.2.1,remapPositions (p.2.1,p.1.1.2.2)),polyPush remapBlock (p.2.1,chosen))

theorem relocate_poly : Poly relocate := by
  let X := Benes.BatchPlan TargetTag × List Tally × List Tally
  have picked := (show Poly (fun p : X => (p.1.2,p.2.2)) by fun_prop).compose
    (Poly.push [] [] (Iter.facile emptyBlock).poly)
  have positions := (show Poly (fun p : X => (p.2.1,p.1.1.2.2)) by fun_prop).compose remapPositions_poly
  have blocks := ((show Poly (fun p : X => p.2.1) by fun_prop).pair picked).compose
    (Poly.push [] emptyBlock remapBlock_poly)
  exact ((show Poly (fun p : X => p.1.1.1) by fun_prop).pair
    ((show Poly (fun p : X => p.1.1.2.1) by fun_prop).pair positions)).pair blocks

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePrepared
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The CRT queries of a prepared physical Beneš stage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication IntegerMultiplication.Code

noncomputable abbrev PreparedSeed := HeaderSeed × List Tally × List Tally

/-- Compute the complete natural plan before selecting the physical batch and
transporting the bit positions to the prepared prefix. -/
noncomputable def preparedPlan (p : PreparedSeed) := relocate (stageHeader p.1,p.2)

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableNativePlan
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the native masked-XOR directory for a CRT subbatch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable.Native
open IntegerMultiplication Code Strip
open Controlled PermutationLayout

/-- Stage, low reserve and guard stride, address width, and selected target ordinals. -/
noncomputable abbrev Seed := HeaderSeed × (Tally × Tally) × Tally × List Tally

/-- Switch ports in the numbering of the original little-endian tape address. -/
noncomputable def naturalPlan (x : Seed) :=
  preparedPlan (x.1,(Iter.lineup x.2.2.1).reverse,x.2.2.2)

noncomputable def banks (p : Benes.BatchPlan TargetTag) : List Tally × List Tally :=
  let fields := polyPush Benes.FieldDirectory.split (p.1.2.1,p.2.map (fun z => z.2.2))
  ((fields.map Prod.fst).flatten,p.1.2.2 ++ (fields.map Prod.snd).flatten)

theorem banks_poly : Poly banks := by
  have rows := (show Poly (fun p : Benes.BatchPlan TargetTag => p.2) by fun_prop).compose
    (Poly.maps _ (show Poly (fun z : Benes.BlockPlan TargetTag => z.2.2) by fun_prop))
  have fx := ((show Poly (fun p : Benes.BatchPlan TargetTag => p.1.2.1) by fun_prop).pair rows).compose
    (Poly.push [] [] Benes.FieldDirectory.split_easy.poly)
  have a := fx.compose (Poly.maps _ (Easy.fst (X := List Tally) (Y := List Tally)).poly) |>.compose Easy.flatten.poly
  have b := fx.compose (Poly.maps _ (Easy.snd (X := List Tally) (Y := List Tally)).poly) |>.compose Easy.flatten.poly
  exact a.pair (((show Poly (fun p : Benes.BatchPlan TargetTag => p.1.2.2) by fun_prop).pair b).compose Easy.append.poly)

/-- Both reflected permutations, and the prepared prefix offsets indexed in
the native record's little-endian numbering. -/
noncomputable def placement (x : Seed) :=
  directory (x.2.2.1,x.2.1,banks (naturalPlan x))

/-- Both direction tables and the CRT-specific query program normalized to
the fixed high prefix of the prepared row. -/
noncomputable def prepare (x : Seed) :=
  let p := placement x
  (p.1,preparedPlan (x.1,p.2.reverse,x.2.2.2))

noncomputable def rowMask (p : Benes.BatchPlan TargetTag × List Bool) : List Bool :=
  (Benes.buildBatch targetWordRows p).map Benes.queryBit

end CRTTable.Native

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableNativePlanSpec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the emitted CRT staging directory -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable.Native
open IntegerMultiplication Code Benes.FieldDirectory Controlled Controlled.PermutationLayout

variable {box : List (ℕ × ℕ)} {k L b n : ℕ} (hb : BoxShape.Valid k L box)

variable (sel : Fin b → Fin (targetOrder box.length n).length) (side inv : Bool) (j G low : ℕ)

noncomputable def model (lift : Fin k → ℕ) : Benes.BatchPlan TargetTag :=
  let a := BoxFin.modulus box
  let w := axisWidth box
  Benes.makePlan side j
    ((externalSlots w n).map fun e => tally (lift (finite hb e.1 e.2))) (w ∘ Chosen sel)
    (fun q => tagAt a w n (targetRank _ _ (sel q)).1.val (targetRank _ _ (sel q)).2.val inv)
    (fun q i => lift (finite hb (Chosen sel q) i))

end CRTTable.Native

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PermutationLayoutMask
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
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

noncomputable def prefixWord (y : Block 2 (maskWidth p b G low)) : Block 2 p :=
  ((flatSpan p (cap b (G-1) 0) 0 low).cast.symm y).1

/-- The physical bit addressed by `targetPos q` reads control `q`. -/
theorem mask_target (pos : 0 < G) (fit : low+2*((b+1)*G)+c ≤ maskWidth p b G low)
    (control : Block 2 p → Fin b → Bool) (y : Block 2 (maskWidth p b G low)) (q : Fin b) :
    (least (flatMask (H := G-1) p 0 low control y))[(targetPos pos fit q).val]? =
      (least y)[(targetPos pos fit q).val]?.map
        (fun d => maskDigit (Bool.xor (title d) (control (prefixWord y) q))) := by
  have ht := flatMask_slot (H := G-1) p 0 low control y (targetPos pos fit q).val
  dsimp only at ht
  have den : G-1+1 = G := Nat.sub_add_cancel pos
  have posEq : (targetPos pos fit q).val = low+(b+1)*G+q.rev.val*G := offset_rev q
  have li : low + (b+1)*G ≤ (targetPos pos fit q).val := posEq ▸ Nat.le_add_right _ _
  have subtract : (targetPos pos fit q).val - (low+(b+1)*G) = q.rev.val*G := by rw [posEq]; omega
  simpa only [guard_width b G pos, Nat.add_zero, den, subtract, Nat.mul_div_cancel _ pos, Nat.mul_mod_left,
    li, q.rev.isLt, and_self, dite_true, Fin.eta, Fin.rev_rev, prefixWord] using ht

/-- A physical bit outside all the prescribed target addresses keeps its previous value. -/
theorem mask_other (pos : 0 < G) (fit : low+2*((b+1)*G)+c ≤ maskWidth p b G low)
    (control : Block 2 p → Fin b → Bool) (y : Block 2 (maskWidth p b G low))
    (j : Fin (maskWidth p b G low)) (other : ∀ q, j ≠ targetPos pos fit q) :
    (least (flatMask (H := G-1) p 0 low control y))[j.val]? = (least y)[j.val]? := by
  have ht := flatMask_slot (H := G-1) p 0 low control y j.val
  dsimp only at ht
  have den : G-1+1 = G := Nat.sub_add_cancel pos
  have absent : ¬ (low+(b+1)*G ≤ j.val ∧
      (j.val - (low+(b+1)*G))/G < b ∧ (j.val - (low+(b+1)*G))%G = 0) := by
    rintro ⟨hle,hi,hm⟩
    let n := j.val - (low+(b+1)*G)
    let t : Fin b := ⟨n/G,hi⟩
    apply other t.rev
    apply Fin.ext
    change j.val = targetOffset b G low t.rev.val
    rw [offset_rev t.rev,Fin.rev_rev]
    have split := Nat.mod_add_div n G
    change n%G = 0 at hm
    rw [hm,Nat.zero_add,Nat.mul_comm] at split
    change j.val = low+(b+1)*G+(n/G)*G
    rw [split]
    dsimp [n]
    omega
  simpa only [guard_width b G pos, Nat.add_zero, den, absent, dite_false] using ht

end
end Controlled.PermutationLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PermutationLayoutConjugate
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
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

noncomputable def naturalStage (π : Equiv.Perm (Fin (maskWidth p b G low))) (control : Block 2 p → Fin b → Bool)
    (w : Block 2 (maskWidth p b G low)) :=
  (permuteNative π).symm (flatMask (H:=G-1) p 0 low control (permuteNative π w))

variable (pos : 0<G) (fit : low+2*((b+1)*G)+c ≤ maskWidth p b G low)
  (π : Equiv.Perm (Fin (maskWidth p b G low))) (control : Block 2 p → Fin b → Bool)
  (w : Block 2 (maskWidth p b G low))

/-- Cyclically moving all original bits into and out of the prepared coordinates
preserves their identities. Only the target ports undergo the prefix-directed XOR. -/
theorem natural_target (q : Fin b) :
    prefixBit (naturalStage π control w) (π (targetPos pos fit q)) =
      (prefixBit w (π (targetPos pos fit q)) ^^ control (prefixWord (permuteNative π w)) q) := by
  rw [naturalStage,backward_bit,Equiv.symm_apply_apply,← forward_bit]
  let y := permuteNative π w
  let j := targetPos pos fit q
  have eq := mask_target pos fit control y q
  have ht (v : Block 2 (maskWidth p b G low)) : j.val < (least v).length := by simp
  rw [List.getElem?_eq_getElem (ht _),List.getElem?_eq_getElem (ht y),Option.map_some] at eq
  have dig (v : Bool) : title (maskDigit v) = v := by cases v <;> rfl
  exact (congrArg title (Option.some.inj eq)).trans (dig _)

theorem natural_other (j : Fin (maskWidth p b G low))
    (untouched : ∀ q : Fin b, j ≠ π (targetPos pos fit q)) :
    prefixBit (naturalStage π control w) j = prefixBit w j := by
  rw [naturalStage,backward_bit]
  have outside (q : Fin b) : π.symm j ≠ targetPos pos fit q :=
    fun h => untouched q (by simpa only [Equiv.apply_symm_apply] using congrArg π h)
  let y := permuteNative π w
  have h := mask_other pos fit control y (π.symm j) outside
  have ht (v : Block 2 (maskWidth p b G low)) : (π.symm j).val < (least v).length := by simp
  rw [List.getElem?_eq_getElem (ht _),List.getElem?_eq_getElem (ht y)] at h
  have eq := congrArg title (Option.some.inj h)
  exact eq.trans ((forward_bit π w (π.symm j)).trans (by rw [Equiv.apply_symm_apply]))

/-- The local prefix port actually read by the control program observes the
corresponding original physical bit before the placement permutation. -/
theorem prefix_source (j : Fin c) :
    prefixBit (prefixWord (permuteNative π w)) (prefixIndex pos fit j) =
      prefixBit w (π (controlPos fit j)) := by
  rw [prefixWord,flatPrefixPort_bit,forward_bit]
  congr 2
  apply Fin.ext
  simp [flatPrefixPort,controlPos,controlOffset,prefixIndex,guard_width b G pos]
  omega

end
end Controlled.PermutationLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationQuery
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length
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

theorem relative_read (pos : 0<G) (fit : low+2*((b+1)*G)+c ≤ maskWidth p b G low)
    (π : Equiv.Perm (Fin (maskWidth p b G low))) (w : Block 2 (maskWidth p b G low))
    (i : Fin c) :
    Benes.prefixBit (List.ofFn (Controlled.prefixBit (prefixWord (PositionProgram.permuteNative π w))),
      tally (offset π G low b (π (controlPos fit i)))) =
        Controlled.prefixBit w (π (controlPos fit i)) := by
  have e : offset π G low b (π (controlPos fit i)) = (prefixIndex pos fit i).val := by
    simp [PermutationLayout.offset,controlPos,controlOffset,prefixIndex]
  rw [e,listBit,prefix_source]

/-- A whole local switch query can use a dummy bit at its target. Every other
input to the switch is read from its assigned location in the prefix. -/
theorem relocated_query (pos : 0<G) (fit : low+2*((b+1)*G)+c ≤ maskWidth p b G low)
    (π : Equiv.Perm (Fin (maskWidth p b G low))) (port : Fin d → Fin (maskWidth p b G low))
    {f : Equiv.Perm (Word d)} {t : RawTable} (rep : RawRepresents f t)
    (side : Bool) (j : Fin d)
    (cover : ∀ i : Fin d, i ≠ j → ∃ a : Fin c, π (controlPos fit a) = port i)
    (w : Block 2 (maskWidth p b G low)) :
    let codes := List.ofFn (Controlled.prefixBit (prefixWord (PositionProgram.permuteNative π w)))
    let read := prefixWordAt (fun i => offset π G low b (port i)) codes
    let v := fun i => Controlled.prefixBit w (port i)
    let flag := rawSetting t j.val (List.ofFn v)
    queryBit (query d t side j.val read) = (if side then flag.2 else flag.1) := by
  intro codes read v flag
  have eq : read = Function.update v j (read j) := by
    funext i
    by_cases he : i=j
    · subst i; simp
    obtain ⟨a,ha⟩ := cover i he
    rw [Function.update_of_ne he]
    change Benes.prefixBit (_,tally (offset π G low b (port i))) = Controlled.prefixBit w (port i)
    rw [← ha]
    exact relative_read pos fit π w a
  change switchBit (generateTables (tally d,t),side,tally j.val,List.ofFn read) = _
  rw [switchBit_generated rep,if_pos j.isLt,eq,rawSetting_update]

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableNativePlanReads
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the prepared native row at the actual padded record address -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable.Native
open IntegerMultiplication Code Adic Controlled Controlled.PermutationLayout

noncomputable section

variable {A b G low n L : ℕ} {box : List (ℕ × ℕ)}
    (hb : BoxShape.Valid (maskWidth A b G low) L box)
    [∀ g, NeZero (BoxFin.modulus box g)]

/-- Physical CRT axis value of the indicated tape record. -/
noncomputable abbrev address (x : Block 2 (maskWidth A b G low)) :=
  (BoxFin.recordIndex hb).symm (flatAddress 2 _ x)

include hb in
omit [∀ g, NeZero (BoxFin.modulus box g)] in
theorem fitAxis (g : Fin box.length) : BoxFin.modulus box g ≤ 2^(axisWidth box g) :=
  (hb.axisBounds _ (List.get_mem box g)).2.2.2

noncomputable abbrev localWord (x : Block 2 (maskWidth A b G low)) (g : Fin box.length) :=
  wordEquiv (axisWidth box g) (axisNumber (fitAxis hb g) (address hb x g))

theorem originalPort (x : Block 2 (maskWidth A b G low)) (g : Fin box.length) (i : Fin (axisWidth box g)) :
    Controlled.prefixBit x (finite hb g i) = localWord hb x g i := by
  have e := boxRecord_port hb (flatAddress 2 _ x) g i
  rw [complement hb] at e
  exact (by simpa only [Equiv.symm_apply_apply] using
    Controlled.prefixBit_address (flatAddress 2 _ x) (finite hb g i) :
      Controlled.prefixBit x (finite hb g i) = (flatAddress 2 _ x).val.testBit (finite hb g i).val) |>.trans e.symm

variable (sel : Fin b → Fin (targetOrder box.length n).length) (j : ℕ)
  (pos : 0<G)
  (fit : low+2*((b+1)*G)+(controlSlots (axisWidth box) sel j).length ≤ maskWidth A b G low)
  (π : Equiv.Perm (Fin (maskWidth A b G low)))
  (place : ∀ i, π (controlPos fit i) = controls _ (total hb) sel j i)

noncomputable abbrev prefixCode (x : Block 2 (maskWidth A b G low)) :=
  List.ofFn (Controlled.prefixBit (prefixWord (PositionProgram.permuteNative π x)))

include pos place in
/-- Every port contributing to an external or local control is read from
its computed prefix coordinate after the address permutation. -/
theorem readPort (x : Block 2 (maskWidth A b G low)) {p : Port (axisWidth box)}
    (hp : p ∈ controlSlots (axisWidth box) sel j) :
    Benes.prefixBit (prefixCode π x,tally (offset π G low b (finite hb p.1 p.2))) =
      localWord hb x p.1 p.2 := by
  obtain ⟨i,hi⟩ := controls_covers _ (total hb) sel j hp
  have h : π (controlPos fit i) = finite hb p.1 p.2 := (place i).trans hi
  have off : offset π G low b (finite hb p.1 p.2) = (prefixIndex pos fit i).val := by
    rw [← h]
    simp [PermutationLayout.offset,controlPos,controlOffset,prefixIndex]
  rw [off]
  exact ((Iter.entry (Controlled.prefixBit (prefixWord (PositionProgram.permuteNative π x)))
    (prefixIndex pos fit i) false).trans (prefix_source pos fit π x i)).trans
      ((congrArg (Controlled.prefixBit x) h).trans (originalPort hb x p.1 p.2))

include pos place in
/-- The complete MSF control string recovered from the prepared prefix
is precisely the input to the CRT table program on the original record. -/
theorem readExternal (x : Block 2 (maskWidth A b G low)) :
    Benes.prefixBits (prefixCode π x,(externalSlots (axisWidth box) n).map
      (fun p => tally (offset π G low b (finite hb p.1 p.2)))) =
      packedControl n (List.finRange box.length)
        (addressField (BoxFin.modulus box) (axisWidth box) (fun _ => id) (address hb x)) := by
  let w := axisWidth box
  let all := CRTTree.controls n (List.finRange box.length)
  let atPos (g : Fin box.length) (i : Fin (w g)) := offset π G low b (finite hb g i)
  have shape : ((externalSlots w n).map (fun p => tally (atPos p.1 p.2))) =
      selectionPositions w atPos all := by
    simp [externalSlots,selectionPositions,List.sigma,List.map_flatMap,List.ofFn_eq_map,
      List.map_map,Function.comp_def,all]
  change Benes.prefixBits (_, (externalSlots w n).map (fun p => tally (atPos p.1 p.2))) = _
  rw [shape]
  apply prefixBits_selectionPositions
  intro g hg
  have words : Benes.prefixWordAt (atPos g) (prefixCode π x) = localWord hb x g := by
    funext i
    apply readPort hb sel j pos fit π place x (p := ⟨g,i⟩)
    exact List.mem_append_left _ ((externalSlots_mem _).mpr ((mem_controls_iff_external _ _ g).mp hg))
  rw [words,localWord,ofFn_wordEquiv]
  exact congrArg (fun s => (Bits.phrase (w g) s).reverse) (axisNumber_val (fitAxis hb g) (address hb x g))


noncomputable abbrev nativeTable (inv : Bool) (x : Block 2 (maskWidth A b G low)) (r : TargetIndex box.length n) :=
  packedTables _ _ (fitAxis hb) n inv ((packAddress _ _ (fitAxis hb) n (address hb x)).1) r

theorem nativeTable_eq (inv : Bool) (x : Block 2 (maskWidth A b G low))
    (r : TargetIndex box.length n) :
    targetWordRows (tagAt (BoxFin.modulus box) (axisWidth box) n r.1.val r.2.val inv,
      packedControl n (List.finRange box.length)
        (addressField (BoxFin.modulus box) (axisWidth box) (fun _ => id) (address hb x))) = nativeTable hb inv x r := by
  let a := BoxFin.modulus box
  let w := axisWidth box
  let y := address hb x
  let e := (packAddress a w (fitAxis hb) n y).1
  apply congrArg (fun bits => targetWordRows (tagAt a w n r.1.val r.2.val inv,bits))
  unfold packedControl packFields
  apply List.flatMap_congr
  intro g hg
  have he := (mem_controls_iff_external _ _ g).mp (List.mem_reverse.mp hg)
  have hv : representative a w (fitAxis hb) n e g = y g :=
    representative_external a w (fitAxis hb) n e ⟨g,he⟩
  exact congrArg (fun z => (Bits.phrase (w g) (coordinate id z)).reverse) hv.symm

/-- The switch vector controlled by the original record and the true raw
tables of the simultaneous CRT shear. -/
noncomputable def flags (inv side : Bool) (x : Block 2 (maskWidth A b G low)) (q : Fin b) : Bool :=
  let raw := nativeTable hb inv x (targetRank _ _ (sel q))
  let s := Benes.rawSetting raw j (List.ofFn (localWord hb x (Chosen sel q)))
  if side then s.2 else s.1

include pos place in
/-- The entire row mask emitted by the native physical program agrees with
the switch settings of the padded CRT, even though target bits are omitted
from the prepared prefix. -/
theorem mask_spec (hn : n < Nat.clog 2 box.length)
    (wide : ∀ q, j < axisWidth box (Chosen sel q)) (inv side : Bool)
    (x : Block 2 (maskWidth A b G low)) :
    rowMask (model hb sel side inv j (offset π G low b),prefixCode π x) =
      List.ofFn (flags hb sel j inv side x) := by
  simp only [rowMask,model,Benes.buildBatch_plan,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext q
  rw [readExternal hb sel j pos fit π place x, nativeTable_eq hb inv x (targetRank _ _ (sel q))]
  let r := targetRank _ _ (sel q)
  let g := Chosen sel q
  let s : Fin (axisWidth box g) := ⟨j,wide q⟩
  have covers (i : Fin (axisWidth box g)) (hi : i ≠ s) :
      ∃ a, π (controlPos fit a) = finite hb g i := by
    have hm : (⟨g,i⟩ : Port (axisWidth box)) ∈ localSlots (axisWidth box) sel j := by
      apply (localSlots_mem _ _ _).mpr
      exact ⟨⟨q,rfl⟩,fun h => hi (Fin.ext h)⟩
    obtain ⟨i,he⟩ := controls_covers _ (total hb) sel j (List.mem_append_right _ hm)
    exact ⟨i,(place i).trans he⟩
  have cert := packedTables_represents _ _ (fitAxis hb) (fun g => axis_half_full hb (List.get_mem box g))
    (BoxFin.pairwise hb) n hn inv ((packAddress _ _ (fitAxis hb) n (address hb x)).1) r
  have output := Benes.PackedBatchHeader.relocated_query pos fit π (finite hb g) cert side s covers x
  dsimp only at output
  change Benes.queryBit _ = _
  refine output.trans ?_
  have word : (fun i => Controlled.prefixBit x (finite hb g i)) = localWord hb x g :=
    funext (originalPort hb x g)
  rw [word]
  rfl

end
end CRTTable.Native

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableNativePlanAction
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The native masked XOR acting on the original padded CRT records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable.Native
open IntegerMultiplication Code Adic Controlled Controlled.PermutationLayout

noncomputable section

variable {A b G low n L : ℕ} {box : List (ℕ × ℕ)}
    (hb : BoxShape.Valid (maskWidth A b G low) L box)
    [∀ g, NeZero (BoxFin.modulus box g)]
    (sel : Fin b → Fin (targetOrder box.length n).length) (j : ℕ)
    (pos : 0<G)
    (fit : low+2*((b+1)*G)+(controlSlots (axisWidth box) sel j).length ≤ maskWidth A b G low)
    (π : Equiv.Perm (Fin (maskWidth A b G low)))

/-- The per-row controller of the native masked-XOR machine. -/
noncomputable def ctrl (side inv : Bool) (z : Block 2 A) (q : Fin b) : Bool :=
  (rowMask (model hb sel side inv j (offset π G low b), List.ofFn (Controlled.prefixBit z)))[q.val]?.getD false

omit [∀ g, NeZero (BoxFin.modulus box g)] in
theorem ctrl_word (side inv : Bool) (z : Block 2 A) :
    rowMask (model hb sel side inv j (offset π G low b),List.ofFn (Controlled.prefixBit z)) =
      List.ofFn (ctrl hb sel j π side inv z) := by
  unfold ctrl rowMask model
  simp only [Benes.buildBatch_plan,List.map_ofFn,Function.comp_def]
  simp

noncomputable def view : Block 2 (maskWidth A b G low) ≃ Packed (BoxFin.modulus box) (axisWidth box) n :=
  ((flatAddress 2 _).trans (BoxFin.recordIndex hb).symm).trans (packAddress _ _ (fitAxis hb) n)

/-- The permutation of tensor addresses that the stage is intended to execute. -/
noncomputable def subbatch (which : TargetIndex box.length n → ℕ) (batch : ℕ) (side inv : Bool) :=
  Benes.batchStage which (fun r => axisWidth box (targetAxis _ _ r))
    (packedTables _ _ (fitAxis hb) n inv) (side,j) batch

variable (which : TargetIndex box.length n → ℕ) (batch : ℕ) (side inv : Bool)
    (hn : n < Nat.clog 2 box.length) (wide : ∀ q, j < axisWidth box (Chosen sel q))
    (selected : ∀ q, which (targetRank _ _ (sel q)) = batch)
    (complete : ∀ r, which r = batch → j < axisWidth box (targetAxis _ _ r) →
      ∃ q, targetRank _ _ (sel q) = r)
    (placed : ∀ q, π (targetPos pos fit q) = targets _ (total hb) sel j wide q)
    (place : ∀ i, π (controlPos fit i) = controls _ (total hb) sel j i)

include hn wide selected complete placed place in
/-- A physical position permutation, the row mask and the inverse position
permutation together implement exactly the selected CRT Beneš subbatch. -/
theorem execute (x : Block 2 (maskWidth A b G low)) :
    view (n:=n) hb (naturalStage π (ctrl hb sel j π side inv) x) =
      subbatch hb j which batch side inv (view hb x) := by
  let w := axisWidth box
  let c := ctrl hb sel j π side inv
  let y := naturalStage π c x
  have stable (g : Fin box.length) (i : Fin (w g))
      (off : ∀ q, finite hb g i ≠ targets _ (total hb) sel j wide q) :
      localWord hb y g i = localWord hb x g i := by
    rw [← originalPort hb y, ← originalPort hb x]
    exact natural_other pos fit π c x _ fun q => (placed q).symm ▸ off q
  apply Prod.ext
  · funext g
    change address hb y g.val = address hb x g.val
    apply (axisNumber (fitAxis hb g.val)).injective
    apply (wordEquiv (w g.val)).injective
    funext i
    apply stable
    intro q h
    have eq := congrArg Sigma.fst ((Benes.FieldDirectory.finitePort _ (total hb)).injective h)
    exact g.property ⟨targetRank _ _ (sel q), eq.symm⟩
  · funext r i
    rw [subbatch,Benes.batchStage_bit]
    by_cases h : which r = batch ∧ j = i.val
    · obtain ⟨q,rfl⟩ := complete r h.1 (h.2.symm ▸ i.isLt)
      rw [ite_eq_left h]
      have hri : i = ⟨j,wide q⟩ := Fin.ext h.2.symm
      have pslot : π (targetPos pos fit q) = finite hb (Chosen sel q) i := by
        rw [hri]
        exact placed q
      have bit := natural_target pos fit π c x q
      rw [pslot,originalPort hb,originalPort hb] at bit
      have mask := mask_spec hb sel j pos fit π place hn wide inv side x
      have flag := congrArg (fun l : List Bool => l[q.val]?.getD false) mask
      simp only [List.getElem?_ofFn,Fin.is_lt,↓reduceDIte,Option.getD_some] at flag
      change c _ q = flags hb sel j inv side x q at flag
      rw [flag] at bit
      exact bit
    · rw [ite_eq_right h]
      apply stable
      intro q he
      have eq := (Benes.FieldDirectory.finitePort _ (total hb)).injective he
      have hs := targetAxis_injective box.length n (congrArg Sigma.fst eq)
      have hi := congrArg (fun p : Port w => p.2.val) eq
      exact h ⟨hs ▸ selected q,hi.symm⟩


include hn wide selected complete placed place in
/-- Pulling an arbitrary record array through the physical XOR is exactly its
scatter by the selected CRT subbatch. The switch is its own inverse. -/
theorem execute_scatter {V : Type*}
    (v : Packed (BoxFin.modulus box) (axisWidth box) n → V) (x : Block 2 (maskWidth A b G low)) :
    v (view hb (naturalStage π (ctrl hb sel j π side inv) x)) =
      Benes.scatter (subbatch hb j which batch side inv) v (view hb x) := by
  rw [execute hb sel j pos fit π which batch side inv hn wide selected complete placed place x]
  change v (subbatch hb j which batch side inv (view hb x)) = v ((subbatch hb j which batch side inv).symm (view hb x))
  exact congrArg (fun e : Equiv.Perm (Packed (BoxFin.modulus box) (axisWidth box) n) => v (e (view hb x)))
    (Benes.batchStage_selfInverse which _ _ (side,j) batch).symm

end
end CRTTable.Native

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

noncomputable abbrev tail (i : I) := (threads (line b (f i)) ord).cart
  ((Dims.layout (G i)).cart ((threads (line b (f i)) ord).cart (Dims.layout (B i))))

end BatchFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineProject
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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

namespace Geometry

theorem bitSize (g : Geometry) (x : Pin g.field) :
    (send (born ((layout g.field).index x).val)).count ≤ g.bits := by
  change size (born _) ≤ _
  rw [size_word]
  have c : ((layout g.field).index x).val ≤ room g.field := by
    simpa only [Dims.space] using ((layout g.field).index x).isLt.le
  have a := Carry.depth ((layout g.field).index x).val
  have b := Nat.clog_monotone 2 c
  unfold bits
  omega

theorem carries : Carries (fun g : Geometry => (g.budget : ℝ))
    (fun g => send g.desc) result := by
  let P (g : Geometry) := layout g.pre
  let H (g : Geometry) := layout g.field
  let B (g : Geometry) := layout g.post
  have pp (g : Geometry) : 1 ≤ (P g).count := by rw [show (P g).count = room g.pre from Dims.space _]; exact wide _ g.preSolid
  have ph (g : Geometry) : 1 ≤ (H g).count := by rw [show (H g).count = room g.field from Dims.space _]; exact wide _ g.fieldSolid
  have pb (g : Geometry) : 1 ≤ (B g).count := by rw [show (B g).count = room g.post from Dims.space _]; exact wide _ g.postSolid
  have rp := ruler Geometry.pre Geometry.preSolid ⟨_,Easy.fst, fun _ => rfl⟩ (fun g => (counts g).1)
  have rh := ruler Geometry.field Geometry.fieldSolid ⟨_, Easy.snd.compose Easy.fst, fun _ => rfl⟩
    (fun g => (counts g).2.1)
  have rb := ruler Geometry.post Geometry.postSolid ⟨_, Easy.snd.compose Easy.snd, fun _ => rfl⟩
    (fun g => (counts g).2.2)
  let val (g : Geometry) (x : Pin g.field) := send (born ((H g).index x).val)
  have ranks := binaryRanks H rh (fun g => by
    exact_mod_cast (show ((H g).count+1)^2 ≤ g.budget by
      unfold budget
      simp only [H,Dims.space]
      omega))
  have full (g : Geometry) : (P g).count * ((H g).count * ((B g).count * (g.bits+2))) ≤ g.budget := by
    have a : g.rows.count * (g.bits+2) ≤ g.budget := by unfold budget; omega
    simpa only [rows,Board,Series.count_cart,P,H,B,Nat.mul_assoc] using a
  have r := appendCopies H B val bits bitSize ph pb rh rb ranks (fun g => by
    exact_mod_cast (Nat.le_mul_of_pos_left _ (pp g)).trans (full g))
  apply prepend P (fun g => (H g).cart (B g)) (fun g x => val g x.1) bits
    (fun g x => bitSize _ x.1) pp (fun g => by rw [Series.count_cart]; exact Nat.mul_pos (ph g) (pb g))
    rp r
  intro g
  rw [Series.count_cart,Nat.mul_assoc (H g).count]
  exact_mod_cast full g

end Geometry
end AffineAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineClass
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.values_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

namespace Comparison

theorem contract : ∃ d, Carries (fun z : Comparison => (budget d z : ℝ)) (fun z => send z.desc) result := by
  obtain ⟨u,⟨d,C,hcost⟩,inspectRun⟩ := inspect_poly
  refine ⟨d,?_⟩
  let w (z : Comparison) : ℝ := budget d z
  let rows (z : Comparison) := z.first.rows
  let cell (z : Comparison) := z.heightBound + (z.heightBound+1)^d + 2
  have big (z : Comparison) : ((rows z).count+1)*cell z ≤ budget d z := by dsimp [budget,cell,rows]; omega
  have pc (z : Comparison) : 1 ≤ cell z := by dsimp [cell]; omega
  have pos (z : Comparison) : 1 ≤ w z := by dsimp only [w]; exact_mod_cast (show 1 ≤ budget d z by unfold budget; omega)
  have vol : Volume w (fun z => send z.desc) := by
    refine ⟨1,fun z => ?_⟩
    simp only [Nat.cast_one,one_mul,w]
    exact_mod_cast (show size z.desc ≤ budget d z by unfold budget; omega)
  have get1 : Easy (fun p : InterchangeAffineMask.Header Word × Triple × Triple => p.2.1) := by fun_prop
  have get2 : Easy (fun p : InterchangeAffineMask.Header Word × Triple × Triple => p.2.2) := by fun_prop
  have first := (Carries.func pos vol _ get1).chain
    ((Geometry.carries.slide Comparison.first).larger (d:=w) (fun z => by
      dsimp only [Function.comp_apply,w]
      exact_mod_cast (show z.first.budget ≤ budget d z by unfold budget; omega)))
  have second := (Carries.func pos vol _ get2).chain
    ((Geometry.carries.slide Comparison.second).larger (d:=w) (fun z => by
      dsimp only [Function.comp_apply,w]
      exact_mod_cast (show z.second.budget ≤ budget d z by unfold budget; omega)))
  let v (z : Comparison) x := address z.first (rows z) rfl x
  let u' (z : Comparison) x := address z.second (rows z) z.aligned x
  have vs : Carries w (fun z => send z.desc) (stackRun rows fun z x => send (v z x)) := by
    convert first using 1
    all_goals try with_reducible_and_instances rfl
    funext z
    exact aligned_stripe (rows z) z.first rfl
  have us : Carries w (fun z => send z.desc) (stackRun rows fun z x => send (u' z x)) := by
    convert second using 1
    all_goals try with_reducible_and_instances rfl
    funext z
    exact aligned_stripe (rows z) z.second z.aligned
  have scalar := Carries.func pos vol (Prod.fst : InterchangeAffineMask.Header Word × Triple × Triple → _) Easy.fst
  have base := vs
  change Carries w _ (fun z => stripe (rows z) (fun x => send (v z x))) at base
  simp_rw [stripe_eq'] at base
  have cnt := base.chain (Carries.func base.budget base.out (ruler (X:=Word)) (by fun_prop))
  have re (z : Comparison) : ruler ((rows z).tab (v z)) = tally (rows z).count := by
    simp [ruler,List.map_const',tally]
  simp_rw [re] at cnt
  have copied := spread rows (fun z => send z.scalar) (cnt.twice scalar) (by
    refine ⟨1,fun z => ?_⟩
    simp only [Nat.cast_one,one_mul,w]
    have le : size z.scalar ≤ cell z := by dsimp [cell,heightBound]; omega
    exact_mod_cast (Nat.mul_le_mul_left ((rows z).count+1) le).trans (big z))
  have pairs := coalesce rows _ _ vs us
  have packet := coalesce rows _ _ copied pairs
  let input (z : Σ t : Comparison, Pin t.first.pre × Pin t.first.field × Pin t.first.post) := z.1.query z.2
  have cap z : size (input z) ≤ z.1.heightBound := by
    have h₁ : size (v z.1 z.2) ≤ z.1.first.bits := Geometry.bitSize ..
    have h₂ : size (u' z.1 z.2) ≤ z.1.second.bits := Geometry.bitSize ..
    change size (z.1.scalar, v z.1 z.2, u' z.1 z.2) ≤ z.1.heightBound
    change size z.1.scalar + (size (v z.1 z.2) + size (u' z.1 z.2) + 1) + 1 ≤
      size z.1.scalar + z.1.first.bits + z.1.second.bits + 2
    omega
  have test : Carries (fun z => (cell z.1 : ℝ)) (send ∘ input) (fun z => send (inspect (input z))) := by
    have cov (z : Σ t : Comparison, Pin t.first.pre × Pin t.first.field × Pin t.first.post) :
        (1 : ℝ) ≤ cell z.1 := by exact_mod_cast pc z.1
    refine ⟨⟨cov, _, inspectRun.on input, C+1, fun z => ?_⟩,1, fun z => ?_⟩
    · have h := (hcost (input z)).trans (Nat.mul_le_mul_left C
        (Nat.pow_le_pow_left (Nat.succ_le_succ (cap z)) d))
      have t : u (input z) + 1 ≤ (C+1)*cell z.1 := by
        have le : (z.1.heightBound+1)^d ≤ cell z.1 := by dsimp [cell]; omega
        have m := h.trans (Nat.mul_le_mul_left C le)
        rw [Nat.add_mul,Nat.one_mul]
        have := pc z.1
        omega
      change (u (input z) : ℝ)+1 ≤ ((C+1 : ℕ) : ℝ)*(cell z.1 : ℝ)
      exact_mod_cast t
    · simp only [Nat.cast_one,one_mul,Function.comp_apply]
      change (size (input z) : ℝ) ≤ (cell z.1 : ℝ)
      exact_mod_cast (cap z).trans (show z.1.heightBound ≤ cell z.1 by dsimp [cell]; omega)
  apply packet.chain
  apply (liftoff rows (fun z x => send (query z x)) (fun z x => send (inspect (query z x)))
    (fun z => (cell z : ℝ)) test).larger
  intro z
  have b : (rows z).count * cell z + 1 ≤ budget d z := by
    have := big z
    rw [Nat.add_mul,Nat.one_mul] at this
    have := pc z
    omega
  change ((rows z).count : ℝ) * (cell z : ℝ) + 1 ≤ (budget d z : ℝ)
  exact_mod_cast b

theorem program : ∃ d, Code.Task (budget d) (fun z => send z.desc) result := by
  obtain ⟨d,h⟩ := contract
  obtain ⟨_,u,task,K,bound⟩ := h.runs
  refine ⟨d,task.bound K fun z => ?_⟩
  have b := bound z
  change (u z : ℝ)+1 ≤ (K : ℝ)*(budget d z : ℝ) at b
  have ub : u z+1 ≤ K*budget d z := by exact_mod_cast b
  rw [Nat.mul_add]
  omega

end Comparison
end AffineAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineNative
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

theorem follow_cast {A B : Type} {s : Series A} {t : Series B} (e : Adopt s t)
    (i : Fin s.count) : t.follow (Fin.cast e.cost i) = e.cast (s.follow i) := by
  have tab := e.route id
  let j : Fin t.count := Fin.cast e.cost i
  have left : j.val < (t.tab id).length := by simpa only [Series.card] using j.isLt
  have right : i.val < (s.tab (id ∘ e.cast)).length := by simpa only [Series.card] using i.isLt
  have p : (t.tab id)[j.val]'left = (s.tab (id ∘ e.cast))[i.val]'right :=
    List.getElem_of_eq tab _
  rw [t.get id j, s.get (id ∘ e.cast) i] at p
  exact p

theorem cast_index {A B : Type} {s : Series A} {t : Series B} (e : Adopt s t)
    (x : A) : t.index (e.cast x) = Fin.cast e.cost (s.index x) := by
  have g := follow_cast e (s.index x)
  rw [Series.follow_index] at g
  rw [← g,Series.index_follow]

end AffineAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressLanes
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair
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

variable {p f : ℕ} [NeZero p] {s : Series A} {P G S : Tape}

/-- Pull a field's classification back to flat native records. -/
theorem slot_lanes {T U : Type} [DecidableEq T] {u : Series U} {key tag : U → T}
    (e : Slot s P u S) (r : Ranger u u key tag) (v : A → V) (k : T) :
    Ribbon.read k (blob s (key ∘ e.read) v) =
      Ribbon.read k (blob s (tag ∘ e.read) (v ∘ (e.tune r.run).symm)) := by
  let w := v ∘ e.view.cast.symm
  have main := prefix_lane (layout P) (u.cart (layout S)) (u.cart (layout S))
    (fun x => (key x.2.1,w x)) (fun x => (tag x.2.1,w (x.1,r.run.symm x.2.1,x.2.2)))
    k (fun z => suffix_lane r (layout S) (fun x => w (z,x)) k)
  rw [e.view.route, e.view.route] at main
  simpa [blob,Function.comp_def,w,Slot.read,Slot.tune,Slot.alter] using main

/-- The local permutation and its source and destination labels may depend
on the earlier slot, even if an arbitrary spectator region separates them. -/
theorem axis_lanes {T U W : Type} [DecidableEq T] {u : Series U} {t : Series W}
    {key tag : U → W → T} (e : Axis s P u G t S) (r : ∀ a, Ranger t t (key a) (tag a))
    (v : A → V) (k : T) :
    Ribbon.read k (blob s (fun x => key (e.pair x).1 (e.pair x).2) v) =
      Ribbon.read k (blob s (fun x => tag (e.pair x).1 (e.pair x).2)
        (v ∘ (e.tune (slideOver fun a => (r a).run)).symm)) := by
  let w := v ∘ e.view.cast.symm
  let src (x : Pin P × U × Pin G × W × Pin S) := (key x.2.1 x.2.2.2.1,w x)
  let dst (x : Pin P × U × Pin G × W × Pin S) :=
    (tag x.2.1 x.2.2.2.1,w (x.1,x.2.1,x.2.2.1,(r x.2.1).run.symm x.2.2.2.1,x.2.2.2.2))
  have main : Ribbon.read k ((Path P u G t S).tab src) = Ribbon.read k ((Path P u G t S).tab dst) := by
    apply prefix_lane
    intro z
    apply prefix_lane
    intro i
    apply prefix_lane
    intro g
    exact suffix_lane (r i) (layout S) (fun x => w (z,i,g,x)) k
  rw [e.view.route, e.view.route] at main
  simpa [blob,Function.comp_def,w,src,dst,Axis.pair,Axis.tune,Axis.bridge,slideOver] using main

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAffineLag
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm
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

noncomputable def widthAction (s : Span p) (f : ℕ) : Block p f ≃ Block p f :=
  if s.neg then mirror.trans (sweep s f) else sweep s f

theorem width_certified (s : Span p) (f : ℕ) :
    let q := widthRows s.neg s.top.count s.down.count
    Certified q.1 q.2 0 (widthAction s f) := by
  have h := ROMLagEquation.slopes_coprime s f
  refine ⟨Nat.pos_of_ne_zero s.top.pos, Nat.pos_of_ne_zero s.down.pos, h.1.symm,h.2.symm,
    Nat.zero_le _,fun x => ?_⟩
  cases hs : s.neg with
  | false =>
    simpa [widthRows,widthAction,hs,stamp,offset] using ROMLagEquation.width_pos s hs x
  | true =>
    simpa [widthRows,widthAction,hs,stamp,offset] using ROMLagEquation.width_neg s hs x

theorem width_certifiedAt (s : Span p) (f c : ℕ) (hc : c≤p^f) :
    let q := widthRows s.neg s.top.count s.down.count
    Certified q.1 q.2 c (widthAction s f) := by
  have h := width_certified s f
  exact ⟨h.spos,h.dpos,h.sunit,h.dunit,hc,fun x => by
    simpa [widthRows,stamp,offset] using h.link x⟩

@[simp] theorem width_sourceKey (s : Span p) (f c : ℕ) (x : Block p f) :
    let q := widthRows s.neg s.top.count s.down.count
    sourceKey (p^f) q.1 q.2 c (widthAction s f) x =
      sourceKey (p^f) q.1 q.2 0 (widthAction s f) x := by
  simp [widthRows,sourceKey,stamp,offset]

@[simp] theorem width_destKey (s : Span p) (f c : ℕ) (x : Block p f) :
    let q := widthRows s.neg s.top.count s.down.count
    destKey (p^f) q.1 q.2 c (widthAction s f) x =
      destKey (p^f) q.1 q.2 0 (widthAction s f) x :=
  width_sourceKey s f c _

/-- A signed gather always has positive slope on the later address. The sign
determines the side to which the earlier coordinate contributes. -/
noncomputable def gatherRows (neg : Bool) (top down : ℕ) : Row ℕ × Row ℕ :=
  ((down,if neg then 0 else top,0),(down,if neg then top else 0,0))

noncomputable def pinRows (s : Pinpoint p) : Row ℕ × Row ℕ :=
  s.elim (gatherRows false 0 1) (fun a => gatherRows a.neg a.top.count a.down.count)

noncomputable def gatherAction (s : Pinpoint p) (x : Block p f) : Block p f ≃ Block p f :=
  glide (s.stamp f * index p f x)

theorem gather_certified (s : Pinpoint p) (c : Block p f) :
    Certified (pinRows s).1 (pinRows s).2 (number c) (gatherAction s c) := by
  cases s with
  | none =>
    refine ⟨(by decide : 0<1), (by decide : 0<1), by simp [pinRows,gatherRows], by simp [pinRows,gatherRows],
      (number_lt c).le, fun x => ?_⟩
    have eq : gatherAction (none : Pinpoint p) c x = x := ROMLagEquation.gather_none c x
    rw [eq]
    rfl
  | some s =>
    have h := (ROMLagEquation.slopes_coprime s f).2.symm
    refine ⟨Nat.pos_of_ne_zero s.down.pos,Nat.pos_of_ne_zero s.down.pos,h,h,(number_lt c).le,
      fun x => ?_⟩
    cases hs : s.neg with
    | false =>
      simpa [pinRows,gatherRows,gatherAction,hs,stamp,offset] using ROMLagEquation.gather_pos s hs c x
    | true =>
      simpa [pinRows,gatherRows,gatherAction,hs,stamp,offset] using ROMLagEquation.gather_neg s hs c x

end InterchangeAffineMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineNativeRows
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stable masked rows for the two native affine instructions

The masks consumed by the color-routing loop are the output of the physical
binary inspector on two projected field words. A width uses its own field for
both projections. A shear uses the earlier control and the later address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic IntegerMultiplication.Bits IntegerMultiplication.Carry
  InterchangeAffineMask InterchangeROMColors

variable {X : Type} {s : Series X} {P G S : Tape} {p f : ℕ} [NeZero p]

noncomputable def labels (s : Series X) (key tag : X → Class ℕ) (v w : X → Tree) (A B : Row ℕ)
    (lane : ∀ k, Ribbon.read k (blob s key v) = Ribbon.read k (blob s tag w))
    (cover : ∀ x, tag x ∈ colors A B) : Labeled (Class ℕ) where
  source := blob s key v
  target := blob s tag w
  lengths := (Series.card ..).trans (Series.card ..).symm
  lanes := lane
  colors := colors A B
  distinct := colors_nodup A B
  covers z hz := by
    obtain ⟨x,rfl⟩ := (Series.elements ..).mp hz
    exact cover x

noncomputable def slotRows (e : Slot s P (line p f) S) (a : Span p) (v : X → Tree) :
    Labeled (Class ℕ) :=
  let coeff := widthRows a.neg a.top.count a.down.count
  let h := width_certified a f
  let key := sourceKey (p^f) coeff.1 coeff.2 0 (widthAction a f)
  let tag := destKey (p^f) coeff.1 coeff.2 0 (widthAction a f)
  labels s (key ∘ e.read) (tag ∘ e.read) v (v ∘ (e.tune (widthAction a f)).symm) coeff.1 coeff.2
    (slot_lanes e h.lanes v) (fun x => h.covered (e.read x))

noncomputable def axisRows (e : Axis s P (line p f) G (line p f) S) (a : Pinpoint p) (v : X → Tree) :
    Labeled (Class ℕ) :=
  let coeff := pinRows a
  let h := gather_certified (f:=f) a
  let key (t : Block p f) := sourceKey (p^f) coeff.1 coeff.2 (number t) (gatherAction a t)
  let tag (t : Block p f) := destKey (p^f) coeff.1 coeff.2 (number t) (gatherAction a t)
  labels s (fun x => key (e.pair x).1 (e.pair x).2) (fun x => tag (e.pair x).1 (e.pair x).2)
    v (v ∘ (e.tune (slideOver (gatherAction a))).symm) coeff.1 coeff.2
    (axis_lanes e (fun t => (h t).lanes) v) (fun x => (h (e.pair x).1).covered (e.pair x).2)

@[simp] theorem slotRows_colors (e : Slot s P (line p f) S) (a : Span p) (v : X → Tree) :
    let q := widthRows a.neg a.top.count a.down.count
    (slotRows e a v).colors = colors q.1 q.2 := rfl

@[simp] theorem axisRows_colors (e : Axis s P (line p f) G (line p f) S) (a : Pinpoint p)
    (v : X → Tree) : (axisRows e a v).colors = colors (pinRows a).1 (pinRows a).2 := rfl

@[simp] theorem slotRows_source (e : Slot s P (line p f) S) (a : Span p) (v : X → Tree) :
    (slotRows e a v).source.map Prod.snd = s.tab v := Series.map_tab ..

@[simp] theorem slotRows_target (e : Slot s P (line p f) S) (a : Span p) (v : X → Tree) :
    (slotRows e a v).target.map Prod.snd = s.tab (v ∘ (e.tune (widthAction a f)).symm) :=
  Series.map_tab ..

@[simp] theorem axisRows_source (e : Axis s P (line p f) G (line p f) S) (a : Pinpoint p)
    (v : X → Tree) : (axisRows e a v).source.map Prod.snd = s.tab v := Series.map_tab ..

@[simp] theorem axisRows_target (e : Axis s P (line p f) G (line p f) S) (a : Pinpoint p)
    (v : X → Tree) : (axisRows e a v).target.map Prod.snd = s.tab (v ∘ (e.tune (slideOver (gatherAction a))).symm) :=
  Series.map_tab ..

/-- Both physical faces of one high-carry class, in their original row order. -/
noncomputable def maskRows (s : Series X) (M : ℕ) (A B : Row ℕ) (k : Class ℕ) (c y : X → Word) :=
  (s.tab (fun x => inspect (literal M A B k,c x,y x)),
   s.tab (fun x => inspect (literal M B A k.swap,c x,y x)))

theorem labels_masks (key tag : X → Class ℕ) (v w : X → Tree) (A B : Row ℕ)
    (lane : ∀ k, Ribbon.read k (blob s key v) = Ribbon.read k (blob s tag w))
    (cover : ∀ x, tag x ∈ colors A B) (k : Class ℕ) (M : ℕ) (c y : X → Word)
    (src : ∀ x, inspect (literal M A B k,c x,y x) = decide (key x = k))
    (dst : ∀ x, inspect (literal M B A k.swap,c x,y x) = decide (tag x = k)) :
    (labels s key tag v w A B lane cover).masks k = maskRows s M A B k c y := by
  simp only [Labeled.masks,labels,blob,maskRows,Series.map_tab,src,dst]
  rfl

theorem slotRows_masks (e : Slot s P (line p f) S) (a : Span p) (v : X → Tree) (k : Class ℕ) :
    let q := widthRows a.neg a.top.count a.down.count
    let z := fun x => born (number (e.read x))
    (slotRows e a v).masks k = maskRows s (p^f) q.1 q.2 k z z := by
  apply labels_masks _ _ _ _ _ _ (slot_lanes e (width_certified a f).lanes v)
    (fun x => (width_certified a f).covered (e.read x))
  · intro x
    let z := e.read x
    let h := width_certifiedAt a f (number z) (number_lt z).le
    exact (h.source z k _ _ (birthValue _) (birthValue _)).trans
      (congrArg (fun key => decide (key=k)) (width_sourceKey a f (number z) z))
  · intro x
    let z := e.read x
    let h := width_certifiedAt a f (number z) (number_lt z).le
    exact (h.dest z k _ _ (birthValue _) (birthValue _)).trans
      (congrArg (fun key => decide (key=k)) (width_destKey a f (number z) z))

theorem axisRows_masks (e : Axis s P (line p f) G (line p f) S) (a : Pinpoint p) (v : X → Tree)
    (k : Class ℕ) :
    let q := pinRows a
    (axisRows e a v).masks k = maskRows s (p^f) q.1 q.2 k
      (fun x => born (number (e.pair x).1)) (fun x => born (number (e.pair x).2)) := by
  apply labels_masks _ _ _ _ _ _ (axis_lanes e (fun t => (gather_certified a t).lanes) v)
    (fun x => (gather_certified a (e.pair x).1).covered (e.pair x).2)
  · intro x
    exact (gather_certified a (e.pair x).1).source (e.pair x).2 k _ _ (birthValue _) (birthValue _)
  · intro x
    exact (gather_certified a (e.pair x).1).dest (e.pair x).2 k _ _ (birthValue _) (birthValue _)

end InterchangeROMAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pricing an affine mask bank on a native interchange stream -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace AffineAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic InterchangeROMAddress InterchangeAffineMask InterchangeROMColors

noncomputable abbrev headerCount {D : Type} {mask : D → Tree} (desc : D → Tree) (bank : BankInput D mask) :=
  (Task.forest (pairDesc desc) bank.configs).count

end AffineAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHaloMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.BinaryHalo.instDecidableOccupied _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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

/-- The command is uniform in both field ranges and all three spectators.
It includes construction of the directory and every allocated mask bit. -/
theorem mask_task : Task (fun x : {s : Shape // Good s} => x.val.volume)
    (fun x => send x.val.header) (fun x => send x.val.mask) := by
  let input (x : {s : Shape // Good s}) := trim x.val.axes
  have legal (x : {s : Shape // Good s}) : ∀ p ∈ input x, 2 ≤ BoxOrder.total p := by
    intro p hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  let use := BoxMask.task.on (fun x : {s : Shape // Good s} => ⟨input x, legal x⟩)
  have eq (x : {s : Shape // Good s}) : BoxOrder.expand (input x) = x.val.mask :=
    trim_expand _ (axis_pos x.property)
  have hm := use.conform (fun x => (congrArg List.length (eq x)).trans (mask_length _ x.property.hDE))
    (fun x => congrArg send (prepare_header x.val).symm) (fun x => congrArg send (eq x))
  apply ((prepare_easy.on (fun x : {s : Shape // Good s} => x.val.header)).compose hm).bound 12
  intro x
  have := header_bound x.property
  omega

end BinaryHalo

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHalo
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.BinaryHalo.instDecidableOccupied _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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

/-- Both scans include generating the mask on the actual tape from the unary
five-field header. The constant is independent of the field and spectator ranges. -/
theorem task (grow : Bool) : Task cost (input grow) (output grow) := by
  have build := mask_task.on (fun q : Packet => ⟨q.shape,q.good⟩)
  have len (q : Packet) : q.rows.length ≤ q.shape.mask.length := by
    rw [mask_length _ q.good.hDE]; exact q.length_le
  have eq (q : Packet) : scanVolume q.shape.mask.length q.width = cost q := by
    rw [cost, mask_length _ q.good.hDE]
  cases grow with
  | true =>
    have scan := expandWith_task (fun q : Packet => q.shape.mask) Packet.rows Packet.fill Packet.width len
      Packet.sized Packet.fill_sized
    have both := (build.left (fun q : Packet => send (q.rows,q.fill))).compose scan
    apply both.bound 2
    intro q; dsimp only; rw [eq]; have := le_cost q; omega
  | false =>
    have scan := scan_task _ (compress_easy (.atom false : Tree)) (fun q : Packet => q.shape.mask)
      Packet.rows Packet.width len Packet.sized
    have both := (build.left (fun q : Packet => send q.rows)).compose scan
    apply both.bound 2
    intro q; dsimp only; rw [eq]; have := le_cost q; omega

open _root_.OAI.Computability.NearSquareRoot.BinaryHalo (header_bound)
open _root_.OAI.Computability.NearSquareRoot.BoxMaskedRecords (rows_size)

end BinaryHalo

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryHaloNative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native stock layout for the two equal interchangeable fields -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BinaryHalo

open IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims
open IntegerMultiplication.Adic IntegerMultiplication.Loom

noncomputable section

noncomputable def naturalView {T : Type} (data : Series T) {k : ℕ} (h : data.count = k) :
    Adopt (Series.natural k) data := h ▸ data.native.back

/-- The natural address of each segment follows the literal order of its native records. -/
noncomputable def nativeView (s : Shape) (w b e : ℕ) (P G B : Tape)
    (hp : s.P = room P) (hg : s.G = room G) (hb : s.B = room B) (hw : w = b^e) :
    Adopt (series s w) (stock b P G B e) :=
  let wing := naturalView (line b e) ((lineSize b e).trans hw.symm)
  (naturalView (layout P) ((space P).trans hp.symm)).split (wing.split
    ((naturalView (layout G) ((space G).trans hg.symm)).split
      (wing.split (naturalView (layout B) ((space B).trans hb.symm)))))

end
end BinaryHalo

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

/-- Uniqueness from the active fields and the spectator fields. -/
theorem eq_update (s : I ↪ Spot J) (F : (I → R) → I → R) {x y : Duplex J R}
    (h : ∀ i, hear y (s i) = F (view s x) i)
    (outside : ∀ u, (∀ i, u ≠ s i) → hear y u = hear x u) : y = update s F x := by
  apply hear_all
  intro u
  by_cases hs : ∃ i, u = s i
  · obtain ⟨i, rfl⟩ := hs
    exact (h i).trans (update_selected s F x i).symm
  · have hu : ∀ i, u ≠ s i := fun i H => hs ⟨i,H⟩
    rw [update_outside _ _ _ _ hu, outside _ hu]

@[simp] theorem update_id (s : I ↪ Spot J) (x : Duplex J R) : update s id x = x :=
  (eq_update s id (fun _ => rfl) (fun _ _ => rfl)).symm

theorem update_comp (s : I ↪ Spot J) (F G : (I → R) → I → R) (x : Duplex J R) :
    update s G (update s F x) = update s (G ∘ F) x := by
  apply eq_update
  · simp
  · intro u hu
    rw [update_outside _ _ _ _ hu, update_outside _ _ _ _ hu]

/-- Extend a permutation of the selected values to a physical address permutation. -/
noncomputable def perm (s : I ↪ Spot J) (F : Equiv.Perm (I → R)) : Equiv.Perm (Duplex J R) where
  toFun := update s F
  invFun := update s F.symm
  left_inv x := by rw [update_comp]; simp
  right_inv x := by rw [update_comp]; simp

@[simp] theorem perm_apply (s : I ↪ Spot J) (F : Equiv.Perm (I → R)) (x : Duplex J R) :
    perm s F x = update s F x := rfl

@[simp] theorem perm_symm (s : I ↪ Spot J) (F : Equiv.Perm (I → R)) :
    (perm s F).symm = perm s F.symm := rfl

@[simp] theorem perm_trans (s : I ↪ Spot J) (F G : Equiv.Perm (I → R)) :
    (perm s F).trans (perm s G) = perm s (F.trans G) := by
  apply Equiv.ext
  exact update_comp s F G

variable {K : Type} [Semiring K] [AddCommMonoid R] [Module K R]


/-- The original active fields: all early reserve fields followed by the
earlier and later main fields of the selected query. -/
noncomputable def querySlots (a : ℕ) {m : ℕ} (j : Fin m) : Fin (a+2) ↪ Spot (Fin (a+m+a)) :=
  ⟨active (c:=a) (e:=0) (Nat.add_zero a) j, active_injective _ j⟩

@[simp] theorem querySlots_first (a : ℕ) {m : ℕ} (j : Fin m) :
    querySlots a j (firstMain a) = (false, mainRank a j) := active_first _ _

@[simp] theorem querySlots_second (a : ℕ) {m : ℕ} (j : Fin m) :
    querySlots a j (secondMain a) = (true, mainRank a j) := active_second _ _

end InterchangeStageLift

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSupportedToken
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Specializing address changes supported on selected physical fields

On a selected output field, a selected input basis vector gives the small
matrix entry. A basis vector outside the selection has zero projection onto
the selected fields. On the unselected outputs the extended map is the identity.
This accounts for both directions of the physical change of coordinates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange
open IntegerMultiplication.Port InterchangeStageLift

/-- Flat field coordinates and P192's physical two-wing address. -/
noncomputable def duplexCoords (J R : Type) [CommRing R] : (Spot J → R) ≃ₗ[R] Duplex J R where
  toFun x := (fun j => x (false,j), fun j => x (true,j))
  invFun := hear
  left_inv x := by funext u; rcases u with ⟨_ | _, j⟩ <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem hear_duplexCoords {J R : Type} [CommRing R] (x : Spot J → R) (u : Spot J) :
    hear (duplexCoords J R x) u = x u := by rcases u with ⟨_ | _, j⟩ <;> rfl

/-- Express a physical address permutation in its flat field coordinates. -/
noncomputable def coordinateAddress {J R : Type} [CommRing R] (F : Duplex J R ≃ₗ[R] Duplex J R) :
    (Spot J → R) ≃ₗ[R] (Spot J → R) :=
  ((duplexCoords J R).trans F).trans (duplexCoords J R).symm

@[simp] theorem coordinateAddress_apply {J R : Type} [CommRing R]
    (F : Duplex J R ≃ₗ[R] Duplex J R) (x : Spot J → R) (u : Spot J) :
    coordinateAddress F x u = hear (F (duplexCoords J R x)) u := rfl

@[simp] theorem coordinateAddress_symm {J R : Type} [CommRing R]
    (F : Duplex J R ≃ₗ[R] Duplex J R) : (coordinateAddress F).symm = coordinateAddress F.symm := rfl

@[simp] theorem coordinateAddress_trans {J R : Type} [CommRing R]
    (F G : Duplex J R ≃ₗ[R] Duplex J R) :
    (coordinateAddress F).trans (coordinateAddress G) = coordinateAddress (F.trans G) := by
  apply LinearEquiv.ext
  intro x
  simp [coordinateAddress]

end Interchange

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSupportDomain
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Realizing full field permutations in the physical address domain

P192's square records the two field arrays and the prefix, gap and suffix.
Conjugating a field permutation by this square keeps all three spectators and
identifies its execution with the native recreation of its lag instructions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Support
open IntegerMultiplication.Port IntegerMultiplication.Loom IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Adic

variable {b : ℕ} [NeZero b] {J : Type} (P G B : Tape) {f : ℕ}

noncomputable def extendDomain (e : Equiv.Perm (Duplex J (Tower b f))) :
    Equiv.Perm (Keys P G B J (Block b f)) := Optic.field square e

@[simp] theorem square_extendDomain (e : Equiv.Perm (Duplex J (Tower b f)))
    (x : Keys P G B J (Block b f)) :
    square (extendDomain P G B e x) = (e (chase x), watcher x) := by
  simp only [extendDomain, Optic.field, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.prodCongr_apply]; rfl

@[simp] theorem chase_extendDomain (e : Equiv.Perm (Duplex J (Tower b f)))
    (x : Keys P G B J (Block b f)) : chase (extendDomain P G B e x) = e (chase x) :=
  congrArg Prod.fst (square_extendDomain P G B e x)

@[simp] theorem watcher_extendDomain (e : Equiv.Perm (Duplex J (Tower b f)))
    (x : Keys P G B J (Block b f)) : watcher (extendDomain P G B e x) = watcher x :=
  congrArg Prod.snd (square_extendDomain P G B e x)

@[simp] theorem extendDomain_refl : extendDomain P G B (Equiv.refl (Duplex J (Tower b f))) =
    Equiv.refl _ := by
  apply Equiv.ext; intro x; apply square.injective
  rw [square_extendDomain]; rfl

@[simp] theorem extendDomain_trans (d e : Equiv.Perm (Duplex J (Tower b f))) :
    (extendDomain P G B d).trans (extendDomain P G B e) = extendDomain P G B (d.trans e) := by
  apply Equiv.ext; intro x; apply square.injective
  simp

@[simp] theorem extendDomain_symm (d : Equiv.Perm (Duplex J (Tower b f))) :
    (extendDomain P G B d).symm = extendDomain P G B d.symm := by
  apply Equiv.ext; intro x; rfl

variable {L Bx Q H : Type} {r : Bx → Rectangle L}

/-- Lift the whole stage diagram, including its two commuting triangles, to
native addresses. -/
noncomputable def extendLayout (g : StageRoute.Layout r Q (Duplex J (Tower b f))) :
    StageRoute.Layout r Q (Keys P G B J (Block b f)) where
  S j v := extendDomain P G B (g.S j v)
  T j v := extendDomain P G B (g.T j v)
  C j k := extendDomain P G B (g.C j k)
  prepareSrc e := extendDomain P G B (g.prepareSrc e)
  prepareDst e := extendDomain P G B (g.prepareDst e)
  localSrc j e := extendDomain P G B (g.localSrc j e)
  localDst j e := extendDomain P G B (g.localDst j e)
  source_triangle j e := by simp only [extendDomain_trans, g.source_triangle]
  target_triangle j e := by simp only [extendDomain_trans, g.target_triangle]

@[simp] theorem extendLayout_perm {u v : H → L} (g : StageRoute.Layout r Q (Duplex J (Tower b f)))
    (op : StageRoute.Move r Q u v) :
    (extendLayout P G B g).perm op = extendDomain P G B (g.perm op) := by
  cases op with
  | idle => exact (extendDomain_refl P G B).symm
  | prepare | align => rfl
  | restore | unalign => exact extendDomain_symm _ _ _ _
  | gather _ term => rcases term with ⟨i,_ | q⟩ <;> rfl
  | distribute _ term => rcases term with ⟨i,_ | q⟩ <;> exact extendDomain_symm _ _ _ _

end Interchange.Support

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

/-- Pulling back the diagonal geometric transfer with the same numbering of
the entire physical column gives the ordinary quadratic query. -/
theorem transfer_self {m L b : ℕ} (G : BitRoutingGeometry 2 L b) (j : Fin m) (v : BitLabel L b) :
    (G.transfer binaryRoot 1 1 j v v).submatrix (physical m (G.D-1)) (physical m (G.D-1)) =
      query (u:=G.D-1) j := by
  rw [G.transfer_self]
  simp only [Units.val_one, ZMod.val_one, pow_one]
  ext y x
  rw [query, localize_apply]
  simp only [Matrix.submatrix_apply, LinearMap.toMatrix'_apply]
  congr! 10

end
end BinaryQuery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PermutationLayoutBatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A physical sparse-mask operation on the actual packed Beneš address -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PermutationLayout
open IntegerMultiplication IntegerMultiplication.Adic PositionProgram BoxFin

noncomputable section
variable {p b G low c L : ℕ} {box : List (ℕ × ℕ)} [∀ i, NeZero (modulus box i)]
variable (hb : BoxShape.Valid (maskWidth p b G low) L box) (hd : 4 ≤ box.length)
  (pos : 0 < G) (fit : low+2*((b+1)*G)+c ≤ maskWidth p b G low)
  (π : Equiv.Perm (Fin (maskWidth p b G low)))
  (control : Block 2 p → Fin b → Bool) (which : Fin (box.length / 4) → ℕ)
  (tables : Fin (box.length / 4) → Benes.RawTable) (stage : Bool × ℕ) (batch : ℕ)

/-- Conjugating the physical sparse XOR with its position permutation performs the
requested batched Beneš layer on the packed residue address. The local table
read is needed only for blocks having a port at the current stage. -/
theorem natural_batch (active : Fin b → Fin (box.length / 4))
    (wide : ∀ q, stage.2 < physicalWidth (box := box) (active q))
    (selected : ∀ q, which (active q) = batch)
    (complete : ∀ j, which j = batch → stage.2 < physicalWidth (box := box) j → ∃ q, active q = j)
    (placed : ∀ q, π (targetPos pos fit q) = packedPort hb hd ⟨active q,⟨stage.2,wide q⟩⟩)
    (y : Block 2 (maskWidth p b G low))
    (read : ∀ q, control (prefixWord (permuteNative π y)) q =
      let s := Benes.rawSetting (tables (active q)) stage.2 (List.ofFn ((packedRecord hb hd (flatAddress 2 _ y)).2 (active q)))
      if stage.1 then s.2 else s.1) :
    packedRecord hb hd (flatAddress 2 _ (naturalStage π control y)) =
      Benes.batchStage which (physicalWidth (box := box)) (fun _ : Unit => tables) stage batch
        (packedRecord hb hd (flatAddress 2 _ y)) := by
  apply Prod.ext
  · apply Subsingleton.elim
  funext j r
  rw [Benes.batchStage_bit]
  by_cases h : which j = batch ∧ stage.2 = r.val
  · obtain ⟨q,rfl⟩ := complete j h.1 (h.2.symm ▸ r.isLt)
    have hr : r = ⟨stage.2,wide q⟩ := Fin.ext h.2.symm
    rw [ite_eq_left h, packedRecord_blockBit, packedRecord_blockBit, hr, ← placed q,
      natural_target pos fit, read q]
  · rw [ite_eq_right h, packedRecord_blockBit, packedRecord_blockBit]
    apply natural_other pos fit
    intro q heq
    rw [placed q] at heq
    have same := (packedPort hb hd).injective heq
    have hj := congrArg Sigma.fst same
    have hr := congrArg (fun v : Σ j, Fin (physicalWidth (box := box) j) => v.2.val) same
    exact h ⟨(congrArg which hj).trans (selected q),hr.symm⟩

end
end Controlled.PermutationLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorOpcode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing native address instructions between two spectator fields -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Strip IntegerMultiplication.Staff IntegerMultiplication.Loom
open IntegerMultiplication.Packed NearSquareRoot.Space NearSquareRoot.Controlled
open NearSquareRoot.Controlled.PositionProgram XorReserve

/-- A physical cell carries the low spectators and all bits of their records. -/
noncomputable def cell {P k : ℕ} {U : Type} (u : Series U)
    (f : (Fin k → Bool) → Block 2 P → U → Bead) (a : Block 2 (P+k)) : Tree :=
  let z := (prefixView (rfl : P+k=P+k)).cast.symm a
  strip u (f (prefixBit z.2) z.1)

@[simp] theorem cell_at {P k : ℕ} {U : Type} (u : Series U)
    (f : (Fin k → Bool) → Block 2 P → U → Bead) (a : Block 2 P) (b : Block 2 k) :
    cell u f ((prefixView rfl).cast (a,b)) = strip u (f (prefixBit b) a) := by simp [cell]

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterfly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite-precision direct Walsh butterfly

The odd selected address bit is treated by addition and subtraction on paired
records, followed by multiplication by a dyadic approximation to `1 / √2`.
The guard on the input is the full allowance at an internal layer boundary.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

/-- Encoded scalar multiplication after exact preparation of one branch. -/
noncomputable def normalizedBranch (k : ℕ) (negative : Bool) (x y c : Record k) : Record k :=
  multiply k (butterflySum negative x y) c

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterflyLayer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One normalized Walsh bit with a computed binary scaling constant -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

variable (ι : Type*) [Fintype ι]

/-- Record prepared by the P192 binary integer square-root program for each
direct two-point normalization. -/
noncomputable def butterflyCoefficient (k : ℕ) : Record k :=
  invSqrtRecord (fractionBits k) (componentBits k) 2

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterflyPrepare
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing fixed-point records for a normalized butterfly

The input stream alternates the two operands of each butterfly. The program
packs the pairs, computes both signed branches, and broadcasts the supplied
scale and fractional-bit ruler to every output record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ButterflyTask

open IntegerMultiplication IntegerMultiplication.Code FixedPoint

variable {I : Type*} (k : I → ℕ)
    (rows : (i : I) → List (Record (k i) × Record (k i)))
    (c : (i : I) → Record (k i))

/-- Packed input pairs of tape words, before arithmetic. -/
noncomputable def paired (i : I) : List (Dusk.Pair × Dusk.Pair) :=
  (rows i).map fun p => (Dusk.mark p.1, Dusk.mark p.2)

/-- The sum and difference records in butterfly output order. -/
noncomputable def branches (i : I) : List (Record (k i)) :=
  (rows i).flatMap fun p => [butterflySum false p.1 p.2, butterflySum true p.1 p.2]

/-- The ruler and encoded common scale of the butterfly. -/
noncomputable def header (i : I) : Grid.Orb := (tally (fractionBits (k i)), Dusk.mark (c i))

/-- Records consumed by the rounded complex multiplication command. -/
noncomputable def cells (i : I) : List (Dusk.Pair × Grid.Orb) :=
  ((branches k rows i).map Dusk.mark).map fun a => (a, header k c i)

theorem branches_length (i : I) : (branches k rows i).length = 2 * (rows i).length := by
  unfold branches
  induction rows i with
  | nil => simp
  | cons p l ih => simp [ih, Nat.mul_add]

theorem cells_length (i : I) : (cells k rows c i).length = 2 * (rows i).length := by
  simp [cells, branches_length]

theorem header_size (i : I) : size (header k c i) = 524 * k i + 27 := by
  rw [header, size_prod, record_size, size_tally, tally_length, fractionBits]
  omega

/-- All multiplication cells, including the ruler and the scale, have linear
width in the address parameter. -/
theorem cells_width (i : I) (z : Dusk.Pair × Grid.Orb) (hz : z ∈ cells k rows c i) :
    size z ≤ 1200 * (k i + 1) := by
  rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
  rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
  rw [size_prod, record_size, header_size]
  omega

theorem expand_eq (i : I) :
    PairRows.consecutive ((paired k rows i).map expand) = (branches k rows i).map Dusk.mark := by
  unfold paired branches
  induction rows i with
  | nil => rfl
  | cons p l ih =>
    simpa [expand, butterflySum, sub_eq_add_neg] using ih

/-- Prepare all the branch-and-scale multiplication records in charged tape
steps, including reading the adjacent operands and replicating the scale. -/
theorem prepare : Task (fun i => ((rows i).length + 1) * (k i + 1))
    (fun i => send (PairRows.consecutive (paired k rows i), header k c i))
    (fun i => send (cells k rows c i)) := by
  have scan := (PairRows.packPairs.on (paired k rows)).compose (expandStream.on (paired k rows))
  simp_rw [expand_eq] at scan
  have stream := scan.left (fun i => send (header k c i))
  have distribute := Cartesian.broadcastRight.on
    (fun i => ((branches k rows i).map Dusk.mark, header k c i))
  apply (stream.compose distribute).bound 5000
  intro i
  have packed : size (paired k rows i) =
      (rows i).length * ((384 * k i + 23) * 2 + 2) + 1 := by
    rw [paired, size_map _ ((384 * k i + 23) * 2 + 1)]
    intro a
    rw [size_prod, record_size, record_size]
    omega
  change size (paired k rows i) + size (paired k rows i) +
    (size ((branches k rows i).map Dusk.mark) +
      (((branches k rows i).map Dusk.mark).length + 1) * size (header k c i)) + 1 ≤ _
  rw [packed, size_map _ _ (record_size (k i)), List.length_map,
    branches_length, header_size]
  nlinarith

end ButterflyTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterflyHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating the complete odd-bit normalization header

The subroutine reads just the unary address width. It expands the two width
rulers, computes the dyadic reciprocal square root by integer arithmetic, and
returns the fractional ruler together with the signed complex coefficient.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ButterflyTask

open IntegerMultiplication Code FixedPoint

theorem makeHeader_eq (k : ℕ) : makeHeader (tally k) = header id butterflyCoefficient k := by
  simp only [makeHeader, affine_tally, header, id_eq, fractionBits, componentBits]
  have hwidth : (tally (70*k+1)).length+1 ≤ (tally (96*k+4)).length := by
    simp only [tally_length]; omega
  rw [invSqrtRecordWord_spec _ _ _ hwidth, tally_length, tally_length]
  rfl

/-- One input-independent command for scalar setup, charged to a polynomial
in the address width including the cost of emitting the header. -/
theorem buildHeader : ∃ d : ℕ, Task (fun k : ℕ => (k+1)^d)
    (fun k => send (tally k)) (fun k => send (header id butterflyCoefficient k)) := by
  obtain ⟨steps, ⟨d, C, h⟩, run⟩ := makeHeader_poly
  refine ⟨d, ?_⟩
  have cmd := run.on tally
  simp only [makeHeader_eq] at cmd
  apply cmd.bound (C*2^d+1)
  intro k
  have bound := h (tally k)
  rw [size_tally, tally_length] at bound
  have he : (2*k+1+1)^d = 2^d * (k+1)^d := by rw [← mul_pow]; congr 1
  rw [he, ← Nat.mul_assoc] at bound
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

end ButterflyTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterflyRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running the rounded direct butterfly on adjacent tape records

The common scalar and binary-point ruler are supplied once. The pass emits
the two normalized branches consecutively, in address order. Scratch for a
single record operation can be reused after each pair of operands is consumed.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ButterflyTask

open IntegerMultiplication Code FixedPoint

variable {I : Type} (k : I → ℕ) (rows : (i : I) → List (Record (k i) × Record (k i)))
    (c : (i : I) → Record (k i))

noncomputable def query (i : I) : Tree := send (PairRows.consecutive (paired k rows i), header k c i)

noncomputable def answers (i : I) : List Dusk.Pair :=
  (rows i).flatMap fun p => [Dusk.mark (normalizedBranch (k i) false p.1 p.2 (c i)),
                             Dusk.mark (normalizedBranch (k i) true p.1 p.2 (c i))]

theorem answers_eq (i : I) : (cells k rows c i).map Grid.adjust = answers k rows c i := by
  simp only [cells, List.map_map, branches, answers, header]
  induction rows i with
  | nil => rfl
  | cons p l ih => simp [Function.comp_def, multiply_encoding, normalizedBranch] at ih ⊢; exact ih

theorem output_width (i : I) {z : Dusk.Pair × Grid.Orb} (hz : z ∈ cells k rows c i) :
    size (Grid.adjust z) = 384 * k i + 23 := by
  obtain ⟨_, h, rfl⟩ := List.mem_map.mp hz
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
  exact (congrArg size (multiply_encoding (k i) x (c i))).trans (record_size _ _)

/-- A common envelope for the encoded streams at the arithmetic call boundaries. -/
noncomputable def volume (i : I) := 4000 * (((rows i).length+1)*(k i+1))

theorem query_volume (i : I) : (query k rows c i).count ≤ volume k rows i := by
  change size (PairRows.consecutive (paired k rows i), header k c i) ≤ _
  rw [size_prod, PairRows.size_consecutive]
  have hp : size (paired k rows i) ≤ (rows i).length*((384*k i+23)*2+2)+1 := by
    convert list_size_le (l := paired k rows i) (w := (384*k i+23)*2+1) ?_ using 1
    · simp [paired]
    · intro a h
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
      rw [size_prod, record_size, record_size]
      omega
  rw [header, size_prod, record_size, size_tally, tally_length, fractionBits]
  unfold volume
  nlinarith

theorem input_volume (i : I) : size (cells k rows c i) ≤ volume k rows i := by
  have h := list_size_le (cells_width k rows c i)
  rw [cells_length] at h
  unfold volume
  nlinarith

theorem output_volume (i : I) : size ((cells k rows c i).map Grid.adjust) ≤ volume k rows i := by
  have h := list_size_le (l := (cells k rows c i).map Grid.adjust) (w := 384*k i+23) (by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    exact (output_width k rows c i hz).le)
  rw [List.length_map, cells_length] at h
  unfold volume
  nlinarith

end ButterflyTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterflyComputed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Initializing and running a full odd-bit layer

The caller provides just the address-width ruler and the payload stream.
The program computes its normalization coefficient on the working tapes.
The setup cost is absorbed by the number of addresses in this layer.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ButterflyTask

open IntegerMultiplication Code FixedPoint

variable {I : Type} (k : I → ℕ) (rows : (i : I) → List (Record (k i) × Record (k i)))

noncomputable def rawQuery (i : I) : Tree := send (PairRows.consecutive (paired k rows i), tally (k i))

theorem raw_volume (i : I) : (rawQuery k rows i).count ≤ volume k rows i := by
  have h := query_volume k rows (fun i => butterflyCoefficient (k i)) i
  change size (PairRows.consecutive (paired k rows i), header k (fun i => butterflyCoefficient (k i)) i) ≤ _ at h
  change size (PairRows.consecutive (paired k rows i), tally (k i)) ≤ _
  rw [size_prod] at h ⊢
  rw [header, size_prod, size_tally, tally_length, fractionBits] at h
  rw [size_tally, tally_length]
  dsimp only at h ⊢
  omega

/-- Read `k` in unary, construct both rulers and the reciprocal square-root
coefficient, and pair every branch with its arithmetic header. -/
theorem prepareComputed (hN : ∀ i, 2*(rows i).length = 2^(k i)) :
    Task (volume k rows) (rawQuery k rows)
      (fun i => send (cells k rows (fun i => butterflyCoefficient (k i)) i)) := by
  obtain ⟨d, build⟩ := buildHeader
  obtain ⟨C, hC⟩ := polynomial_le_multiple_array_length d
  have headerCmd := ((build.bound (C+1) (b' := fun n => 2^n) (by
    intro n
    refine (Nat.succ_le_succ (hC n)).trans ?_
    generalize (2 : ℕ)^n = t
    rw [Nat.succ_mul, Nat.mul_succ]
    omega)).on k)
  let c (i : I) := butterflyCoefficient (k i)
  have start := headerCmd.right (fun i => send (PairRows.consecutive (paired k rows i)))
  apply (start.compose (prepare k rows c)).bound 4
  intro i
  have hv := raw_volume k rows i
  change size (PairRows.consecutive (paired k rows i), tally (k i)) ≤ _ at hv
  rw [size_prod] at hv
  dsimp only at hv
  change size (PairRows.consecutive (paired k rows i)) + 2^k i +
    ((rows i).length+1)*(k i+1) + 1 ≤ _
  rw [← hN]
  unfold volume at *
  nlinarith

end ButterflyTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterflyArray
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Address order and the numerical result of the odd-bit pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ButterflyTask

open IntegerMultiplication Code FixedPoint

variable {m k : ℕ}

/-- Serialize the array with the final Boolean coordinate as the low bit. -/
noncomputable def arrayWords (x : Fin m × Bool → Record k) : List Dusk.Pair :=
  (List.finRange m).flatMap fun j => [Dusk.mark (x (j,false)), Dusk.mark (x (j,true))]

noncomputable def arrayRows (x : Fin m × Bool → Record k) : List (Record k × Record k) :=
  (List.finRange m).map fun j => (x (j,false), x (j,true))

/-- The same two branch values as the stack command, indexed by address. -/
noncomputable def arrayOutput (x : Fin m × Bool → Record k) (j : Fin m × Bool) : Record k :=
  normalizedBranch k j.2 (x (j.1,false)) (x (j.1,true)) (butterflyCoefficient k)

variable {I : Type} (k m : I → ℕ) (x : (i : I) → Fin (m i) × Bool → Record (k i))

theorem arrayQuery_eq (i : I) :
    rawQuery k (fun i => arrayRows (x i)) i = send (arrayWords (x i), tally (k i)) := by
  simp only [rawQuery, paired, PairRows.consecutive, arrayRows, arrayWords,
    List.flatMap_map]

theorem arrayAnswers_eq (i : I) :
    answers k (fun i => arrayRows (x i)) (fun i => butterflyCoefficient (k i)) i =
      arrayWords (arrayOutput (x i)) := by
  simp only [answers, arrayRows, arrayWords, arrayOutput, List.flatMap_map]

end ButterflyTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridTask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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

/-- The output has linear encoded length; a call costs O(w log(2+w)).
The length invariant permits arbitrary fixed compositions of the record operations. -/
@[fun_prop] structure Fast {A B : Type} [Codec A] [Codec B] (f : A → B) : Prop where
  length : ∃ C : ℕ, ∀ a, size (f a) ≤ C * (size a + 1)
  run : Computes (fun a => recordCost (size a)) f

end GridTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedBoxRow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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

variable {k : ℕ} {b : List (ℕ × ℕ)} [∀ i, NeZero (BoxFin.modulus b i)]
  (layout : BoxLayout b)

/-- The actual local slot, as a function of the physical block and its opcodes. -/
noncomputable def boxSlot (j : Fin (b.length/4)) : SlotDescriptor → Slot (BlockAddress (BoxAxis b) j) :=
  decodeSlot (axisMod b j) (axisPad b j) (expAt b j) (layout.spectator j)
    (fun _ => active_bound _) (fun _ => (doubled_pad_lt (NeZero.pos _)).le)
    (layout.bits j) (even_card (layout.bits j))

end
end ShortFourier.BatchWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedCRTStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing dense streams into the padded Fourier array and back

The CRT permutation here is the balanced recursive construction. Conjugating by
the physical tape address equivalence relates the mask and record scans to the
tensor's residue coordinates on both the occupied and unoccupied slots.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open SynchronizedPadding ResidueFourier
noncomputable section

variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)] [NeZero (∏ i, modulus box i)]

/-- The balanced CRT permutation acting on flat tape addresses. -/
noncomputable def crtSlotPerm : Equiv.Perm (Fin (2^k)) :=
  ((recordIndex hb).symm.trans
    (CRT.paddedPermutation (modulus box) (fun i => Fin (padding box i)))).trans (recordIndex hb)

/-- Physical residue-format address where the natural-rank digit is sent. -/
noncomputable def residueSlot (t : Fin (∏ i, modulus box i)) : Fin (2^k) :=
  recordIndex hb (occupied (fun i => Fin (padding box i))
    (CRT.scaled _ (pairwise hb) (ZMod.finEquiv _ t)))

end
end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationActiveIDs
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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

noncomputable abbrev IDQuery := (Tally × Tally × Tally) × List Tally

theorem numeric {X : Type} [Codec X] (f : X → Tally) (P : Poly f) :
    Realizes (qreg X) (fun x => (f x).length) := by
  change Poly (fun x : X => tally (f x).length)
  simpa only [recover_tally] using P

/-- The actual number of block targets budgeted in a single physical pass. -/
theorem capacity_poly : Poly (fun k : Tally => tally (capacity k.length)) := by
  have K := numeric id (Code.Poly.identity (X := Tally))
  have lg := (Figure.of_spoken (K.plus (.fix 1))).short_log
  have w := (Realizes.fix 140).times ((Realizes.fix 1).plus lg)
  exact K.dividing (((Realizes.fix 8).times (.fix 1)).times w)

noncomputable def selected (p : IDQuery × Tally) : Bool :=
  let q := p.1
  decide (p.2.length / capacity q.1.1.length = q.1.2.1.length) &&
    decide (q.1.2.2.length < (Iter.pick [] (q.2,p.2)).length)

theorem selected_poly : Poly selected := by
  let X := IDQuery × Tally
  let band (p : X) : Tally := p.1.1.2.1
  have C := (show Poly (fun p : X => p.1.1.1) by fun_prop).compose capacity_poly
  have I := numeric (fun p : X => p.2) Easy.snd.poly
  have cap : Realizes (qreg X) (fun p => capacity p.1.1.1.length) := C
  have idx : Poly (fun p : X => tally (p.2.length / capacity p.1.1.1.length)) := I.dividing cap
  have eqn := (idx.pair (show Poly band by unfold band; fun_prop)).compose
    (Iter.linked (X := Unit) (Y := Unit)).poly
  have width := (show Easy (fun p : X => (p.1.2,p.2)) by fun_prop).compose (Iter.facile ([] : Tally))
  have test := ((show Easy (fun p : X => p.1.1.2.2) by fun_prop).pair width).compose (Iter.small_easy (X := Unit) (Y := Unit))
  have h : Poly (fun p : X => decide (p.2.length / capacity p.1.1.1.length = p.1.1.2.1.length)) := by
    simpa only [tally_length,band] using eqn
  exact (h.pair test.poly).compose (Easy.finite (fun p : Bool × Bool => p.1 && p.2)).poly

/-- Collect the active block indices from the global width, batch number,
local switch index and width directory, all given in unary. -/
noncomputable def activeIDs (q : IDQuery) : List Tally :=
  (((Iter.lineup (ruler q.2)).map fun i => (i,selected (q,i))).filter Prod.snd).map Prod.fst

theorem activeIDs_poly : Poly activeIDs := by
  have idx := (Easy.ruler (Easy.snd (X := Tally × Tally × Tally) (Y := List Tally))).poly.compose Iter.poly_line
  have both := (Code.Poly.identity.pair idx).compose
    (Poly.push default [] (Easy.snd.poly.pair selected_poly))
  exact (both.compose (Poly.filter Prod.snd Easy.snd.poly)).compose (Poly.maps _ Easy.fst.poly)

theorem activeIDs_eq {d : ℕ} (k β step : ℕ) (w : Fin d → ℕ) :
    activeIDs ((tally k,tally β,tally step),List.ofFn fun i => tally (w i)) =
      (activeBlocks k β step w).map (fun i => tally i.val) := by
  let q : IDQuery := ((tally k,tally β,tally step),List.ofFn fun i => tally (w i))
  have line : Iter.lineup (ruler q.2) = (List.finRange d).map (fun i => tally i.val) := by
    rw [← recover_tally (ruler q.2),ruler_length]
    change Iter.lineup (tally (List.ofFn (fun i => tally (w i))).length) = _
    rw [List.length_ofFn,Iter.lined,List.ofFn_eq_map]
  change (((Iter.lineup (ruler q.2)).map _).filter _).map _ = _
  rw [line,List.map_map]
  change (((List.finRange d).map (fun i => (tally i.val, selected (q,tally i.val)))).filter Prod.snd).map Prod.fst = _
  rw [collect]
  simp only [q,selected,tally_length,Iter.entry,activeBlocks]

theorem activeIDs_ofFn {d : ℕ} (k β step : ℕ) (w : Fin d → ℕ) :
    activeIDs ((tally k,tally β,tally step),List.ofFn fun i => tally (w i)) =
      List.ofFn fun t => tally (selectBlock k β step w t).val := by
  conv_lhs => rw [activeIDs_eq, ← List.ofFn_get (activeBlocks k β step w),List.map_ofFn]
  rfl

/-- The active block IDs for an actual directed row, with its computed width directory. -/
noncomputable def activeRow (p : PermDirectory.Query × Tally × Tally) : List Tally :=
  activeIDs ((p.1.2.1,p.2.1,p.2.2),(PermDirectory.directory p.1).map Prod.fst)

theorem activeRow_poly : Poly activeRow := by
  let X := PermDirectory.Query × Tally × Tally
  have W := ((Easy.fst (X := PermDirectory.Query) (Y := Tally × Tally)).poly.compose PermDirectory.directory_poly).compose
    (Poly.maps _ Easy.fst.poly)
  exact ((show Poly (fun x : X => (x.1.2.1,x.2.1,x.2.2)) by fun_prop).pair W).compose activeIDs_poly

theorem activeRow_eq {k L : ℕ} (hb : BoxShape.Valid k L (CoprimeBox.box k)) (dir : Bool)
    (stage : Tally) (β step : ℕ) :
    activeRow ((dir,tally k,stage),tally β,tally step) =
      List.ofFn (fun t => tally (selectBlock k β step
        (BoxFin.physicalWidth (box := CoprimeBox.box k)) t).val) := by
  rw [activeRow,PermHeader.rowWidths hb,activeIDs_ofFn]

end Benes.FieldDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationDirectoryCorrect
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

noncomputable def typedRoute (i : Fin (count j)) (b : Fin 15) :=
  ((routingStrides (box := box) j i, RoutingTable.dimensions
    (fiberCount (blockModulus (box := box) j) (blockPadding j) i) (blockModulus j i)
      (blockPadding j i) (2^(expAt box j i)) b), tally (physicalWidth (box := box) j))

include hb in
theorem seeds_eq (dir : Bool) (i : Fin (count j)) (b : Fin 15) (op : Inst) (micro : Tally) :
    seeds (summary (PermHeader.block box j),PermHeader.fields (PermHeader.block box j,tally i.val),
      dir,(encode (i,b,op),micro)) =
      (directTableQuery j (expAt box j) i b op.1.length op.2.1.length, typedRoute (box := box) j i b) := by
  simp only [seeds,summary, PermHeader.width_eq hb j,PermHeader.volume_eq_pow hb j,PermHeader.low_eq hb j,
    PermHeader.fields_eq hb j i, encode, measures,tally_length, Nat.mod_eq_of_lt b.isLt,
    directTableQuery,packedQuery,typedRoute,RoutingTable.dimensions,routingStrides, unaryPadding, recover_tally]
  rfl

theorem idle_rep (dir : Bool) :
    let e := blockWord hb j
    Benes.RawRepresents (e.symm.trans ((push dir (Equiv.refl _)).trans e))
      (blockEntry (PermHeader.block box j,dir,none)).2 := by
  change Benes.RawRepresents _ (idlePortTable (PermHeader.volume _,PermHeader.width _))
  rw [PermHeader.volume_eq_pow hb j,PermHeader.width_eq hb j]
  cases dir <;> simpa [push] using idlePortTable_represents (physicalWidth (box := box) j)

theorem live_rep (dir : Bool) (i : Fin (count j)) (b : Fin 15) (op : Inst) (micro : Tally)
    (hc : (micro=[] ∧ (op.1.length=0 ∨ op.1.length=18)) ∨
      (op.1.length=10 ∧ (micro=tally 1 ∨ micro=tally 8))) :
    let z := (encode (i,b,op),micro)
    ∃ p : Equiv.Perm (BlockAddress (BoxAxis box) j),
      boxSlot (physicalLayout hb) j z = .permutation p ∧
        Benes.RawRepresents ((blockWord hb j).symm.trans ((push dir p).trans (blockWord hb j)))
          (blockEntry (PermHeader.block box j,dir,some z)).2 := by
  dsimp only
  let a := axisMod box j
  let c := axisPad box j
  let w := expAt box j
  let har : ∀ i, a i ≤ 2^w i := fun _ => active_bound _
  let hbr : ∀ i, 2*2^w i ≤ 8*a i := fun _ => (doubled_pad_lt (NeZero.pos _)).le
  let he := even_card (numberedBits hb j)
  have D := decode_routes a c w (blockSpectators hb j) har hbr (numberedBits hb j) he (i,b,op)
  let p := (completeMatching a c w (blockSpectators hb j) har hbr he i b).symm.trans (numberedBits hb j).symm
  let g := PermHeader.block box j
  have entry (s : Tally) : (blockEntry (g,dir,some (encode (i,b,op),s))).2 =
      liveTable (summary g,PermHeader.fields (g,tally i.val),dir,(encode (i,b,op),s)) := rfl
  rcases hc with ⟨rfl,ht⟩ | ⟨_,hm⟩
  · let q := opcodeSource a c w (blockSpectators hb j) har hbr i b op.1.length op.2.1.length
    refine ⟨q,decode_opcodeSource a c w (blockSpectators hb j) har hbr (numberedBits hb j) he i b op ht,?_⟩
    rw [entry,liveTable,seeds_eq hb j]
    change Benes.RawRepresents _ (portTable (directTableQuery j w i b op.1.length op.2.1.length))
    have H := directTable_represents hb j w har hbr i b op.1.length op.2.1.length
    have inv : q.symm = q := opcodeSource_inv a c w (blockSpectators hb j) har hbr i b _ _
    cases dir <;> simp only [push,Bool.cond_true,Bool.cond_false,inv] <;> exact H
  · have H := rawRouting_benes hb j w har hbr he i b
    change Benes.RawRepresents _ (RoutingTable.rawRouting (typedRoute (box := box) j i b)).1 ∧
      Benes.RawRepresents _ (RoutingTable.rawRouting (typedRoute (box := box) j i b)).2 at H
    rcases hm with rfl|rfl
    · refine ⟨p,D.1,?_⟩
      rw [entry,liveTable,seeds_eq hb j]
      cases dir
      · exact H.2
      · exact H.1
    · refine ⟨p.symm,D.2,?_⟩
      rw [entry,liveTable,seeds_eq hb j]
      cases dir
      · exact H.1
      · exact H.2

section Emitted

variable {k L : ℕ} (h : BoxShape.Valid k L (CoprimeBox.box k)) [∀ i, NeZero (modulus (CoprimeBox.box k) i)]

/-- Every computed block entry has the physical block width and the exact
scattering graph of the selected local action, including absent fields. -/
theorem directory_represents (dir : Bool) (s : Fin (directedPlan (dir,tally k)).length)
    (b : Fin ((CoprimeBox.box k).length/4))
    (hp : (directedPlan (dir,tally k))[s.val].2.1 = kindCode .permutation) :
    let r := (directedPlan (dir,tally k))[s.val]
    let e := blockWord h b
    ∃ (p : Equiv.Perm (BlockAddress (BoxAxis (CoprimeBox.box k)) b)) (t : Benes.RawTable),
      (readBlock r.2 b.val).elim (.permutation (Equiv.refl _)) (boxSlot (physicalLayout h) b) = .permutation p ∧
      (directory (dir,tally k,tally s.val))[b.val]? = some (tally (physicalWidth (box := CoprimeBox.box k) b),t) ∧
      Benes.RawRepresents (e.symm.trans ((push r.1 p).trans e)) t := by
  let r := (directedPlan (dir,tally k))[s.val]
  let g := PermHeader.block (CoprimeBox.box k) b
  have hperm : r.2.1 = (false,false) := hp
  have hr : r ∈ directedPlan (dir,tally k) := List.getElem_mem _
  have entry := directory_entry dir s b
  cases hz : readBlock r.2 b.val with
  | none =>
    refine ⟨Equiv.refl _,(blockEntry (g,r.1,none)).2,?_,?_,idle_rep h b r.1⟩
    · change (readBlock r.2 b.val).elim _ _ = _
      rw [hz]
      rfl
    · rw [entry]
      change some (fromRow (r,tally b.val,g)) = _
      simp only [fromRow,tally_length,hperm,ite_true, if_true,hz]
      exact congrArg (fun w => some (w,(blockEntry (g,r.1,none)).2)) (PermHeader.width_eq h b)
  | some z =>
    obtain ⟨i,j,op,_,z₁,hc⟩ := directed_permutation_cases hr hp b hz
    have zeq : z = (encode (i,j,op),z.2) := Prod.ext z₁ rfl
    obtain ⟨p,hs,ht⟩ := live_rep h b r.1 i j op z.2 hc
    refine ⟨p,(blockEntry (g,r.1,some z)).2,?_,?_,?_⟩
    · change (readBlock r.2 b.val).elim _ _ = _
      rw [hz]
      exact zeq ▸ hs
    · rw [entry]
      change some (fromRow (r,tally b.val,g)) = _
      simp only [fromRow,tally_length,hperm,ite_true, if_true,hz]
      exact congrArg (fun w => some (w,(blockEntry (g,r.1,some z)).2)) (PermHeader.width_eq h b)
    · simpa only [← zeq] using ht

end Emitted

end ShortFourier.BatchWord.PermDirectory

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

variable (hb : BoxShape.Valid (maskWidth p b G low) L box) (hd : 4 ≤ box.length)
  (pos : 0<G) (fit : low+2*((b+1)*G)+c ≤ maskWidth p b G low)
  (π : Equiv.Perm (Fin (maskWidth p b G low)))

/-- The conjugated, computed batch realizes the selected switch operations on every
natural record position, including spare entries of the padded residue box. -/
theorem execute_batch (which : Fin (box.length/4) → ℕ) (tables : Fin (box.length/4) → RawTable)
    (stage : Bool × ℕ) (batch : ℕ) (active : Fin b → Fin (box.length/4))
    (wide : ∀ q, stage.2 < physicalWidth (box := box) (active q))
    (selected : ∀ q, which (active q) = batch)
    (complete : ∀ j, which j = batch → stage.2 < physicalWidth (box := box) j → ∃ q, active q = j)
    (placed : ∀ q, π (targetPos pos fit q) = packedPort hb hd ⟨active q,⟨stage.2,wide q⟩⟩)
    (covered : ∀ q (i : Fin (physicalWidth (box := box) (active q))), i.val ≠ stage.2 →
      ∃ a : Fin c, π (controlPos fit a) = packedPort hb hd ⟨active q,i⟩)
    (cert : ∀ q, ∃ f : Equiv.Perm (Word (physicalWidth (box:=box) (active q))),
      RawRepresents f (tables (active q)))
    (y : Block 2 (maskWidth p b G low)) :
    let ctrl := switchControl (physicalWidth (box:=box)) tables active
      (fun q i => PermutationLayout.offset π G low b (packedPort hb hd ⟨q,i⟩)) stage.1 stage.2
    packedRecord hb hd (flatAddress 2 _ (naturalStage π ctrl y)) =
      batchStage which (physicalWidth (box:=box)) (fun _ : Unit => tables) stage batch
        (packedRecord hb hd (flatAddress 2 _ y)) := by
  intro ctrl
  apply natural_batch hb hd pos fit π ctrl which tables stage batch active wide selected complete placed
  intro q
  obtain ⟨f,hf⟩ := cert q
  let j : Fin (physicalWidth (box:=box) (active q)) := ⟨stage.2,wide q⟩
  have query := relocated_query pos fit π (fun i => packedPort hb hd ⟨active q,i⟩) hf stage.1 j
    (fun i hi => covered q i (fun eq => hi (Fin.ext eq))) y
  have word : (fun i => Controlled.prefixBit y (packedPort hb hd ⟨active q,i⟩)) =
      (packedRecord hb hd (flatAddress 2 _ y)).2 (active q) :=
    funext fun i => (packedRecord_blockBit hb hd y (active q) i).symm
  dsimp only [ctrl,switchControl]
  simpa only [word,j] using query

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationPrepare
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus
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

/-- Direction and switch depth, low reserve and stride, total address width, the
emitted local switch tables, and the active block indices. -/
noncomputable abbrev Seed := ((Bool × Tally) × (Tally × Tally) × Tally) × Directory × List Tally

noncomputable def fields (x : Seed) :=
  FieldDirectory.batch ((widths x.2.1,x.1.1.2),x.2.2)

theorem fields_poly : Poly fields :=
  (show Poly (fun x : Seed => ((widths x.2.1,x.1.1.2),x.2.2)) by fun_prop).compose FieldDirectory.batch_poly

noncomputable def placement (x : Seed) :=
  PermutationLayout.directory (x.1.2.2,x.1.2.1,
    ((fields x).map Prod.fst).flatten,((fields x).map Prod.snd).flatten)

theorem placement_poly : Poly placement := by
  have a := (fields_poly.compose (Poly.maps _ (Easy.fst (X:=List Tally) (Y:=List Tally)).poly)).compose Easy.flatten.poly
  have b := (fields_poly.compose (Poly.maps _ (Easy.snd (X:=List Tally) (Y:=List Tally)).poly)).compose Easy.flatten.poly
  exact ((show Poly (fun x : Seed => x.1.2.2) by fun_prop).pair
    ((show Poly (fun x : Seed => x.1.2.1) by fun_prop).pair (a.pair b))).compose PermutationLayout.directory_poly

noncomputable def prepare (x : Seed) : Staging :=
  let v := placement x
  (v.1, plan (x.1.1,(x.2.1,v.2),x.2.2))

@[fun_prop] theorem prepare_poly : Poly prepare := by
  have ctx := (show Poly (fun x : Seed => x.2.1) by fun_prop).pair placement_poly.sndCompose
  exact placement_poly.fstCompose.pair (((show Poly (fun x : Seed => x.1.1) by fun_prop).pair
    (ctx.pair (show Poly (fun x : Seed => x.2.2) by fun_prop))).compose plan_poly)

noncomputable def seed {d b : ℕ} (w : Fin d → ℕ) (t : Fin d → RawTable) (sel : Fin b → Fin d)
    (side : Bool) (j k G low : ℕ) : Seed :=
  (((side,tally j),(tally low,tally G),tally k),
    List.ofFn (fun u => (tally (w u),t u)), List.ofFn fun q => tally (sel q).val)

variable {d b k G low : ℕ} (w : Fin d → ℕ) (total : ∑ q, w q = k) (sel : Fin b → Fin d)
  (inj : Function.Injective sel) (tables : Fin d → RawTable) (side : Bool) (j : ℕ) (wide : ∀ q, j < w (sel q))
  (pos : 0<G) (fit : low+2*((b+1)*G)+FieldDirectory.controlCount w sel j ≤ k)

include inj
set_option maxHeartbeats 1200000 in
/-- The actual emitted staging data spells the preparatory permutation and its inverse,
and all local switch details in the new physical prefix. Every live switch has its target
in the sparse bank and all its other inputs in the prefix. -/
theorem prepare_spec :
    ∃ π : Equiv.Perm (Fin k),
      (∀ q, π (targetPos pos fit q) = FieldDirectory.finitePort w total ⟨sel q,⟨j,wide q⟩⟩) ∧
      (∀ q (i : Fin (w (sel q))), i.val ≠ j →
        ∃ a, π (controlPos fit a) = FieldDirectory.finitePort w total ⟨sel q,i⟩) ∧
      prepare (seed w tables sel side j k G low) =
        ((Reflections.table π,Reflections.table π.symm),makePlan side j [] (w ∘ sel) (tables ∘ sel)
          (fun q i => PermutationLayout.offset π G low b (FieldDirectory.finitePort w total ⟨sel q,i⟩))) := by
  have ha := FieldDirectory.targetBank_injective w total sel j inj wide
  have hb := FieldDirectory.controlBank_injective w total sel j inj
  have hc := FieldDirectory.target_ne_control w total sel j wide
  obtain ⟨π,ht,hs,_,out⟩ := directory_spec ha hb hc pos fit
  refine ⟨π,ht,?_,?_⟩
  · intro q i hi
    obtain ⟨a,e⟩ := FieldDirectory.covered w total sel j q i hi
    exact ⟨a,(hs a).trans e⟩
  · have fs : fields (seed w tables sel side j k G low) = FieldDirectory.selectedRows w sel j := by
      simp [fields,seed,widths,FieldDirectory.selectedRows,List.map_ofFn,Function.comp_def]
    have place : placement (seed w tables sel side j k G low) =
         ((Reflections.table π,Reflections.table π.symm),List.ofFn fun j => tally (PermutationLayout.offset π G low b j)) := by
      unfold placement
      rw [fs,FieldDirectory.batch_targets w total sel j wide,FieldDirectory.batch_controls w total sel j wide]
      exact out
    rw [prepare,place]
    congr 1
    exact plan_eq w tables sel (fun q i => FieldDirectory.finitePort w total ⟨q,i⟩)
      (FieldDirectory.finitePort_val w total) _ side j

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal compiled switch controls and their action on every native Fourier record -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader
open IntegerMultiplication Adic Code Strip Controlled Controlled.PermutationLayout BoxFin

/-- Read all controls from the batch header and the actual scanned address prefix. -/
noncomputable def maskBits (q : Staging × List Bool) :=
  (buildBatch (Prod.fst : RawTable × List Bool → RawTable) (q.1.2,q.2)).map queryBit

@[fun_prop] theorem maskBits_poly : Poly maskBits := by
  exact ((show Poly (fun q : Staging × List Bool => (q.1.2,q.2)) by fun_prop).compose
    (buildBatch_poly [] Prod.fst Easy.fst.poly)).compose (Poly.maps queryBit queryBit_poly)

variable {p b G low L : ℕ} {box : List (ℕ × ℕ)} [∀ i, NeZero (modulus box i)]
  (hb : BoxShape.Valid (maskWidth p b G low) L box) (hd : 4 ≤ box.length)
  (tables : Fin (box.length/4) → RawTable) (active : Fin b → Fin (box.length/4))
  (hinj : Function.Injective active) (which : Fin (box.length/4) → ℕ) (stage : Bool × ℕ)
  (batch : ℕ) (wide : ∀ q, stage.2 < physicalWidth (box:=box) (active q))
  (selected : ∀ q, which (active q) = batch)
  (complete : ∀ j, which j = batch → stage.2 < physicalWidth (box:=box) j → ∃ q, active q = j)
  (pos : 0<G) (fit : low+2*((b+1)*G)+FieldDirectory.controlCount
    (physicalWidth (box:=box)) active stage.2 ≤ maskWidth p b G low)
  (cert : ∀ q, ∃ f : Equiv.Perm (Word (physicalWidth (box:=box) (active q))),
    RawRepresents f (tables (active q)))

include hinj wide selected complete pos fit cert in
/-- The two scanned position tables are inverse, and between the two permutations the
literal polynomial mask program performs precisely the prescribed block switches. -/
theorem native_seed :
    let w := physicalWidth (box:=box)
    let k := maskWidth p b G low
    let out := prepare (seed w tables active stage.1 stage.2 k G low)
    ∃ π : Equiv.Perm (Fin k), ∃ ctrl : Block 2 p → Fin b → Bool,
      out.1 = (Reflections.table π,Reflections.table π.symm) ∧
      (∀ z, maskBits (out,List.ofFn (Controlled.prefixBit z)) = List.ofFn (ctrl z)) ∧
      ∀ y, packedRecord hb hd (flatAddress 2 _ (naturalStage π ctrl y)) =
        batchStage which w (fun _ : Unit => tables) stage batch
          (packedRecord hb hd (flatAddress 2 _ y)) := by
  let w := physicalWidth (box:=box)
  let total := sum_physicalWidth hb hd
  obtain ⟨π,targ,others,out⟩ := prepare_spec w total active hinj tables stage.1 stage.2 wide pos fit
  let inv := fun (q : Fin (box.length/4)) (i : Fin (w q)) =>
    PermutationLayout.offset π G low b (packedPort hb hd ⟨q,i⟩)
  let ctrl := switchControl w tables active inv stage.1 stage.2 (p:=p)
  refine ⟨π,ctrl,congrArg Prod.fst out,?_,?_⟩
  · intro z
    rw [maskBits,out,buildBatch_plan]
    simp only [List.map_ofFn]
    rfl
  · exact execute_batch hb hd pos fit π which tables stage batch active wide selected complete targ others cert

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSeed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building a physical switch-pass header from its directed Fourier row -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader
open IntegerMultiplication Code Staff Strip Carry ShortFourier.BatchWord Controlled

noncomputable abbrev RowPass := PermDirectory.Query × (Bool × Tally) × Tally

noncomputable def scale : Regime Tally := ⟨Code.size,send,Dom.base _⟩

theorem scale_value : Realizes scale (fun x : Tally => x.length) := by
  change Poly (fun x : Tally => tally x.length)
  simpa only [recover_tally] using (Poly.identity (X := Tally))

theorem logarithm : Realizes scale (fun x : Tally => Nat.clog 2 (x.length+1)) :=
  (Figure.of_spoken (scale_value.plus (.fix 1))).short_log

theorem stride_poly : Poly (fun x : Tally => tally (guardWidth x.length)) :=
  (Realizes.fix 7).plus ((Realizes.fix 2).times logarithm)

/-- The pass header includes the row tables, the cutoffs used by the physical
program, and the ordered list of active block numbers. -/
noncomputable def rowSeed (D : ℕ) (x : RowPass) : Seed :=
  let k := x.1.2.1
  ((x.2.1,(tally (payloadBits D k.length),tally (guardWidth k.length)),k),
    PermDirectory.directory x.1,FieldDirectory.activeRow (x.1,x.2.2,x.2.1.2))

theorem rowSeed_eq {k L : ℕ} (hb : BoxShape.Valid k L (CoprimeBox.box k)) (D : ℕ) (dir : Bool)
    (row : Tally) (side : Bool) (j β : ℕ) :
    rowSeed D ((dir,tally k,row),(side,tally j),tally β) =
      (((side,tally j),(tally (payloadBits D k),tally (guardWidth k)),tally k),
        PermDirectory.directory (dir,tally k,row),
        List.ofFn (fun q => tally (FieldDirectory.selectBlock k β j
          (BoxFin.physicalWidth (box := CoprimeBox.box k)) q).val)) := by
  simp only [rowSeed,tally_length,FieldDirectory.activeRow_eq hb dir row β j]


/-- Join an arbitrary Fourier row's generated switch tables with its own pass
parameters. The compiler emits both whole-address permutations and the switch plan. -/
noncomputable def fullHeader (D : ℕ) (x : RowPass) : Staging := prepare (rowSeed D x)

variable {k L : ℕ} (hb : BoxShape.Valid k L (CoprimeBox.box k)) (D : ℕ) (dir : Bool)
  (row : Tally) (side : Bool) (j β : ℕ)
  (tables : Fin ((CoprimeBox.box k).length/4) → RawTable)

include hb in
theorem fullHeader_eq
    (entries : ∀ q, (PermDirectory.directory (dir,tally k,row))[q.val]? =
      some (tally (BoxFin.physicalWidth (box := CoprimeBox.box k) q),tables q)) :
    let w := BoxFin.physicalWidth (box := CoprimeBox.box k)
    fullHeader D ((dir,tally k,row),(side,tally j),tally β) =
      prepare (seed w tables (FieldDirectory.selectBlock k β j w) side j k (guardWidth k) (payloadBits D k)) := by
  intro w
  rw [fullHeader,rowSeed_eq hb]
  apply congrArg prepare
  apply congrArg (fun dirs : Directory => (((side,tally j),(tally (payloadBits D k),tally (guardWidth k)),tally k),
    dirs,List.ofFn (fun q => tally (FieldDirectory.selectBlock k β j w q).val)))
  have len := congrArg List.length (PermHeader.rowWidths hb dir row)
  simp only [List.length_map,List.length_ofFn] at len
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using len
  · intro i hi _
    let q : Fin ((CoprimeBox.box k).length/4) := ⟨i,len ▸ hi⟩
    have e := entries q
    simpa only [List.getElem_ofFn] using (Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans e))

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

/-- Exact behavior of one compiled pass on the entire native array, with both
position sweeps and the evaluated per-row control word fixed by the raw header. -/
noncomputable def RealizesBatch {k L p b G low : ℕ} {box : List (ℕ × ℕ)} [∀ i, NeZero (modulus box i)]
    (hb : BoxShape.Valid k L box) (hd : 4 ≤ box.length) (out : Staging)
    (tables : Fin (box.length/4) → RawTable) (which : Fin (box.length/4) → ℕ)
    (stage : Bool × ℕ) (batch : ℕ) : Prop :=
  ∃ e : maskWidth p b G low = k, ∃ π : Equiv.Perm (Fin (maskWidth p b G low)),
    ∃ ctrl : Block 2 p → Fin b → Bool,
      out.1 = (Reflections.table π,Reflections.table π.symm) ∧
      (∀ z, maskBits (out,List.ofFn (Controlled.prefixBit z)) = List.ofFn (ctrl z)) ∧
      ∀ y, let rank := fun w => Fin.cast (congrArg (2^·) e) (flatAddress 2 _ w)
        packedRecord hb hd (rank (naturalStage π ctrl y)) =
          batchStage which (physicalWidth (box:=box)) (fun _ : Unit => tables) stage batch (packedRecord hb hd (rank y))

variable {k L D : ℕ} [∀ i,NeZero (modulus (CoprimeBox.box k) i)]
  (hb : BoxShape.Valid k L (CoprimeBox.box k)) (hd : 4 ≤ (CoprimeBox.box k).length)
  (budget : BoxPasses k D 2) (dir : Bool) (row : Tally) (side : Bool) (j β : ℕ)
  (tables : Fin ((CoprimeBox.box k).length/4) → RawTable)

include budget
set_option maxHeartbeats 1200000 in
theorem fullHeader_batch
    (entries : ∀ q, (PermDirectory.directory (dir,tally k,row))[q.val]? = some (tally (W k q),tables q))
    (cert : ∀ q, ∃ f : Equiv.Perm (Word (W k q)), RawRepresents f (tables q)) :
    RealizesBatch (p:=highBits D k β j) (b:=live k β j) (G:=guardWidth k) (low:=payloadBits D k)
      hb hd (fullHeader D ((dir,tally k,row),(side,tally j),tally β)) tables
      (fun q => q.val / capacity k) (side,j) β := by
  let active := FieldDirectory.selectBlock k β j (W k)
  have good := FieldDirectory.selectBlock_live k β j (W k)
  have wide (q) : j < W k (active q) := (good q).2
  have chosen (q) : (active q).val / capacity k = β := (good q).1
  have all (q) (hs : q.val / capacity k = β) (hj : j < W k q) : ∃ a, active a = q :=
    (FieldDirectory.selectBlock_range k β j (W k) q).mpr ⟨hs,hj⟩
  have bound := FieldDirectory.activeLayout_le (W k) budget.width_bound budget.fits budget.reserves β j
  dsimp only at bound
  have cnt := FieldDirectory.controlCount_eq (W k) active j wide
  let c := FieldDirectory.controlCount (W k) active j
  have cap : payloadBits D k+2*((live k β j+1)*guardWidth k)+c ≤ k := by
    change payloadBits D k+2*(((FieldDirectory.activeBlocks k β j (W k)).length+1)*guardWidth k)+
      FieldDirectory.controlCount (W k) active j ≤ k
    rw [cnt]
    dsimp only [active]
    omega
  have pos : 0 < guardWidth k := by unfold guardWidth; omega
  have eq : maskWidth (highBits D k β j) (live k β j) (guardWidth k) (payloadBits D k) = k := by
    rw [maskWidth_eq _ _ _ _ pos,highBits]
    omega
  let h' : BoxShape.Valid (maskWidth (highBits D k β j) (live k β j) (guardWidth k) (payloadBits D k)) L
      (CoprimeBox.box k) := eq.symm ▸ hb
  have fit : payloadBits D k+2*((live k β j+1)*guardWidth k)+c ≤
      maskWidth (highBits D k β j) (live k β j) (guardWidth k) (payloadBits D k) := eq.symm ▸ cap
  have result := native_seed h' hd tables active active.injective (fun q => q.val / capacity k) (side,j) β
    wide chosen all pos fit (fun q => cert (active q))
  dsimp only at result
  rw [RealizesBatch,fullHeader_eq hb D dir row side j β tables entries]
  obtain ⟨π,ctrl,emitted,read,action⟩ := result
  have front : prepare (seed (W k) tables active side j
      (maskWidth (highBits D k β j) (live k β j) (guardWidth k) (payloadBits D k)) (guardWidth k) (payloadBits D k)) =
      prepare (seed (W k) tables active side j k (guardWidth k) (payloadBits D k)) := by rw [eq]
  refine ⟨eq,π,ctrl,?_,?_,?_⟩
  · rw [← front]
    exact emitted
  · rw [← front]
    exact read
  · intro y
    simpa only [packed_cast h' hb hd eq] using action y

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

variable {k L p b G low : ℕ} {box : List (ℕ × ℕ)} [∀ i, NeZero (modulus box i)]
variable (hb : BoxShape.Valid k L box) (hd : 4 ≤ box.length)

noncomputable def declaredStage (e : maskWidth p b G low=k) (π : Equiv.Perm (Fin (maskWidth p b G low)))
    (ctrl : Block 2 p → Fin b → Bool) (y : Block 2 k) :=
  castWord e (naturalStage π ctrl ((castWord e).symm y))

variable {out : Staging} {tables : Fin (box.length/4) → RawTable} {which : Fin (box.length/4) → ℕ}
  {stage : Bool × ℕ} {batch : ℕ}

universe u

/-- The literal sparse-mask program pulls arbitrary payloads through the same permutation
that the batched switch scatters. Both the layout-width and declared-width forms are given. -/
theorem RealizesBatch.pull (h : RealizesBatch (p:=p) (b:=b) (G:=G) (low:=low) hb hd out tables which stage batch) :
    let net := batchStage which (physicalWidth (box:=box)) (fun _ : Unit => tables) stage batch
    ∃ e : maskWidth p b G low=k, ∃ π : Equiv.Perm (Fin (maskWidth p b G low)), ∃ ctrl : Block 2 p → Fin b → Bool,
      out.1 = (Reflections.table π,Reflections.table π.symm) ∧
      (∀ z, maskBits (out,List.ofFn (Controlled.prefixBit z)) = List.ofFn (ctrl z)) ∧
      Function.Involutive (naturalStage π ctrl) ∧
      (∀ {V : Type u} (f : PackedAddress Unit (physicalWidth (box:=box)) → V) y,
        f (recordAddress hb hd (castWord e (naturalStage π ctrl y))) =
          scatter net f (recordAddress hb hd (castWord e y))) ∧
      ∀ {V : Type u} (f : PackedAddress Unit (physicalWidth (box:=box)) → V) y,
        f (recordAddress hb hd (declaredStage e π ctrl y)) = scatter net f (recordAddress hb hd y) := by
  intro net
  obtain ⟨e,π,ctrl,emitted,mask,act⟩ := h
  have comm (y) : recordAddress hb hd (castWord e (naturalStage π ctrl y)) =
      net (recordAddress hb hd (castWord e y)) := by
    simpa only [recordAddress,Equiv.trans_apply,castWord_rank] using act y
  have inv : net.symm = net := batchStage_selfInverse ..
  have pull {V : Type u} (f : PackedAddress Unit (physicalWidth (box:=box)) → V) y :
      f (recordAddress hb hd (castWord e (naturalStage π ctrl y))) =
        scatter net f (recordAddress hb hd (castWord e y)) := by
    change _ = f (net.symm _)
    rw [inv,comm]
  refine ⟨e,π,ctrl,emitted,mask,?_,@pull,?_⟩
  · intro y
    apply (castWord e).injective
    apply (recordAddress hb hd).injective
    rw [comm,comm]
    simpa only [inv] using net.symm_apply_apply (recordAddress hb hd (castWord e y))
  · intro V f y
    simpa only [declaredStage,Equiv.apply_symm_apply] using pull f ((castWord e).symm y)

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationDirectoryTicket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the permutation directory from a chronological stage ticket -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord.PermDirectory

open IntegerMultiplication Code Strip FixedLayerTickets NearSquareRoot.Space

/-- The ticket retains the physical width, transform direction and matrix-list index. -/
noncomputable def forTicket (t : Ticket) := directory (t.2.2.1,t.2.1,t.2.2.2)

@[simp] theorem forTicket_header (dir : Bool) (k s : Tally) :
    forTicket (header ((dir,k),s)) = directory (dir,k,s) := rfl

/-- A valid chronological matrix index, with its actual query stored in unary. -/
noncomputable abbrev ValidStage := (u : Bool × ℕ) × Fin (directedPlan (u.1,tally u.2)).length

noncomputable def stageKey (u : ValidStage) : Key × Tally := ((u.1.1,tally u.1.2),tally u.2.val)

theorem stageKey_gauge : Dom (fun u : ValidStage => u.1.2) (fun u => size (stageKey u)) := by
  let w (u : ValidStage) := u.1.2
  have base : Dom w (fun u => size (u.1.1,tally u.1.2)) :=
    ⟨1,3,fun u => by simp [size_prod,size_tally,size_bit,w];omega⟩
  have plan := (directedPlan_poly.on base).length base
  have idx : Dom w (fun u : ValidStage => u.2.val) := plan.mono (fun u =>
    u.2.isLt.le.trans (Code.duration _).le)
  apply (((Dom.const w 2).mul ((Dom.base w).add idx)).add (Dom.const w 5)).mono
  intro u
  simp [stageKey,w,size_prod,size_bit,size_tally]
  omega

end ShortFourier.BatchWord.PermDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectiveSeed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating permutation headers with the reserve exponent supplied in unary -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader

open IntegerMultiplication Code Staff Strip Carry ShortFourier.BatchWord Controlled

/-- Compute the low payload cutoff from two unary arguments, including the
reserve exponent supplied by the selected candidate. -/
theorem jointLow_poly : Poly (fun z : Tally × Tally => tally (payloadBits z.1.length z.2.length)) := by
  let r : Regime (Tally × Tally) := ⟨Code.size,send,Dom.base _⟩
  have d : Realizes r (fun z => z.1.length) := by
    change Poly (fun z : Tally × Tally => tally z.1.length)
    simpa only [recover_tally] using (Poly.identity (X := Tally × Tally)).fstCompose
  have k : Realizes r (fun z => z.2.length) := by
    change Poly (fun z : Tally × Tally => tally z.2.length)
    simpa only [recover_tally] using (Poly.identity (X := Tally × Tally)).sndCompose
  exact d.times (Figure.of_spoken (k.plus (.fix 1))).short_log

/-- Generate the common pass parameters, row table and active block indices. -/
theorem jointRowSeed_poly : Poly (fun z : Tally × RowPass => rowSeed z.1.length z.2) := by
  have k : Poly (fun z : Tally × RowPass => z.2.1.2.1) := by fun_prop
  have d : Poly (fun z : Tally × RowPass => z.1) := by fun_prop
  have side : Poly (fun z : Tally × RowPass => z.2.2.1) := by fun_prop
  have dirs := (show Poly (fun z : Tally × RowPass => z.2.1) by fun_prop).compose
    PermDirectory.directory_poly
  have ids := (show Poly (fun z : Tally × RowPass => (z.2.1,z.2.2.2,z.2.2.1.2)) by fun_prop).compose
    FieldDirectory.activeRow_poly
  exact (side.pair ((((d.pair k).compose jointLow_poly).pair (k.compose stride_poly)).pair k)).pair
    (dirs.pair ids)

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepGeometry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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

/-- Full width, prepared prefix width, guard parameter, live block count and low reserve. -/
noncomputable abbrev Geometry := Tally × Tally × Tally × Tally × Tally
noncomputable abbrev PlacedHeader := Geometry × Staging

theorem scalar {X : Type} [Codec X] (f : X → Tally) (P : Poly f) :
    Realizes (params X) (fun x => (f x).length) := by
  change Poly (fun x : X => tally (f x).length)
  simpa only [recover_tally] using P

noncomputable def geometry (x : Seed) : Geometry :=
  let k := x.1.2.2
  let G := x.1.2.1.2.length
  let low := x.1.2.1.1
  let b := x.2.2.length
  (k,tally (k.length-(2*((b+1)*G)+low.length)),tally (G-1),tally b,low)

theorem geometry_poly : Poly geometry := by
  have k : Poly (fun x : Seed => x.1.2.2) := by fun_prop
  have low : Poly (fun x : Seed => x.1.2.1.1) := by fun_prop
  have G := scalar (fun x : Seed => x.1.2.1.2) (by fun_prop)
  have b : Realizes (params Seed) (fun x => x.2.2.length) := by
    change Poly (fun x : Seed => tally x.2.2.length)
    simpa only [ruler,tally,List.map_const'] using
      (show Easy (fun x : Seed => ruler x.2.2) from Easy.ruler Easy.snd.sndCompose).poly
  have H := G.minused (.fix 1)
  have padded := (Realizes.fix 2).times ((b.plus (.fix 1)).times G)
  have high := (scalar _ k).minused (padded.plus (scalar _ low))
  exact k.pair (Regime.Has.pair (r := params Seed) high (Regime.Has.pair H (Regime.Has.pair b low)))

noncomputable def preparedGeometry (x : Seed) : PlacedHeader := (geometry x, prepare x)

theorem preparedGeometry_poly : Poly preparedGeometry := geometry_poly.pair prepare_poly

/-- The single header contains all masks, relocations and the rulers used by
the physical rearrangement, including when the selected batch is empty. -/
noncomputable def placedHeader (q : Tally × RowPass) : PlacedHeader :=
  preparedGeometry (rowSeed q.1.length q.2)

theorem placedHeader_poly : Poly placedHeader :=
  Code.Poly.compose (f := fun q : Tally × RowPass => rowSeed q.1.length q.2)
    (g := preparedGeometry) jointRowSeed_poly preparedGeometry_poly

/-- True dimensions are read from the full width, guard stride and the enumerated
active row length, even if the finite switch plan contains no entries. -/
theorem geometry_eq {k L : ℕ} (hb : BoxShape.Valid k L (CoprimeBox.box k)) (D : ℕ) (dir : Bool)
    (row : Tally) (side : Bool) (j β : ℕ) :
    let w := BoxFin.physicalWidth (box := CoprimeBox.box k)
    let b := (FieldDirectory.activeBlocks k β j w).length
    let G := guardWidth k
    let B := payloadBits D k
    let z : RowPass := ((dir,tally k,row),(side,tally j),tally β)
    placedHeader (tally D,z) =
      ((tally k,tally (k-(2*((b+1)*G)+B)),tally (G-1),tally b,tally B),fullHeader D z) := by
  dsimp only
  rw [placedHeader,tally_length,rowSeed_eq hb,preparedGeometry]
  apply Prod.ext
  · simp only [geometry,tally_length,List.length_ofFn]
  · exact congrArg prepare (rowSeed_eq hb D dir row side j β).symm

end Benes.PackedBatchHeader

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

/-- Physical switch table read from one numbered directory entry. -/
noncomputable def switchTable (dir : Bool) (s : ℕ) (b : Fin ((CoprimeBox.box k).length/4)) : Benes.RawTable :=
  ((directory (dir,tally k,tally s))[b.val]?.getD ([],[])).2

/-- Undirected local permutation in the indexed Fourier row, including idle blocks. -/
noncomputable def localPermutation (r : Directed) (b : Fin ((CoprimeBox.box k).length/4)) :
    Equiv.Perm (BlockAddress (BoxAxis (CoprimeBox.box k)) b) :=
  slotPermutation ((readBlock r.2 b.val).elim (.permutation (Equiv.refl _)) (boxSlot (physicalLayout h) b))

/-- Source read by the directed permutation matrix. -/
noncomputable def localSource (r : Directed) (b : Fin ((CoprimeBox.box k).length/4)) :=
  (push r.1 (localPermutation h r b)).symm

theorem switchTable_spec (dir : Bool) (s : Fin (directedPlan (dir,tally k)).length)
    (hp : (directedPlan (dir,tally k))[s.val].2.1 = kindCode .permutation)
    (b : Fin ((CoprimeBox.box k).length/4)) :
    let r := (directedPlan (dir,tally k))[s.val]
    let e := blockWord h b
    (readBlock r.2 b.val).elim (.permutation (Equiv.refl _)) (boxSlot (physicalLayout h) b) =
        .permutation (localPermutation h r b) ∧
      Benes.RawRepresents (e.symm.trans ((localSource h r b).symm.trans e)) (switchTable dir s.val b) := by
  obtain ⟨p,t,hp',ht,hr⟩ := directory_represents h dir s b hp
  dsimp only
  simp only [localPermutation,localSource,hp',slotPermutation,switchTable,ht,Option.getD_some,Equiv.symm_symm]
  exact ⟨trivial,hr⟩

end
end ShortFourier.BatchWord.PermDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepGeometryRow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical geometry and switch tables of an actual directed Fourier pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord.PermDirectory

open IntegerMultiplication Code SynchronizedLayers SynchronizedLayers.ScheduleProgram BoxFin

theorem switchTable_entry {k L : ℕ} (h : BoxShape.Valid k L (CoprimeBox.box k))
    [∀ i, NeZero (modulus (CoprimeBox.box k) i)] (dir : Bool)
    (s : Fin (directedPlan (dir,tally k)).length)
    (hp : (directedPlan (dir,tally k))[s.val].2.1 = kindCode .permutation)
    (b : Fin ((CoprimeBox.box k).length/4)) :
    (directory (dir,tally k,tally s.val))[b.val]? =
      some (tally (physicalWidth (box := CoprimeBox.box k) b),switchTable dir s.val b) := by
  obtain ⟨_,_,_,entry,_⟩ := directory_represents h dir s b hp
  simp only [switchTable,entry,Option.getD_some]

end ShortFourier.BatchWord.PermDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationUniversal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One Fourier switch domain for all widths, reserve parameters and array payloads -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader
open IntegerMultiplication Code Strip Controlled SynchronizedPermutationBudget
open SynchronizedLayers.ScheduleProgram ShortFourier.BatchWord

/-- A literal pass in a directed Fourier word. Putting the reserve parameter in this
domain lets a single fixed program handle every admissible value of that parameter. -/
structure PassPoint where
  k : ℕ
  D : ℕ
  dir : Bool
  row : Fin (directedPlan (dir,tally k)).length
  kind : (directedPlan (dir,tally k))[row.val].2.1 = kindCode .permutation
  budget : BoxPasses k D 2
  long : 4 ≤ (CoprimeBox.box k).length
  side : Bool
  depth : Fin (SynchronizedPermutationBudget.width k)
  batch : Fin (batches ((CoprimeBox.box k).length / 4) k)

namespace PassPoint

noncomputable def query (x : PassPoint) : Tally × RowPass :=
  (tally x.D,(x.dir,tally x.k,tally x.row.val),(x.side,tally x.depth.val),tally x.batch.val)

noncomputable def descriptor (x : PassPoint) : PlacedHeader := placedHeader x.query

theorem reserve_le (x : PassPoint) : x.D ≤ x.k := by
  have fit := x.budget.fits
  have log : 0 < Nat.clog 2 (x.k+1) := by
    by_contra! h
    have one := Nat.le_pow_clog (b:=2) (by decide) (x.k+1)
    rw [show Nat.clog 2 (x.k+1)=0 by omega,Nat.pow_zero] at one
    unfold SynchronizedPermutationBudget.width at fit
    omega
  have h : x.D ≤ payloadBits x.D x.k := Nat.le_mul_of_pos_right _ log
  have room := x.budget.reserves
  omega

theorem batch_le (x : PassPoint) : x.batch.val ≤ 2*x.k := by
  have wd : 0<SynchronizedPermutationBudget.width x.k := by unfold SynchronizedPermutationBudget.width; positivity
  have fit := x.budget.fits
  have cap := batch_count_le (j:=1) (by decide) wd (BoxFin.blockCount_le x.budget.valid) (by simpa using fit)
  have idx := x.batch.isLt
  change x.batch.val < batchCount _ _ _ _ at idx
  omega

/-- Even while the reserve parameter varies, the complete prepared-header input has
polynomial size in the natural address width. The stage number is measured in the
actual generated word and the batch number in its actual division-based schedule. -/
theorem query_gauge : Dom k (fun x => size x.query) := by
  let key (x : PassPoint) : PermDirectory.ValidStage := ⟨(x.dir,x.k),x.row⟩
  have row := PermDirectory.stageKey_gauge.map key
  have base : Dom k (fun x => 32*(x.k+1)) := ⟨1,32,fun x => by simp⟩
  apply (row.add base).mono
  intro x
  have r := reserve_le x
  have b := batch_le x
  have w := x.budget.fits
  have j := x.depth.isLt
  simp only [query,PermDirectory.stageKey,key,size_prod,size_tally,size_bit,tally_length]
  omega

theorem descriptor_gauge : Dom k (fun x => size x.descriptor) :=
  (placedHeader_poly.on query_gauge).length query_gauge

/-- The raw header of the physical switch routine contains exactly the descriptor
emitted by the scheduling program. Extra mathematical parameters can vary freely. -/
noncomputable def regime {X : Type} (point : X → PassPoint) : Regime X :=
  ⟨fun x => (point x).k,fun x => send (point x).descriptor,descriptor_gauge.map point⟩

theorem geometry (x : PassPoint) :
    x.descriptor = ((tally x.k,tally (highBits x.D x.k x.batch.val x.depth.val),tally (guardWidth x.k-1),
      tally (live x.k x.batch.val x.depth.val),tally (payloadBits x.D x.k)),fullHeader x.D x.query.2) := by
  exact geometry_eq x.budget.valid x.D x.dir (tally x.row.val) x.side x.depth.val x.batch.val

/-- The intrinsic header has the same table semantics on the universal domain as on a
fixed tuple. The native word and digit payload do not enter the table program. -/
theorem realizes (x : PassPoint) :
    letI := BoxFin.modulus_neZero x.budget.valid
    RealizesBatch (p:=highBits x.D x.k x.batch.val x.depth.val) (b:=live x.k x.batch.val x.depth.val)
      (G:=guardWidth x.k) (low:=payloadBits x.D x.k) x.budget.valid x.long x.descriptor.2
      (PermDirectory.switchTable x.dir x.row.val) (fun q => q.val / capacity x.k) (x.side,x.depth.val) x.batch.val := by
  let _ := BoxFin.modulus_neZero x.budget.valid
  rw [geometry]
  apply fullHeader_batch x.budget.valid x.long x.budget
  · exact PermDirectory.switchTable_entry x.budget.valid x.dir x.row x.kind
  · intro q
    exact ⟨_,(PermDirectory.switchTable_spec x.budget.valid x.dir x.row x.kind q).2⟩

end PassPoint
end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationUniversalNative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform physical batch sweep with the reserve degree selected after compilation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader.PassPoint
open IntegerMultiplication Code Strip Adic Packed Loom Controlled BoxFin Space
open SynchronizedPermutationBudget ShortFourier.BatchWord Controlled.PositionProgram

noncomputable def high (x : PassPoint) := highBits x.D x.k x.batch.val x.depth.val
noncomputable def count (x : PassPoint) := live x.k x.batch.val x.depth.val
noncomputable def suffix (x : PassPoint) := payloadBits x.D x.k

variable {X : Type} (point : X → PassPoint)

noncomputable abbrev fields (x : PassPoint) := physicalWidth (box:=CoprimeBox.box x.k)

noncomputable def rank (x : PassPoint) : Block 2 x.k ≃ PackedAddress Unit x.fields :=
  letI := modulus_neZero x.budget.valid
  recordAddress x.budget.valid x.long

noncomputable def network (x : PassPoint) : Equiv.Perm (PackedAddress Unit x.fields) :=
  batchStage (fun q => q.val / capacity x.k) x.fields
    (fun _ : Unit => PermDirectory.switchTable x.dir x.row.val) (x.side,x.depth.val) x.batch.val

end Benes.PackedBatchHeader.PassPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepExecute
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One fixed bounded program for all Fourier batch descriptors and record arrays -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader.PassPoint
open IntegerMultiplication Code Adic Strip Loom FixedPoint Controlled Space PositionProgram SynchronizedPermutationBudget

noncomputable section

/-- The data transported by a pass can be an arbitrary coefficient array. -/
noncomputable abbrev Input := (p : PassPoint) × (PackedAddress Unit p.fields → Record p.k)

noncomputable def move (s : Input) : Input := ⟨s.1,scatter s.1.network s.2⟩

noncomputable def volumeB (p : PassPoint) : ℕ := 2^p.k * (2*(componentBits p.k+1))

noncomputable def beads (s : Input) : Tree :=
  stripe (line 2 s.1.k) fun a => strip (Series.natural (2*(componentBits s.1.k+1))) (Dusk.stock (s.2 (s.1.rank a)))

end
end Benes.PackedBatchHeader.PassPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectiveChoice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal position tables and control vectors for the emitted Fourier batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader.PassPoint
open IntegerMultiplication Code Adic Strip Loom FixedPoint Controlled
open Controlled.PermutationLayout Space PositionProgram

noncomputable section

noncomputable abbrev nativeWidth (p : PassPoint) := maskWidth p.high p.count (guardWidth p.k) p.suffix

/-- Actual emitted tables determine all representations up to the equality of
their induced action on the natural addresses. -/
structure Placement (p : PassPoint) where
  width : p.nativeWidth = p.k
  route : Equiv.Perm (Fin p.nativeWidth)
  flag : Block 2 p.high → Fin p.count → Bool
  tables : p.descriptor.2.1 = (Reflections.table route,Reflections.table route.symm)
  vector : ∀ z : Block 2 p.high, maskBits (p.descriptor.2,List.ofFn (Controlled.prefixBit z)) = List.ofFn (flag z)
  address : ∀ a, p.rank (castWord width (naturalStage route flag a)) =
    p.network.symm (p.rank (castWord width a))

noncomputable def charts (s : Input) := line 2 s.1.nativeWidth
noncomputable def grain (s : Input) := Series.natural (2*(componentBits s.1.k+1))

end
end Benes.PackedBatchHeader.PassPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationPassProgram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single emitted batch program for both unrestricted and fast executions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader.PassPoint
open IntegerMultiplication Code Adic Strip Loom Packed FixedPoint Controlled Controlled.PermutationLayout
open Space PositionProgram SynchronizedPermutationBudget EffectiveBoundedTask

noncomputable section
set_option maxHeartbeats 500000

noncomputable abbrev result (s : Input) := beads (move s)

noncomputable def charge (ρ : ℝ) (p : PassPoint) : ℕ :=
  p.volumeB*(positionFactor ρ p.k+rowFactor p.k ρ+1)

end
end Benes.PackedBatchHeader.PassPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationPointFinite
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resource maxima at a fixed physical switch width and reserve -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader.PassPoint
open IntegerMultiplication Code FixedPoint SynchronizedPermutationBudget SynchronizedLayers.ScheduleProgram
open ShortFourier.BatchWord

/-- One width and one reserve identify a finite collection of physical switch calls,
including all admissible row descriptors and every representable record array. -/
noncomputable abbrev Fiber (k D : ℕ) := {s : Input // s.1.k = k ∧ s.1.D = D}

noncomputable abbrev Coordinates (k : ℕ) :=
  (dir : Bool) × Fin (directedPlan (dir,tally k)).length × Bool ×
    Fin (SynchronizedPermutationBudget.width k) × Fin (batches ((CoprimeBox.box k).length/4) k) ×
    (PackedAddress Unit (BoxFin.physicalWidth (box := CoprimeBox.box k)) → Record k)

noncomputable def coordinates (s : Input) : Coordinates s.1.k :=
  ⟨s.1.dir,s.1.row,s.1.side,s.1.depth,s.1.batch,s.2⟩

noncomputable def encode {k D : ℕ} (s : Fiber k D) : Coordinates k := s.2.1 ▸ coordinates s.1

theorem encode_injective {k D : ℕ} : Function.Injective (@encode k D) := by
  rintro ⟨⟨⟨kx,Dx,dx,rx,tx,bx,lx,sx,jx,cx⟩,vx⟩,hx,ex⟩
    ⟨⟨⟨ky,Dy,dy,ry,ty,by',ly,sy,jy,cy⟩,vy⟩,hy,ey⟩ eqn
  change kx = k at hx
  change Dx = D at ex
  change ky = k at hy
  change Dy = D at ey
  subst kx
  subst Dx
  subst ky
  subst Dy
  change (⟨dx,rx,sx,jx,cx,vx⟩ : Coordinates k) = ⟨dy,ry,sy,jy,cy,vy⟩ at eqn
  have dirEq := congrArg Sigma.fst eqn
  change dx = dy at dirEq
  subst dy
  have payloadEq := eq_of_heq (Sigma.mk.inj eqn).2
  simp only [Prod.mk.injEq] at payloadEq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := payloadEq
  rfl

noncomputable instance finiteFiber (k D : ℕ) : Finite (Fiber k D) := by
  let _ : Finite (Record k) := Finite.of_injective _ (QuadraticAlgebra.equivProd
    (-1 : Dusk.day (componentBits k)) 0).injective
  exact Finite.of_injective _ encode_injective

/-- The reserve is bounded by the physical width on every admissible ticket. -/
noncomputable instance finiteAtWidth (k : ℕ) : Finite {s : Input // s.1.k = k} := by
  let f (x : {s : Input // s.1.k = k}) : (d : Fin (k+1)) × Fiber k d.val :=
    ⟨⟨x.1.1.D,Nat.lt_succ_of_le (x.1.1.reserve_le.trans_eq x.2)⟩,x.1,x.2,rfl⟩
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (congrArg (fun z => z.2.val) e))

noncomputable local instance instFintypeFiber (k D : ℕ) : Fintype (Fiber k D) := Fintype.ofFinite _

/-- Maximum for an arbitrary resource measurement on the finite fiber. An empty
fiber contributes zero, so all widths have a defined resource profile. -/
noncomputable def maximumAt (k D : ℕ) (f : Input → ℕ) : ℕ :=
  Finset.univ.sup (fun x : Fiber k D => f x.val)

end Benes.PackedBatchHeader.PassPoint

end NearSquareRoot
end Computability
end OAI
end


