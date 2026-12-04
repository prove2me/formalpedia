-- Prove2me | Definitions.hex_38.hex_30.Def_OAIQ684N018
-- name    : OAIQ684N018
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:34:55.955485+00:00
-- url     : https://prove2.me/theorems/38307ff6-bf35-5e3f-aadb-162faceb79c7
-- title:
--   Definitions bundle OAIQ684N018 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 579 declarations of OpenAI's Lean: 182 definitions, 4 inductive types or structures and 393 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Dune.acute`, `OAI.Computability.IntegerMultiplication.Dune.entry_`, `OAI.Computability.IntegerMultiplication.Dune.pickS`, `OAI.Computability.IntegerMultiplication.Lea.answer`, `OAI.Computability.IntegerMultiplication.Lea.downP`, `OAI.Computability.IntegerMultiplication.Lea.ear`, `OAI.Computability.IntegerMultiplication.Lea.emit`, `OAI.Computability.IntegerMultiplication.Lea.inputs`, `OAI.Computability.IntegerMultiplication.Lea.lot`, `OAI.Computability.IntegerMultiplication.Lea.rays`, `OAI.Computability.IntegerMultiplication.Lea.scale0`, `OAI.Computability.IntegerMultiplication.Lea.spritz`, `OAI.Computability.IntegerMultiplication.Lea.stripT`, `OAI.Computability.IntegerMultiplication.Lea.tokenP`, `OAI.Computability.IntegerMultiplication.Lea.water`, `OAI.Computability.IntegerMultiplication.Lea.words`, `OAI.Computability.IntegerMultiplication.Phase.order_`, `OAI.Computability.IntegerMultiplication.Wave.Crown`, `OAI.Computability.IntegerMultiplication.Wave.Evidence`, `OAI.Computability.IntegerMultiplication.Wave.Packr`, `OAI.Computability.IntegerMultiplication.Wave.Per`, `OAI.Computability.IntegerMultiplication.Wave.PiScale`, `OAI.Computability.IntegerMultiplication.Wave.Pprice`, `OAI.Computability.IntegerMultiplication.Wave.Signa`, `OAI.Computability.IntegerMultiplication.Wave.countK`, `OAI.Computability.IntegerMultiplication.Wave.cover_s`, `OAI.Computability.IntegerMultiplication.Wave.curveV`, `OAI.Computability.IntegerMultiplication.Wave.lookS`, `OAI.Computability.IntegerMultiplication.Wave.offset`, `OAI.Computability.IntegerMultiplication.Wave.rLabel`, `OAI.Computability.IntegerMultiplication.Wave.receipt`, `OAI.Computability.IntegerMultiplication.Wave.tell`, `OAI.Computability.IntegerMultiplication.Wave.wheel`, `OAI.Computability.IntegerMultiplication.Wave.α`, `OAI.Computability.IntegerMultiplication.budgetB`, `OAI.Computability.IntegerMultiplication.inpSt`, `OAI.Computability.IntegerMultiplication.longS`, `OAI.Computability.IntegerMultiplication.n0`, `OAI.Computability.IntegerMultiplication.outSt`, `OAI.Computability.IntegerMultiplication.shortS` and 146 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `IntegerMultiplication_Dune_Gate`, `IntegerMultiplication_Dune_Lace`, `IntegerMultiplication_Dune_Mask`, `IntegerMultiplication_Dune_Site`, `IntegerMultiplication_Foundation`, `IntegerMultiplication_Grid_Comp`, `IntegerMultiplication_Grid_Estimate`, `IntegerMultiplication_Grid_Value`, `IntegerMultiplication_Halo_Color`, `IntegerMultiplication_Halo_Group`, `IntegerMultiplication_Halo_Minor`, `IntegerMultiplication_Lea_Assembly`, `IntegerMultiplication_Lea_Crops`, `IntegerMultiplication_Lea_Input`, `IntegerMultiplication_Lea_Output`, `IntegerMultiplication_Lea_Pose`, `IntegerMultiplication_Lea_Ruler`, `IntegerMultiplication_Lea_Wintry`, `IntegerMultiplication_Net_Second`, `IntegerMultiplication_Olive_Market`, `IntegerMultiplication_Param_Axis`, `IntegerMultiplication_Param_Cut`, `IntegerMultiplication_Param_Wage`, `IntegerMultiplication_Phase_Guild`, `IntegerMultiplication_Scale_Deeds`, `IntegerMultiplication_Scale_Newsroom`, `IntegerMultiplication_Scale_Season`, `IntegerMultiplication_Scale_Stars`, `IntegerMultiplication_Wave_Chart`, `IntegerMultiplication_Wave_Frame`, `IntegerMultiplication_Wave_Liner`, `IntegerMultiplication_Wave_Local`, `IntegerMultiplication_Wave_Numbers`, `IntegerMultiplication_Wave_Reel`, `IntegerMultiplication_Wave_Terminal`, `IntegerMultiplication_Wave_Ticket`, `IntegerMultiplication_Well_Mist`, `NearSquareRoot_CRTControlledCross`, `NearSquareRoot_CRTControlledEffectiveCross`, `NearSquareRoot_CRTControlledEffectiveFlat`, `NearSquareRoot_CRTControlledEffectiveHighRow`, `NearSquareRoot_CRTControlledEffectiveMaskRows`, `NearSquareRoot_CRTControlledEffectiveRect`, `NearSquareRoot_CRTControlledEffectiveRectPrep`, `NearSquareRoot_CRTControlledEffectiveRectRate`, `NearSquareRoot_CRTControlledEffectiveRectangle`, `NearSquareRoot_CRTControlledEffectiveSelection`, `NearSquareRoot_CRTControlledEffectiveXor`, `NearSquareRoot_CRTControlledElementary`, `NearSquareRoot_CRTControlledElementaryRun`, `NearSquareRoot_CRTControlledFlatGate`, `NearSquareRoot_CRTControlledFlatSwapList`, `NearSquareRoot_CRTControlledFlatSwapSchedule`, `NearSquareRoot_CRTControlledFlatSwaps`, `NearSquareRoot_CRTControlledMask`, `NearSquareRoot_CRTControlledMaskRowCommand`, `NearSquareRoot_CRTControlledRepair`, `NearSquareRoot_CRTControlledReserveCutoff`, `NearSquareRoot_CRTControlledReserveSmallRun`, `NearSquareRoot_CRTControlledRotate`, `NearSquareRoot_CRTControlledRow`, `NearSquareRoot_CRTControlledRowControls`, `NearSquareRoot_CRTControlledTrimmed`, `NearSquareRoot_CRTPositionChunkSwap`, `NearSquareRoot_CRTPositionCommand`, `NearSquareRoot_CRTPositionEffectiveTable`, `NearSquareRoot_CRTPositionFourCommand`, `NearSquareRoot_CRTPositionFourCommandCutoff`, `NearSquareRoot_CRTPositionFourCommandPrepare`, `NearSquareRoot_CRTPositionFourCommandRun`, `NearSquareRoot_CRTPositionFourCommandSwaps`, `NearSquareRoot_CRTPositionFourCommandWidths`, `NearSquareRoot_CRTPositionNamedBranch`, `NearSquareRoot_CRTPositionNamedOpcode`, `NearSquareRoot_CRTPositionNamedPacked`, `NearSquareRoot_CRTPositionNamedSingleton`, `NearSquareRoot_CRTPositionNamedSum`, `NearSquareRoot_CRTPositionNamedSwap`, `NearSquareRoot_CRTPositionNamedSwapView`, `NearSquareRoot_CRTPositionOpcodeCall`, `NearSquareRoot_CRTPositionOpcodeStage`, `NearSquareRoot_CRTPositionPackedDispatch`, `NearSquareRoot_CRTPositionProgramTable`, `NearSquareRoot_CRTPositionRowCommandCaps`, `NearSquareRoot_CRTPositionRowCommandLow`, `NearSquareRoot_CRTPositionRowCommandPackets`, `NearSquareRoot_CRTPositionRowCommandRun`, `NearSquareRoot_CRTPositionSingletonStage`, `NearSquareRoot_CRTPositionSmallCommand`, `NearSquareRoot_CRTPositionWindowRow`, `NearSquareRoot_CRTTableBatch`, `NearSquareRoot_CRTTableBenesQuery`, `NearSquareRoot_CRTTableBoxRun`, `NearSquareRoot_CRTTableElimination`, `NearSquareRoot_CRTTableEntry`, `NearSquareRoot_CRTTableFullLevel`, `NearSquareRoot_CRTTableInput`, `NearSquareRoot_CRTTableLayerProduct`, `NearSquareRoot_CRTTableLevel`, `NearSquareRoot_CRTTableLevelEntry`, `NearSquareRoot_CRTTableNativePlan`, `NearSquareRoot_CRTTableNativePlanSpec`, `NearSquareRoot_CRTTableNode`, `NearSquareRoot_CRTTablePackedLayer`, `NearSquareRoot_CRTTablePackedRun`, `NearSquareRoot_CRTTablePackedSchedule`, `NearSquareRoot_CRTTablePrefixProgram`, `NearSquareRoot_CRTTablePrepared`, `NearSquareRoot_CRTTableRelocate`, `NearSquareRoot_CRTTableSchedule`, `NearSquareRoot_CRTTableStage`, `NearSquareRoot_CRTTableStageHeader`, `NearSquareRoot_CRTTableStageSlots`, `NearSquareRoot_CRTTableStageStream`, `NearSquareRoot_InterchangeAddress`, `NearSquareRoot_InterchangeBatchFrame`, `NearSquareRoot_InterchangeROMAddressAffineLanes`, `NearSquareRoot_InterchangeROMAddressAffineNative`, `NearSquareRoot_PhysicalWalshParamLiterals`, `NearSquareRoot_PhysicalWalshXorGate`, `NearSquareRoot_PhysicalWalshXorOpcode`, `NearSquareRoot_PhysicalWalshXorOpcodeCommand`, `NearSquareRoot_PhysicalWalshXorOpcodeTotal`, `NearSquareRoot_PhysicalWalshXorRowData`, `NearSquareRoot_PhysicalWalshXorRowEnds`, `NearSquareRoot_PhysicalWalshXorRowsCommand`, `NearSquareRoot_PhysicalWalshXorRowsTotal`, `NearSquareRoot_PrecisionGridTask`, `NearSquareRoot_ShortWord`, `NearSquareRoot_SynchronizedPermutationBudgetSuffix`, `NearSquareRoot_SynchronizedPermutationNativeCompiled`, `NearSquareRoot_SynchronizedPermutationNativeEnvelope`, `NearSquareRoot_SynchronizedPermutationPassProgram`, `NearSquareRoot_SynchronizedPermutationSweepEffectiveChoice`, `NearSquareRoot_SynchronizedPermutationSweepPlace`.
--
--   **Imports.** It imports the published bundles `Def_OAIIntMulTapeModel`, `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002` and `Def_OAIQ684E003`; the bundles `OAIQ684N011`, `OAIQ684N012`, `OAIQ684N013`, `OAIQ684N014` and `OAIQ684N015` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N022`, `OAIQ684N023`, `OAIQ684N024`, `OAIQ684N030`, `OAIQ684N031` and `OAIQ684N033`.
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
import Definitions.hex_80.hex_b5.Def_OAIQ684N011
import Definitions.hex_42.hex_36.Def_OAIQ684N012
import Definitions.hex_80.hex_25.Def_OAIQ684N013
import Definitions.hex_ed.hex_c2.Def_OAIQ684N014
import Definitions.hex_a5.hex_c4.Def_OAIQ684N015

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Cut
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Filter

theorem faces_hold :
    Large fun n=> 1≤ faces n ∧ 1 ≤ scouts n := by
  filter_upwards [batch,dim_grows.eventually (eventually_ge_atTop 3)] with n h v
  have s : 1 ≤ scouts n := by unfold scouts; omega
  refine ⟨(Nat.le_div_iff_mul_le (chunk_pos n)).2 (by unfold facing; nlinarith [Nat.mul_le_mul_right (span_ n) s]),s⟩

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Axis
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

theorem axis_more :
    Large fun n=> ∀ i < lanes n,
      budget n ≤ moduli n i ∧ moduli n i < side n i ∧ side n i ≤ 2^budget n := by
  filter_upwards [axis_margins,rooms 2 1] with n h v i t
  obtain ⟨x,_⟩ := h i t
  refine ⟨?_,x.strict (Nat.pow_pos (by decide)) (lanes_pos _),(side_le n i).2.trans (upright _)⟩
  have q := x.far (lanes_pos _)
  have e := (side_le n i).1
  rw [pow_one] at v
  omega

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Second
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Shuttle
open Finset Matrix Motif Carnival Tensor _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo Walsh
theorem trust : cycle.ok := ok_net _ Triple.phase_near_symm
theorem quiet : cycle.smooth (Place.road adapt) := smooth_net _

variable {R : Type} [CommRing R]
theorem signed (c : Quarter R) (y : FPclock → R) (w : FPclock) :
    cycle.logical c.half y (route w) = sign w * y w :=
  run_net Triple.phase _ (Triple.phase_good _ c.two) y w

end Net.Shuttle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Guild
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.ShortFourier.swapHalf_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Walsh Net.Tensor Strip Strip.Dims Strip.Optic Packed Loom
open Finset Matrix
variable (J W U : Type) [Fintype J] [DecidableEq J] [Fintype W]

noncomputable section
open Net.Shuttle Net.Motif Net.Motif.Carnival
noncomputable def order_ : Guild Point FPclock Mark Motif.sigma := by
  classical
  letI := Shuttle.pieces
  refine {
    large := by rw [dim, Shuttle.volume]; norm_num [Motif.radix]
    order := Fintype.equivFin Point
    rank := ?_
    engine := Shuttle.cycle
    civil := Shuttle.trust
    band := addressPhase
    edge := Place.road adapt
    ticket := allow
    direction := Shuttle.quiet
    pay := fun a b e=>?_
    witness := Shuttle.witness
    scar := fun
    | .inr (.inl _) => true
    | _ => false
    due := route
    answer := ?_
    result := Shuttle.profile
    less := price }
  · let a : Motif.Piece := Classical.arbitrary _
    exact Fintype.card_pos_iff.mpr (Nonempty.intro (Sum.inl fun _ => a))
  · obtain ⟨l,c,d,e⟩ := howMany a b e
    exact ⟨⟨l,d,c,e⟩⟩
  intros R I c x w
  cases w with
  | inl a => simpa [sign,c.null] using signed c x (.inl a)
  | inr v =>
    cases v with
    | inl a => simpa [sign,c.moon] using signed c x (.inr (.inl a))
    | inr a => simpa [sign,c.null] using signed c x (.inr (.inr a))

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Value
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Morse.twiceR _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.length_faceWord _root_.OAI.Computability.NearSquareRoot.ShortFourier.swapHalf_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Net Net.Walsh Net.Tensor Matrix Finset
variable {I J K R : Type} [Fintype I] [DecidableEq I]
variable {k l : ℕ}
noncomputable section

-- Walsh-H application via retinal. may leverage all input upper values scaled by 2^p, no overflow assuming sum value <2^k. Hom argument via patch
theorem imageLaw [CommRing R] (q : Cell→+*R) (i:Fin l) (x : Axon.Scr I l→Cell) :
    q ∘ (Axon.zoom i Walsh.F *ᵥ x) = Axon.zoom i Walsh.F *ᵥ (q ∘ x) := by
  funext v
  rw [Function.comp_apply, Axon.retinal _,Axon.retinal _]
  simp only [Tensor.app,map_sum,map_mul,map_prod]
  have s (x y : B) : q (Walsh.F x y) = Walsh.F x y := by
    unfold Walsh.F; dsimp only [of_apply]; split <;> simp
  simp only [s,Function.comp_def]

theorem law_norm (i:Fin l) (x : Axon.Scr I l → ℂ) (v:ℝ) (h:∀ i,‖x i‖≤ v) (z : Axon.Scr I l) :
    ‖(Axon.zoom i F *ᵥ x) z‖ ≤ 2^(Fintype.card I)*v := by
  classical
  rw [Axon.retinal _]
  unfold Tensor.mat
  let m (q : Walsh.Addr I) := (∏ j:I,(Walsh.F (Axon.who i z j) (q j):ℂ))*x (Axon.replaceAt i z q)
  change ‖∑ q,m q‖≤_
  have e (q) : ‖m q‖ ≤ v := by
    unfold m; rw [norm_mul,norm_prod] -- v rw? invalid rewrite def
    have z (x y:B) : ‖(F x y:ℂ)‖=1 := by unfold F; dsimp only [of_apply]; split <;> simp
    simp_rw [z]
    simp; exact h _
  calc
   _ ≤ ∑ q : Walsh.Addr I, v := norm_sum_le_of_le _ (fun i _=> e i)
   _ = _ := by simp [Walsh.Addr, Tensor.Vec, Walsh.B]

theorem realH (p k:ℕ) (i : Fin l) (x : Axon.Scr I l→Dusk.Grain k)
    (v:ℝ) (h : ∀ i,‖meaning p k (x i)‖≤ v)
    (d : (2:ℝ)^p*2^(Fintype.card I)*v < 2^k) :
    meaning p k ∘ (Axon.zoom i F *ᵥ x) = Axon.zoom i F *ᵥ (meaning p k ∘ x) := by
  let s := aspect ∘ x
  let C := toC ∘ s
  have e (i): ‖C i‖ ≤ (2:ℝ)^p*v := by
    have g := h i; unfold meaning at g
    rw [norm_div,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num] at g
    change ‖C i‖/(2:ℝ)^p≤ v at g
    rw [div_le_iff₀ (by positivity),mul_comm] at g
    exact g
  let y := Axon.zoom i F *ᵥ s
  have sizeY q :
      ‖toC (y q)‖ < (2:ℝ)^k := by
    change ‖(toC ∘ y) q‖ < _
    unfold y; rw [imageLaw]
    exact (law_norm i C _ e q).trans_lt (by nlinarith)
  have ret : x=wrapMap k ∘ s := funext fun t=> (back (x t)).symm
  have scaled :
      meaning p k ∘ x= (((2:ℂ)^p)⁻¹ : ℂ) • (toC ∘ s) := by
    funext t; simp [s,meaning,div_eq_mul_inv,mul_comm]
  rw [scaled,mulVec_smul]
  funext z
  nth_rw 1 [ret]
  rw [← imageLaw]
  change toC (aspect (wrapMap k (y z)))/ _= (((2:ℂ)^p)⁻¹)*(Axon.zoom i F *ᵥ (toC ∘ s)) z
  have a : focus k (y z) := short _ (into _) (sizeY z)
  rw [← imageLaw,recovers _ a]; exact div_eq_mul_inv .. |>.trans (mul_comm ..)
end
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Wage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Net Real

/-- many tabulateds (e.g. imaging). -/
theorem sparseFund (c:ℕ) :
    ∃ k : ℕ,∀ n a, a≤ c*(budget n+1) →
      (Grid.tax a:ℝ)*(lanes n:ℝ) * ((lanes n:ℝ)^29+1) ≤ k * fund n := by
  obtain ⟨k,e⟩ := relativeTax c
  refine ⟨k*2,fun n a h=>?_⟩
  have i := e n a h
  let d:= (lanes n:ℝ)
  have W : d^29+1 ≤ 2*d^29 := by
    have s: (1:ℝ)≤d^29 := one_le_pow₀ (man n)
    linarith
  calc
    _ ≤ k*d^((9:ℝ)/10)*d*(2*d^29) := by gcongr
    _ ≤ (k*2:ℕ)*d^(31:ℕ) := by
      have t : d^((9:ℝ)/10) ≤ d := Real.rpow_le_self_of_one_le (man n) (by norm_num)
      push_cast
      calc
       _ ≤ k*d*d*(2*d^29) := by gcongr
       _ = _ := by ring
    _ ≤ _ := by gcongr; exact ranger n 31 (le_trans (by norm_num) allow.2.2.2)

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Season
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Scale
open IntegerMultiplication.Fourier Param Filter

theorem season : Large Season := by
  filter_upwards [dim_grows.eventually (eventually_ge_atTop (64*(H0+20))),axis_more,axis_margins,load_r,field_,full_volume,
    Param.faces_hold, Param.batch,Param.spar,cut_large] with n p q e f g w t y x s
  exact ⟨p,fun i t=> (q i t).1,fun i t=> (e i t).1,fun i t => (e i t).2,
    f,g,w,t.1,y,x,s.2, Nat.le_trans (Nat.pow_pos (lanes_pos n)) s.1⟩

end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Deeds
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.ShortFourier.localV_rankBits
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
include Q
theorem dose : Realizes r (d i) := by
  let x:= Figure.of_spoken (Q.sourceSize i)
  have h := (Figure.of_spoken (Q.toCalendar.royalty n)).repeated (.fix 16)
  exact ((x.repeated (.fix 2)).quotients h).pay (((diameter (s i) (Q.sourceSize i)).pow 2).mono
    (fun j=>Nat.div_le_self ..))

open IntegerMultiplication.Fourier

theorem launch (k:(x:I)→ Spot (t i x)) (j:(x:I)→ Spot (s i x))
    (h:Figure r (fun x=>(k x).val)) (v:Figure r (fun x=>(j x).val)):
    ∃ f:(x:I)→G (n:=n) x, Satisfactory (fun x=>Scale.W (n x)) r f ∧ ∀ x,
      ‖meaning (Scale.F (n x)) (Scale.W (n x)) (f x)-win (d i x) (k x) (j x)‖≤ err (n x) := by
  have p (x:I) : d i x ≤ 2^(2*P (n x)) := by
    unfold d D Fourier.paramD
    apply (Nat.div_le_self ..).trans
    have e (i:Direction (n x)):
      moduli (n x) i ≤ 2^P (n x) := ((Q.shines x).upper i).1.trans ((Q.shines x).upper i).2
    rw [mul_comm 2,pow_mul]
    gcongr; exact e _
  let H:=Q.toCalendar
  obtain ⟨f,t,e⟩:= winds k (.of_spoken (Q.sourceSize i)) (.of_spoken (Q.targetSize i)) h j v
    (d i) (Scale.F ∘ n) (Scale.W ∘ n) (Scale.P ∘ n)
    (Q.dose i) (H.fraction _) (H.format _) (H.guide.fund _) p (headroom (n:=n))
  exact ⟨_,t,fun x=> (e x).trans (round_n _)⟩
set_option maxHeartbeats 370000 in
theorem settling (u:Bool)
    (a b:(x:I)→Spot (s i x))
    (p:Figure r (fun i=>(a i).val)) (h:Figure r (fun i=>(b i).val)) :
    ∃ f:(x:I)→G (n:=n) x, Satisfactory (Scale.W ∘ n) r f ∧ ∀ x,
      ‖φ (n:=n) x (f x)-Garden.climate u (Sieve i x (a x) (b x)) (s i x)‖≤ err (n x) := by
  let q:=Q.toCalendar
  have hr (x) : ‖Sieve i x (a x) (b x)‖*2^Scale.F (n x)+2<2^Scale.W (n x) := by
    apply lt_of_le_of_lt ?_ (model _)
    rw [Real.norm_eq_abs]; gcongr
    exact (resonances (Q.shines x) _ _ _).trans ((wash_le _).trans (hi_mono (n x) (by decide :24 ≤1000)))
  have V : ∃ f:(x:I)→G (n:=n) x, Satisfactory (Scale.W ∘ n) r f ∧ ∀ x,
      ‖φ (n:=n) x (f x)-Garden.climate u (Sieve i x (a x) (b x)) (s i x)‖≤ 2*Star.drop_ (Scale.F (n x)) :=
    Garden.sheeting (s:=s i) (t:=t i) (r:=r) (D:=d i) (l:=Scale.J ∘ n)
      (m:=Scale.K ∘ n) (F:=Scale.F ∘ n) (W:=Scale.W ∘ n)
      (i:=a) (j:=b)
      (Q.dose i) (Q.sourceSize i) (Q.targetSize i)
      (q.rate n) (q.drills n) p h
      (fun x v=> (q.shines x).mud (i x) v) (q.fraction _) (q.format _) u hr
  obtain ⟨f,t0,e⟩:= V
  exact ⟨f,t0,fun x=> (e x).trans ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 3) (drop_p (Scale.F (n x))).le).trans (round_n (n x)))⟩
end RoomLine
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Newsroom
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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
variable (Q:RoomLine r n a)

-- generalized gather of assignment with supplied estimates per entry
variable (v m : I→ℕ) (V:Realizes r v) (M:Realizes r m)

include Q
-- A table.
theorem catalog :
    ∃ B:(i:I)→Chart (n:=n) (RoomLine.t a) (RoomLine.s a) i,
      r.Has (Dossier (RoomLine.t a) (RoomLine.s a) B) ∧
      ∀ i x y,‖meaning (F (n i)) (W (n i)) (B i x y)-win (D (n i) (a i)) x y‖ ≤ err (n i) := by
  let v:=RoomLine.t a
  let m:=RoomLine.s a
  let V:= Q.targetSize a
  let M:= Q.sourceSize a
  let P i (x:Fin (v i)) (y:Fin (m i)) (b:ord n i) :=
    ‖meaning (F (n i)) (W (n i)) b-win (D (n i) (a i)) x y‖ ≤ err (n i)
  apply chorale v m V M P
  let R:=_root_.OAI.Computability.IntegerMultiplication.Staff.signal v V
  let g (x:Across v):=m x.1
  let G:Realizes R g:=landing v V m M
  let K:=Across g
  let T:= (Q.levels a v V)
  have H:= (T.levels _ g G)
  have e:= floor_ g G
  have f:= landing g G _ (floor_ v V)
  exact _root_.OAI.Computability.IntegerMultiplication.Scale.RoomLine.launch (I:=K) (fun i=>a i.1.1) H (fun i:K=>i.1.2) (fun i:K=>i.2)
    (Figure.of_spoken f) (Figure.of_spoken e)

theorem library (u:Bool) :
    ∃ B:(i:I)→Chart (n:=n) (RoomLine.s a) (RoomLine.s a) i,
      r.Has (Dossier (RoomLine.s a) (RoomLine.s a) B) ∧
      ∀ i x y,
        ‖meaning (F (n i)) (W (n i)) (B i x y)-
          Garden.climate u (RoomLine.Sieve a i x y) (RoomLine.s a i)‖ ≤ err (n i) := by
  let m:=RoomLine.s a
  let M:= Q.sourceSize a
  let P i (x:Fin (m i)) (y:Fin (m i)) (b:ord n i) :=
    ‖meaning (F (n i)) (W (n i)) b-Garden.climate u (RoomLine.Sieve a i x y) (RoomLine.s a i)‖ ≤ err (n i)
  apply chorale m m M M P
  let R:=_root_.OAI.Computability.IntegerMultiplication.Staff.signal m M
  let g (x:Across m):=m x.1
  let G:Realizes R g:=landing m M m M
  let K:=Across g
  let T:= (Q.levels a m M)
  have H:= (T.levels _ g G)
  have e:= floor_ g G
  have f:= landing g G _ (floor_ m M)
  exact settling (I:=K) (fun i=>a i.1.1) H u (fun i:K=>i.1.2) (fun i:K=>i.2)
    (Figure.of_spoken f) (Figure.of_spoken e)
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Stars
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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
include q

theorem sounds :
    ∃ z:(i:I)→ Vect n i,
      r.Has (ArrayScript n z) ∧
      ∀ (i:I) a j k,
        ‖meaning (F (n i)) (W (n i)) (z i a j k)-win (D (n i) a) j k‖ ≤ err (n i) := by
  obtain ⟨b,h,e⟩:= catalog _ (space n q)
  let Z (i:I) a j k := b ⟨i,a⟩ j k
  refine ⟨Z,?_,fun i a j k=>e ⟨i,a⟩ j k⟩
  exact harvest _ (q.royalty n)
    (fun i a=> List.ofFn fun j:Spot (side (n i) a)=> List.ofFn fun k:Spot (moduli (n i) a)=> Dusk.mark (Z i a j k)) h

theorem shrines (u:Bool) :
    ∃ z:(i:I)→Vest n i,r.Has (RestoreScript n z) ∧
    ∀ (i:I) a j k,
      ‖meaning (F (n i)) (W (n i)) (z i a j k)-Garden.climate u
      (mixTable (side (n i) a) (D (n i) a) (nhood (Scale.J (n i))) (Scale.K (n i)) j k)
      (moduli (n i) a)‖ ≤ err (n i) := by
  obtain ⟨b,h,e⟩:= library _ (space n q) u
  let Z (i:I) a j k := b ⟨i,a⟩ j k
  refine ⟨Z,?_,fun i a j k=>e ⟨i,a⟩ j k⟩
  exact harvest _ (q.royalty n) (fun i a=>List.ofFn fun j:Spot (moduli (n i) a)=>
    List.ofFn fun k:Spot (moduli (n i) a)=> mark (Z i a j k)) h

namespace Faculty
variable (v : Faculty n)

theorem obtain_ :
    ∃ v:Faculty n,v.quality n ∧ v.release n r := by
  obtain ⟨z,H,E⟩:= sounds n q
  choose b a t using shrines n q
  obtain ⟨k,V,Y⟩:= Scale.desk n q
  exact ⟨⟨z,b,k⟩,⟨E,fun i u j x y=>t u i j _ _,Y⟩,⟨H,a,V⟩⟩
end Faculty
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Estimate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Morse.twiceR _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.length_faceWord _root_.OAI.Computability.NearSquareRoot.ShortFourier.swapHalf_apply _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk Bits Hook
open Matrix Finset
noncomputable section
variable {n f k : ℕ} (p : ℕ) (q : Fin f→Word) (b : ℕ → Grain k)

theorem zoom_v (v:Gl (n:=n) (f:=f)) (i:Fin n) (x:Gl (n:=n) (f:=f)→ℂ) (B:ℝ) (h:∀ a,‖x a‖≤ B) :
    ‖(Axon.zoom i Net.Walsh.F *ᵥ x) v‖≤ amps f*B := by simpa [amps] using Grid.law_norm i x B h v

theorem sign_v (v:Gl (n:=n) (f:=f)) (i:Fin n) (x:Gl (n:=n) (f:=f)→ℂ) (B:ℝ) (h:∀ a,‖x a‖≤ B) :
    ‖spirit q i x v‖≤ amps f*B := by rw [spirit_r,norm_mul,twine_ok,one_mul]; exact zoom_v v i x B h

variable {d B:ℝ}
variable (d0 : 0 ≤ d) (B0 : 1 ≤ B) (d1 : d≤1)
variable (h : ∀ i:Fin (2^n),‖meaning p k (b i)-Axon.R n (i.val:ℕ)‖≤d)
include h d0 d1

variable (RD : 2/(2:ℝ)^p ≤ d)
include RD B0
theorem oneRound (i:Fin n) (x:Gl (n:=n) (f:=f)→Grain k)
    (v : ∀ i,‖Msec p (x i)‖ ≤ B)
    (fit : (2:ℝ)^p*2*(amps f*B)+2 < 2^k)
    (y:Gl (f:=f) (n:=n)) :
    ‖Msec p (effort p q b i x y) - spirit q i (Msec p ∘ x) y‖ ≤ d*(2*amps f*B) := by
  let Y := Axon.zoom i F *ᵥ x
  let X := Msec p (Y y)
  let T := twine i (Qu q) y
  let a := b (θ i (Bits.value ∘ q) y%2^n)
  let B₁ := meaning p k a
  have e : (2:ℝ)^p*2^Fintype.card (Fin f)*B < 2^k := by
    rw [Fintype.card_fin]
    unfold amps at fit
    have t : (0:ℝ) ≤ 2^p*2^f*B := by positivity
    linarith
  have eq : X=(Axon.zoom i F *ᵥ (meaning p k ∘ x)) y :=
    congrFun (realH p k i x B v e) y
  have y0 : ‖X‖≤ amps f*B := eq ▸ zoom_v y i _ B v
  obtain ⟨t₁,t₂⟩ := pitch p q b d1 h i y
  change ‖B₁-T‖≤_ at t₁
  change ‖B₁‖≤_ at t₂
  have haz : ‖X*B₁‖*2^p+2 < 2^k := by
    refine lt_of_le_of_lt ?_ fit
    have t : ‖X*B₁‖ ≤ (amps f*B)*2 := by rw [norm_mul]; gcongr; unfold amps; positivity
    nlinarith [mul_le_mul_of_nonneg_right t (by positivity : (0:ℝ) ≤ 2^p)]
  let Z := Msec p (effort p q b i x y)
  have z : ‖Z-X*B₁‖≤d := (confident p (Y y) a haz).trans RD
  rw [spirit_r]
  change ‖Z - T*(Axon.zoom i F *ᵥ (Msec p (k:=k) ∘ x)) y‖≤_
  rw [← eq,show Z-T*X = (Z-X*B₁)+(B₁-T)*X from by ring]
  calc
   _ ≤ ‖Z-X*B₁‖+‖(B₁-T)*X‖ := norm_add_le ..
   _ ≤ d+d*(amps f*B) := by rw [norm_mul]; gcongr
   _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (amps_v f) B0) d0]

omit d0 B0 d1 h RD
include d0 B0 d1 h RD
/-- k symbols grid postscaling controlled each round. -/
theorem traverse (x: Gl (n:=n) (f:=f)→ Grain k) (v: ∀ i,‖Msec p (x i)‖≤ B)
    (l : List (Fin n))
    (fit : (2:ℝ)^p*2*(B*(4*amps f)^l.length)+2 < 2^k) :
    let z := l.foldl (fun x i=> effort p q b i x) x
    let s := l.foldl (fun x i=> spirit q i x) (Msec p (k:=k) ∘ x)
    (∀ y,‖Msec p (z y)‖ ≤ B*(4*amps f)^l.length) ∧
    (∀ y,‖Msec p (z y)-s y‖≤ d*l.length*(B*(4*amps f)^l.length)) := by
  let A := amps f; have W := amps_v f
  induction l using List.reverseRecOn with
  | nil=> simpa using v
  | append_singleton l i ih =>
    let s := B*(4*A)^l.length
    have E : s*(4*A)=B*(4*A)^(l.length+1) := by rw [pow_succ]; ring
    have hS : 1≤ s := by unfold s; exact one_le_mul_of_one_le_of_one_le B0 (one_le_pow₀ (by unfold A; linarith))
    simp only [List.length_append,List.length_cons,List.length_nil, Nat.zero_add] at fit -- 1
    change (2:ℝ)^p*2*(B*(4*A)^(l.length+1))+2 < 2^k at fit
    rw [← E] at fit
    have ps : (0:ℝ)<2^p := by positivity
    obtain ⟨t₁,t₂⟩ := ih (lt_of_le_of_lt (by
        change (2:ℝ)^p*2*s+2 ≤ (2:ℝ)^p*2*(s*(4*A))+2
        gcongr; apply le_mul_of_one_le_right <;> (first|unfold A; linarith|linarith)) fit)
    let z := l.foldl (fun x i=> effort p q b i x) x
    let u := Msec p (k:=k) ∘ z
    let y := l.foldl (fun x i=> spirit q i x) (Msec p (k:=k) ∘ x)
    have t0 : (amps f)*s≤ s*(4*A) := by unfold A; nlinarith
    have f2 := lt_of_le_of_lt (show (2:ℝ)^p*2*(A*s)+2 ≤ _ by gcongr) fit
    have da (i_:Gl (n:=n) (f:=f)) := oneRound p q b d0 hS d1 h RD i z t₁ f2 i_
    change (∀ i,‖u i‖≤ s) at t₁
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_cons,List.length_nil]
    rw [← E]
    constructor
    · intro w
      let Z := Msec p (effort p q b i z w)
      let S := spirit q i u w
      have r : ‖S‖≤A*s := sign_v q w i _ s t₁
      have f : ‖Z-S‖ ≤ d*(2*A*s) := da w
      change ‖Z‖≤_
      have e := norm_add_le (Z-S) S
      rw [sub_add_cancel] at e
      have p : 0 ≤ A*s := by unfold A; positivity
      nlinarith [mul_le_mul_of_nonneg_right d1 p]
    intro w
    let Z := Msec p (effort p q b i z w)
    let S := spirit q i u w
    let T := spirit q i y w
    let ε := d*l.length*s
    have f : ‖Z-S‖ ≤ d*(2*A*s) := da w
    have e : ‖S-T‖ ≤ A*ε := by
      change ‖(spirit q i u-spirit q i y) w‖≤_
      rw [← spirit_s]
      exact sign_v q w i (u-y) ε t₂
    change ‖Z-T‖≤ d*((l.length+1:ℕ):ℝ)*(s*(4*A))
    push_cast
    have t := norm_add_le (Z-S) (S-T)
    rw [sub_add_sub_cancel] at t
    have C : 0≤d * s * A * l.length := by unfold A amps; positivity
    have J : 0 ≤ d*s*A := by unfold A amps; positivity
    unfold ε at e
    nlinarith

end
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Comp
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk Bits Hook
open Matrix Finset
noncomputable section
variable {n f k : ℕ} (p : ℕ) (q : Fin f→Word) (b : ℕ → Grain k)
variable (n)
variable {n}
variable (odd : ∀ i, Odd (Bits.value (q i):ℕ))
include odd
theorem latitude {d B:ℝ} (d0 : 0≤d) (B0:1≤B) (d1:d≤1)
    (RD:2/(2:ℝ)^p ≤ d)
    (a : ∀ i:Fin (2^n),‖Msec p (b i)-Axon.R n (i.val:ℕ)‖≤d)
    (x: Sat (n:=n) (f:=f) → Grain k)
    (t:∀i,‖Msec p (x i)‖ ≤ B)
    (fit : (2:ℝ)^p*2*(B*raygain n f)+2 < 2^k) :
    (∀ i,‖Msec p (azimuth p q b x i)‖≤B*raygain n f) ∧
    (∀ i,‖Msec p (azimuth p q b x i) - Grid.aim q (Msec p ∘ x) i‖ ≤ d*n*(B*raygain n f)) := by
  rw [← arp q odd]
  have e := traverse p q b d0 B0 d1 a RD x t (layers n) (by simpa only [layers,List.length_ofFn])
  dsimp only at e
  simp only [layers,List.length_ofFn] at e
  exact ⟨fun t=> e.1 _,fun t=> e.2 _⟩
end
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Color
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.look_s _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.ShortFourier.localV_rankBits _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Halo
open Param Scale Echo Cap IntegerMultiplication.Fourier Grid Axon Dusk Finset
variable {n k f:ℕ} (q:Fin f→Bits.Word) (b:ℕ→ Cone.G n)
noncomputable section

-- zap obeys Flow analog for farms on restricted index
theorem cert (odd:∀ i,Odd (Bits.value (q i)))
    (a:∀ i:Fin (2^k), ‖Cone.look n (b i)-Axon.R k (i.val:ℕ)‖ ≤err n)
    (t:(f+2)*k ≤ P n) (x:xy k f→ Cone.G n)
    {B:ℝ} (v:1≤B)(u:B≤hi n 750) (w:Bound (Cone.look n ∘ x) B):
    Bound (Cone.look n ∘ color q b x) (B*hi n 1) ∧
      Gap (Cone.look n ∘ color q b x) (trueC q (Cone.look n ∘ x)) (err n*B*hi n 2) := by
  let X:=x ∘ pixel
  have W : ∀ i:Sat (n:=k) (f:=f),‖Msec (Scale.F n) (X i)‖≤B := fun i=>w (pixel i)
  have rd : (2:ℝ)/2^Scale.F n ≤ err n := (round_n n).trans' (by
    unfold Star.drop_; rw [one_div,inv_pow,← div_eq_mul_inv]; gcongr; norm_num)
  have ex:=rayPay t
  have W0 : (2:ℝ)^Scale.F n*2*(B*raygain k f)+2<2^Scale.W n :=
    calc
    _ ≤ (hi n 1000)*(2:ℝ)^Scale.F n+2 := by
      rw [mul_assoc,mul_comm ((2:ℝ)^Scale.F n)]
      gcongr
      have y : 0 ≤ raygain k f := by unfold raygain amps; positivity
      calc
        _ ≤ 2*(hi n 750 * hi n 1):=by have D:=hi1 n 750; gcongr
        _ = 2*hi n 751 := by rw [heightA]
        _ ≤ _ := (overhead ..).trans (hi_mono _ (by decide))
    _ < _ := model n
  have Q:=latitude (Scale.F n) q b odd (invp n).le v (err1 n) rd a X W W0
  constructor
  · intro i
    apply (Q.1 (pixel.symm i)).trans
    gcongr
  intro i
  have j:=Q.2 (pixel.symm i)
  suffices H : Grid.aim q (Msec (Scale.F n) ∘ X) (pixel.symm i) = trueC q (Cone.look n ∘ x) i by
    rw [H] at j
    refine j.trans ?_
    have R:= ribs (by nlinarith : k≤P n)
    have e : 0≤err n := (invp n).le
    calc
      _ ≤ err n * hi n 1 *(B*hi n 1) := by
        have D:=hi1 n 1
        have u : 0 ≤ raygain k f := by unfold raygain amps; positivity
        gcongr
      _ = _ := by rw [show hi n 2=hi n 1*hi n 1 from (heightA n 1 1).symm]; ring
  unfold Grid.aim trueC
  change mDFT _ _ (pixel (pixel.symm _)) = _
  rw [Equiv.apply_symm_apply]
  congr 1
  funext v
  change Cone.look n (x (pixel (pixel.symm v)))=_
  rw [Equiv.apply_symm_apply]; rfl
end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Group
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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
section slit
variable {X S α:Type}
variable (e : Tri n≃xy k f×S) (q:Fin f → Bits.Word) (b:ℕ→ Cone.G n)
theorem orbit_r (odd:∀ i,Odd (Bits.value (q i)))
    (a:∀ i:Fin (2^k), ‖Cone.look n (b i)-Axon.R k (i.val:ℕ)‖ ≤err n)
    (t:(f+2)*k≤P n):
    Flow 750 1 2 (orbit e (color q b)) (orbit e (trueC q)) where
  norm_ _B u v x w i := (cert q b odd a t (fun c=>x (e.symm (c,(e i).2)))
    u v (fun _j=>w _)).1 ((e i).1)
  delta _B u v x w i := (cert q b odd a t (fun c=>x (e.symm (c,(e i).2))) u v
    (fun _j=>w _)).2 ((e i).1)
  normal _B p x y h i :=
    colorNorm q p (fun c=>x (e.symm (c,(e i).2))) (fun c=>y (e.symm (c,(e i).2))) (fun _c=>h _) t ((e i).1)

end slit
variable (h:Season n)
include h
theorem career (b:ℕ→ Cone.G n) (a:∀ i:Fin (wall n), ‖Cone.look n (b i)-Axon.R (ell n) (i.val:ℕ)‖ ≤err n) :
    Flow 700 3 13 (umi h b) (glen h) := by
  have p : ∀ i:Direction n, Odd (modulus n i) := fun i=>h.odd _ i.isLt
  have A : Flow 750 1 2 (Ho h b) (Fo h) := orbit_r _ _ _
    (fun i=>pricedA h i ▸ p _) a (paidA h)
  have B : Flow 750 1 2 (Hs h b) (Fs h) := orbit_r (sightB h) _ _ (fun i=> (pricedN h _ (near_s h)) ▸ p _)
    (mint h b a) (paidB h)
  have C : Flow 750 1 2 (Hl h b) (Fl h) := orbit_r _ _ _ (fun i=> (pricedN h _ (rear_f h)) ▸ p _)
    a (paidC h)
  -- A→B→C. A→B: l2+2+1+1+1=7; then C =>7+2+2+1+1=13
  have Q := ((A.chain B 730 (by decide) (by decide)).chain C 700 (by decide) (by decide))
  exact Q
end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Minor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

theorem organ (a:∀ i:Fin (wall n), ‖Cone.look n (b i)-Axon.R (ell n) (i.val:ℕ)‖ ≤err n):
    Angled n (opera h b) where
  norms B u f V W t := by
    have e:= (career h b a).norm_ B V W (skirt u f) (fun i=> by
      change ‖look n (clime u _)‖≤_
      rw [look_s,wist_n]; exact t i)
    intro i
    change ‖look n (clime u _)‖≤_
    rw [look_s,wist_n]; exact (e i).trans (mul_le_mul_of_nonneg_left (hi_mono _ (by decide)) (by linarith))
  error B u f V W t := by
    have e:= (career h b a).delta B V W (skirt u f) (fun i=> by
      change ‖look n (clime u (f i))‖≤_
      rw [look_s,wist_n]; exact t i)
    rw [← sMount u]
    rw [glen_s h] at e
    have w : array_ n (skirt u f) = blush u (array_ n f):= funext fun i=>look_s u _
    rw [w] at e
    intro i
    change ‖look n (clime u _) - wist u _‖ ≤ _
    rw [look_s,wist_g]; exact (e i).trans (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hi_mono n (by decide)) (invp n).le) (by linarith))
end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Well_Mist
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Well
open Bureau Scale Brief Strip Code Param Staff Carry
variable {I:Type}
variable (n:I→ℕ)
variable (r:Regime I)

variable {n r}{p q a:I→Tree} (l:Origin n r)
include l
variable {f:I→ℝ}(v:∀ i,1≤f i)
include v
omit l v
include l

section sweep
-- pull arbitrary labels
variable {X:Type} (u:X→I)

open Dial
-- extension by tick
variable (k:I→ℕ)(H:Realizes r k)
variable (T:I→Type)
omit l in
theorem spot : Realizes (S0 k H T) (fun i:PxB k T=>(focus k i).val) :=
  (show Realizes (S0 k H T) (fun v=>v.1.tick) from Task.BT.map (Dial.tick_ k H) _).minused (.fix 1)

-- iterator cost via Breeze adapters
omit l in
theorem boil (h : close n p) : Alive r (fun _=>1) (ton n) p := by
  obtain ⟨C,U⟩:= h
  refine ⟨0,Carries.idles (unit_mass (fun _=> le_refl _) _) ⟨C,fun i=>(U i).trans (by unfold mass;push_cast; rw [one_mul]; gcongr;unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token; simp)⟩⟩
end sweep
end Well

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Market
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Code Rivulet Dusk Grid
open Echo Cone Cap Brief Staff IntegerMultiplication.Fourier Dial
open Finset
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)
variable (h:∀ i,Season (n i))
variable (P:Faculty n)(B:P.release n r)
noncomputable section
theorem referee :
    ∃ k:ℕ,∀ i:I,dues n i≤ k * Bureau.hue n i:= by
  obtain ⟨k,h⟩:=Param.sparseFund 8192
  refine ⟨8*k,fun i=>?_⟩
  let t:=n i
  have V : W t ≤8192*(budget t+1):=by unfold Scale.W Scale.P; omega
  have W:=h t (W t) V
  dsimp only [dues,fern,Bureau.hue,g]
  change (↑(4*(lanes t^29+1):ℕ):ℝ)* ↑(Grid.tax _)*((lanes t:ℝ)+1) ≤ _
  push_cast; have e:=Param.man t
  have P : 0 ≤ (Grid.tax (Scale.W t):ℝ)*(lanes t:ℝ)^29 := by positivity
  have T : 0 ≤(Grid.tax (Scale.W t):ℝ):=by positivity
  unfold t at *
  nlinarith

include T B h
variable (x:(i:I)→Farm (n i))

variable {f:I→ℝ}{p q:I→Tree}
omit T h B in
theorem scored (v : Mid n r (dues n) p q):
    Mid n r (hue n) p q := by
  obtain ⟨c,t⟩:= referee n
  exact v.times (mint_ n (color_p n)) c (by intro i; unfold grant; rw [mul_left_comm (c:ℝ) (Bureau.token n i)]; exact mul_le_mul_of_nonneg_left (t i) (show 0≤ Bureau.token n i by unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token; positivity))
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Terminal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.erased _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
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
noncomputable abbrev lookS := (prefixS s u i).cart ((botS s i).cart (suffixS s u i))
theorem ordinal_ (x v z):
    ((road s u).index (offered s u i x v z)).val=((prefixS s u i).index x).val*((s i)*afterS s u i)+
      v.val*afterS s u i+((suffixS s u i).index z).val := by
  rw [rank_ _ _ ((routeS s u i).view)]
  change ((lookS s u i).index (x,v,z)).val=_
  rw [lookS,cart_rank,cart_rank,Series.count_cart,botS,natural_rank,Series.count_natural]
  unfold afterS;omega
theorem locS (x v z):
    offered s u i x v z i=v:=by
  let b:=routeS s u i
  have U (t:Vector_ s): b.read t=t i := by
    subst b; cases u
    · exact (drawer s i).sees t
    exact (window s i).sees t
  change b.view.cast.symm (x,v,z) i=v
  rw [← U (b.view.cast.symm (x,v,z))]; unfold Slot.read; rw [Equiv.apply_symm_apply]
theorem locO (x:Person s true i)(v : Fin (s i))(z : Zone s true i) (a):
    (routeS s true i).alter (offered s true i x v z) a=offered s true i x a z:= by
  unfold Slot.alter offered; rw [Equiv.apply_symm_apply]
theorem setO (x v z a):
    Function.update (offered s true i x v z) i a=offered s true i x a z:= by
  have g:= (window s i).gives
  change Function.update (offered s true i x v z) i a=_
  rw [← g]
  exact locO s i x v z a
theorem earlier (x:Person s true i) (v w : Fin (s i))(z y: Zone s true i) :
    ∀ j,j < i → offered s true i x v z j=offered s true i x w y j := by
  apply (window s i).prior
  change ((window s i).cam.view.cast ((window s i).cam.view.cast.symm _)).1=((window s i).cam.view.cast ((window s i).cam.view.cast.symm _)).1
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
theorem rankA (x:Vector_ s) :
    (x i).val=((road s u).index x).val/afterS s u i%(s i):=by
  let t:=(routeS s u i)
  obtain ⟨⟨y,v,z⟩,rfl⟩:=t.view.cast.symm.surjective x
  change (offered s u i y v z i).val=_
  rw [locS]
  change _=((road s u).index (offered s u i y v z)).val/afterS s u i%(s i)
  rw [ordinal_]
  let a:= afterS s u i; let b:=s i; let p:=((suffixS s u i).index z).val
  let l:= ((prefixS s u i).index y).val
  have h:p<a:=((suffixS s u i).index z).isLt
  have o:=v.isLt
  have h0:0<a:=by omega
  change v.val=(l*(b*a)+v.val*a+p)/a%b
  rw [show l*(b*a)+v.val*a+p=p+a*(v.val+b*l) by ring,Nat.add_mul_div_left _ _ h0,Nat.div_eq_of_lt h,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt o]
variable [∀ i,NeZero (s i)]
theorem complement :
    let d:=Cap.space s/(Cap.base s i*s i)
    afterS s true i=d ∧ beforeS s false i=d:= by
  constructor
  · rw [space_sum s true i,← baseB]
    rw [← Nat.mul_assoc,Nat.mul_div_cancel_left _ (Nat.mul_pos (posB s true i) (Nat.pos_of_neZero _))]
  · rw [space_sum s false i,← baseA,Nat.mul_comm (s i),Nat.mul_div_cancel _ (Nat.mul_pos (posA s false i) (Nat.pos_of_neZero _))]

-- math only control
noncomputable abbrev Crown (x:Person s true i): Vector_ s:=
  offered s true i x (⟨0,Nat.pos_of_neZero _⟩:Fin (s i)) ((suffixS s true i).follow ⟨0,posA s true i⟩)
theorem crown_ (x:Person s true i):
    ((top s).index (Crown s i x)).val=((prefixS s true i).index x).val*(s i*afterS s true i):= by
  change ((road s true).index (offered s true i x (⟨0,Nat.pos_of_neZero _⟩:Fin (s i)) ((suffixS s true i).follow ⟨0,posA s true i⟩))).val=_
  rw [ordinal_,Series.index_follow]; simp
theorem crownV (x:Person s true i) (j):
    (Crown s i x j).val = (((prefixS s true i).index x).val*(s i*afterS s true i))/(afterS s true j)%s j := by
  rw [rankA s true j]
  change ((top s).index _).val/_%_=_
  rw [crown_]

noncomputable abbrev wheel (r:Bounds d)(x) :=
  Atoll.leanValue r i (Crown s i x)
theorem wheel_r (r:Bounds d)(x p z):
    Atoll.leanValue r i (offered s true i x p z)=wheel s i r x:=
  constantV _ _ _ (earlier s i x p _ z _)

end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Chart
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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
theorem name0 : Figure r (ct (A0 n a)):=by
  have F:ct (A0 n a)=L0 n a:=funext fun i=>Series.count_natural _
  rw [F];exact side_ n a g e

include h
theorem chart : Figure r (ct (X0 n a u)) ∧ Figure r (ct (Y0 n a u)):= by
  have G: Figure r (fun i=>Cap.base (criterion (n i)) (a i)):=base_ n a g e true
  let a₀(i:I):=Cap.base (criterion (n i)) (a i)
  let q (i:I):=Cap.space (criterion (n i))/(a₀ i * L0 n a i)
  have Q : Figure r q := (boon n h g).quotients (G.multiplied (side_ n a g e))
  unfold ct
  cases u
  · change Figure r (fun i=>beforeS _ false (a i))∧Figure r (fun i=>afterS _ false (a i))
    simp_rw [baseA,show ∀ i:I,beforeS (criterion (n i)) false _=q i from fun i=>(complement _ (a i)).2]
    exact ⟨Q,G⟩
  · change Figure r (fun i=>beforeS _ true (a i))∧Figure r (fun i=>afterS _ true (a i))
    simp_rw [baseB,show ∀ i:I,afterS (criterion (n i)) true _=q i from fun i=>(complement _ (a i)).1]
    exact ⟨G,Q⟩
omit g e h
theorem binary_ (i:I):
    ∃ k:ℕ, beforeS (criterion (n i)) true (a i)=2^k:= by
  rw [baseB]
  unfold Cap.base
  let t:=(n i)
  let s:= a i
  change ∃ k,(∏ j:Direction t,if j < s then 2^axle t j else 1)=2^k
  refine ⟨∑ j:Direction t,if j < s then axle t j else 0,?_⟩
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl; intro j _; split <;> rfl
noncomputable abbrev countK(i:I):= Nat.clog 2 (ct (X0 n a true) i)
theorem shadow_ (i:I): (X0 n a true i).count=2^countK n a i := by
  obtain ⟨k,e⟩:=binary_ n a i
  change beforeS (criterion (n i)) true (a i) = 2^Nat.clog 2 (beforeS (criterion (n i)) true (a i))
  rw [e,Nat.clog_pow _ _ (by decide)] -- args
include g e h
theorem status_ : Realizes r (countK n a):= (chart n h a true g e).1.short_log

end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Numbers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

variable (n:I→ℕ)(a:(i:I)→Direction (n i))
noncomputable abbrev α(i:I):=Person (Echo.criterion (n i)) true (a i)
variable  (Q:(i:I)→α n a i→Tree)(q: Strip.Trace r (X0 n a true) Q)
omit h v
variable (H:Realizes r (fun i=>(a i).val))(g:Guide r n)(w:∀ i,Season (n i))
variable (j:I→Bits.Word)(J:r.Has j)
variable (L:∀ i,Bits.value (j i)= Cap.coefficient (modulus (n i)) (a i))

noncomputable abbrev PiScale:= onboard r Q q.meter
variable (R:Figure (PiScale n a Q q) (fun i:Sigma (α n a)=>((X0 n a true i.1).index i.2).val))

-- arbitrary prefix element. show wheel computable
include H g w J L R
theorem driver :
    Figure (PiScale n a Q q) (fun i:Sigma (α n a)=>wheel (criterion (n i.1)) (a i.1) (modulus (n i.1)) i.2) := by
  let l:= Sigma.fst (β:=α n a)
  let D:= Sigma (α n a)
  let m:=n ∘ l
  let b:=(fun (i:D)=>a i.1)
  let F:=PiScale n a Q q
  have aM (v:I→Tree)(z:r.Small v):F.Small (v ∘ l):=onboard_small _ _ _ z
  have g' : Guide F m:= by
    obtain ⟨c,x,e⟩:=g
    -- c figure, actually nested?
    exact ⟨c ∘ l,aM (send ∘ c) x,fun i=>e _⟩
  have H':Realizes F (fun i:D=>(b i).val):=aM (fun i=> send (Code.tally (a i).val)) H
  let w':∀ i,Season (m i):=fun i=>w _ -- Function.comp Prop? w type forall, not function ?
  have U : Figure F (fun i=>Cap.coefficient (modulus (m i)) (b i)):=⟨j ∘ l,aM (send ∘ j) J,fun i=> L _⟩
  have X: Figure F (fun i=>Well.axio m b i * afterS (criterion (m i)) true (b i)):= (side_ m b g' H').multiplied
    ((chart m w' b true g' H').2)
  -- compute ((prefixIndex)*X)
  let T:D→ℕ:=fun i=> ((X0 n a true i.1).index i.2).val*(Well.axio m b i*afterS (criterion (m i)) true (b i))
  have V : Figure F T:=R.multiplied X
  let s:=Param.lanes ∘ m; let N:=g'.spread m
  unfold wheel Atoll.leanValue
  apply U.multiplied
  apply (Cap.lists s N _ _).2
  let A:=Across s
  let root(k:A):=k.1
  let r':= signal s N
  have G:= g'.abroad m N
  have V': Figure r' (T ∘ root):= Garden.ferryF s N V
  have I:=floor_ s N
  let a' : (i:A)→Direction ((m ∘ root) i):=fun k=>k.2
  have B := (chart (m ∘ root) (fun i=>w _ ) a' true G I).2
  let x (k:A):= ((Crown (criterion (m k.1)) (b k.1) k.1.2) k.2).val
  have z : Figure r' x:=by
    unfold x
    simp_rw [crownV]
    exact (V'.quotients B).modded (G.length_ (m ∘ root) I)
  have p:Figure r' (fun k:A=>Cap.base (modulus (m k.1)) k.2):=
    base_ (m ∘ root) a' G I false
  exact (z.multiplied p).variant (.natural 0) (I.below (landing s N _ H'))

end
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Local
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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
variable {r:Regime I}(T:Origin n r)(A:Realizes r (fun i=>(a i).val))
include h
omit h
include T A
theorem symbol : r.Has (symB n a):=
  let p:=Figure.of_spoken A
  (Cap.calibration n T.toCalendar a p).write (T.toCalendar.guide.fund n)
omit T A

include A T
theorem assembly :
    r.Has (writeP n a):=
  (T.guide.amount_.write ((T.guide.fund n).plus (Realizes.fix 1))).pair ((Regime.Has.pair A (symbol n a T A)))

omit T A
include h
-- volume tools. per-prefix budget = side*suffix*P
noncomputable def Pprice(i:I):ℝ:=
 (ct (A0 n a) i:ℝ) * (ct (Y0 n a true) i:ℝ) * (P (n i):ℝ)
theorem priceP(i:I): 1≤ Pprice n a i:= by
  obtain ⟨_,f,g,_⟩:=atlas n h a true
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast f i) (by exact_mod_cast g i)) (by exact_mod_cast budget_p (n i))
theorem costS (i:I): (L0 n a i:ℝ)≤ Pprice n a i:= by
  unfold Pprice ct A0
  rw [Series.count_natural]
  exact (le_mul_of_one_le_right (by positivity) (by exact_mod_cast ((atlas n h a true).p i))).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast budget_p _))
theorem allot (i:I): ((X0 n a true i).count:ℝ)*Pprice n a i=Bureau.token n i:= by
  unfold Pprice _root_.OAI.Computability.IntegerMultiplication.Bureau.token ton
  have E:=bill0 n a true i
  rw [show Cap.space (criterion (n i))=load _ from (h i).volume] at E
  simp only [← mul_assoc]; norm_cast
  unfold ct at E; rw [E]
theorem per_cost :
    Regime.ripe (r:=joltB n a) (Pprice n a):= by
  refine ⟨priceP n h a,fun k=>?_⟩
  obtain ⟨C,v⟩:= (columnRoof n).2 k
  exact ⟨C,fun i=> (v i).trans (mul_le_mul_of_nonneg_left
    (le_trans (show (Param.room (n i):ℝ) ≤ (L0 n a i:ℝ) by exact_mod_cast (side_le (n i) (a i)).1)
    (costS n h a i)) (Nat.cast_nonneg _))⟩

end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Ticket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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
noncomputable abbrev Signa(i:I)(x:α n a i):Tree:=send (markNum (X0 n a true) (countK n a) i x)
theorem imprint (x:Sigma (α n a)):
    Bits.value (markNum (X0 n a true) (countK n a) x.1 x.2)=((X0 n a true x.1).index x.2).val := by
  rw [markNum,Bits.value_short, Nat.mod_eq_of_lt] -- args
  rw [← shadow_ n a]
  exact Fin.isLt _
include h
noncomputable abbrev Evidence := Strip.Trace (joltB n a) (X0 n a true) (Signa n a)
theorem evidence: Evidence n a :=
  let g:=guideQ n a; let p:=digitQ n a
  marks _ _ (shadow_ n a) (status_ n h a g p)
noncomputable abbrev Packr := PiScale n a (Signa n a) (evidence n h a)
noncomputable abbrev rLabel (i:I)(x:α n a i):= wheel (criterion (n i)) (a i) (modulus (n i)) x
noncomputable abbrev offset (i:I)(x:α n a i)(v:Bool):ℕ:=
  (bif v then Atoll.debt (sZ n a i) (rLabel n a i x) else rLabel n a i x)%(sZ n a i)
noncomputable abbrev receipt (v:Bool)(i:I)(x:α n a i):Ticket := (Code.tally (sZ n a i),Code.tally (offset n a i x v))
noncomputable abbrev Per(x:Sigma (α n a)):= Pprice n a x.1
theorem binary_r {m:Sigma (α n a)→ℕ} (H:Figure (Packr n h a) m)
    (t:∀ x,(m x:ℝ)≤ Per n a x):
    Carries (Per n a) (Packr n h a).header (fun x=>send (Code.tally (m x))) := by
  obtain ⟨c,e,u⟩:=H
  have V:= Regime.Small.cooked (r:=Packr n h a) (a:=fun i=>send (c i))
    (show Regime.ripe (r:=Packr n h a) (Per n a) from ⟨fun x=>priceP n h a x.1,fun k=>by
      obtain ⟨j,v⟩:=(per_cost n h a).2 k; exact ⟨j,fun i=> v i.1⟩⟩) e
  have D:= rice.on c
  simp only [u] at D
  obtain ⟨j,U⟩:= V.out
  refine V.sequence ⟨V.budget,_,D,j+2,fun i=>?_⟩
  specialize U i; change (size (c i):ℝ)≤_ at U
  specialize t i; push_cast <;> linarith [V.budget i]

end
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Liner
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau

variable {I:Type}(n:I→ℕ)(h:∀i,Season (n i))(a:(i:I)→Direction (n i))(u:Bool)
noncomputable abbrev cover_s (i:I):
    Adopt (T0 n u i) (Moira.land (Moira.land (X0 n a u) (A0 n a)) (Y0 n a u) i):=
  ((routeS (criterion (n i)) u (a i)).view).thenDo (Adopt.rotate _ _ _).back
variable (x:(i:I)→Tri (n i)→Tree)
theorem scoreS :
    stripeN n u x=Moira.raw (X0 n a u) (A0 n a) (Y0 n a u) (emit n a u x):= by
  funext i
  unfold Moira.raw stripeN stackRun
  rw [(cover_s n a u i).packet]
  apply congrArg (stripe _)
  funext c
  exact (congrArg (x i) ((cover_s n a u i).cast.symm_apply_apply c)).symm

variable {r:Regime I}(T:Origin n r)(A:Realizes r (fun i=> (a i).val))
variable {p:I→Tree}{f:I→ℝ}
theorem wharf (s:Carries f p (beltN n a u x)): Carries f p (stripeN n u x):= by
  rw [scoreS n a]
  let z:= X0 n a u; let v:=A0 n a; let K:=Y0 n a u
  have R:= Strip.flatten z v (fun i (j:headS n a u i×Fin (L0 n a i))=>stripe (K i) (emit n a u x i j.1 j.2)) s
  exact Strip.flatten (land z v) K (fun i j=> emit n a u x i j.1.1 j.1.2 j.2) R
include h T A
omit T A
theorem volts (c:ℕ)(q:∀ i a,(x i a).count≤ c*P (n i)):
    close n (stripeN n u x):= by
  refine ⟨c+4,fun i=>?_⟩
  let k:=n i
  have e:= stripe_size (T0 n u i) (x i) (c*P k) (q i)
  rw [Series.total,Cap.card,show Cap.space (criterion _)=load (n i) from (h i).volume] at e
  unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token ton; norm_cast
  have s:1≤load k:=Nat.pow_pos (by decide); have f:1≤P k:=budget_p _
  exact e.trans (by unfold k at *; nlinarith)
-- typed variant
variable {X:Type}[Codec X](g:(i:I)→Tri (n i)→X) -- ≥1

omit h in
theorem mimic : SpeakB n a u g=beltN n a u (fun i a=>send (g i a)):= by
  funext i
  unfold SpeakB stackRun beltN Moira.triple
  apply congrArg (stripe _)
  funext b
  let G:=Card n a u g i b
  have W (j : Fin (L0 n a i)): stripe (Y0 n a u i) (emit n a u (fun i c=>send (g i c)) i b j)=send (G j):= stripe_eq' ..
  simp_rw [W, stripe_eq']
  change send (List.ofFn G) = send (List.map G (List.finRange _))
  simp [List.finRange,Function.comp_def]
include A T
omit A T h
theorem toN(v:Carries f p (SpeakB n a u g)):Carries f p (SpeakN n u g):= by
  rw [mimic] at v
  exact wharf n a u _ v
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Frame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)(h:∀ i,Season (n i))(a:(i:I)→Direction (n i))(A:Realizes r (fun i=>(a i).val))
variable (x:(i:I)→ Cone.Farm (n i))
noncomputable section
noncomputable abbrev curveV(v:Bool) (i:I):=Atoll.present (pitch (h i)) v (a i) (x i)

include h
theorem primary :
    LandN n h x=Layout0 n x := by
  funext i
  unfold LandN flat
  rw [Atoll.standard]
  rfl
variable (v:Bool)
theorem windN (i:I)(l:α n a i):
    spin (receipt n a v i l,SpeakS n a true (markFarm n x) i l) =
      SpeakS n a true (markFarm n (curveV n h a x v)) i l := by
  unfold receipt offset SpeakS
  let e:= pitch (h i)
  have E : 0 < sZ n a i:=Nat.pos_of_neZero _
  rw [spin_l (e (a i)) _ (Card n a true (markFarm n x) i l) E]
  congr 1
  funext j
  unfold Card
  apply congrArg (Series.tab _)
  funext b
  let c:=criterion (n i)
  let t:=modulus (n i)
  let y:=offered c true (a i) l j b
  have H := wheel_r c (a i) t l j b
  have M := locS c true (a i) l j b
  change Dusk.mark (x i (offered c true (a i) l _ b))= Dusk.mark (x i (Atoll.column _ _ _ y))
  apply congrArg _; apply congrArg _
  unfold Atoll.column
  change y (a i)=j at M; change Atoll.leanValue t (a i) y=_ at H
  rw [H,M]
  unfold y
  rw [setO]
  apply congrArg (fun j=>offered c true (a i) l j b)
  cases v <;> rfl

end
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Mask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dune
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau Atoll Wave

variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)(h:∀ i,Season (n i))(a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
variable (x:(i:I)→markL n i)
include h
theorem sizeM : close n (Mask n x):=
  volts n h false (fun i a=> send (x i a)) 1 (fun i a=> (show (send (x i a)).count≤1 from le_refl _).trans (by rw [one_mul]; exact budget_p _)) -- order u after a? volts includes a?
omit h
theorem readyW i l:
    smother (Code.tally (sZ n a i),SpeakS n a false x i l)=SpeakS n a false (fun i=> assess n i (a i) (x i)) i l:=by
  let z:= Card n a false x i l
  change smother (_,List.ofFn z)=_
  rw [memberN,Code.tally_length]
  change List.ofFn _=List.ofFn (Card n a false _ i l)
  apply congrArg List.ofFn; funext j
  unfold z Card
  let b (j:Fin (L0 n a i)) q:=offered (criterion (n i)) false (a i) l j q
  have g (q:tailS n a false i) :(b j q (a i))=j:= Wave.locS ..
  let s:=Y0 n a false i
  by_cases e:j.val < sZ n a i
  · rw [ite_eq_left e]
    apply congrArg (s.tab)
    funext k
    change _= if (b j k (a i)).val<_ then _ else _
    rw [g k,ite_eq_left e]
  rw [ite_eq_right e,Series.map_tab]
  apply congrArg (s.tab)
  funext k; change _= if (b j k (a i)).val<_ then _ else _; rw [g k,ite_eq_right e]; rfl
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Reel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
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
variable {I J : Type} (n:I→ℕ){r:Regime I}(T:Origin n r)(h:∀ i,Season (n i))
variable (k i:ℕ)
variable {A:Type}
variable {p q:I→Tree}
theorem fameW (a:Well.Mid n r (landF n) p q): Well.Mid n r (hue n) p q :=
  a.times (mint_ n (color_p n)) 2 (fun i=>by
    unfold Bureau.grant landF hue
    have T:(lanes (n i):ℝ)≤fund (n i):= by
      simpa using ranger (n i) 1 (by norm_num [alpha])
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token; positivity)
    push_cast <;> linarith [Param.man (n i)])
variable (u:Bool)
noncomputable section
variable (x:(i:I)→ Cone.Farm (n i))
noncomputable abbrev tell i:= (if u then march else march.reverse).foldr (Atoll.present (pitch (h i)) u) (x i)
end
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Site
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dune
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau Atoll Wave
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)(h:∀ i,Season (n i))
include h
include T
variable {p:I→Tree}(U:close n p)
include U
omit T U h
theorem memB (i:I)(l:List (Direction (n i)))(j):
    (l.foldr (assess n i) (fun _=>true) j)=true ↔ ∀ a∈l,(j a).val < modulus (n i) a:= by
  induction l with
  | nil=>simp
  | cons a l ih=>
    simp only [List.foldr_cons,assess,List.forall_mem_cons]
    split
    next h=> simp only [h,true_and]; exact ih
    next h=> simp only [h, Bool.false_eq_true, false_and]
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Lace
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.CRTTable.ofFn_wordEquiv _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dune
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau Atoll Wave Dusk
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)(h:∀ i,Season (n i))
variable (z:(i:I)→ Cone.Farm (n i))
noncomputable section

noncomputable abbrev pickS := stackRun (fun i=>bot (modulus (n i))) (fun i p=>send (Dusk.mark (z i (patch (pitch (h i)) p))))
theorem filterN (i:I):
    ((fullF n i).explore.filter (interior n i)).map (Wave.markFarm n z i)=(bot (modulus (n i))).tab (Wave.markFarm n z i ∘ patch (pitch (h i))):= by
  rw [interior,fullF,Atoll.original (pitch (h i))]
  simp only [Series.tab,List.map_map]

theorem filterG i:
    pickS n h z i=send (((fullF n i).explore.filter (interior n i)).map (Wave.markFarm n z i)):= by
  rw [filterN n h]
  exact stripe_eq' (bot (modulus (n i))) (fun p=>Dusk.mark (z i (patch (pitch (h i)) p)))
theorem burn i: Mask n (interior n) i=send ((fullF n i).tab (interior n i)):=stripe_eq' ..
include h
theorem light : close n (firstLayout n z):= Wave.volts n h false _ 40000 (W n z) -- expects count (send)
theorem true_count(i:I):
    (bot (modulus (n i))).count≤load (n i):= by
  rw [← samples n h i]
  suffices q:((fullF n i).explore.filter (interior n i)).length=(bot (modulus (n i))).count from
    q ▸ List.length_filter_le ..
  rw [interior,fullF,original (pitch (h i)),Series.card]
theorem light_i : close n (pickS n h z):= by
  refine ⟨41000,fun i=>?_⟩
  have q:=stripe_size (bot (modulus (n i))) (fun p=>send (Dusk.mark (z i (patch (pitch (h i)) p)))) (40000*P (n i))
    (fun p=>W n z i _)
  unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token ton; norm_cast
  have m:= true_count n h i
  refine q.trans (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ m) _) ?_)
  have a:0<load (n i):=Nat.pow_pos (by decide)
  have b:0<P (n i):=budget_p _
  nlinarith
omit h
include T
theorem ink0 :r.Has (fun i=>Dusk.mark (0:Cone.G (n i))) := by
  let k i:= Scale.W (n i)
  let t:= T.toCalendar.format n
  have v:Realizes r (fun i=>k i+1):=t.plus (.fix 1)
  let f i:=Dusk.trip (0:Dusk.day (Scale.W (n i)))
  have Q:r.Has f:= by
    have p : r.Has (fun i=>Bits.phrase (k i+1) 0):=
      (Figure.natural 0).phrase_ v (fun i=>Nat.pow_pos (by decide))
    unfold f Dusk.trip
    simpa [k] using p
  exact Q.pair Q
end
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Gate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

variable (z:Faculty n) (p:z.release n (city n)) (P:z.quality n)
variable (x y:(i:I)→GrainV (n i))
noncomputable section
noncomputable abbrev entry_ (i:I):Farm (n i):= Echo.shell (x i ∘ rank (modulus (n i)))
noncomputable abbrev acute (i:I):= tell n h true (entry_ n x) i
include d v
variable (a:(i:I)→Farm (n i))

include h
omit [Fintype J] [DecidableEq J] [Fintype A] d v in
theorem small_ : close n (Lexi n x):= by
  refine ⟨41000,fun i=>?_⟩
  let s:=modulus (n i); let b:=n i
  have E:=stripe_size (bot s) (fun p=>send (Dusk.mark (x i (rank s p)))) (40000*Scale.P (n i))
    (by intro p; change size (Dusk.mark _) ≤_
        rw [Dusk.volume]; have g:=near_ (n i);have V:1≤Scale.P (n i):=budget_p _; omega)
  rw [stripe_eq' _ (fun p=>Dusk.mark (x i (rank s p)))] at E
  rw [show (bot s).tab (fun p=>Dusk.mark (x i (rank s p)))=List.ofFn (Dusk.mark ∘ x i) from Atoll.etd s (Dusk.mark ∘ x i)] at E
  unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token ton; norm_cast
  have f: (bot s).count≤ load b:= by
    have p:(bot (criterion b)).count=load b:=by rw [Series.total,Cap.card,show Cap.space (criterion b)=load b from (h i).volume]  -- include h
    rw [← p,Series.total, Series.total, Cap.card, Cap.card]
    exact Finset.prod_le_prod' (f:=modulus b) (g:=criterion b) (fun j _=>pitch (h i) j)
  exact E.trans (by
    have p:=Nat.mul_le_mul_right (40000*Scale.P b+1) f
    have t:1≤Scale.P b:=budget_p _
    have d:1≤load b:= Nat.pow_pos (by decide)
    change (bot s).count*(40000*Scale.P b+1)+1 ≤41000*(load b*Scale.P b)
    nlinarith)

-- include P
end
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Crops
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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
variable (k)

theorem sawn (x:Word):
    saw ((List.replicate k (Code.tally p),Code.tally (k*p)),x)=List.ofFn (crop p k x) := by
  unfold saw
  change (Piecework.segment _ (sized (k*p) x)).1=_
  rw [← (crop_ p k x).2,show List.replicate k (Code.tally p)=(List.ofFn (crop p k x)).map (Code.tally ∘ List.length) by
    rw [List.map_ofFn]
    simp only [Function.comp_def,(crop_ p k x).1]
    -- List.ofFn const
    apply List.ext_getElem (by simp); intro; simp]
  rw [parcel,Piecework.prescribed]
end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Pose
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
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
theorem runs {x:Word}(v:value x<2^P n):
    pedal (x,Code.tally (Scale.F n))= Dusk.mark (fluid n (value x)):= by
  let W:=Scale.W n
  let p:=Scale.F n
  have H:W=p+p:=by unfold W Scale.W p Scale.F; omega
  let s:=Code.tally p
  let t:=()::s++s
  have L:t=Code.tally (W+1):= by rw [← recover_tally t]; unfold t s; simp [H,Nat.add_right_comm]
  have E : (2:ℕ)^W≤ Dusk.period W := by have e:= period_s W; rw [pow_succ] at e; have h:0<(2:ℕ)^W:=Nat.pow_pos (by decide); omega
  have M : value x * 2^p < Dusk.period W:= (counts n _ v).trans_le E
  have A : ZMod.val (fluid n (value x)).re=value x*2^p:= by
    change ZMod.val ((↑((↑(value x*2^p:ℕ)):ℤ)):day W)=_
    simp only [Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt M]
  apply Prod.ext
  · change resize (t,fill false s ++ x)=trip _
    apply word_inject
    · rw [L,trip_length]; exact sized_length ..
    · rw [L]; change value (sized (W+1) _)=_
      rw [sized_low,value_append,fill_eq,tally_length,zeroes,List.length_replicate,zero_add,trips,A,mul_comm]
      exact Nat.mod_eq_of_lt (by have g:= counts n _ v; exact g.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  change fill false t=trip _
  apply word_inject
  · rw [trip_length,L,fill_eq,tally_length,List.length_replicate]
  rw [fill_eq,zeroes,trips,show (fluid n (value x)).im=0 from (by simp [fluid, wrapMap, raw]),ZMod.val_zero]

end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Ruler
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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
include h
theorem boxes_lt: boxes n≤load n:=by
  rw [← h.volume]
  exact Finset.prod_le_prod' (f:=modulus n) (g:=criterion n) (fun j _=>pitch h j)
theorem enough_x : n≤ boxes n*Scale.P n :=
  (budget_times n).trans (by rw [mul_comm]; apply Nat.mul_le_mul_right _; have h:2*Param.amount n≤ boxes n:= h.enoughBits; omega)

variable {I:Type}{r:Regime I}(n:I→ℕ)(g:Guide r n)
omit h
include g
omit g

variable (v:∀i,Season (n i))
include v
noncomputable abbrev tokenP (a:I→ℕ) i:=send (Code.tally (a i))
theorem tag_w i:tagK n i ≤ton n i:= (boxes_lt (v i)).trans (Nat.le_mul_of_pos_right _ (budget_p _))
theorem tagN :
    Carries (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) (cell n) (tokenP (tagK n)):= dispatchT _ (boxes_cook n (guide_city n)) (tag_w n v)
omit v in
theorem tagP :
    Carries (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) (cell n) (tokenP (budgetK n)):=
  Bureau.dispatch ((guide_city n).fund n)
theorem periodT :
    Carries (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) (cell n) (tokenP (LongPx n)) :=
  let g:=guide_city n
  dispatchT _ ((boxes_cook n g).multiplied (Figure.of_spoken (g.fund n))) (fun i=>Nat.mul_le_mul_right _ (boxes_lt (v i)))

noncomputable abbrev stripT (p:I→ℕ)(i:I):=send (List.replicate (tagK n i) (Code.tally (p i)))
theorem planT (p:I→ℕ)(a:Carries (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) (cell n) (tokenP p))
    (q:ℕ) (e:∀i,p i≤q*Scale.P (n i)):
    Carries (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) (cell n) (stripT n p):= by
  let b:= tagK n
  let s i:= Series.natural (b i)
  have V:
      Carries (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) (cell n) (stackRun s (fun i _=>send (Code.tally (p i)))) := by
    apply Strip.spread
    · unfold s; simp only [Series.count_natural]; exact (tagN n v).twice a
    refine ⟨5*q+2,fun i=>?_⟩
    unfold s
    change _ *(size (Code.tally (p i)):ℝ) ≤_
    rw [size_tally,tally_length,Series.count_natural]
    unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token ton; norm_cast
    have V:=boxes_lt (v i)
    have Q:=budget_p (n i)
    have Y:1≤load (n i):=Nat.pow_pos (by decide)
    have M:(b i+1)*(2*p i+1)≤ (load (n i)+1)*(2*(q*(P (n i)))+1):= Nat.mul_le_mul
      (Nat.add_le_add_right V 1) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (e i)) 1)
    exact M.trans (by unfold Scale.P at *; nlinarith [Nat.mul_le_mul_right (q*budget (n i)) Y,Nat.le_mul_of_pos_right (load (n i)) Q])
  have L i:(stackRun s (fun i _=>send (Code.tally (p i)))) i=stripT n p i:=by
    unfold stackRun s stripT
    rw [stripe_eq' _ (fun _=>Code.tally _),Series.tab]; congr 1
    change (List.finRange _).map _=_
    simp [List.map_const',b]
  rw [← funext L]; exact V

omit v in
theorem sizeInput (x:I→Bits.Word)(a:∀ i,(x i).length=n i):
    close n (send ∘ x):= by
  refine ⟨3,fun i=>?_⟩
  change (Code.size (x i):ℝ)≤ _
  rw [Bits.size_word,a]
  unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token
  norm_cast
  have V: n i≤ton n i:=widthX (n:=n i); have H:=tonp n i; omega
end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Input
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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
noncomputable abbrev rays(i:I):Hint (n i)→Word:=crop (P (n i)) (boxes (n i)) (x i).reverse
noncomputable abbrev lot(i:I):=value ∘ rays n x i
noncomputable abbrev water(i:I): GrainV (n i):= fluid (n i) ∘ lot n x i
theorem cardP(i:I)(j:Hint (n i)): (rays n x i j).length=P (n i):= (crop_ ..).1 j
theorem lotP(i:I)(j:Hint (n i)):lot n x i j<2^P (n i):= (cardP n x i j) ▸ value_lt (rays n x i j)

include h hx
theorem scoreR(i:I):score (radix (P (n i))) (lot n x i)= bitValue (x i):= by
  rw [endianness]
  refine scoreV _ _ _ ?_
  rw [List.length_reverse,hx]
  exact enough_x (h i)
theorem sparseR (i:I)(j:Hint (n i))(e:Param.amount (n i)≤j.val): lot n x i j=0:= by
  refine emptyCrop (P (n i)) (boxes (n i)) _ (Param.amount (n i)) ?_ ?_ j e
  · rw [List.length_reverse,hx]; exact budget_times (n i)
  rw [List.length_reverse,hx]; exact enough_x (h i)

end
end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Wintry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Code Bits Cap Finset

variable {m:ℕ}(p:ℕ)
noncomputable abbrev scale0(m k:ℕ):Rod:=(List.replicate m (Code.tally k),Code.tally k)
noncomputable abbrev downP (x:Fin m→Word)(i:Fin m):Word:=(x i).drop p
theorem reap (x:Fin m→Word):
    pan (List.ofFn x,scale0 m p)=(parcel (sized p ∘ x), List.ofFn (downP p x)):= by
  unfold pan parcel
  -- dsimp only
  change ((lock _ [] [] (List.ofFn x, List.replicate m _)).flatten, lock _ [] [] (List.ofFn x,List.replicate m _))=_
  rw [maskLock,maskLock]
  refine Prod.ext rfl ?_
  change List.ofFn _=_
  apply congrArg List.ofFn
  funext i
  simp [cutLists,downP]

theorem step_u (x:Word):
    value x=value (sized p x) + 2^p*value (x.drop p):= by
  rw [sized_low]
  by_cases h:x.length≤p
  · have P:value x<2^p:= (value_lt x).trans_le (Nat.pow_le_pow_right (by decide) h)
    rw [List.drop_eq_nil_of_le h,value_nil,mul_zero,add_zero,Nat.mod_eq_of_lt P]
  have Q:=value_append (x.take p) (x.drop p)
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left (by omega)] at Q
  have U:value (x.take p)<2^p:= by convert! value_lt (x.take p); simp;omega
  conv_rhs=> lhs; rw [Q,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt U]
  exact Q

theorem savored (k:ℕ) (x:Fin m→Word)(v:∀ i,(x i).length ≤ k*p):
    value (harvest k (List.ofFn x,scale0 m p))= Cap.score (radix p) (value ∘ x):= by
  induction k generalizing x with
  | zero=>
    have E(i):x i=[]:=List.length_eq_zero_iff.mp (by simpa using v i)
    simp [harvest,E,Cap.score]
  | succ k ih=>
    unfold harvest
    rw [reap]
    change value (Bits.add (_, fill false _ ++ _))=_
    rw [add_val,value_append,fill_eq,Code.tally_length,zeroes,List.length_replicate,zero_add]
    change value (parcel (sized p ∘ x))+2^p*value (harvest k (List.ofFn (downP p x),scale0 m p))=_
    rw [roundtrip p (sized p ∘ x) (fun _=> sized_length ..),ih _]
    · unfold Cap.score radix
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i _=>?_
      dsimp only [Function.comp_apply]
      rw [step_u p (x i)] -- may rewrite in sized argument?
      unfold downP;ring
    intro j
    change ((x j).drop p).length≤_
    rw [List.length_drop]
    specialize v j
    rw [Nat.add_mul] at v; omega
end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Output
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Code Bits Dusk Cone Param Scale Bureau Birch Grid Strip Dune Staff Brief
variable {I:Type}(n:I→ℕ)(h:∀ i,Season (n i))
variable (x:(i:I)→GrainV (n i))
noncomputable abbrev ear (i:I)(j:Hint (n i)):Word:= roundedG (Code.tally (wx (n i)),Dusk.mark (x i j))
theorem layer_ok(i j): (ear n x i j).length ≤ Layer*P (n i) :=
  (range_ _ _).trans (by unfold wx Scale.W Layer Scale.F; have V:0<P (n i):=budget_p _; omega)
theorem gleaned (u:ℕ)(i j)(v:‖look (n i) (x i j)-(u:ℂ)‖<1/4):
    value (ear n x i j)=u:=
  rests _ _ _ (by rw [w1]; exact v.le)

include h
omit h in
theorem lengthT :
    Carries (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) (cell n) (tokenP (OutPx ∘ n)):= by
  let g:=guide_city n
  have M:= (Carry.Figure.natural (r:=city n) 2).multiplied g.amount_
  -- may ≤2*ton n; actually 2n≤ton? load_above yields4n.
  apply Bureau.dispatchT _ M
  intro i
  let k:=n i
  change 2*k≤load k*P k
  have u:= Nat.mul_le_mul_right (P k) (load_above k)
  have q:=budget_times k
  unfold Scale.P at *
  nlinarith

noncomputable abbrev emit (i:I): Word:= (sized (2*n i) (IntegerMultiplication.Lea.harvest Layer (List.ofFn (ear n x i),scale0 (boxes (n i)) (P (n i))))).reverse -- harvest ambiguous
noncomputable abbrev spritz (i:Tally×Trigger):Word := (resize (i.1,IntegerMultiplication.Lea.harvest Layer i.2)).reverse
omit h in
theorem spritzE : Easy spritz:=
  (easy_resize (Easy.fst.pair (Easy.snd.compose (harvestE _)))).compose Easy.reverse

end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Assembly
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Param Scale Code Strip Bureau Cap Echo Dusk Cone Brief Dune Staff Carry Bits
variable {I:Type} (n:I→ℕ)(h:∀i,Season (n i))(x y:I→Word)
variable (p:∀i,(x i).length=n i)(q:∀i,(y i).length=n i)

noncomputable abbrev answer (j: Interface.Pair): Bits.Word:=
  (sized (2*j.1.length) (Bits.product (j.1.reverse,j.2.reverse))).reverse
theorem date_length (j): (answer j).length=2*j.1.length:= by unfold answer; simp
theorem value_answer {j:Interface.Pair}(v:j.1.length=j.2.length):
    bitValue (answer j)=bitValue j.1*bitValue j.2 := by
  unfold answer
  rw [endianness,List.reverse_reverse,sized_low,exact_prod]
  change (value j.1.reverse*value j.2.reverse)%_=_
  rw [← endianness,← endianness,Nat.mod_eq_of_lt (value_ans v)]

noncomputable abbrev inputs(i:I):Interface.Pair:=(x i,y i)
noncomputable section
-- specialized large all proxies
variable (z:Faculty n)(u : z.release n (city n))(H:z.quality n)
include H h p q
omit H
noncomputable abbrev words :=send ∘ inputs x y
end
end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Foundation
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- # Existence of a finite-alphabet multiplication TM with power saving. -/
open Param Scale Code Strip Bureau Cap Echo Dusk Cone Brief Dune Staff Carry Bits Lea Interface
variable (k n:ℕ)
noncomputable abbrev v : Domain → Interface.Pair := fun x=> x.val.val
noncomputable abbrev n0 (x:Domain):= (v x).1.length
theorem l1 (x:Domain) : (v x).2.length=n0 x:=x.val.2.symm
noncomputable abbrev tags (x:Domain):Bool:=decide (n0 x < k)
noncomputable abbrev budgetB (x:Domain):ℝ:=goalB (n0 x)
theorem pos0(x:Domain):1≤budgetB x:=headK _ x.property
noncomputable abbrev inpSt := send ∘ v
noncomputable abbrev outSt := send ∘ Lea.answer ∘ v
theorem roomW (x:Domain) :
    ((inpSt x).count:ℝ)≤ 8*budgetB x:=by
  change (Code.size (v x):ℝ)≤_
  simp [size_word]
  rw [l1]
  change 2*(n0 x:ℝ)+1+(2*(n0 x:ℝ)+1)+1≤8*goalB (n0 x)
  have q: (1:ℝ)≤ goalB (n0 x):=pos0 x
  linarith [headP (n0 x) x.2,pos0 x]
-- tag true short program poly generic
theorem fastHome : Poly answer := by
  have z:Poly Bits.product:=Bits.Poly.product_base
  unfold answer Bits.sized
  let f(y:Interface.Pair):= Code.ruler y.1 ++ Code.ruler y.1
  suffices e: Poly (fun y:Interface.Pair=> (Bits.resize (f y, Bits.product (y.1.reverse,y.2.reverse))).reverse) by
    have q(x:Interface.Pair): f x=Code.tally (2*x.1.length):=by unfold f;rw [← Code.recover_tally (Code.ruler x.1++Code.ruler x.1)]; simp [two_mul]
    simp_rw [q] at e; exact e
  have p : Poly (fun i: Code.Tally × Bits.Word => resize i):= (Bits.easy_resize Easy.identity).poly
  apply Poly.compose _ Easy.reverse.poly
  apply Poly.compose _ p
  have t : Poly f:=(show Easy f from by unfold f; fun_prop).poly
  apply t.pair
  exact (show Poly (fun y:Interface.Pair=> (y.1.reverse,y.2.reverse)) from (show Easy _ from by fun_prop).poly).compose z
noncomputable abbrev shortS := {x: Domain // tags k x=true}
theorem capS (x:shortS k):
    Code.size (v x.val) ≤ 8*(k+1) := by
  simp only [size_prod,size_word];rw [l1]
  change 2*n0 x.val+_+(_+_)+_≤_
  have q:n0 x.val<k:=of_decide_eq_true x.property
  omega
theorem winter :
    Sized (fun i:shortS k=>budgetB i.val) (fun i=> inpSt i.val) (fun i=>outSt i.val):= by
  obtain ⟨t,Y,h⟩:=fastHome
  obtain ⟨j,c,L⟩:=Y
  refine ⟨fun i=>pos0 _,_,(Task.on h (fun i: shortS k=> v i)), c*(8*(k+1)+1)^j+1,fun x=>?_⟩
  have p: t (v x.val) ≤ c*(8*(k+1)+1)^j := (L _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (capS k x) 1) _))
  exact (by exact_mod_cast (Nat.add_le_add_right p 1) :
    (t (v x.val):ℝ)+1 ≤ ↑(c*(8*(k+1)+1)^j+1)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (pos0 _))
noncomputable abbrev longS := {x : Domain // tags k x=false}

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledRow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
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

attribute [local irreducible] Packed.order

noncomputable def rowWalk (c : Queue H L i) (t : Turn) := onRow (walk t) (walk_first t) c

noncomputable def rowCruise (c : Queue H L i) (o : List Turn) := onRow (cruise o) (cruise_first o) c

theorem rowCruise_cons (c : Queue H L i) (t : Turn) (o : List Turn) :
    rowCruise c (t :: o) = (rowWalk c t).trans (rowCruise c o) := by
  apply Equiv.ext
  intro yz
  change (cruise o (walk t (c,yz))).2 = (cruise o (c,(walk t (c,yz)).2)).2
  rw [show (c, (walk t (c,yz)).2) = walk t (c,yz) from Prod.ext (walk_first t (c,yz)).symm rfl]

theorem rowRepair_packed (c : Queue H L i) (yz : Row H L i) :
    (c, rowRepair c yz) = repair (c,yz) := by
  apply Prod.ext
  · exact (repair_first (c,yz)).symm
  · rfl

theorem rowRepair_fixed (c : Queue H L i) (yz : Row H L i)
    (h : spotted (c,yz) = false) : rowRepair c yz = yz :=
  congrArg Prod.snd (valid_repair (c,yz) h)

noncomputable def rowIdeal (c : Queue H L i) := onRow ideal (fun _ => rfl) c

theorem rowRepaired (c : Queue H L i) :
    (rowCruise c Packed.order).trans (rowRepair c) = rowIdeal c := by
  apply Equiv.ext
  intro yz
  change (repair (c,(cruise Packed.order (c,yz)).2)).2 = (ideal (c,yz)).2
  rw [show (c, (cruise Packed.order (c,yz)).2) = cruise Packed.order (c,yz) from
    Prod.ext (cruise_first Packed.order (c,yz)).symm rfl]
  simp [repair]

/-- The sparse-sort density bound holds for each external setting separately. -/
theorem row_spotted_rate (c : Queue H L i) :
    2^width H L * (Finset.univ.filter (fun yz : Row H L i => spotted (c,yz))).card ≤
      32*i * Fintype.card (Row H L i) := by
  classical
  have p := @spotted_rate H L i
  have he : Finset.univ.filter (fun x : Plate H L i => spotted x) =
      (Finset.univ : Finset (Queue H L i)) ×ˢ
        (Finset.univ.filter (fun yz : Row H L i => spotted (c,yz))) := by
    ext x
    simp [spotted]
  have cardPlate : Fintype.card (Plate H L i) = Fintype.card (Queue H L i) * Fintype.card (Row H L i) := Fintype.card_prod ..
  rw [he, Finset.card_product, Finset.card_univ, cardPlate] at p
  let : Nonempty (Queue H L i) := ⟨c⟩
  have hp : 0 < Fintype.card (Queue H L i) := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card (Queue H L i)) _ hp
  simpa only [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using p

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledRotate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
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

theorem slide_package_symm {H L i} (o : Packed.Span ℤ i) (z : Block 2 (cap i H L)) :
    (slide (H := H) (L := L) o).symm ((package H L i).cast.symm z) =
      (package H L i).cast.symm ((glide (offsets (H := H) (L := L) o)).symm z) := by
  apply plane.injective
  have hp (b) : plane ((package H L i).cast.symm b) = Adic.index 2 (cap i H L) b :=
    congrArg (Adic.index 2 _) ((package H L i).cast.apply_symm_apply b)
  rw [hp, Packed.slide, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply, hp]
  let v := offsets (H := H) (L := L) o
  let b := (glide v).symm z
  have e : Adic.index 2 (cap i H L) z = Adic.index 2 (cap i H L) b + v := by
    simpa only [b, Equiv.apply_symm_apply] using move_nat v b
  change Adic.index 2 (cap i H L) z + -v = Adic.index 2 _ b
  rw [e, add_assoc, add_neg_cancel, add_zero]

variable {X : Type} {r : Regime X} {l : X → ℕ}
variable (H L i : X → ℕ) (shape : r.Has fun x => signs (H x) (L x) (i x))
variable (extentReady : r.Has (tally ∘ extent H L i))
variable (t : Turn) (ht : t.shift = 1 ∨ t.shift = -1)

include shape extentReady ht

open Fleet in
/-- Rotate one fibre, including its whole spectator suffix, after both control words
are available as encoded words in the current header. -/
theorem rotateFibre {B : X → Type} (s : (x : X) → Series (B x)) (hs : Station r s)
    (ctrl remote : (x : X) → Queue (H x) (L x) (i x))
    (hc : r.Has fun x => badge (ctrl x)) (hr : r.Has fun x => badge (remote x))
    (f : (x : X) → Queue (H x) (L x) (i x) × B x → Tree) (hf : Manifest _ l f) :
    Fleet r l (cartS (Qt H L i) s) (cartS (Qt H L i) s) f
      (fun x v => f x ((slide (start t (ctrl x) (remote x))).symm v.1, v.2)) := by
  let A x := (package (H x) (L x) (i x)).split (Adopt.same (s x))
  let n := extent H L i
  let v x := offsets (H := H x) (L := L x) (start t (ctrl x) (remote x))
  let f' (x : X) (b : Block 2 (n x) × B x) := f x ((A x).cast.symm b)
  obtain ⟨w, ready, value⟩ := revealed H L i shape ctrl remote hc hr t ht
  have move := Adic.offset (p := 2) (by decide) n extentReady hs w v value ready f'
    (hf.shift _) Pinpoint.unit
  apply Fleet.align _ _ (t := cartS (fun x => line 2 (n x)) s)
    (u := cartS (fun x => line 2 (n x)) s) A A
  suffices e :
      (fun x => (fun v => f x ((slide (start t (ctrl x) (remote x))).symm v.1, v.2)) ∘
          (A x).cast.symm) = fun x b => f' x ((glide (v x)).symm b.1, b.2) by
    rw [e]
    simp only [Pinpoint.one, one_mul] at move
    exact move
  funext x b
  change f x ((Packed.slide _).symm ((package ..).cast.symm b.1), b.2) =
    f x ((package ..).cast.symm ((glide (v x)).symm b.1), b.2)
  rw [slide_package_symm]

open Fleet in
/-- There is one stream entry for every setting of the two physical chunks and both
spectators. For each address of the first chunk its actual bits supply the second
control word of the packed rotation. -/
theorem rotateRowRight {G S : X → Type} (g : (x : X) → Series (G x))
    (s : (x : X) → Series (S x)) (hg : Station r g) (hs : Station r s)
    (ctrl : (x : X) → Queue (H x) (L x) (i x)) (hc : r.Has fun x => badge (ctrl x))
    (f : (x : X) → Queue (H x) (L x) (i x) × G x × Queue (H x) (L x) (i x) × S x → Tree)
    (hf : Manifest _ l f) :
    let q := Qt H L i
    let rows := cartS q (cartS g (cartS q s))
    Fleet r l rows rows f (fun x a => f x
      (a.1, a.2.1, (slide (start t (ctrl x) a.1)).symm a.2.2.1, a.2.2.2)) := by
  let Q x := Queue (H x) (L x) (i x)
  let q := Qt H L i
  let badgeLabel (x : X) (a : Q x) := send (badge a)
  have z := initiative H L i extentReady
  have st := z.valid.product hs
  apply Fleet.guide z.valid (hg.product st) hf badgeLabel z.meter
    (z.offer.monoSize (fun _ => le_rfl) (fun _ => Nat.zero_le _))
  let Y := Sigma Q
  let r' := onboard r badgeLabel z.meter
  let g' (x : Y) := g x.1
  let s' (x : Y) := s x.1
  let f' (x : Y) (b : G x.1 × Q x.1 × S x.1) := f x.1 (x.2,b)
  have hf' : Manifest _ (fun x : Y => l x.1) f' :=
    Manifest.localize (s := fun x a b => f x (a,b)) hf
  apply Fleet.wind (hg.adapt badgeLabel z.meter g) (st.adapt badgeLabel z.meter _) hf'
  let Y' := Sigma (fun x : Y => G x.1)
  let rr := r'.pull (Sigma.fst : Y' → Y)
  have lift {F : Type} [Codec F] {p : X → F} (hp : r.Has p) :
      rr.Has (fun x : Y' => p x.1.1) :=
    Task.BT.map (onboard_small (r := r) badgeLabel z.meter (send ∘ p) hp) Sigma.fst
  have rem : rr.Has (fun x : Y' => badge x.1.2) :=
    Task.BT.map (onboard_hat (r := r) badgeLabel z.meter) Sigma.fst
  have hm : Manifest _ (fun x : Y' => l x.1.1) (fun x b => f x.1.1 (x.1.2,x.2,b)) :=
    Manifest.localize (s := fun (x : Y) a b => f' x (a,b)) hf'
  exact rotateFibre (r := rr) (fun x => H x.1.1) (fun x => L x.1.1) (fun x => i x.1.1)
    (lift shape) (lift extentReady) t ht (fun x => s x.1.1)
    ((hs.adapt badgeLabel z.meter s).pull _) (fun x => ctrl x.1.1) (fun x => x.1.2)
    (lift hc) rem _ hm

open Fleet in
/-- The virtual controls may depend on the preceding address. Their production is
charged by a P192 trace computing the per-prefix `badge` from the original header. -/
theorem rotateRowRightWithPrefix {P G S : X → Type} (p : (x : X) → Series (P x))
    (g : (x : X) → Series (G x)) (s : (x : X) → Series (S x))
    (hg : Station r g) (hs : Station r s)
    (ctrl : (x : X) → P x → Queue (H x) (L x) (i x))
    (hc : Strip.Trace r p fun x a => send (badge (ctrl x a)))
    (f : (x : X) → P x × Queue (H x) (L x) (i x) × G x × Queue (H x) (L x) (i x) × S x → Tree)
    (hf : Manifest _ l f) :
    let q := Qt H L i
    let rows := cartS p (cartS q (cartS g (cartS q s)))
    Fleet r l rows rows f fun x a => f x (a.1, a.2.1, a.2.2.1,
      (Packed.slide (start t (ctrl x a.1) a.2.1)).symm a.2.2.2.1, a.2.2.2.2) := by
  let header (x : X) (a : P x) := send (badge (ctrl x a))
  let Y := Sigma P
  let rr := onboard r header hc.meter
  have stations := (initiative H L i extentReady).valid
  apply Fleet.guide hc.valid (stations.product (hg.product (stations.product hs))) hf header hc.meter
    (hc.offer.monoSize (fun _ => le_rfl) (fun _ => Nat.zero_le _))
  have lift {F : Type} [Codec F] {v : X → F} (h : r.Has v) : rr.Has (fun x : Y => v x.1) :=
    onboard_small header hc.meter (send ∘ v) h
  exact rotateRowRight (r := rr) (fun y => H y.1) (fun y => L y.1) (fun y => i y.1)
    (lift shape) (lift extentReady) t ht (fun y => g y.1) (fun y => s y.1)
    (hg.adapt header hc.meter g) (hs.adapt header hc.meter s)
    (fun y => ctrl y.1 y.2) (onboard_hat header hc.meter)
    _ (Manifest.localize (s := fun x a b => f x (a,b)) hf)

omit shape extentReady ht

/-- Coordinates of the active chunks together with three spectator ranges. -/
noncomputable abbrev RotationAddress (P G S : X → Tape) (x : X) :=
  SpanKey (P x) (G x) (S x) (Queue (H x) (L x) (i x))

variable (P G S : X → Tape) (ρ : ℝ) {U : X → Type} (u : (x : X) → Series (U x))

/-- A charged operation on the two addressed chunks. The other three address fields
and all payload bits are carried unchanged to the image. -/
noncomputable abbrev RowStage (e : (x : X) → Pin (P x) → Equiv.Perm (Row (H x) (L x) (i x))) :=
  ∀ f : (x : X) → RotationAddress H L i P G S x → U x → Bead,
    let s := rotationLayout H L i P G S
    Breeze (Spindle.modes (extent H L i) (τ := ρ)) r (fun x => (s x).count) l
      (together r.header (cloth s u f))
      (cloth s u (fun x a => f x (replaceRow a ((e x a.1).symm (sourceRow a)))))

variable (hP : Told r P) (hG : Told r G) (hS : Told r S)
variable (guard : ∀ x j, j ∈ P x ++ G x ++ S x → j ≤ Net.Shuttle.base)
variable (hρ : 0 ≤ ρ)
variable (z : ∀ x, (u x).count ≤ l x)

variable (ctrl : (x : X) → Pin (P x) → Queue (H x) (L x) (i x))
variable (hc : Strip.Trace r (fun x => layout (P x)) fun x a => send (badge (ctrl x a)))

/-- One conditional displacement towards the last chunk. -/
noncomputable def lastTurn {H L i} (c : Queue H L i) (t : Turn) : Equiv.Perm (Row H L i) where
  toFun a := (a.1, Packed.slide (start t c a.1) a.2)
  invFun a := (a.1, (Packed.slide (start t c a.1)).symm a.2)
  left_inv a := by simp
  right_inv a := by simp

include shape extentReady ht hG hS hc z hρ in
theorem lastTurnStage : RowStage H L i P G S ρ (r := r) (l := l) u
    (fun x p => lastTurn (ctrl x p) t) := by
  intro f
  apply Strip.Breeze.launch _ (Spindle.belly _ hρ)
  exact rotateRowRightWithPrefix H L i shape extentReady t ht _ _ _
    hG.station hS.station ctrl hc _ (visible u f z)

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledRepair
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

attribute [local irreducible] repair rowRepair

set_option synthInstance.maxSize 1000

/-- Apply the row repair on a selected two-chunk coordinate of a larger layout.
The stable-sort machine keeps spectator coordinates in their original order. -/
theorem repairRowFile (hc : r.Has (tally ∘ extent H L i))
    (hs : r.Has fun x => signs (H x) (L x) (i x))
    (sparse : ∀ x, (3 * extent H L i x + 1) * (32 * i x) ≤ 2 ^ width (H x) (L x))
    {O B : X → Type} [(x : X) → Fintype (O x)] [(x : X) → DecidableEq (O x)]
    [(x : X) → Fintype (B x)] [(x : X) → DecidableEq (Row (H x) (L x) (i x))]
    {s : (x : X) → Series (O x)} {b : (x : X) → Series (B x)}
    (g : (x : X) → File (s x) (Row (H x) (L x) (i x)) (b x))
    (tags : Strip.Trace r s (fun x yz => send (names (ctrl x, slot (g x) yz))))
    {l : X → ℕ} (f : (x : X) → O x → Tree) (vol : Manifest O l f) :
    Fleet r l s s f (fun x => travel (field (g x).focus (rowRepair (ctrl x))) (f x)) := by
  let key (x : X) (yz : Row (H x) (L x) (i x)) := emblem (names (ctrl x,yz))
  let bad (x : X) (yz : Row (H x) (L x) (i x)) := spotted (ctrl x,yz)
  let tag (x : X) (yz : O x) := send (names (ctrl x,slot (g x) yz))
  let rt := onboard r tag tags.meter
  let V (z : Sigma O) := (ctrl z.1,slot (g z.1) z.2)
  have v : rt.Has fun z : Sigma O => names (V z) := onboard_hat tag tags.meter
  have h : rt.Has (fun z : Sigma O => signs (H z.1) (L z.1) (i z.1)) :=
    onboard_small tag tags.meter (send ∘ _) hs
  have dst : Strip.Trace r s (fun x yz => send (_root_.OAI.Computability.IntegerMultiplication.Fix.sheet (g x) (bad x) (key x ∘ rowRepair (ctrl x)) yz)) := by
    apply tags.tune
    change rt.Has (fun z : Sigma O => (spotted (V z),
      emblem (names (ctrl z.1,rowRepair (ctrl z.1) (slot (g z.1) z.2)))))
    simp_rw [rowRepair_packed]
    exact send0 h V v
  have src : Strip.Trace r s (fun x yz => send (_root_.OAI.Computability.IntegerMultiplication.Fix.sheet (g x) (bad x) (key x) yz)) :=
    tags.tune (send1 h V v)
  have st := tags.valid
  have hv := vol.lives st
  have fetch := Drive.fetch st.1 hv
  obtain ⟨C, c⟩ := vol.size
  let : (x : X) → Fintype (Row (H x) (L x) (i x)) := fun _ => inferInstance
  refine Palace g (fun x => rowRepair (ctrl x)) bad key
    (fun x _ _ hk => congrArg Prod.snd (identify hk))
    f (fun x => rowRepair_fixed (ctrl x))
    (d := fun x => 3 * extent H L i x) (fun x yz => size_key (ctrl x,yz))
    (Drive.self st.1 hv) (fetch.chain (dst.offer.monoSize (fun _ => le_rfl) (fun _ => Nat.zero_le _)))
    (fetch.chain (src.offer.monoSize (fun _ => le_rfl) (fun _ => Nat.zero_le _)))
    (fun _ => le_rfl) ?_ C c ?_
  · have hsize : Dom r.scale (extent H L i) :=
      (Regime.Small.extent (k := fun x => send (tally (extent H L i x))) hc).mono
        (fun x => by change _ ≤ size (tally _); rw [size_tally,tally_length]; omega)
    exact (Dom.const _ 3).mul hsize
  · refine ⟨1, fun x => ?_⟩
    rw [one_mul]
    exact cancelRate (row_spotted_rate (ctrl x)) (sparse x) (by positivity)

open Fleet in
theorem repairSpan {G S : X → Type} [(x : X) → Fintype (G x)] [(x : X) → Fintype (S x)]
    (g : (x : X) → Series (G x)) (s : (x : X) → Series (S x))
    (hg : Station r g) (hs : Station r s)
    (hc : r.Has (tally ∘ extent H L i)) (hx : r.Has fun x => badge (ctrl x))
    (shape : r.Has fun x => signs (H x) (L x) (i x))
    (sparse : ∀ x, (3 * extent H L i x + 1) * (32 * i x) ≤ 2 ^ width (H x) (L x))
    {l : X → ℕ}
    (f : (x : X) → Queue (H x) (L x) (i x) × G x × Queue (H x) (L x) (i x) × S x → Tree)
    (vol : Manifest _ l f) :
    let q := Qt H L i
    let t := cartS q (cartS g (cartS q s))
    Fleet r l t t f (fun x a => let yz := (rowRepair (ctrl x)).symm (a.1,a.2.2.1)
                                f x (yz.1,a.2.1,yz.2,a.2.2.2)) := by
  classical
  let Q x := Queue (H x) (L x) (i x)
  let O x := Q x × G x × Q x × S x
  let B x := Unit × G x × Unit × S x
  let q := Qt H L i
  let t := cartS q (cartS g (cartS q s))
  let : (x : X) → Fintype (O x) := fun _ => inferInstanceAs (Fintype (_ × _ × _ × _))
  let : (x : X) → Fintype (B x) := fun _ => inferInstanceAs (Fintype (_ × _ × _ × _))
  let : (x : X) → DecidableEq (O x) := fun _ => Classical.decEq _
  let : (x : X) → DecidableEq (Q x) := fun _ => Classical.decEq _
  let : (x : X) → DecidableEq (Row (H x) (L x) (i x)) := fun x => inferInstanceAs (DecidableEq (Q x × Q x))
  let labels (x : X) (a : O x) := send (badge a.1, false, badge a.2.2.1, false)
  have z := initiative H L i hc
  have trace : Strip.Trace r t labels :=
    z.product ((Strip.Trace.always hg (send false)).product (z.product (Strip.Trace.always hs (send false))))
  apply repairRowFile H L i ctrl hc shape sparse (fun x => window (q x) (g x) (s x)) _ f vol
  apply trace.tune
  let rt := onboard r labels trace.meter
  have c : rt.Has (fun z : Sigma O => badge (ctrl z.1)) := onboard_small labels trace.meter (send ∘ _) hx
  have v : rt.Has (fun z : Sigma O => (badge z.2.1,false,badge z.2.2.2.1,false)) := onboard_hat labels trace.meter
  exact c.pair (v.ez (f := fun (a : Adic.Raw 2 × Bool × Adic.Raw 2 × Bool) => (a.1,a.2.2.1)) (by fun_prop))

open Dims

variable {l : X → ℕ} (P G S : X → Tape) (ρ : ℝ)
variable {U : X → Type} (u : (x : X) → Series (U x))
variable (c : (x : X) → Pin (P x) → Queue (H x) (L x) (i x))

/-- Charge a radix repair independently at each prefix, with the two active
chunks separated or followed by any stationary spectator fields. -/
theorem rowRepairStage (hc : r.Has (tally ∘ extent H L i))
    (shape : r.Has fun x => signs (H x) (L x) (i x))
    (sparse : ∀ x, (3 * extent H L i x + 1) * (32 * i x) ≤ 2 ^ width (H x) (L x))
    (hg : Station r (fun x => layout (G x))) (hs : Station r (fun x => layout (S x)))
    (ready : Strip.Trace r (fun x => layout (P x)) (fun x p => send (badge (c x p))))
    (z : ∀ x, (u x).count ≤ l x) (hr : 0 ≤ ρ) :
    RowStage H L i P G S ρ (r := r) (l := l) u (fun x p => rowRepair (c x p)) := by
  intro f
  apply Strip.Breeze.launch _ (Spindle.belly _ hr)
  let Y := Sigma (fun x => Pin (P x))
  let header (x : X) (p : Pin (P x)) := send (badge (c x p))
  let rr := onboard r header ready.meter
  have hq := (initiative H L i hc).valid
  have vol := visible u f z
  apply Fleet.guide ready.valid (hq.product (hg.product (hq.product hs))) vol header ready.meter
    (ready.offer.monoSize (fun _ => le_rfl) (fun _ => Nat.zero_le _))
  let : (y : Y) → Fintype (Pin (G y.1)) := fun _ => inferInstance
  let : (y : Y) → Fintype (Pin (S y.1)) := fun _ => inferInstance
  have lift {F : Type} [Codec F] {v : X → F} (h : r.Has v) : rr.Has (fun y : Y => v y.1) :=
    onboard_small header ready.meter (send ∘ v) h
  exact repairSpan (r := rr) (fun y => H y.1) (fun y => L y.1) (fun y => i y.1)
    (fun y => c y.1 y.2) (fun y => layout (G y.1)) (fun y => layout (S y.1))
    (hg.adapt header ready.meter _) (hs.adapt header ready.meter _)
    (lift hc) (onboard_hat header ready.meter) (lift shape) (fun y => sparse y.1) _
    (Manifest.localize (s := fun x p a => strip (u x) (f x (p,a))) vol)


end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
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

/-- The low-order bit of each segment carries its corresponding external control. -/
noncomputable def controlMask (H L : ℕ) {i : ℕ} (b : Fin i → Bool) : Queue H L i :=
  ((zeroBlock H,0), fun j => (zeroBlock L,zeroBlock H,maskDigit (b j)), zeroBlock L)

theorem badge_controlMask (H L : ℕ) {i : ℕ} (b : Fin i → Bool) :
    badge (controlMask H L b) = maskBadge (tally H, tally L, List.ofFn b) := by
  rw [Packed.restored]
  unfold maskBadge
  apply congrArg Packed.flatten_
  apply Prod.ext
  · change most ((flag H).cast (zeroBlock H, 0)) = _
    rw [flag_word, most_zeroBlock]
  · apply Prod.ext
    · change List.ofFn (fun j => most ((furrow H L).cast ((controlMask H L b).2.1 j))) = _
      rw [List.map_ofFn]
      apply congrArg List.ofFn
      funext j
      rw [furrow_word, Packed.guard, tile_most]
      simp only [controlMask, most_zeroBlock, Function.comp_apply]
    · exact most_zeroBlock L

/-- Broadcast an arbitrary per-prefix control vector into the guarded mask at the
local regime's polynomial budget. The controls are listed in segment order. -/
theorem controlMaskTrace {X : Type} {r : Regime X} {A : X → Type} {s : (x : X) → Series (A x)}
    (H L i : X → ℕ) (shape : r.Has fun x => signs (H x) (L x) (i x))
    (controls : (x : X) → A x → Fin (i x) → Bool)
    (ready : Strip.Trace r s (fun x a => send (List.ofFn (controls x a)))) :
    Strip.Trace r s (fun x a => send (badge (controlMask (H x) (L x) (controls x a)))) := by
  let header (x : X) (a : A x) := send (List.ofFn (controls x a))
  let rr := onboard r header ready.meter
  apply ready.tune
  have dim : rr.Has (fun y : Sigma A => signs (H y.1) (L y.1) (i y.1)) :=
    onboard_small header ready.meter _ shape
  have ctrl : rr.Has (fun y : Sigma A => List.ofFn (controls y.1 y.2)) :=
    onboard_hat header ready.meter
  have hh := dim.ez (Easy.fst : Easy (fun v : Packed.Dim => v.1))
  have hl := dim.ez (Easy.snd.compose Easy.fst : Easy (fun v : Packed.Dim => v.2.1))
  simp only [badge_controlMask]
  exact (hh.pair (hl.pair ctrl)).thenDo poly_maskBadge

theorem guide_controlMask {H L i : ℕ} (b : Fin i → Bool) (y : Queue H L i) :
    Packed.guide (controlMask H L b) y = maskTarget b y := by
  simp [Packed.guide, controlMask, maskTarget, other_maskDigit]

theorem rowIdeal_controlMask {H L i : ℕ} (b : Fin i → Bool) (yz : Row H L i) :
    rowIdeal (controlMask H L b) yz = (maskTarget b yz.1,yz.2) :=
  congrArg (fun v => (v, yz.2)) (guide_controlMask b yz.1)

theorem rowIdeal_controlMask_symm {H L i : ℕ} (b : Fin i → Bool) (yz : Row H L i) :
    (rowIdeal (controlMask H L b)).symm yz = (maskTarget b yz.1,yz.2) :=
  rowIdeal_controlMask b yz

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledTrimmed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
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

/-- Mask on two width-`N` chunks whose active slices start at little-endian bit `r`. -/
noncomputable def trimmedMask {H i : ℕ} (p N g s r : ℕ) (fit : r + cap i H 0 ≤ N)
    (src : Fin i → Option (Fin p)) (y : Block 2 (p+N+g+N+s)) : Block 2 (p+N+g+N+s) :=
  let h := cap i H 0
  let top := trimTop N r h
  let c := trimCast p N g s r h fit
  c.cast (flatMask (p+top) (r+g+top) (r+s) (trimSource top src) (c.cast.symm y))

/-- The selected bit in each target segment uses the source in the original prefix.
All indices of this formula are in the full physical word. -/
theorem trimmedMask_slot {H i : ℕ} (p N g s r : ℕ) (fit : r + cap i H 0 ≤ N)
    (src : Fin i → Option (Fin p)) (y : Block 2 (p+N+g+N+s)) (n : ℕ) :
    let start := s+N+g+r
    let bit := n-start
    (least (trimmedMask p N g s r fit src y))[n]? =
      if h : start ≤ n ∧ bit / (H+1) < i ∧ bit % (H+1) = 0 then
        (least y)[n]?.map (fun d => maskDigit (Bool.xor (title d)
          (((src (⟨bit/(H+1),h.2.1⟩ : Fin i).rev).map
            (fun q => prefixBit y (wholePrefixPort p N g s q))).getD false)))
      else (least y)[n]? := by
  let w := cap i H 0
  let top := trimTop N r w
  let c := trimCast p N g s r w fit
  let raw := c.cast.symm y
  let a := (flatSpan (p+top) w (r+g+top) (r+s)).cast.symm raw
  have rd (j : Fin i) : trimSource top src a.1 j =
      ((src j).map (fun q => prefixBit y (wholePrefixPort p N g s q))).getD false := by
    unfold trimSource
    cases val : src j with
    | none => rfl
    | some q =>
      change prefixBit a.1 (trimPort top q) = _
      rw [show prefixBit a.1 (trimPort top q) =
        prefixBit raw (flatPrefixPort (p+top) w (r+g+top) (r+s) (trimPort top q))
        from flatPrefixPort_bit ..]
      rw [show prefixBit raw _ = _ from castPrefixSymm (trimmedWidth p N g s r w fit) y _]
      apply congrArg (prefixBit y)
      apply Fin.ext
      change (r+s)+w+(r+g+top)+w+(q.val+top) = s+N+g+N+q.val
      dsimp [top,trimTop]
      omega
  have h := flatMask_slot (p+top) (r+g+top) (r+s) (trimSource top src) raw n
  have hraw : least raw = least y := castLeastSymm _ _
  have hword : least (trimmedMask p N g s r fit src y) =
      least (flatMask (p+top) (r+g+top) (r+s) (trimSource top src) raw) := castLeast _ _
  dsimp only at h ⊢
  rw [hword]
  have startEq : (r+s) + cap i H 0 + (r+g+top) = s+N+g+r := trimmedStart N g s r w fit
  have rd' (j : Fin i) : trimSource top src
      ((flatSpan (p+top) (cap i H 0) (r+g+top) (r+s)).cast.symm raw).1 j =
      ((src j).map (fun q => prefixBit y (wholePrefixPort p N g s q))).getD false := rd j
  simpa only [hraw, startEq, rd'] using h

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledCross
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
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

/-- The actual trimmed packed row, or the identity when even its leading chunk
does not fit. -/
noncomputable def crossResidueMask {N G r : ℕ} (hg : 0 < G) (read : Fin N → Option (Fin N))
    (y : Block 2 (crossWidth N)) : Block 2 (crossWidth N) :=
  if h : r+G ≤ N then trimmedMask N N 0 0 r (crossFit hg h) (crossRead read G r) y else y

theorem trimmedControl_bit {N G r : ℕ} (hg : 0 < G) (fit : r+G ≤ N)
    (read : Fin N → Option (Fin N)) (y : Block 2 (crossWidth N)) (n : Fin (crossWidth N)) :
    prefixBit (crossResidueMask (r := r) hg read y) n =
      (prefixBit y n ^^ ((crossControl read G r n).map (fun q => crossBits y (0,q))).getD false) := by
  let z := trimmedMask N N 0 0 r (crossFit hg fit) (crossRead read G r) y
  unfold crossResidueMask
  rw [dite_eq_left fit]
  change prefixBit z n = _
  have eq := trimmedMask_slot N N 0 0 r (crossFit hg fit) (crossRead read G r) y n
  have hk : G-1+1=G := by omega
  simp only [Nat.zero_add,Nat.add_zero,hk,sourcePort] at eq
  change (least z)[n.val]? = _ at eq
  have hlen (x : Block 2 (crossWidth N)) : n.val < (least x).length := by simp
  rw [List.getElem?_eq_getElem (hlen z),List.getElem?_eq_getElem (hlen y)] at eq
  unfold prefixBit crossControl
  dsimp only
  split
  · rename_i e
    rw [dite_eq_left e] at eq
    have th := congrArg title (Option.some.inj eq)
    have digit (v : Bool) : title (maskDigit v) = v := by cases v <;> rfl
    simpa only [digit,crossBits,prefixBit] using th
  · rename_i e
    rw [dite_eq_right e] at eq
    simpa only [Option.map_none,Option.getD_none,Bool.xor_false] using congrArg title (Option.some.inj eq)

/-- The serialized opcode can read a source position more than once. Every
destination still sees the original source chunk because that chunk is read only. -/
theorem crossResidueMask_read {N G r : ℕ} (hg : 0 < G) (hr : r < G)
    (read : Fin N → Option (Fin N)) (y : Block 2 (crossWidth N)) (c : Fin 3) (j : Fin N) :
    crossBits (crossResidueMask (r := r) hg read y) (c,j) =
      if c = 1 then xorFrom (fun j => if residuePass G j = r then read j else none)
        (fun q => crossBits y (0,q)) (fun q => crossBits y (1,q)) j else crossBits y (c,j) := by
  by_cases fit : r+G ≤ N
  · rw [crossBits,trimmedControl_bit hg fit]
    fin_cases c
    · have h : N+N ≤ (crossPort N (0,j)).val := by simp [crossPort,two_mul]
      simp [highControl _ _ h,crossBits]
    · have h : (crossPort N (1,j)).val = N+j := by simp [crossPort]
      change (prefixBit y (crossPort N (1,j)) ^^ ((crossControl read G r (crossPort N (1,j))).map
        (fun q => crossBits y (0,q))).getD false) = _
      rw [h,middleControl _ hg hr]
      by_cases e : residuePass G j = r <;> cases f : read j <;> simp [xorFrom,e,f,crossBits]
    · have h : ¬N+r ≤ (crossPort N (2,j)).val := by simp [crossPort]; omega
      simp [crossControl,h,crossBits]
  · by_cases h : c = 1 <;> simp [crossResidueMask,fit,noFit_pass hr fit,xorFrom,h]

open IntegerMultiplication.Staff

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledElementary
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A finite map on two separated address fields

P192's fixed-field lifts expose both selected bits at the front. Their four long
slices can then be rearranged by any prescribed two-bit gate and lowered back into
place. All work is linear in the physical bit volume, including for width-one payloads.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Thin

theorem staticPrefix {I X : Type} {w : I → ℝ} {z : I → Tree} {S : I → Type}
    (x : Series X) (s : (i : I) → Series (S i)) (hs : Rim w z s) (perm : X → X)
    (f : (i : I) → X × S i → Tree)
    (h : Carries w z (stackRun (fun i => x.cart (s i)) f)) :
    Carries w z (stackRun (fun i => x.cart (s i)) (fun i a => f i (perm a.1,a.2))) := by
  obtain ⟨D, size⟩ := hs.pay.rate s
  have area : ∃ B : ℕ, ∀ i, (x.count+1:ℝ)*((s i).count+1) ≤ (B:ℝ)*w i := by
    refine ⟨(x.count+1)*(D+1),fun i => ?_⟩
    push_cast
    have b := h.budget i
    have sz := size i
    calc
      _ ≤ (x.count+1:ℝ)*(D*w i + w i) := by gcongr
      _ = _ := by ring
  have rows := carve (fun _ : I => x) s f h
    ((fixture h.small h.budget (send (tally x.count))).twice hs.pay) area
  have moved := finite_series x (fun i j => stripe (s i) (fun a => f i (perm j,a)))
    h.small h.budget (fun j => finite_cell x _ rows (perm j))
  exact flatten (fun _ : I => x) s _ moved

variable {I X : Type} {w : I→ℝ} {z : I→Tree} {S T U : I→Type}
variable (p : (i:I)→Series (S i)) (g : (i:I)→Series (T i)) (b : (i:I)→Series (U i))
    (x : Series X) (qx : 1 ≤ x.count)
    (s : Rim w z p) (t : Rim w z g) (u : Rim w z b)
    (fit : ∃ D:ℕ,∀ i,((p @@ g @@ b) i).count ≤ (D:ℝ)*w i)

include qx s t u fit in
/-- A constant finite gate on two separated fields, with all intervening data carried
intact. The input supplies the three real range tallies. -/
theorem elementaryGate (gate : X × X → X × X)
    (a : (i:I)→S i× X×T i×X×U i→Tree)
    (h : Carries w z (stackRun (p @@ sr x @@ g @@ sr x @@ b) a)) :
    Carries w z (stackRun (p @@ sr x @@ g @@ sr x @@ b)
      (fun i v => let gateBits := gate (v.2.1,v.2.2.2.1)
                  a i (v.1,gateBits.1,v.2.2.1,gateBits.2,v.2.2.2.2))) := by
  have raw : ∃ D:ℕ,∀ i,((g @@ b) i).count ≤ (D:ℝ)*w i := by
    obtain ⟨D,e⟩ := fit
    refine ⟨D,fun i=>le_trans ?_ (e i)⟩
    have := s.li i
    change ((g i).cart (b i)).count ≤ (((p i).cart ((g i).cart (b i))).count:ℝ)
    rw [Series.count_cart (p i)]; push_cast
    apply le_mul_of_one_le_left (by positivity)
    exact_mod_cast this
  obtain ⟨D,e⟩ := fit
  let E := x.count * D
  have raw₀ (i:I) : (p i).count*(g i).count*(x.count:ℝ)*(b i).count ≤ (E:ℝ)*w i := by
    specialize e i
    simp only [fusion,Series.count_cart,Nat.cast_mul] at e
    unfold E; push_cast
    have j := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) x.count)
    nlinarith
  let R := sr (I:=I) x
  have a₀ := Rim.fixR _ t x qx
  -- combine XG by associating p x g (x b) -> p (x g) (x b)
  let a₁ (i:I) (j : S i×(X×T i)×X×U i) := a i (j.1,j.2.1.1,j.2.1.2,j.2.2)
  have f₁ : Carries w z (stackRun (p @@ (R @@ g) @@ R @@ b) a₁) := by
    let d i := (Adopt.same (p i)).split (Adopt.rotate x (g i) (x.cart (b i)))
    have e (i:I) :
        stripe ((p @@ R @@ g @@ R @@ b) i) (a i)=
        stripe ((p @@ (R @@ g) @@ R @@ b) i) (a₁ i) := (d i).packet _
    change Carries w z (stackRun (p @@ R @@ g @@ R @@ b) a) at h
    unfold stackRun at h ⊢; simp_rw [← e]; exact h
  have d₁ : ∃ D:ℕ,∀ i,((p @@ (R @@ g) @@ b) i).count ≤ (D:ℝ)*w i := by
    refine ⟨E,fun i=>?_⟩
    specialize raw₀ i
    simp only [fusion,R,sr,Series.count_cart,Nat.cast_mul] <;> nlinarith
  have y := mount p (R @@ g) b x qx s a₀ u d₁ a₁ f₁
  let a₂ (i:I) (j:X×S i×X×T i×U i) := a i (j.2.1,j.2.2.1,j.2.2.2.1,j.1,j.2.2.2.2)
  have y₂ : Carries w z (stackRun (R @@ p @@ R @@ g @@ b) a₂) := by
    unfold stackRun
    have e (i:I) :
        stripe ((R @@ p @@ R @@ g @@ b) i) (a₂ i)=
        stripe ((R @@ p @@ (R @@ g) @@ b) i)
          (fun j=> a₁ i (j.2.1,j.2.2.1,j.1,j.2.2.2)) :=
      ((Adopt.same _).split ((Adopt.same _).split (Adopt.rotate ..))).packet _
    simp_rw [e]; exact y
  have M : Rim w z R := Rim.rigid x h.small h.budget qx
  have a₃ := rimProd t u raw
  have d₂ : ∃ D:ℕ,∀ i, ((R @@ p @@ (g @@ b)) i).count ≤ (D:ℝ)*w i := by
    refine ⟨E,fun i=>?_⟩
    specialize raw₀ i
    simp only [fusion,R,sr,Series.count_cart,Nat.cast_mul] <;> nlinarith
  have y₃ := mount R p (g @@ b) x qx M s a₃ d₂ a₂ y₂
  -- [Xl Xr P G B], combine PG
  let a₄ (i:I) (j:X×X×(S i×T i)×U i) := a i (j.2.2.1.1,j.1,j.2.2.1.2,j.2.1,j.2.2.2)
  have y₄ : Carries w z (stackRun (R @@ R @@ (p @@ g) @@ b) a₄) := by
    unfold stackRun at *
    have e (i:I) :
        stripe ((R @@ R @@ p @@ g @@ b) i)
          (fun (j:X×X×S i×T i×U i)=> a i (j.2.2.1,j.1,j.2.2.2.1,j.2.1,j.2.2.2.2))=
        stripe ((R @@ R @@ (p @@ g) @@ b) i) (a₄ i) :=
      ((Adopt.same _).split ((Adopt.same _).split (Adopt.rotate ..))).packet _
    simp_rw [← e]; exact y₃
  have pgBound : ∃ D : ℕ, ∀ i, ((p @@ g) i).count ≤ (D:ℝ)*w i := by
    refine ⟨D,fun i => le_trans ?_ (e i)⟩
    simp only [fusion,Series.count_cart,Nat.cast_mul]
    have hb : (1:ℝ) ≤ (b i).count := by exact_mod_cast u.li i
    nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ ((p i).count : ℝ) * (g i).count by positivity)]
  have M' := rimProd s t pgBound
  have e₄ : ∃ D:ℕ,∀ i, ((R @@ (p @@ g) @@ b) i).count ≤ (D:ℝ)*w i := by
    refine ⟨E,fun i=> ?_⟩
    specialize raw₀ i
    simp only [fusion,R,sr,Series.count_cart,Nat.cast_mul] <;> nlinarith
  let fused := (p @@ g) @@ b
  have together : Rim w z fused := rimProd M' u ⟨D,fun i => by
    simpa only [fusion,Series.count_cart,Nat.cast_mul,mul_assoc] using e i⟩
  let flat (i : I) (v : (X × X) × (S i × T i) × U i) :=
    a₄ i (v.1.1,v.1.2,v.2)
  let rows (i : I) := Adopt.rotate x x (fused i)
  have group : Carries w z (stackRun (fun i => (x.cart x).cart (fused i)) flat) := by
    have eq (i : I) : stripe ((R @@ R @@ (p @@ g) @@ b) i) (a₄ i) =
      stripe ((x.cart x).cart (fused i)) (flat i) := (rows i).packet _
    unfold stackRun at *
    simp_rw [← eq]
    exact y₄
  let bits (i : I) (v : X × X × (S i × T i) × U i) :=
    a i (v.2.2.1.1,(gate (v.2.1,v.1)).1,v.2.2.1.2,(gate (v.2.1,v.1)).2,v.2.2.2)
  have lifted := staticPrefix (x.cart x) fused together (fun c => gate c.swap) flat group
  have changed : Carries w z (stackRun (R @@ R @@ (p @@ g) @@ b) bits) := by
    have eq (i : I) : stripe ((R @@ R @@ (p @@ g) @@ b) i) (bits i) =
        stripe ((x.cart x).cart (fused i)) (fun v => flat i (gate v.1.swap,v.2)) := (rows i).packet _
    unfold stackRun at *
    simp_rw [eq]
    exact lifted
  have y₅ := slide R (p @@ g) b x qx M M' u e₄ bits changed
  -- now Xr (PG) Xl b. expand PG
  let a₆ (i:I) (j:X×S i×T i×X×U i) := a i (j.2.1,(gate (j.1,j.2.2.2.1)).1,j.2.2.1,(gate (j.1,j.2.2.2.1)).2,j.2.2.2.2)
  have y₆ : Carries w z (stackRun (R @@ p @@ g @@ R @@ b) a₆) := by
    unfold stackRun
    have e (i:I) :
        stripe ((R @@ p @@ g @@ R @@ b) i) (a₆ i) =
        stripe ((R @@ (p @@ g) @@ R @@ b) i)
          (fun j=> bits i (j.2.2.1,j.1,j.2.1,j.2.2.2)) :=
      ((Adopt.same _).split (Adopt.rotate ..)).packet _
    simp_rw [e]; exact y₅
  have e₆ : ∃ D:ℕ,∀ i, ((g @@ R @@ b) i).count ≤ (D:ℝ)*w i := by
    refine ⟨E,fun i=> ?_⟩
    have hv : (1:ℝ)≤(p i).count := by exact_mod_cast s.li i
    calc
     _ ≤ (((p @@ g @@ R @@ b) i).count:ℝ) := by
      simp only [fusion,R,sr,Series.count_cart,Nat.cast_mul]
      exact le_mul_of_one_le_left (by positivity) hv
     _ ≤ _ := by
      specialize raw₀ i
      simpa only [fusion,R,sr,Series.count_cart,Nat.cast_mul,mul_assoc] using raw₀
  have k₀ := rimProd t (Rim.fixR _ u x qx) e₆
  have e₇ : Rim w z (p @@ g @@ R @@ b) := by
    apply rimProd s k₀; refine ⟨E,fun i=>?_⟩
    specialize raw₀ i
    simpa only [fusion,R,sr,Series.count_cart,Nat.cast_mul,mul_assoc] using raw₀
  exact trail p _ x s k₀ e₇ a₆ y₆ qx

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledElementaryRun
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

/-- A concrete packet and a uniform command for a two-bit gate. Each leaf is an
arbitrary complete record. In particular the same proof applies to one-bit payloads. -/
theorem elementaryTimeSpace {I : Type} (p g b V : I → ℕ) (gate : Fin 2 × Fin 2 → Fin 2 × Fin 2)
    (f : (i : I) → Fin (p i) × Fin 2 × Fin (g i) × Fin 2 × Fin (b i) → Tree)
    (positive : ∀ i, 0 < p i ∧ 0 < g i ∧ 0 < b i)
    (area : ∀ i, p i * g i * b i ≤ V i)
    (inputCap : ∀ i, (stackRun (ElementLayout p g b) f i).count ≤ V i) :
    BoundedTask V V
      (fun i => .fork (send (elementRulers p g b i)) (stackRun (ElementLayout p g b) f i))
      (stackRun (ElementLayout p g b) (fun i v =>
        let q := gate (v.2.1,v.2.2.2.1)
        f i (v.1,q.1,v.2.2.1,q.2,v.2.2.2.2))) := by
  exact withRulers p g b V _ _ positive area inputCap (fun _ _ hp hg hb hf input =>
    elementaryGate _ _ _ (Series.natural 2) (by simp) hp hg hb hf gate f input)

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ShortWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer products inside an array record

The P192 product is available above its top-level input/output driver. At this
interface a caller can park other records on the stacks. The multiplication
command returns the full product and restores the parked data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortWord
open IntegerMultiplication

/-- The two positive equal-width inputs and the full product can contain leading zeros. -/
theorem productSpec (i : Domain) :
    (Lea.answer (v i)).length = 2 * n0 i ∧
    bitValue (Lea.answer (v i)) = bitValue (v i).1 * bitValue (v i).2 :=
  ⟨Lea.date_length _, Lea.value_answer i.val.property⟩

end ShortWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridTask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

noncomputable def sumRuler (x : Toom.IW) := ruler x.1 ++ ruler x.2

noncomputable def padded (x : Toom.IW) : Toom.IW :=
  let t := () :: sumRuler x
  ((resize (t, x.1)).reverse, (resize (t, x.2)).reverse)

noncomputable def finish (x : Word × Tally) : Word := resize (x.2 ++ x.2, x.1.reverse)

theorem setup_easy : Easy (fun x : Toom.IW => (padded x, sumRuler x)) := by
  unfold padded sumRuler
  fun_prop

theorem finish_easy : Easy finish := by unfold finish; fun_prop

theorem padded_eq (x : Toom.IW) :
    let n := x.1.length + x.2.length + 1
    padded x = ((sized n x.1).reverse, (sized n x.2).reverse) := by
  have h := recover_tally (() :: sumRuler x)
  simp only [List.length_cons, sumRuler, List.length_append, ruler_length] at h
  simp only [padded, sized, h, sumRuler]

theorem pad_length (x : Toom.IW) :
    (padded x).1.length = x.1.length + x.2.length + 1 ∧
    (padded x).2.length = x.1.length + x.2.length + 1 := by
  simp [padded_eq]

theorem pad_value (x : Toom.IW) :
    bitValue (padded x).1 = value x.1 ∧ bitValue (padded x).2 = value x.2 := by
  have trim (a : Word) {n : ℕ} (h : a.length ≤ n) :
      value (sized n a) = value a := by
    rw [sized_low, Nat.mod_eq_of_lt ((value_lt a).trans_le (Nat.pow_le_pow_right (by decide) h))]
  simp only [padded_eq, endianness, List.reverse_reverse]
  exact ⟨trim _ (by omega), trim _ (by omega)⟩

theorem finish_eq (x : Toom.IW) (z : Word)
    (h : bitValue z = value x.1 * value x.2) :
    finish (z, sumRuler x) = Bits.product x := by
  let w := 2 * (x.1.length + x.2.length)
  have e : tally w = sumRuler x ++ sumRuler x := by
    convert recover_tally (sumRuler x ++ sumRuler x) using 1
    all_goals try with_reducible_and_instances rfl
    simp [sumRuler, w, two_mul, Nat.add_assoc]
  change resize (sumRuler x ++ sumRuler x, z.reverse) = _
  rw [← e]
  change sized w z.reverse = _
  apply word_inject
  · rw [sized_length, length_prod]
  · have hw : value (Bits.product x) < 2 ^ w := by
      simpa [w, length_prod] using value_lt (Bits.product x)
    rw [sized_low, ← endianness, h, ← exact_prod, Nat.mod_eq_of_lt hw]

/-- Adapt a word multiplier on the padded MSF inputs to the exact redundant
LSF output used by the signed-record routines. This includes zero-width words. -/
theorem adapt (reply : Toom.IW → Word)
    (run : Task (fun x : Toom.IW => (padded x).1.length *
        max 1 (Nat.clog 2 (padded x).1.length))
      (fun x => send (padded x)) (fun x => send (reply x)))
    (hlen : ∀ x, (reply x).length = 2 * (padded x).1.length)
    (hval : ∀ x, bitValue (reply x) = bitValue (padded x).1 * bitValue (padded x).2) :
    Computes (fun x => recordCost (size x)) Bits.product := by
  have call := run.left (fun x => send (sumRuler x))
  have post := Task.on finish_easy (fun x => (reply x, sumRuler x))
  have result := (Task.compose (Task.compose setup_easy call) post)
  have he (x : Toom.IW) : finish (reply x, sumRuler x) = Bits.product x :=
    finish_eq _ _ (by rw [hval, (pad_value x).1, (pad_value x).2])
  simp only [he] at result
  apply result.bound 20
  intro x
  have hsize : x.1.length + x.2.length + 1 ≤ size x + 1 := by
    rw [size_prod, size_word, size_word]; omega
  have hh : max 1 (Nat.clog 2 (x.1.length + x.2.length + 1)) ≤
      Nat.clog 2 (size x + 1) + 1 :=
    max_le (by omega) (Nat.le_succ_of_le (Nat.clog_monotone _ hsize))
  have hcost := Nat.mul_le_mul hsize hh
  have hs : size x + 1 ≤ recordCost (size x) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  simp only [size_prod, size_word, size_tally, hlen, (pad_length x).1, sumRuler,
    List.length_append, ruler_length]
  unfold recordCost at hs ⊢
  simp only [size_prod, size_word] at hs hcost hsize
  omega

theorem fromEasy {A B : Type} [Codec A] [Codec B] {f : A → B}
    (h : Easy f) : Fast f := by
  obtain ⟨c, hc⟩ := h.length
  exact ⟨⟨c, fun x => (hc x).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩,
    h.mono (fun x => (Nat.le_succ _).trans (width_le_recordCost _))⟩

variable {A B C D : Type} [Codec A] [Codec B] [Codec C] [Codec D]

@[fun_prop] theorem fastId : Fast (fun x : A => x) := fromEasy Easy.identity

@[fun_prop] theorem fastCompose {f : A → B} {g : B → C}
    (p : Fast f) (q : Fast g) : Fast (fun x => g (f x)) := by
  obtain ⟨b, hb⟩ := p.length
  obtain ⟨c, hc⟩ := q.length
  obtain ⟨d, hd⟩ := recordCost_scale b
  constructor
  · refine ⟨c * (b + 1), fun x => ?_⟩
    apply (hc _).trans
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul]
    have := hb x
    omega
  · apply (Computes.comp q.run p.run).bound (d + 1)
    intro x
    have h := hd (size x) _ (hb x)
    rw [Nat.add_mul, Nat.mul_add]
    omega

@[fun_prop] theorem fastFst {f : A → B × C} (p : Fast f) :
    Fast (fun x => (f x).1) := fastCompose p (fromEasy Easy.fst)

@[fun_prop] theorem fastSnd {f : A → B × C} (p : Fast f) :
    Fast (fun x => (f x).2) := fastCompose p (fromEasy Easy.snd)

@[fun_prop] theorem fastPair {f : A → B} {g : A → C}
    (p : Fast f) (q : Fast g) : Fast (fun x => (f x, g x)) := by
  obtain ⟨b, hb⟩ := p.length
  obtain ⟨c, hc⟩ := q.length
  constructor
  · refine ⟨b + c + 1, fun x => ?_⟩
    rw [size_prod, Nat.add_mul, Nat.add_mul]
    change size (f x) + size (g x) + 1 ≤ _
    have := hb x
    have := hc x
    omega
  · have h := ((Task.copy (send (X := A))).compose (p.run.left send)).compose
      (q.run.right (fun x => send (f x)))
    apply h.bound (b + 4)
    intro x
    change size x + recordCost (size x) + (size (f x) + recordCost (size x)) + 1 ≤ _
    have hf := (hb x).trans (Nat.mul_le_mul_left b (width_le_recordCost (size x)))
    have hx := width_le_recordCost (size x)
    rw [Nat.add_mul, Nat.mul_add]
    omega

noncomputable def domain (x : Toom.IW) : Domain :=
  ⟨⟨padded x, (pad_length x).1.trans (pad_length x).2.symm⟩, by
    change 1 ≤ (padded x).1.length
    rw [(pad_length x).1]; omega⟩

end GridTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionNamedBranch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed binary decoder for named packed commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open NamedPacked Space CommonRegisters GeneratorSyntax

theorem decodeAt {X : Type} (tag : X → Bool) (a : X → ℝ) (u v : X → Tree)
    (pos : ∀ x, 1 ≤ a x) (vol : Volume a (together (send ∘ tag) u))
    (left right : Cmd)
    (lc : CarriesAt left (a ∘ Subtype.val) (u ∘ Subtype.val) (v ∘ Subtype.val) (X := {x // tag x = false}))
    (rc : CarriesAt right (a ∘ Subtype.val) (u ∘ Subtype.val) (v ∘ Subtype.val) (X := {x // tag x = true})) :
    CarriesAt (decodeBit left right) a (together (send ∘ tag) u) v := by
  let t x := ⌈a x⌉₊
  have go : EffectiveTask.Runs (decodeBit left right) t (together (send ∘ tag) u) v :=
    (
        Exists.intro (Classical.choose (CarriesAt.release lc) + Classical.choose (CarriesAt.release rc) + 8)
          fun (x : X) (env : Env) (r : Deck) =>
          Bool.casesOn (motive := fun (t_1 : Bool) =>
            tag x = t_1 →
              Fits env
                (splitRoot 0 (fun (x : Bool) => Prog.pass)
                  (splitRoot 0 (fun (i : Bool) => bif i then right else left) Prog.pass))
                (pile 0 ((fun (x : X) => (Tree.atom (tag x)).fork (u x)) x) r) (pile 0 (v x) r)
                ((Classical.choose (CarriesAt.release lc) + Classical.choose (CarriesAt.release rc) + 8) * (t x + 1)))
            (tag x)
            (fun (h : tag x = false) =>
              Eq.ndrec (motive := fun (x_1 : Bool) =>
                tag x = x_1 →
                  Fits env
                    (splitRoot 0 (fun (x : Bool) => Prog.pass)
                      (splitRoot 0 (fun (i : Bool) => bif i then right else left) Prog.pass))
                    (pile 0 ((fun (x : X) => (Tree.atom (tag x)).fork (u x)) x) r) (pile 0 (v x) r)
                    ((Classical.choose (CarriesAt.release lc) + Classical.choose (CarriesAt.release rc) + 8) * (t x + 1)))
                (fun (e : tag x = false) =>
                  have h := Classical.choose_spec (CarriesAt.release lc) ⟨x, e⟩ env r;
                  Eq.mpr
                    (id
                      (congrFun'
                        (congrFun'
                          (congrArg
                            (Fits env
                              (splitRoot 0 (fun (x : Bool) => Prog.pass)
                                (splitRoot 0 (fun (i : Bool) => bif i then right else left) Prog.pass)))
                            (congrFun' (congrArg (pile 0) (congrFun' (congrArg Tree.fork (congrArg Tree.atom e)) (u x))) r))
                          (pile 0 (v x) r))
                        ((Classical.choose (CarriesAt.release lc) + Classical.choose (CarriesAt.release rc) + 8) * (t x + 1))))
                    (Fits.mono (fits_pair (fits_bit h))
                      (Eq.mpr
                        (id
                          (congrArg
                            (fun (_a : ℕ) =>
                              Classical.choose (CarriesAt.release lc) *
                                      ((fun (x : { x : X // tag x = false }) => t ↑x) ⟨x, e⟩ + 1) +
                                    4 +
                                  4 ≤
                                _a)
                            (Nat.add_mul (Classical.choose (CarriesAt.release lc) + Classical.choose (CarriesAt.release rc)) 8
                              (t x + 1))))
                        (Eq.mpr
                          (id
                            (congrArg
                              (fun (_a : ℕ) =>
                                Classical.choose (CarriesAt.release lc) *
                                        ((fun (x : { x : X // tag x = false }) => t ↑x) ⟨x, e⟩ + 1) +
                                      4 +
                                    4 ≤
                                  _a + 8 * (t x + 1))
                              (Nat.add_mul (Classical.choose (CarriesAt.release lc)) (Classical.choose (CarriesAt.release rc))
                                (t x + 1))))
                          (id
                            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose (CarriesAt.release lc) * (t x + 1) + 4 + 4 ≤ Classical.choose (CarriesAt.release lc) * (t x + 1) + Classical.choose (CarriesAt.release rc) * (t x + 1) + 8 * (t x + 1))))))))
                (Eq.symm h) (Eq.refl (tag x)))
            (fun (h : tag x = true) =>
              Eq.ndrec (motive := fun (x_1 : Bool) =>
                tag x = x_1 →
                  Fits env
                    (splitRoot 0 (fun (x : Bool) => Prog.pass)
                      (splitRoot 0 (fun (i : Bool) => bif i then right else left) Prog.pass))
                    (pile 0 ((fun (x : X) => (Tree.atom (tag x)).fork (u x)) x) r) (pile 0 (v x) r)
                    ((Classical.choose (CarriesAt.release lc) + Classical.choose (CarriesAt.release rc) + 8) * (t x + 1)))
                (fun (e : tag x = true) =>
                  have h := Classical.choose_spec (CarriesAt.release rc) ⟨x, e⟩ env r;
                  Eq.mpr
                    (id
                      (congrFun'
                        (congrFun'
                          (congrArg
                            (Fits env
                              (splitRoot 0 (fun (x : Bool) => Prog.pass)
                                (splitRoot 0 (fun (i : Bool) => bif i then right else left) Prog.pass)))
                            (congrFun' (congrArg (pile 0) (congrFun' (congrArg Tree.fork (congrArg Tree.atom e)) (u x))) r))
                          (pile 0 (v x) r))
                        ((Classical.choose (CarriesAt.release lc) + Classical.choose (CarriesAt.release rc) + 8) * (t x + 1))))
                    (Fits.mono (fits_pair (fits_bit h))
                      (Eq.mpr
                        (id
                          (congrArg
                            (fun (_a : ℕ) =>
                              Classical.choose (CarriesAt.release rc) *
                                      ((fun (x : { x : X // tag x = true }) => t ↑x) ⟨x, e⟩ + 1) +
                                    4 +
                                  4 ≤
                                _a)
                            (Nat.add_mul (Classical.choose (CarriesAt.release lc) + Classical.choose (CarriesAt.release rc)) 8
                              (t x + 1))))
                        (Eq.mpr
                          (id
                            (congrArg
                              (fun (_a : ℕ) =>
                                Classical.choose (CarriesAt.release rc) *
                                        ((fun (x : { x : X // tag x = true }) => t ↑x) ⟨x, e⟩ + 1) +
                                      4 +
                                    4 ≤
                                  _a + 8 * (t x + 1))
                              (Nat.add_mul (Classical.choose (CarriesAt.release lc)) (Classical.choose (CarriesAt.release rc))
                                (t x + 1))))
                          (id
                            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose (CarriesAt.release rc) * (t x + 1) + 4 + 4 ≤ Classical.choose (CarriesAt.release lc) * (t x + 1) + Classical.choose (CarriesAt.release rc) * (t x + 1) + 8 * (t x + 1))))))))
                (Eq.symm h) (Eq.refl (tag x)))
            (Eq.refl (tag x)))
  refine ⟨pos,⟨t,go,3,fun x => ?_⟩,vol⟩
  have h := Nat.ceil_lt_add_one (a := a x) (by linarith [pos x])
  change (⌈a x⌉₊ : ℝ)+1 ≤ 3*(a x)
  linarith [pos x]

/-- Choose the fixed decoder once. Only the two child commands depend on the
outer routing parameter. -/
theorem namedBranch {X : Type} {r : Regime X} {n w : X → ℕ} {u v : X → Tree}
    (tag : X → Bool) (prep : Rip r n w u (together (send ∘ tag) u)) :
    ∃ pre : Cmd, ∀ (rate : X → ℝ) (left right : Cmd),
      BreezeAt left (rate ∘ Subtype.val) (r.pull Subtype.val) (n ∘ Subtype.val) (w ∘ Subtype.val)
        (u ∘ Subtype.val) (v ∘ Subtype.val) (X := {x // tag x = false}) →
      BreezeAt right (rate ∘ Subtype.val) (r.pull Subtype.val) (n ∘ Subtype.val) (w ∘ Subtype.val)
        (u ∘ Subtype.val) (v ∘ Subtype.val) (X := {x // tag x = true}) →
      BreezeAt (branchCmd pre left right) rate r n w u v := by
  obtain ⟨pre,hpre⟩ := BreezeAt.launch (f:=fun _ => (1:ℝ)) prep (fun _ => le_rfl)
  refine ⟨pre,?_⟩
  intro rate left right hl hr
  have pos (x : X) : 1 ≤ rate x := by
    cases h : tag x
    · exact hl.1 ⟨x,h⟩
    · exact hr.1 ⟨x,h⟩
  obtain ⟨_,a,head⟩ := hpre.raise pos
  obtain ⟨_,b,l⟩ := hl
  obtain ⟨_,d,h⟩ := hr
  let D := a+b+d
  let budget := runrate rate r n w D
  have head' : CarriesAt pre budget u (together (send ∘ tag) u) :=
    head.larger (fun i => rate_higher i (pos i) (by dsimp [D]; omega))
  have l' : CarriesAt left (budget ∘ Subtype.val) _ _ (X:={x // tag x = false}) :=
    l.larger (fun i => rate_higher (r:=r) (n:=n) (l:=w) i.val (pos _) (by dsimp [D]; omega))
  have h' : CarriesAt right (budget ∘ Subtype.val) _ _ (X:={x // tag x = true}) :=
    h.larger (fun i => rate_higher (r:=r) (n:=n) (l:=w) i.val (pos _) (by dsimp [D]; omega))
  exact ⟨pos,D,head'.next (decodeAt tag budget u v head'.budget head'.forget.out left right l' h')⟩

end Controlled.PositionProgram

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

noncomputable abbrev RowProgram (e : (x : X) → Pin (P x) → Equiv.Perm (Row (H x) (L x) (i x))) :=
  ∀ f : (x : X) → RotationAddress H L i P G S x → U x → Bead,
    let s := rotationLayout H L i P G S
    Program rect (extent H L i) r (fun x => (s x).count) l
      (together r.header (cloth s u f))
      (cloth s u fun x a => f x (replaceRow a ((e x a.1).symm (sourceRow a))))

variable (hp : Told r P) (hg : Told r G) (hs : Told r S)
variable (shape : r.Has (fun x => signs (H x) (L x) (i x))) (hc : r.Has (tally ∘ extent H L i))
variable (z : ∀ x, (u x).count ≤ l x)
variable (swap : RectangleProgram (r := r) (l := l) rect P G S u (extent H L i))

include swap in
theorem exchangeTemplate : RowProgram rect H L i P G S (r := r) (l := l) u
    (fun _ _ => Equiv.prodComm _ _) := by
  intro f
  let row := rotationLayout H L i P G S
  let raw x := stock 2 (P x) (G x) (S x) (extent H L i x)
  let v (x : X) : Adopt (row x) (raw x) :=
    let q := package (H x) (L x) (i x)
    (Adopt.same _).split (q.split ((Adopt.same _).split (q.split (Adopt.same _))))
  have w := swap (fun x a => f x ((v x).cast.symm a))
  have countEq (x : X) : (raw x).count = (row x).count := (v x).cost.symm
  have transfer (g : (x : X) → RotationAddress H L i P G S x → U x → Bead) :
      cloth raw u (fun x a => g x ((v x).cast.symm a)) = cloth row u g := by
    funext x
    unfold cloth stackRun
    rw [(v x).packet]
    apply congrArg (stripe _)
    funext a
    change strip (u x) (g x ((v x).cast.symm ((v x).cast a))) = _
    rw [Equiv.symm_apply_apply]
  have swapped (x : X) (a : _) : (v x).cast.symm (swapper _ _ _ a) =
      replaceRow ((v x).cast.symm a) (sourceRow ((v x).cast.symm a)).swap := rfl
  change Program _ _ _ (fun x => (raw x).count) _
    (together _ (cloth raw u (fun x a => f x ((v x).cast.symm a))))
    (cloth raw u (fun x a => f x ((v x).cast.symm (swapper _ _ _ a)))) at w
  simp only [countEq, swapped] at w
  rw [transfer f, transfer (fun x a => f x (replaceRow a (sourceRow a).swap))] at w
  exact w

include z in
theorem composeTemplate (st : Station r (rotationLayout H L i P G S))
    {a b : (x : X) → Pin (P x) → Equiv.Perm (Row (H x) (L x) (i x))}
    (ha : RowProgram rect H L i P G S (r := r) (l := l) u a)
    (hb : RowProgram rect H L i P G S (r := r) (l := l) u b) :
    RowProgram rect H L i P G S (r := r) (l := l) u (fun x p => (a x p).trans (b x p)) := by
  intro f
  exact (ha f).pipe (hb (fun x v => f x (replaceRow v ((a x v.1).symm (sourceRow v)))))
    st.1 (cloth_size _ _ st f z)

variable (ctrl : (x : X) → Pin (P x) → Queue (H x) (L x) (i x))
variable (ready : Strip.Trace r (fun x => layout (P x)) fun x a => send (badge (ctrl x a)))

include hp hg hs shape hc swap ready z in
theorem walkTemplate (t : Turn) (ht : t.shift = 1 ∨ t.shift = -1) :
    RowProgram rect H L i P G S (r := r) (l := l) u (fun x p => rowWalk (ctrl x p) t) := by
  have last : RowProgram rect H L i P G S (r := r) (l := l) u (fun x p => lastTurn (ctrl x p) t) :=
    fun f => Program.fixed (lastTurnStage H L i shape hc t ht P G S 0 u hg hs le_rfl z ctrl ready f)
  let exchange := exchangeTemplate rect H L i P G S u swap
  let st := rotationStation H L i hc P G S hp hg hs
  cases e : t.wing with
  | true =>
    have eq (x p) : rowWalk (ctrl x p) t = lastTurn (ctrl x p) t := by
      ext yz : 1
      change (Packed.walk t (ctrl x p,yz)).2 = _
      rw [Packed.walk,e,ite_eq_left rfl]
      rfl
    simp_rw [eq]
    exact last
  | false =>
    have eq (x p) : rowWalk (ctrl x p) t =
        ((Equiv.prodComm _ _).trans (lastTurn (ctrl x p) t)).trans (Equiv.prodComm _ _) := by
      ext yz : 1
      change (Packed.walk t (ctrl x p,yz)).2 = _
      rw [Packed.walk,e,ite_eq_right (by decide)]
      rfl
    simp_rw [eq]
    exact composeTemplate rect H L i P G S u z st (composeTemplate rect H L i P G S u z st exchange last) exchange

include hp hg hs shape hc swap ready z in
theorem cruiseTemplate :
    RowProgram rect H L i P G S (r := r) (l := l) u (fun x p => rowCruise (ctrl x p) Packed.order) := by
  have st := rotationStation H L i hc P G S hp hg hs
  suffices bound : ∀ o : List Turn, (∀ t ∈ o, t ∈ Packed.order) →
      RowProgram rect H L i P G S (r := r) (l := l) u (fun x p => rowCruise (ctrl x p) o) from
    bound _ fun _ => id
  intro o
  induction o with
  | nil =>
    intro _ f
    exact Program.ofRip (Drive.self st.1 (cloth_size _ _ st f z))
  | cons t ts ih =>
    intro allowed
    have et := allowed t List.mem_cons_self
    have ht : t.shift = 1 ∨ t.shift = -1 := by
      simp only [Packed.order, List.mem_cons, List.not_mem_nil, or_false] at et
      rcases et with h|h|h|h|h|h|h|h <;> subst t <;> decide
    simp_rw [rowCruise_cons]
    exact composeTemplate rect H L i P G S u z st
      (walkTemplate rect H L i P G S u hp hg hs shape hc z swap ctrl ready t ht)
      (ih fun t ha => allowed t (List.mem_cons_of_mem _ ha))

include hp hg hs shape hc swap ready z in
theorem rowIdealTemplate (sparse : ∀ x, (3*extent H L i x+1)*(32*i x) ≤ 2^width (H x) (L x)) :
    RowProgram rect H L i P G S (r := r) (l := l) u (fun x p => rowIdeal (ctrl x p)) := by
  have st := rotationStation H L i hc P G S hp hg hs
  have cruise := cruiseTemplate rect H L i P G S u hp hg hs shape hc z swap ctrl ready
  have repair : RowProgram rect H L i P G S (r := r) (l := l) u (fun x p => rowRepair (ctrl x p)) :=
    fun f => Program.fixed (rowRepairStage H L i P G S 0 u ctrl hc shape sparse hg.station hs.station ready z le_rfl f)
  simpa only [rowRepaired] using composeTemplate rect H L i P G S u z st cruise repair

include hp hg hs shape hc z swap in
/-- All Boolean control masks share the same fixed setup and finite sequence
of rectangle calls for the chosen runtime family, including the repair pass. -/
theorem maskedXorTemplate (b : (x : X) → Pin (P x) → Fin (i x) → Bool)
    (sparse : ∀ x, (3*extent H L i x+1)*(32*i x) ≤ 2^width (H x) (L x))
    (controls : Strip.Trace r (fun x => layout (P x)) fun x a => send (List.ofFn (b x a)))
    (f : (x : X) → RotationAddress H L i P G S x → U x → Bead) :
    let s := rotationLayout H L i P G S
    Program rect (extent H L i) r (fun x => (s x).count) l
      (together r.header (cloth s u f)) (cloth s u fun x a =>
        f x (a.1,maskTarget (b x a.1) a.2.1,a.2.2)) := by
  have run := rowIdealTemplate rect H L i P G S u hp hg hs shape hc z swap
    (fun x p => controlMask (H x) (L x) (b x p)) (controlMaskTrace H L i shape b controls) sparse f
  simpa only [rowIdeal_controlMask_symm,replaceRow,sourceRow] using run

end
end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveFlat
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named masked-XOR programs on flat binary stripes -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.Effective

open IntegerMultiplication Code Strip Strip.Dims Loom Adic Packed

noncomputable section

/-- The priced masked XOR on a pair of physical binary blocks. -/
theorem maskedBlockTemplate {X : Type} {r : Regime X} {l : X → ℕ} (rect : Cmd → ℝ → Prop) (H i : X → ℕ)
    (P G S : X → Tape) {U : X → Type} (u : (x : X) → Series (U x))
    (b : (x : X) → Pin (P x) → Fin (i x) → Bool)
    (hc : r.Has (tally ∘ extent H (fun _ => 0) i))
    (shape : r.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3 * cap (i x) (H x) 0 + 1) * (32 * i x) ≤ 2 ^ width (H x) 0)
    (hp : Told r P) (hg : Told r G) (hs : Told r S)
    (sw : RectangleProgram (r := r) (l := l) rect P G S u (extent H (fun _ => 0) i))
    (ready : Strip.Trace r (fun x => layout (P x)) (fun x a => send (List.ofFn (b x a))))
    (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → SpanKey (P x) (G x) (S x) (Block 2 (cap (i x) (H x) 0)) → U x → Bead) :
    let n := extent H (fun _ => 0) i
    let s := fun x => stock 2 (P x) (G x) (S x) (n x)
    Program rect n r (fun x => (s x).count) l
      (together r.header (cloth s u f)) (cloth s u fun x a =>
        f x (a.1, maskBlock (b x a.1) a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2)) := by
  let n := extent H (fun _ => 0) i
  let raw := fun x => stock 2 (P x) (G x) (S x) (n x)
  let rows := rotationLayout H (fun _ => 0) i P G S
  let block (x : X) := package (H x) 0 (i x)
  let v (x : X) : Adopt (rows x) (raw x) := (Adopt.same _).split <|
    (block x).split ((Adopt.same _).split ((block x).split (Adopt.same _)))
  have transfer (g : (x : X) → SpanKey (P x) (G x) (S x) (Block 2 (n x)) → U x → Bead) :
      cloth raw u g = cloth rows u (fun x a => g x ((v x).cast a)) := by
    funext x
    exact (v x).packet _
  have w := maskedXorTemplate rect H (fun _ => 0) i P G S u hp hg hs shape hc z sw b sparse ready
    (fun x a => f x ((v x).cast a))
  have hb (x : X) (a : RotationAddress H (fun _ => 0) i P G S x) :
      maskBlock (b x a.1) ((block x).cast a.2.1) =
        (block x).cast (maskTarget (b x a.1) a.2.1) := by simp [maskBlock, block]
  change Program rect _ r (fun x => (raw x).count) l (together _ (cloth raw u f))
    (cloth raw u fun x a => f x (a.1, maskBlock (b x a.1) a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2))
  rw [← funext (fun x => (v x).cost), transfer f, transfer]
  convert w using 1
  all_goals try with_reducible_and_instances rfl
  apply congrArg (cloth rows u)
  funext x a
  change f x (a.1, maskBlock (b x a.1) ((block x).cast a.2.1), a.2.2.1,
    (block x).cast a.2.2.2.1, a.2.2.2.2) = _
  rw [hb x a]
  rfl


/-- One fixed program template for a flat-address mask pass, with an arbitrary named rectangle. -/
theorem flatControlledTemplate {X : Type} {r : Regime X} {l : X → ℕ} (rect : Cmd → ℝ → Prop) (H i p g s : X → ℕ)
    {U : X → Type} (u : (x : X) → Series (U x))
    (b : (x : X) → Block 2 (p x) → Fin (i x) → Bool)
    (hc : r.Has (tally ∘ extent H (fun _ => 0) i))
    (shape : r.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3 * cap (i x) (H x) 0 + 1) * (32 * i x) ≤ 2 ^ width (H x) 0)
    (hp : r.Has (tally ∘ p)) (hg : r.Has (tally ∘ g)) (hs : r.Has (tally ∘ s))
    (sw : RectangleProgram (r := r) (l := l) rect (fun x => field 2 (p x)) (fun x => field 2 (g x))
      (fun x => field 2 (s x)) u (extent H (fun _ => 0) i))
    (ctrl : Strip.Trace r (fun x => line 2 (p x)) (fun x a => send (List.ofFn (b x a))))
    (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → Block 2 (p x + cap (i x) (H x) 0 + g x + cap (i x) (H x) 0 + s x) → U x → Bead) :
    let n := extent H (fun _ => 0) i
    let flat x := line 2 (p x + n x + g x + n x + s x)
    Program rect n r (fun x => (flat x).count) l
      (together r.header (cloth flat u f))
      (cloth flat u fun x a => f x (flatMask (p x) (g x) (s x) (b x) a)) := by
  let n := extent H (fun _ => 0) i
  let P x := field 2 (p x)
  let G x := field 2 (g x)
  let S x := field 2 (s x)
  let raw x := stock 2 (P x) (G x) (S x) (n x)
  let flat x := line 2 (p x + n x + g x + n x + s x)
  let view x := flatSpan (p x) (n x) (g x) (s x)
  have w := maskedBlockTemplate rect H i P G S u b hc shape sparse
    (Told.carrier (q := 2) (by decide) p hp) (Told.carrier (q := 2) (by decide) g hg)
    (Told.carrier (q := 2) (by decide) s hs) sw ctrl z
    (fun x a => f x ((view x).cast a))
  have transfer (k : (x : X) → Block 2 (p x + n x + g x + n x + s x) → U x → Bead) :
      cloth flat u k = cloth raw u (fun x a => k x ((view x).cast a)) := by
    funext x
    exact (view x).packet _
  dsimp only
  change Program rect _ r (fun x => (flat x).count) l (together r.header (cloth flat u f))
    (cloth flat u fun x a => f x (flatMask (p x) (g x) (s x) (b x) a))
  rw [← funext (fun x => (view x).cost), transfer f, transfer]
  convert w using 1
  all_goals try with_reducible_and_instances rfl
  apply congrArg (cloth raw u)
  funext x a
  unfold flatMask
  change f x ((view x).cast (((view x).cast.symm ((view x).cast a)).1,
    maskBlock (b x (((view x).cast.symm ((view x).cast a)).1)) (((view x).cast.symm ((view x).cast a)).2.1),
    ((view x).cast.symm ((view x).cast a)).2.2)) = _
  rw [Equiv.symm_apply_apply]

end
end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveRectPrep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

namespace Controlled.Effective

open IntegerMultiplication Code Strip Strip.Dims Loom Adic NamedPacked InterchangeROMBinary KernelEffectiveFamily

theorem prepareRect {X : Type} {r : Regime X} (P G B : X → Tape) (n : X → ℕ)
    (hn : r.Has (tally ∘ n)) (hp : Told r P) (hg : Told r G) (hb : Told r B) :
    ∃ pre : Cmd, ∀ (l : X → ℕ) {T : X → Type} (u : (x : X) → Series (T x)), (∀ x, (u x).count ≤ l x) →
      ∀ (v : (x : X) → SpanKey (P x) (G x) (B x) (Block 2 (n x)) → T x → Bead)
        (ρ : ℝ), 0 ≤ ρ →
      let s x := stock 2 (P x) (G x) (B x) (n x)
      BreezeAt pre (Spindle.modes n (τ := ρ)) r (fun x => (s x).count) l
        (together r.header (cloth s u v))
        (together (fun x => header (n x) (P x) (G x) (B x)) (cloth s u v)) := by
  let hdr x := header (n x) (P x) (G x) (B x)
  have ready : r.Small hdr := hn.pair (hp.shape.pair (hg.shape.pair hb.shape))
  have rsmall : Rip r (fun _ => 1) (fun _ => 0) r.header hdr := Rip.header (fun _ => le_rfl) ready
  obtain ⟨d,work⟩ := rsmall
  obtain ⟨prep,raw⟩ := CarriesAt.exists_of_carries work
  refine ⟨leftCmd prep,fun l T u len v ρ hρ => ?_⟩
  let s x := stock 2 (P x) (G x) (B x) (n x)
  let N x := (s x).count
  have one := terminal (p := 2) (by decide) n hn
  have st : Station r s := hp.station.product (one.product (hg.station.product (one.product hb.station)))
  have pos := Spindle.belly n hρ
  apply BreezeAt.left (h := cloth s u v) _ (cloth_size s u st v len)
  refine ⟨pos,d,raw.larger fun x => ?_⟩
  have size : mass r (fun _ => 1) (fun _ => 0) d x ≤ mass r N l d x := by
    have Npos : (1:ℝ) ≤ N x := by exact_mod_cast st.1 x
    have hs : (0:ℝ) ≤ (r.scale x+1:ℝ)^d := by positivity
    simp only [mass,Nat.cast_one,Nat.cast_zero,zero_add,one_mul]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg (l x))).trans
      (le_mul_of_one_le_left (by positivity) Npos)
  exact size.trans (le_mul_of_one_le_right (by unfold mass; positivity) (pos x))

end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveRectRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2000000

/-! # Time and packed mass of the physical binary rectangle -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication Code Strip Strip.Dims Loom Adic NamedPacked InterchangeROMBinary

/-- The canonical-header rectangle meets the packed stripe rate with the
very same tape program and arbitrary fixed-width bead payloads. -/
theorem native_beads {X : Type} {r : Regime X} {c : Cmd} {ρ : ℝ} {D : ℕ}
    (phys : RectPhysical c ρ D) (hρ : 0 ≤ ρ)
    (P G B : X → Tape) (n : X → ℕ)
    (hn : r.Has (tally ∘ n)) (hp : Told r P) (hg : Told r G) (hb : Told r B)
    (guard : ∀ x d, d ∈ P x ++ G x ++ B x → d ≤ Net.Shuttle.base)
    (l : X → ℕ) {T : X → Type} (u : (x : X) → Series (T x)) (len : ∀ x, (u x).count ≤ l x)
    (v : (x : X) → SpanKey (P x) (G x) (B x) (Block 2 (n x)) → T x → Bead) :
    let s x := stock 2 (P x) (G x) (B x) (n x)
    BreezeAt c (Spindle.modes n (τ := ρ)) r (fun x => (s x).count) l
      (together (fun x => header (n x) (P x) (G x) (B x)) (cloth s u v))
      (cloth s u fun x a => v x (swapper _ _ _ a)) := by
  let hdr x := header (n x) (P x) (G x) (B x)
  let s x := stock 2 (P x) (G x) (B x) (n x)
  let N x := (s x).count
  have headReady : r.Small hdr := hn.pair (hp.shape.pair (hg.shape.pair hb.shape))
  have one := terminal (p := 2) (by decide) n hn
  have st : Station r s := hp.station.product (one.product (hg.station.product (one.product hb.station)))
  have prep : Rip r N l (together r.header (cloth s u v)) (together hdr (cloth s u v)) :=
    (Rip.header st.1 headReady).left (cloth_size s u st v len)
  have solid (x : X) (d : ℕ) (hd : d ∈ P x ++ G x ++ B x) : 2 ≤ d ∧ d ≤ Net.Shuttle.base := by
    refine ⟨?_,guard x d hd⟩
    simp only [List.mem_append] at hd
    rcases hd with (h|h)|h
    · exact hp.solid x d h
    · exact hg.solid x d h
    · exact hb.solid x d h
  have executes := namedTime (phys.beads n P G B solid u v)
  obtain ⟨d,C,cb⟩ := charge_bound (N := N) headReady len D
  obtain ⟨b,start⟩ := prep
  let E := max d b
  let f := Spindle.modes n (τ := ρ)
  have pos := Spindle.belly n hρ
  have leM (x : X) : mass r N l b x ≤ runrate f r N l E x :=
    (mass_le (r := r) (n := N) (l := l) (le_max_right d b) x).trans
      (le_mul_of_one_le_right (by unfold mass; positivity) (pos x))
  have room := (start.larger leM).out
  refine ⟨pos,E,⟨(fun x => (unit_mass st.1 b x).trans (leM x)),⟨_,executes,C+2,?_⟩,room⟩⟩
  intro x
  let M := charge (N x) (u x).count (hdr x).count D
  let p := f x
  have pe : 0 ≤ p := (by linarith [pos x] : (0:ℝ) ≤ f x)
  have step : (M:ℝ) * p ≤ C * runrate f r N l E x := by
    change (M:ℝ) * p ≤ C * (mass r N l E x * p)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((cb x).trans (mul_le_mul_of_nonneg_left
      (mass_le (le_max_left d b) x) (Nat.cast_nonneg _))) pe
  have ce := Nat.ceil_lt_add_one (show 0 ≤ (M:ℝ)*p from mul_nonneg (Nat.cast_nonneg _) pe)
  have unit := (unit_mass st.1 b x).trans (leM x)
  change (⌈(M:ℝ)*p⌉₊:ℝ)+1 ≤ ((C+2:ℕ):ℝ) * runrate f r N l E x
  push_cast
  linarith

end Controlled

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

/-- The chosen prelude_ is independent of the rate, the selected native
command and all physical records. -/
theorem rectEmitter {X : Type} {r : Regime X} (P G B : X → Tape) (n : X → ℕ)
    (hn : r.Has (tally ∘ n)) (hp : Told r P) (hg : Told r G) (hb : Told r B)
    (guard : ∀ x j, j ∈ P x ++ G x ++ B x → j ≤ Net.Shuttle.base) :
    ∃ pre : Cmd, ∀ (ρ : ℝ) (c : Cmd) (D : ℕ), 0 ≤ ρ → RectPhysical c ρ D →
      BeadSwap r P G B n (pre.join c) ρ := by
  obtain ⟨pre,prep⟩ := prepareRect P G B n hn hp hg hb
  exact ⟨pre,fun ρ c D pos rect l _ u len v =>
    (prep l u len v ρ pos).next (native_beads rect pos P G B n hn hp hg hb guard l u len v)⟩

end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveRectangle
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- Convert an arbitrary represented P/G/B description to the rectangle's
canonical header. This preprocessor is chosen before the child file and its
exponent. The same template runs every record stream indexed by `X`. -/
theorem rectangleProgram {X : Type} {r : Regime X} (P G B : X → Tape) (n : X → ℕ)
    (hn : r.Has (tally ∘ n)) (hp : Told r P) (hg : Told r G) (hb : Told r B)
    (guard : ∀ x d, d ∈ P x ++ G x ++ B x → d ≤ Net.Shuttle.base)
    (l : X → ℕ) {T : X → Type} (u : (x : X) → Series (T x)) (len : ∀ x, (u x).count ≤ l x)
    (v : (x : X) → SpanKey (P x) (G x) (B x) (Block 2 (n x)) → T x → Bead) :
    let s x := stock 2 (P x) (G x) (B x) (n x)
    Program rectContract n r (fun x => (s x).count) l
      (together r.header (cloth s u v)) (cloth s u fun x a => v x (swapper _ _ _ a)) := by
  obtain ⟨pre,go⟩ := rectEmitter P G B n hn hp hg hb guard
  refine ⟨.next (.fixed pre) .rectangle,fun c ρ hρ ⟨D,run⟩ => ?_⟩
  exact go ρ c D hρ run l u len v

end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveSelection
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named sources for masked XOR with the canonical rectangle interface -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.Effective

open IntegerMultiplication Code Strip Strip.Dims Loom Adic Packed
noncomputable section

/-- Substitute a rectangular binary program into the prepared masked XOR. -/
theorem flatTemplate {X : Type} {r : Regime X} {l : X → ℕ} (H i p g s : X → ℕ)
    {U : X → Type} (u : (x : X) → Series (U x))
    (b : (x : X) → Block 2 (p x) → Fin (i x) → Bool)
    (hc : r.Has (tally ∘ extent H (fun _ => 0) i))
    (shape : r.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3 * cap (i x) (H x) 0 + 1) * (32 * i x) ≤ 2 ^ width (H x) 0)
    (hp : r.Has (tally ∘ p)) (hg : r.Has (tally ∘ g)) (hs : r.Has (tally ∘ s))
    (ctrl : Strip.Trace r (fun x => line 2 (p x)) (fun x a => send (List.ofFn (b x a))))
    (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → Block 2 (p x + cap (i x) (H x) 0 + g x + cap (i x) (H x) 0 + s x) → U x → Bead) :
    let n := extent H (fun _ => 0) i
    let flat x := line 2 (p x + n x + g x + n x + s x)
    Program rectContract n r (fun x => (flat x).count) l
      (together r.header (cloth flat u f))
      (cloth flat u fun x a => f x (flatMask (p x) (g x) (s x) (b x) a)) := by
  let P x := field 2 (p x)
  let G x := field 2 (g x)
  let S x := field 2 (s x)
  have guard (x : X) (j : ℕ) (e : j ∈ P x ++ G x ++ S x) : j ≤ Net.Shuttle.base := by
    simp only [List.mem_append] at e
    rcases e with (a|a)|a
    all_goals exact ((ivory (p := 2) (by decide) j a).2).trans Net.Shuttle.base_large.le
  exact flatControlledTemplate rectContract H i p g s u b hc shape sparse hp hg hs
    (rectangleProgram P G S _ hc (Told.carrier (q := 2) (by decide) p hp)
      (Told.carrier (q := 2) (by decide) g hg) (Told.carrier (q := 2) (by decide) s hs)
      guard l u z) ctrl z f

/-- The selector directory is read from the runtime header for every physical input. -/
theorem flatSelectedTemplate {X : Type} {r : Regime X} {l : X → ℕ} (H i p g s : X → ℕ)
    {U : X → Type} (u : (x : X) → Series (U x))
    (src : (x : X) → Fin (i x) → Option (Fin (p x)))
    (hc : r.Has (tally ∘ extent H (fun _ => 0) i))
    (shape : r.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3 * cap (i x) (H x) 0 + 1) * (32 * i x) ≤ 2 ^ width (H x) 0)
    (hp : r.Has (tally ∘ p)) (hg : r.Has (tally ∘ g)) (hs : r.Has (tally ∘ s))
    (indices : r.Has fun x => List.ofFn fun j => tally (((src x j).map Fin.val).getD (p x)))
    (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → Block 2 (p x + cap (i x) (H x) 0 + g x + cap (i x) (H x) 0 + s x) → U x → Bead) :
    let n := extent H (fun _ => 0) i
    let flat x := line 2 (p x + n x + g x + n x + s x)
    let b x (a : Block 2 (p x)) j := ((src x j).map (prefixBit a)).getD false
    Program rectContract n r (fun x => (flat x).count) l
      (together r.header (cloth flat u f))
      (cloth flat u fun x a => f x (flatMask (p x) (g x) (s x) (b x) a)) := by
  let b x (a : Block 2 (p x)) j := ((src x j).map (prefixBit a)).getD false
  have bits : Strip.Trace r (fun x => line 2 (p x)) (fun _ a => send (List.ofFn (prefixBit a))) := by
    simp only [prefixBit_list]
    exact Curtain.aims (fun _ a => least a) (Curtain.issues p hp)
      _ (Easy.finite title).mapping.poly
  have ctrl : Strip.Trace r (fun x => line 2 (p x)) (fun x a => send (List.ofFn (b x a))) := by
    have F := selectedTrace _ _ bits indices
    simpa only [selectBits_ofFn, b] using F
  exact flatTemplate H i p g s u b hc shape sparse hp hg hs ctrl z f

end
end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveCross
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The occupied residue of a cross-chunk XOR as a command template -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.Effective

open IntegerMultiplication Code Adic Strip Strip.Dims Loom Packed Staff
noncomputable section

/-- Charge a full-word P192 pass using the widths, residual shift, and original
(unshifted) finite-source table from the header. -/
theorem trimmedSelectedTemplate {X : Type} {R : Regime X} {l : X → ℕ} (H i p N g s r : X → ℕ)
    {U : X → Type} (u : (x : X) → Series (U x))
    (src : (x : X) → Fin (i x) → Option (Fin (p x)))
    (fit : ∀ x, r x + cap (i x) (H x) 0 ≤ N x)
    (hc : R.Has (tally ∘ extent H (fun _ => 0) i))
    (shape : R.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3 * cap (i x) (H x) 0 + 1) * (32 * i x) ≤ 2 ^ width (H x) 0)
    (hp : R.Has (tally ∘ p)) (hN : R.Has (tally ∘ N)) (hg : R.Has (tally ∘ g))
    (hs : R.Has (tally ∘ s)) (hr : R.Has (tally ∘ r))
    (indices : R.Has fun x => List.ofFn fun j => tally (((src x j).map Fin.val).getD (p x)))
    (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → Block 2 (p x + N x + g x + N x + s x) → U x → Bead) :
    let flat x := line 2 (p x + N x + g x + N x + s x)
    Program rectContract (extent H (fun _ => 0) i) R (fun x => (flat x).count) l
      (together R.header (cloth flat u f))
      (cloth flat u fun x a => f x (trimmedMask (p x) (N x) (g x) (s x) (r x) (fit x) (src x) a)) := by
  let h := extent H (fun _ => 0) i
  let top x := trimTop (N x) (r x) (h x)
  let P x := p x+top x
  let G x := r x+g x+top x
  let S x := r x+s x
  let raw x := line 2 (P x+h x+G x+h x+S x)
  let full x := line 2 (p x+N x+g x+N x+s x)
  let c x := trimCast (p x) (N x) (g x) (s x) (r x) (h x) (fit x)
  have ht : R.Has (tally ∘ top) := ((show Realizes R N from hN).minused hr).minused hc
  have w := flatSelectedTemplate H i P G S u (fun x j => (src x j).map (trimPort (top x)))
    hc shape sparse ((show Realizes R p from hp).plus ht) (((show Realizes R r from hr).plus hg).plus ht)
    ((show Realizes R r from hr).plus hs)
    (shiftedSelectorHeader src ht indices) z (fun x a => f x ((c x).cast a))
  have transfer (v : (x : X) → Block 2 (p x+N x+g x+N x+s x) → U x → Bead) :
      cloth full u v = cloth raw u (fun x a => v x ((c x).cast a)) := by
    funext x
    exact (c x).packet _
  change Program rectContract _ R (fun x => (full x).count) l (together R.header (cloth full u f))
    (cloth full u fun x a => f x (trimmedMask (p x) (N x) (g x) (s x) (r x) (fit x) (src x) a))
  rw [← funext (fun x => (c x).cost), transfer f, transfer]
  convert w using 1
  all_goals try with_reducible_and_instances rfl
  apply congrArg (cloth raw u)
  funext x a
  change f x ((c x).cast (flatMask (P x) (G x) (S x) (trimSource (top x) (src x))
    ((c x).cast.symm ((c x).cast a)))) = _
  rw [Equiv.symm_apply_apply]
  simp only [Option.map_map, Function.comp_def]
  rfl

/-- All dimensions and selector indices for an occupied pass are manufactured from
the three rulers and the table of the original position gate. -/
theorem crossFitTemplate {X : Type} {R : Regime X} {l : X → ℕ}
    (N G r : X → ℕ) (read : (x : X) → Fin (N x) → Option (Fin (N x)))
    (hg : ∀ x, 0 < G x) (fit : ∀ x, r x+G x ≤ N x)
    (hn : Realizes R N) (hG : Realizes R G) (hr : Realizes R r)
    (tab : R.Has fun x => List.ofFn fun j => tally (((read x j).map Fin.val).getD (N x)))
    (sparse : ∀ x, (3 * crossExtent (N x) (G x) (r x) + 1) * (32 * slots (N x) (G x) (r x)) ≤
        2 ^ width (G x-1) 0)
    {U : X → Type} (u : (x : X) → Series (U x)) (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → Block 2 (crossWidth (N x)) → U x → Bead) :
    let flat x := line 2 (crossWidth (N x))
    Program rectContract (fun x => crossExtent (N x) (G x) (r x))
      R (fun x => (flat x).count) l (together R.header (cloth flat u f))
      (cloth flat u fun x a => f x (crossResidueMask (r := r x) (hg x) (read x) a)) := by
  let H := fun x => G x-1
  let i := fun x => slots (N x) (G x) (r x)
  have hh : Realizes R H := hG.minused (Realizes.fix 1)
  have si : Realizes R i := ((hn.minused hr).dividing hG).minused (Realizes.fix 1)
  have c : Realizes R (extent H (fun _ => 0) i) :=
    (si.plus (Realizes.fix 1)).times ((hh.plus (Realizes.fix 1)).plus (Realizes.fix 0))
  have sh : R.Has (fun x => signs (H x) 0 (i x)) :=
    Regime.Has.pair hh (Regime.Has.pair (Realizes.fix 0) si)
  have run := trimmedSelectedTemplate H i N N (fun _ => 0) (fun _ => 0) r u
    (fun x => crossRead (read x) (G x) (r x)) (fun x => crossFit (hg x) (fit x)) c sh sparse
    hn hn (Realizes.fix 0) (Realizes.fix 0) hr (crossReadHeader N G r read hg hn hG hr tab) z f
  simpa only [crossResidueMask,dite_eq_left (fit _),extent,crossExtent,H,i,crossWidth,Nat.add_zero] using run

end
end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledRowControls
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

theorem fixedPrefixTrace (A : X → ℕ) (hA : r.Has (tally ∘ A)) :
    Strip.Trace r (fun x => line 2 (A x)) (fixedMark A) := by
  change Strip.Trace r _ (fun _ a => send (List.ofFn (prefixBit a)))
  simp only [prefixBit_list]
  exact Curtain.aims (fun _ a => least a) (Curtain.issues A hA) _ (Easy.finite title).mapping.poly

/-- Row-local programs run on one shared header paired with the fixed address bits. -/
noncomputable def fixedRowRegime (r : Regime X) (A : X → ℕ) (hA : r.Has (tally ∘ A)) :
    Regime (Sigma (fun x => Block 2 (A x))) :=
  onboard r (fixedMark A) (fixedPrefixTrace A hA).meter

theorem fixedRowGlobal {T : Type} [Codec T] (A : X → ℕ) (hA : r.Has (tally ∘ A))
    {value : X → T} (h : r.Has value) : (fixedRowRegime r A hA).Has (value ∘ Sigma.fst) :=
  onboard_small (fixedMark A) (fixedPrefixTrace A hA).meter _ h

theorem fixedRowBits (A : X → ℕ) (hA : r.Has (tally ∘ A)) :
    (fixedRowRegime r A hA).Has (fun z => List.ofFn (prefixBit z.2)) :=
  onboard_hat (fixedMark A) (fixedPrefixTrace A hA).meter

/-- All local headers are constructed in physical row order from the global header. -/
theorem fixedHeaderTrace (A : X → ℕ) (hA : r.Has (tally ∘ A)) :
    Strip.Trace r (fun x => line 2 (A x)) (fun x a => (fixedRowRegime r A hA).header ⟨x,a⟩) :=
  (fixedPrefixTrace A hA).tune (Regime.self (r := fixedRowRegime r A hA))

/-- The header construction fits the global stream volume when each row has
room for the fixed polynomial in the shared regime scale. -/
theorem fixedHeaderCarries (A : X → ℕ) (hA : r.Has (tally ∘ A)) :
    ∃ d : ℕ, ∀ V : X → ℕ, (∀ x, 2^(A x) * (r.scale x + 1)^d ≤ V x) →
      Carries (fun x => (V x : ℝ)) r.header (stackRun (fun x => line 2 (A x))
        (fun x a => (fixedRowRegime r A hA).header ⟨x,a⟩)) := by
  obtain ⟨d,D⟩ := (fixedHeaderTrace A hA).offer
  refine ⟨d, fun V hV => D.larger fun x => ?_⟩
  simpa only [mass, lineSize, Nat.cast_zero, zero_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr (hV x)

theorem prefixRowJoin_span {A p n g s : ℕ} (hi : Block 2 A)
    (a : SpanKey (field 2 p) (field 2 g) (field 2 s) (Block 2 n)) :
    (prefixRowJoin A p n g s).cast (hi,(flatSpan p n g s).cast a) =
      (flatSpan (A+p) n g s).cast ((tile 2 A p).cast (hi,a.1), a.2) := by
  apply Adic.distinct
  change most ((castN 2 _ _ _).cast ((tile 2 _ _).cast (hi,(flatSpan p n g s).cast a))) = _
  rw [castN_most, tile_most, flatSpan_most, flatSpan_most]
  simp only [tile_most, List.append_assoc]

theorem flatMask_span {H i p g s : ℕ} (b : Block 2 p → Fin i → Bool)
    (a : SpanKey (field 2 p) (field 2 g) (field 2 s) (Block 2 (cap i H 0))) :
    flatMask p g s b ((flatSpan p (cap i H 0) g s).cast a) =
      (flatSpan p (cap i H 0) g s).cast (a.1,maskBlock (b a.1) a.2.1,a.2.2) := by
  simp only [flatMask, Equiv.symm_apply_apply]

/-- Rejoining the row after the masked XOR gives the original full-address XOR.
Its selectors can read any bits of the original prefix. -/
theorem prefixRowJoin_mask {H i A p g s : ℕ} (b : Block 2 (A+p) → Fin i → Bool)
    (hi : Block 2 A) (row : Block 2 (p+cap i H 0+g+cap i H 0+s)) :
    let join := prefixRowJoin A p (cap i H 0) g s
    join.cast (hi,flatMask p g s (fun lo => b ((tile 2 A p).cast (hi,lo))) row) =
      flatMask (A+p) g s b (join.cast (hi,row)) := by
  obtain ⟨a, rfl⟩ := (flatSpan p (cap i H 0) g s).cast.surjective row
  simp only [flatMask_span, prefixRowJoin_span]

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveHighRow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The named prepared switch mask below a fixed high prefix -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.Effective
open IntegerMultiplication Code Strip Strip.Dims Loom Adic Packed
noncomputable section

/-- Execute the entire header-supplied vector before rejoining the original high prefix. -/
theorem fixedHighMaskTemplate {X : Type} {r : Regime X} {l : X → ℕ}
    (A H i : X → ℕ) (hA : r.Has (tally ∘ A))
    {U : X → Type} (u : (x : X) → Series (U x))
    (ctrl : (x : X) → Block 2 (A x) → Fin (i x) → Bool)
    (hc : r.Has (tally ∘ extent H (fun _ => 0) i))
    (shape : r.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3*cap (i x) (H x) 0+1)*(32*i x) ≤ 2^width (H x) 0)
    (mask : (fixedRowRegime r A hA).Has fun w => List.ofFn (ctrl w.1 w.2))
    (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → Block 2 (A x + cap (i x) (H x) 0 + cap (i x) (H x) 0) → U x → Bead) :
    let h := extent H (fun _ => 0) i
    let n x := 0 + h x + 0 + h x + 0
    let K x := A x + h x + h x
    let join x := prefixRowJoin (A x) 0 (h x) 0 0
    let rr := fixedRowRegime r A hA
    let leaf (x : X) (a : Block 2 (K x)) := strip (u x) (f x a)
    let perm x := flatMask (H := H x) (A x) 0 0 (ctrl x)
    Program rectContract (h ∘ Sigma.fst) rr (fun w => (line 2 (n w.1)).count) (l ∘ Sigma.fst)
      (fun w => Tree.fork (rr.header w) (stripe (line 2 (n w.1)) fun b => leaf w.1 ((join w.1).cast (w.2,b))))
      (fun w => stripe (line 2 (n w.1)) fun b => leaf w.1 (perm w.1 ((join w.1).cast (w.2,b)))) := by
  let h := extent H (fun _ => 0) i
  let n x := 0 + h x + 0 + h x + 0
  let K x := A x + h x + h x
  let join x := prefixRowJoin (A x) 0 (h x) 0 0
  let rr := fixedRowRegime r A hA
  let W := Sigma (fun x => Block 2 (A x))
  let v (w : W) (lo : Block 2 (n w.1)) := (join w.1).cast (w.2,lo)
  have hzero : rr.Has (tally ∘ fun _ => 0) := Regime.fixed (tally 0)
  have trace := fixedPrefixTrace (r := rr) (fun _ => 0) hzero
  have ready : Strip.Trace rr (fun _ => line 2 0) (fun w _ => send (List.ofFn (ctrl w.1 w.2))) :=
    trace.tune (onboard_small _ trace.meter _ mask)
  have row := flatTemplate (r := rr) (l := l ∘ Sigma.fst) (H ∘ Sigma.fst) (i ∘ Sigma.fst)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => u w.1) (fun w _ => ctrl w.1 w.2)
    (fixedRowGlobal A hA hc) (fixedRowGlobal A hA shape) (fun w => sparse w.1)
    hzero hzero hzero ready (fun w => z w.1) (fun w b => f w.1 (v w b))
  have act (w : W) (b : Block 2 (n w.1)) :
      v w (flatMask 0 0 0 (fun _ => ctrl w.1 w.2) b) =
        flatMask (A w.1) 0 0 (ctrl w.1) (v w b) := by
    simpa only [v,join,h,extent,tileEmpty,Nat.add_zero] using prefixRowJoin_mask (A := A w.1) (p := 0)
      (g := 0) (s := 0) (H := H w.1) (ctrl w.1) w.2 b
  dsimp only
  convert row using 1 <;> first | (with_reducible_and_instances rfl) | (try rfl)
  funext w
  apply congrArg (stripe _)
  funext b
  exact congrArg (fun a => strip (u w.1) (f w.1 a)) (act w b).symm

end
end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeAddress
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tape execution of triangular address changes at arbitrary widths

The selected fields can have any common width (including a width supplied
by the parent call). The header supplies the three spectator shapes and
width, in P192's tree representation. P192's `Fleet` budget charges the
number of records times their width plus a polynomial in the header scale
per record. This term is retained for subsequent payload amortization.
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

noncomputable abbrev layoutRows (i : I) := arrays ord (line b (f i)) (P i) (G i) (B i)

end InterchangeAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeBatchFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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
  IntegerMultiplication.Adic IntegerMultiplication.Loom NearSquareRoot.InterchangeAddress

variable {I J : Type} {n b : ℕ} (ord : J ≃ Fin n) (P G B : I → Tape) (f : I → ℕ)

noncomputable abbrev rows (k : ℕ) := layoutRows (b := b) ord (front P k) G B f

noncomputable def view (k : ℕ) (i : I) : Adopt
    (BatchRows.layout (outer P) (tail (b:=b) ord G B f) k i) (rows (b:=b) ord P G B f k i) :=
  (prefixView (P i) k).split (Adopt.same _)

variable {r : Regime I} {l : I → ℕ} {input : I → Tree}

/-- Bank at the native geometry used by the stage. -/
noncomputable abbrev packet {W : ℕ} (v : Fin W → Value (J:=J) (b:=b) P G B f (BatchRows.groups b W)) :=
  fun i => stripe (Series.natural W) fun u => stripe (rows (b:=b) ord P G B f (BatchRows.groups b W) i)
    (v u i)

end BatchFrame

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionChunkSwap
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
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

noncomputable def tripleView (n : ℕ) : Adopt (ChunkSwap.triple n) (line 2 (crossWidth n)) :=
  ((Adopt.same _).split (prefixView (p:=n) (n:=n) rfl)).thenDo
    (prefixView (p:=n) (n:=n+n) (Nat.add_assoc ..).symm)

noncomputable def tripleFlat {n : ℕ} (q : Fin 3 × Fin 3) (a : Block 2 (crossWidth n)) :=
  (tripleView n).cast ((swapOf q).apply ((tripleView n).cast.symm a))

theorem tripleView_bits {n : ℕ} (a : Block 2 n × Block 2 n × Block 2 n) (c : Fin 3) (j : Fin n) :
    crossBits ((tripleView n).cast a) (c,j) = prefixBit (coord a c) j := by
  let b := (prefixView (p:=n) (n:=n) rfl).cast a.2
  let h : n+(n+n) = crossWidth n := (Nat.add_assoc ..).symm
  change prefixBit ((prefixView h).cast (a.1,b)) (crossPort n (c,j)) = _
  fin_cases c
  · convert highPrefixBit h a.1 b j using 2
    · apply Fin.ext
      simp [crossPort,two_mul]
    · rfl
  · have lo := lowPrefixBit h a.1 b (⟨n+j.val,by omega⟩ : Fin (n+n))
    have mid := highPrefixBit (p:=n) (n:=n) rfl a.2.1 a.2.2 j
    exact (show _ = _ from by convert lo using 2; apply Fin.ext; simp [crossPort]).trans mid
  · have lo := lowPrefixBit h a.1 b (⟨j.val,by omega⟩ : Fin (n+n))
    have last := lowPrefixBit (p:=n) (n:=n) rfl a.2.1 a.2.2 j
    exact (show _ = _ from by convert lo using 2; apply Fin.ext; simp [crossPort]).trans last

noncomputable def swapNative (k : ℕ) (q : Fin 3 × Fin 3) := underPrefix (chunkFactor k) (tripleFlat q)

theorem swapNative_bits (k : ℕ) (s d : Fin 3) (hd : s ≠ d) (a : Block 2 k) :
    prefixBit (swapNative k (s,d) a) = swapWord (s,d) (prefixBit a) := by
  obtain ⟨⟨hi,low⟩,rfl⟩ := (prefixView (chunkFactor k)).cast.surjective a
  obtain ⟨u,rfl⟩ := (tripleView (k/3)).cast.surjective low
  funext j
  obtain ⟨z,rfl⟩ := (threeChunksWithTail k).symm.surjective j
  cases z with
  | inl cj =>
    obtain ⟨c,j⟩ := cj
    simp only [swapNative,underPrefix_pair,bulkPrefixBit,tripleFlat,Equiv.symm_apply_apply,tripleView_bits,
      swapWord_bulk,coord_swap _ s d hd]
  | inr j => simp [swapNative,tailPrefixBit,swapWord_tail]

open IntegerMultiplication.Staff

end PositionProgram
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlatGate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

/-- Upper spectator, upper bit, intervening spectator, lower bit, lower spectator. -/
noncomputable def gateLayout (p g b : ℕ) :
    Adopt (ElementLayout (fun _ : Unit => 2^p) (fun _ => 2^g) (fun _ => 2^b) ())
      (line 2 (p+1+g+1+b)) :=
  let A := (binaryNatural p).split ((chip 2).split ((binaryNatural g).split
    ((chip 2).split (binaryNatural b))))
  A.thenDo (flatSpan p 1 g b)

noncomputable def flatGate (p g b : ℕ) (gate : Fin 2 × Fin 2 → Fin 2 × Fin 2)
    (y : Block 2 (p+1+g+1+b)) : Block 2 (p+1+g+1+b) :=
  let v := (gateLayout p g b).cast
  v (changeBits gate (v.symm y))

theorem flatGate_cast {p g b : ℕ} (gate : Fin 2 × Fin 2 → Fin 2 × Fin 2)
    (a : GateAddress p g b) :
    flatGate p g b gate ((gateLayout p g b).cast a) = (gateLayout p g b).cast (changeBits gate a) := by
  simp [flatGate]

theorem gateLayout_least {p g b : ℕ} (a : GateAddress p g b) :
    least ((gateLayout p g b).cast a) =
      least ((binaryNatural b).cast a.2.2.2.2) ++
        a.2.2.2.1 :: (least ((binaryNatural g).cast a.2.2.1) ++
          a.2.1 :: least ((binaryNatural p).cast a.1)) := by
  change least ((flatSpan p 1 g b).cast _) = _
  rw [flatSpan_least]
  change least ((binaryNatural b).cast a.2.2.2.2) ++ least ((chip 2).cast a.2.2.2.1) ++
    least ((binaryNatural g).cast a.2.2.1) ++ least ((chip 2).cast a.2.1) ++
    least ((binaryNatural p).cast a.1) = _
  simp [least,chip_word,List.append_assoc]

/-- At all little-endian addresses, including out-of-range lookups, the two bits
numbered `b` and `b+1+g` are the only positions modified. -/
theorem flatGate_slot {p g b : ℕ} (gate : Fin 2 × Fin 2 → Fin 2 × Fin 2)
    (y : Block 2 (p+1+g+1+b)) (j : ℕ) :
    let hi := ((least y)[b+1+g]?).getD 0
    let lo := ((least y)[b]?).getD 0
    (least (flatGate p g b gate y))[j]? =
      if j = b then some (gate (hi,lo)).2 else if j = b+1+g then some (gate (hi,lo)).1
      else (least y)[j]? := by
  obtain ⟨a,rfl⟩ := (gateLayout p g b).cast.surjective y
  rw [flatGate_cast]
  simp only [gateLayout_least]
  let low := least ((binaryNatural b).cast a.2.2.2.2)
  let mid := least ((binaryNatural g).cast a.2.2.1)
  let top := least ((binaryNatural p).cast a.1)
  have hlo : low.length=b := length' _
  have hmid : mid.length=g := length' _
  have keyl : (low ++ a.2.2.2.1 :: (mid ++ a.2.1 :: top))[b]? = some a.2.2.2.1 := by
    rw [List.getElem?_append_right (by omega),hlo,Nat.sub_self]; rfl
  have keyh : (low ++ a.2.2.2.1 :: (mid ++ a.2.1 :: top))[b+1+g]? = some a.2.1 := by
    rw [List.getElem?_append_right (by omega),hlo,show b+1+g-b=g+1 by omega,
      List.getElem?_cons_succ,List.getElem?_append_right (by omega),hmid,Nat.sub_self]
    rfl
  change (low ++ _ :: (mid ++ _ :: top))[j]? =
    if j=b then some (gate (_, _)).2 else if j=b+1+g then some (gate (_, _)).1
    else (low ++ a.2.2.2.1 :: (mid ++ a.2.1 :: top))[j]?
  rw [keyh,keyl]
  simpa only [hlo,hmid,Option.getD_some,changeBits] using read_two low mid top a.2.1 a.2.2.2.1
    (gate (a.2.1,a.2.2.2.1)).1 (gate (a.2.1,a.2.2.2.1)).2 j

/-- The uniform elementary task directly on flat-address record trees. -/
theorem flatGateTimeSpace {I : Type} (p g b V : I → ℕ) (gate : Fin 2 × Fin 2 → Fin 2 × Fin 2)
    (f : (i:I) → Block 2 (p i+1+g i+1+b i) → Tree)
    (area : ∀ i, 2^(p i) * 2^(g i) * 2^(b i) ≤ V i)
    (inputCap : ∀ i, (stripe (line 2 (p i+1+g i+1+b i)) (f i)).count ≤ V i) :
    BoundedTask V V
      (fun i => .fork (send (elementRulers (fun j => 2^(p j)) (fun j => 2^(g j)) (fun j => 2^(b j)) i))
        (stripe (line 2 (p i+1+g i+1+b i)) (f i)))
      (fun i => stripe (line 2 (p i+1+g i+1+b i)) (f i ∘ flatGate (p i) (g i) (b i) gate)) := by
  let q (i:I) := gateLayout (p i) (g i) (b i)
  have run := elementaryTimeSpace (fun i => 2^(p i)) (fun i => 2^(g i)) (fun i => 2^(b i))
    V gate (fun i a => f i ((q i).cast a)) (fun i => ⟨by positivity,by positivity,by positivity⟩) area
    (fun i => by
      have e := inputCap i
      rw [(q i).packet] at e
      exact e)
  refine run.conform (fun _ => rfl) (fun _ => rfl) (fun i => congrArg _ ((q i).packet (f i)).symm) ?_
  intro i
  rw [(q i).packet]
  unfold stackRun
  apply congrArg _
  funext a
  change f i ((q i).cast (changeBits gate a)) =
    f i (flatGate (p i) (g i) (b i) gate ((q i).cast a))
  rw [flatGate_cast]

/-- Apply a gate specified in upper/lower order at arbitrary distinct selected
positions. The upper spectator, intervening spectator and suffix may all be empty. -/
noncomputable def flatGateAt {k : ℕ} (hi lo : Fin k) (h : lo < hi)
    (gate : Fin 2 × Fin 2 → Fin 2 × Fin 2) (y : Block 2 k) : Block 2 k :=
  let e := (gateResize hi lo h).cast
  e (flatGate (gateUpper hi) (gateMiddle hi lo) lo.val gate (e.symm y))

theorem flatGateAt_slot {k : ℕ} (hi lo : Fin k) (h : lo < hi)
    (gate : Fin 2 × Fin 2 → Fin 2 × Fin 2) (y : Block 2 k) (j : ℕ) :
    let q := gate (((least y)[hi.val]?).getD 0, ((least y)[lo.val]?).getD 0)
    (least (flatGateAt hi lo h gate y))[j]? =
      if j = lo.val then some q.2 else if j = hi.val then some q.1 else (least y)[j]? := by
  obtain ⟨a,rfl⟩ := (gateResize hi lo h).cast.surjective y
  have mid : lo.val + 1 + gateMiddle hi lo = hi.val := by
    change lo.val < hi.val at h
    unfold gateMiddle
    omega
  simp only [flatGateAt,Equiv.symm_apply_apply,least_resize]
  simpa only [mid] using flatGate_slot (p:=gateUpper hi) (g:=gateMiddle hi lo) (b:=lo.val) gate a j

theorem flatGateAt_prefixBit {k : ℕ} (hi lo : Fin k) (h : lo < hi)
    (φ : Bool × Bool → Bool × Bool) (y : Block 2 k) (j : Fin k) :
    prefixBit (flatGateAt hi lo h (digitGate φ) y) j =
      if j = lo then (φ (prefixBit y hi, prefixBit y lo)).2
      else if j = hi then (φ (prefixBit y hi, prefixBit y lo)).1 else prefixBit y j := by
  rw [← at_prefixBit,flatGateAt_slot]
  simp only [digitGate,at_prefixBit]
  split_ifs <;> first | rfl | exact title_mask _ | exact at_prefixBit _ _ | (exfalso; omega)

theorem flatGateAt_swap {k : ℕ} (hi lo : Fin k) (h : lo < hi) (y : Block 2 k) (j : Fin k) :
    prefixBit (flatGateAt hi lo h (digitGate Prod.swap) y) j = prefixBit y (Equiv.swap hi lo j) := by
  rw [flatGateAt_prefixBit]
  by_cases hl : j=lo
  · subst j; simp
  by_cases hh : j=hi
  · subst j; simp [hl]
  simp [hl,hh,Equiv.swap_apply_of_ne_of_ne hh hl]

theorem flatGateAt_xorLow {k : ℕ} (hi lo : Fin k) (h : lo < hi) (y : Block 2 k) (j : Fin k) :
    prefixBit (flatGateAt hi lo h (digitGate (fun v => (v.1,xor v.2 v.1))) y) j =
      if j=lo then xor (prefixBit y j) (prefixBit y hi) else prefixBit y j := by
  rw [flatGateAt_prefixBit]
  split_ifs <;> simp_all

/-- Physical execution at arbitrary flat bit positions over arbitrary nested
records. The time and maximal number of cells visited are both linear in volume. -/
theorem flatGateAtTimeSpace {I : Type} (k V : I → ℕ) (hi lo : (i:I) → Fin (k i))
    (h : ∀ i, lo i < hi i) (gate : Fin 2 × Fin 2 → Fin 2 × Fin 2)
    (f : (i:I) → Block 2 (k i) → Tree)
    (area : ∀ i, 2^(gateUpper (hi i)) * 2^(gateMiddle (hi i) (lo i)) * 2^(lo i).val ≤ V i)
    (inputCap : ∀ i, (stripe (line 2 (k i)) (f i)).count ≤ V i) :
    BoundedTask V V
      (fun i => .fork (send (elementRulers (fun i => 2^gateUpper (hi i))
        (fun i => 2^gateMiddle (hi i) (lo i)) (fun i => 2^(lo i).val) i))
          (stripe (line 2 (k i)) (f i)))
      (fun i => stripe (line 2 (k i)) (f i ∘ flatGateAt (hi i) (lo i) (h i) gate)) := by
  let e i := gateResize (hi i) (lo i) (h i)
  have run := flatGateTimeSpace (fun i => gateUpper (hi i)) (fun i => gateMiddle (hi i) (lo i))
    (fun i => (lo i).val) V gate (fun i => f i ∘ (e i).cast) area (fun i => by
      rw [← (e i).packet]; exact inputCap i)
  refine run.conform (fun _ => rfl) (fun _ => rfl) (fun i => congrArg _ ((e i).packet (f i)).symm) ?_
  intro i
  rw [(e i).packet]
  apply congrArg _
  funext a
  simp [Function.comp_def,flatGateAt,e]

/-- The constructor only needs the short unary width and the two short addresses.
The word count and every intermediate field cardinality fit in the input file. -/
theorem flatGateFromPositions {I : Type} (k V : I → ℕ) (hi lo : (i:I) → Fin (k i))
    (h : ∀ i, lo i < hi i) (gate : Fin 2 × Fin 2 → Fin 2 × Fin 2)
    (f : (i:I) → Block 2 (k i) → Tree)
    (inputCap : ∀ i, (stripe (line 2 (k i)) (f i)).count ≤ V i) :
    BoundedTask V V
      (fun i => .fork (send (elementRulers k (fun i => (hi i).val) (fun i => (lo i).val) i))
        (stripe (line 2 (k i)) (f i)))
      (fun i => stripe (line 2 (k i)) (f i ∘ flatGateAt (hi i) (lo i) (h i) gate)) := by
  have area (i:I) : 2^(k i) ≤ V i := by
    have fc := inputCap i
    rw [stripe,Task.forest_count,Series.card,lineSize] at fc
    omega
  have prep := prepareFlatGatePositions k (fun i => (hi i).val) (fun i => (lo i).val)
    V (fun i => stripe (line 2 (k i)) (f i)) h (fun i => (hi i).isLt) area inputCap
  have small (i:I) : 2^(gateUpper (hi i)) * 2^(gateMiddle (hi i) (lo i)) * 2^(lo i).val ≤ V i := by
    rw [← pow_add, ← pow_add]
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans (area i)
    have hw := gateWidth (hi i) (lo i) (h i)
    omega
  have run := flatGateAtTimeSpace k V hi lo h gate f small inputCap
  exact (prep.compose run).bound 2 1 (fun i => by omega) (fun i => by simp)

/-- An encoded record may itself be a stripe of arbitrary bit data. Only the
outer address is modified, with the inner `u` order retained. -/
theorem flatGateCloth {I X : Type} [Codec X] {U : I → Type} (k V : I → ℕ)
    (hi lo : (i:I) → Fin (k i)) (h : ∀ i, lo i < hi i)
    (φ : Bool × Bool → Bool × Bool) (u : (i:I) → Series (U i))
    (f : (i:I) → Block 2 (k i) → U i → X)
    (inputCap : ∀ i, (cloth (fun i => line 2 (k i)) u f i).count ≤ V i) :
    BoundedTask V V
      (fun i => .fork (send (elementRulers k (fun i => (hi i).val) (fun i => (lo i).val) i))
        (cloth (fun i => line 2 (k i)) u f i))
      (cloth (fun i => line 2 (k i)) u (fun i a => f i (flatGateAt (hi i) (lo i) (h i) (digitGate φ) a))) :=
  flatGateFromPositions k V hi lo h (digitGate φ)
    (fun i a => stripe (u i) (fun j => send (f i a j))) inputCap

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlatSwaps
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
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

/-- A pair of little-endian positions can arrive in either order. -/
noncomputable def swapFlat {k : ℕ} (pair : Fin k × Fin k) (y : Block 2 k) : Block 2 k :=
  if h : pair.1 ≠ pair.2 then
    flatGateAt (max pair.1 pair.2) (min pair.1 pair.2) (min_lt_max.mpr h) (digitGate Prod.swap) y
  else y

theorem swapFlat_of_ne {k : ℕ} (p : Fin k × Fin k) (h : p.1 ≠ p.2) (y : Block 2 k) :
    swapFlat p y =
      flatGateAt (max p.1 p.2) (min p.1 p.2) (min_lt_max.mpr h) (digitGate Prod.swap) y := by
  unfold swapFlat
  split <;> simp_all

theorem swapFlat_prefixBit {k : ℕ} (p : Fin k × Fin k) (y : Block 2 k) (j : Fin k) :
    prefixBit (swapFlat p y) j = prefixBit y (Equiv.swap p.1 p.2 j) := by
  rcases p with ⟨a,b⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [swapFlat_of_ne _ (ne_of_lt hab),flatGateAt_swap]
    simp only [max_eq_right hab.le, min_eq_left hab.le, Equiv.swap_comm b a]
  · simp [swapFlat]
  · rw [swapFlat_of_ne _ (ne_of_gt hba),flatGateAt_swap]
    simp only [max_eq_left hba.le,min_eq_right hba.le]

theorem swapFlat_involutive {k : ℕ} (p : Fin k × Fin k) : Function.Involutive (swapFlat p) := by
  intro y
  apply prefixBit_injective k
  funext j
  simp only [swapFlat_prefixBit,Equiv.swap_apply_self]

noncomputable def swapFlatEquiv {k : ℕ} (p : Fin k × Fin k) : Equiv.Perm (Block 2 k) :=
  (swapFlat_involutive p).toPerm (swapFlat p)

/-- Record address read after processing each pair from head to tail. -/
noncomputable def swapsFlat {k : ℕ} : List (Fin k × Fin k) → Equiv.Perm (Block 2 k)
  | [] => Equiv.refl _
  | p :: l => (swapsFlat l).trans (swapFlatEquiv p)

/-- Bit lookups traverse the transpositions in the reverse order of the composed
record lookup. -/
theorem swapsFlat_prefixBit {k : ℕ} (moves : List (Fin k × Fin k)) (y : Block 2 k) (j : Fin k) :
    prefixBit (swapsFlat moves y) j = prefixBit y ((positionExchanges moves).symm j) := by
  induction moves generalizing j with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    change prefixBit (swapFlat (a,b) (swapsFlat l y)) j = _
    rw [swapFlat_prefixBit, ih]
    rfl

theorem swapsFlat_append {k : ℕ} (xs ys : List (Fin k × Fin k)) :
    swapsFlat (xs ++ ys) = (swapsFlat ys).trans (swapsFlat xs) := by
  induction xs with
  | nil => rfl
  | cons p l ih => ext; simp only [List.cons_append,swapsFlat,ih,Equiv.trans_apply]

theorem swapsFlat_reverse {k : ℕ} (xs : List (Fin k × Fin k)) :
    swapsFlat xs.reverse = (swapsFlat xs).symm := by
  induction xs with
  | nil => rfl
  | cons p l ih =>
    rw [List.reverse_cons,swapsFlat_append,ih]
    rfl

theorem swapsFlat_reverse_prefixBit {k : ℕ} (xs : List (Fin k × Fin k)) (y : Block 2 k) (j : Fin k) :
    prefixBit (swapsFlat xs.reverse y) j = prefixBit y (positionExchanges xs j) := by
  have h := swapsFlat_prefixBit xs ((swapsFlat xs).symm y) (positionExchanges xs j)
  simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_apply,swapsFlat_reverse] using h.symm

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionPackedDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

noncomputable def packedPass {k : ℕ} (q : Tally × List Tally) : Block 2 k → Block 2 k :=
  underPrefix (chunkFactor k) (crossResidueMask (r := q.1.length) (posGuard k) (packedRead q.2))

/-- The charged operation has exactly the serialized instruction's bit action,
including every native remainder position. -/
theorem packedPass_bits {k : ℕ} (q : Tally × List Tally) (h : WellFormed k (guardWidth k) (packed q))
    (y : Block 2 k) : prefixBit (packedPass q y) = passAction (guardWidth k) (prefixBit y) (packed q) := by
  have hr : q.1.length < guardWidth k := h.1
  obtain ⟨⟨a,b⟩,rfl⟩ := (prefixView (chunkFactor k)).cast.surjective y
  rw [passAction_packedRead]
  funext ix
  obtain ⟨u,rfl⟩ := (threeChunksWithTail k).symm.surjective ix
  cases u with
  | inr j => simp only [packedPass,underPrefix_pair,gathered,Equiv.apply_symm_apply,tailPrefixBit]
  | inl cj =>
    obtain ⟨c,j⟩ := cj
    simp only [packedPass,underPrefix_pair,gathered,Equiv.apply_symm_apply,bulkPrefixBit,
      crossResidueMask_read (posGuard _) hr]
    have ch (c : Fin 3) : chunkWord (prefixBit ((prefixView (chunkFactor k)).cast (a,b))) c =
        fun j => crossBits b (c.rev,j) := funext (bulkPrefixBit k a b c)
    simp only [ch]
    fin_cases c <;> simp [Fin.rev]

end
end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionSingletonStage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

/-- Push the two short absolute selectors from the common register descriptor.
The elementary bounded gate then runs in time linear in this packet. -/
theorem absoluteGateStage {I : Type} {R : Regime I} {l : I → ℕ} (k : I → ℕ)
    (hi lo : (i : I) → Fin (k i)) (ord : ∀ i, lo i < hi i)
    (hk : Realizes R k) (hh : Realizes R fun i => (hi i).val) (hl : Realizes R fun i => (lo i).val)
    (φ : Bool × Bool → Bool × Bool) (ρ : ℝ) (hρ : 0 ≤ ρ)
    {U : I → Type} (u : (i : I) → Series (U i)) (z : ∀ i, (u i).count ≤ l i)
    (f : (i : I) → Block 2 (k i) → U i → Bead) :
    let flat i := line 2 (k i)
    Breeze (Spindle.modes k (τ := ρ)) R (fun i => (flat i).count) l
      (together R.header (cloth flat u f))
      (cloth flat u fun i a => f i (flatGateAt (hi i) (lo i) (ord i) (digitGate φ) a)) := by
  intro flat
  let data := cloth flat u f
  let raw i := send (elementRulers k (fun i => (hi i).val) (fun i => (lo i).val) i)
  let V i := (Tree.fork (raw i) (data i)).count
  have st := terminal (by decide : 2 ≤ 2) k hk
  have alive := cloth_size flat u st f z
  have keys : R.Small raw := hk.pair (hh.pair hl)
  have input := (Drive.small st.1 alive keys).twice (Drive.self st.1 alive)
  obtain ⟨d,carry⟩ := input
  have run := flatGateCloth k V hi lo ord φ u f (fun i => by
    change (data i).count ≤ (raw i).count + (data i).count + 1
    omega)
  exact Breeze.launch ⟨d,carry.sequence (Sized.size_shield carry.out carry.budget run.forget)⟩
    (Spindle.belly k hρ)

noncomputable def tailBlock {k G : ℕ} (q : Tally × Tally) (v : WellFormed k G (tailSwap q)) : Block 2 k → Block 2 k :=
  swapFlat (tailPair q v)

theorem tailBlock_bits {k G : ℕ} (q : Tally × Tally) (v : WellFormed k G (tailSwap q))
    (y : Block 2 k) :
    prefixBit (tailBlock q v y) = act G (prefixBit y) (tailSwap q) := by
  funext j
  rw [tailBlock,swapFlat_prefixBit]
  simp only [act,swapPair,v.1,v.2.1,and_self,↓reduceDIte]
  rfl

theorem tailStage {I : Type} {R : Regime I} {l : I → ℕ} (k : I → ℕ) (q : I → Tally × Tally)
    (hk : Realizes R k) (hq : R.Has q) (G : I → ℕ) (v : ∀ i, WellFormed (k i) (G i) (tailSwap (q i)))
    (ρ : ℝ) (hρ : 0 ≤ ρ) {U : I → Type} (u : (i:I) → Series (U i)) (z : ∀ i, (u i).count ≤ l i)
    (f : (i:I) → Block 2 (k i) → U i → Bead) :
    let flat i := line 2 (k i)
    Breeze (Spindle.modes k (τ := ρ)) R (fun i => (flat i).count) l
      (together R.header (cloth flat u f)) (cloth flat u (fun i y => f i (tailBlock (q i) (v i) y))) := by
  let p i := tailPair (q i) (v i)
  have ne i : (p i).1 ≠ (p i).2 := fun h => (v i).2.2.1 (congrArg Fin.val h)
  obtain ⟨a,b⟩ := pairLengths hq
  have top := b.select a (a.below b)
  have bottom := a.select b (a.below b)
  have H : Realizes R (fun i => (max (p i).1 (p i).2).val) := by
    convert top using 1
    all_goals try with_reducible_and_instances rfl
    funext i
    change max (q i).1.length (q i).2.length = _
    split <;> omega
  have L : Realizes R (fun i => (min (p i).1 (p i).2).val) := by
    convert bottom using 1
    all_goals try with_reducible_and_instances rfl
    funext i
    change min (q i).1.length (q i).2.length = _
    split <;> omega
  have run := absoluteGateStage k (fun i => max (p i).1 (p i).2) (fun i => min (p i).1 (p i).2)
    (fun i => min_lt_max.mpr (ne i)) hk H L Prod.swap ρ hρ u z f
  have eq i y : tailBlock (q i) (v i) y =
      flatGateAt (max (p i).1 (p i).2) (min (p i).1 (p i).2)
        (min_lt_max.mpr (ne i)) (digitGate Prod.swap) y := swapFlat_of_ne _ (ne i) _
  simpa only [eq] using run

noncomputable def highCnotBlock {k G : ℕ} (q : Tally × Tally) (v : WellFormed k G (highCnot q)) : Block 2 k → Block 2 k :=
  let s : Fin (k/3) := ⟨q.1.length,v.1⟩
  let d : Fin (k/3) := ⟨q.2.length,v.2⟩
  flatGateAt (chunkSlot 2 s) (chunkSlot 1 d) (highOrder s d) (digitGate (fun a => (a.1,xor a.2 a.1)))

theorem highCnotBlock_bits {k G : ℕ} (q : Tally × Tally) (v : WellFormed k G (highCnot q))
    (y : Block 2 k) :
    prefixBit (highCnotBlock q v y) = act G (prefixBit y) (highCnot q) := by
  let s : Fin (k/3) := ⟨q.1.length,v.1⟩
  let d : Fin (k/3) := ⟨q.2.length,v.2⟩
  have eq : highCnot (tally s.val,tally d.val) = highCnot q := by simp [s,d,recover_tally]
  funext j
  change prefixBit (flatGateAt (chunkSlot 2 s) (chunkSlot 1 d) _ _ y) j =
    passAction G (prefixBit y) (highCnot q) j
  rw [flatGateAt_xorLow,← eq,passAction_highCnot]
  obtain ⟨t,rfl⟩ := (threeChunksWithTail k).symm.surjective j
  rcases t with ⟨c,j⟩ | j
  · by_cases hc : c = 1
    · subst c
      by_cases hj : j = d <;> simp [gathered,chunkSlot,chunkWord,xorFrom,hj]
    · simp [gathered,chunkSlot,hc]
  · simp [gathered,chunkSlot]

theorem highCnotStage {I : Type} {R : Regime I} {l : I → ℕ} (k : I → ℕ) (q : I → Tally × Tally)
    (hk : Realizes R k) (hq : R.Has q) (G : I → ℕ) (v : ∀ i, WellFormed (k i) (G i) (highCnot (q i)))
    (ρ : ℝ) (hρ : 0 ≤ ρ) {U : I → Type} (u : (i:I) → Series (U i)) (z : ∀ i, (u i).count ≤ l i)
    (f : (i:I) → Block 2 (k i) → U i → Bead) :
    let flat i := line 2 (k i)
    Breeze (Spindle.modes k (τ := ρ)) R (fun i => (flat i).count) l
      (together R.header (cloth flat u f)) (cloth flat u (fun i y => f i (highCnotBlock (q i) (v i) y))) := by
  let s i : Fin (k i/3) := ⟨(q i).1.length,(v i).1⟩
  let d i : Fin (k i/3) := ⟨(q i).2.length,(v i).2⟩
  obtain ⟨a,b⟩ := pairLengths hq
  have n := third_realizes hk
  have H : Realizes R (fun i => (chunkSlot 2 (s i)).val) := by
    simpa only [chunkSlot,threeChunksWithTail_bulk,s,Fin.val_two,mul_two,add_assoc] using (a.plus n).plus n
  have L : Realizes R (fun i => (chunkSlot 1 (d i)).val) := by
    simpa only [chunkSlot,threeChunksWithTail_bulk,d,Fin.val_one,mul_one] using b.plus n
  exact absoluteGateStage k (fun i => chunkSlot 2 (s i)) (fun i => chunkSlot 1 (d i))
    (fun i => highOrder (s i) (d i)) hk H L (fun a => (a.1,xor a.2 a.1)) ρ hρ u z f

end
end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionOpcodeStage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform four-way physical interpretation of the position bytecode -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Staff
open IntegerMultiplication.Strip IntegerMultiplication.Loom IntegerMultiplication.Packed

theorem nativeFrom {k G : ℕ} (q : Op) (g : Block 2 k → Block 2 k)
    (h : ∀ y, prefixBit (g y) = act G (prefixBit y) q) (y : Block 2 k) :
    nativeOp k G q y = g y :=
  prefixBit_injective k ((nativeOp_bits ..).trans (h y).symm)

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorOpcode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

noncomputable def store {P k : ℕ} {U : Type} (u : Series U)
    (f : (Fin k → Bool) → Block 2 P → U → Bead) : Tree := stripe (line 2 (P+k)) (cell u f)

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorGate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform physical program for an entire slot-to-slot XOR -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic
open IntegerMultiplication.Strip IntegerMultiplication.Staff IntegerMultiplication.Loom
open IntegerMultiplication.Packed NearSquareRoot.Space NearSquareRoot.Controlled
open NearSquareRoot.Controlled.PositionProgram XorReserve

noncomputable abbrev Input (P k : ℕ) (U : Type) := (Fin k → Bool) → Block 2 P → U → Bead

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorRowData
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

noncomputable def beforeRows (f : (x:X) → Input (P x) (k x) (U x)) (x : X) : Tree :=
  stripe (line 2 (P x)) fun a => Tree.fork ((fixedRowRegime r P hP).header ⟨x,a⟩)
    (stripe (line 2 (k x)) fun b => strip (u x) (f x (prefixBit b) a))

noncomputable def afterRows (g : (x:X) → Input (P x) (k x) (U x)) (x : X) : Tree :=
  stripe (line 2 (P x)) fun a => stripe (line 2 (k x)) fun b => strip (u x) (g x (prefixBit b) a)

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorRowEnds
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named row preparation and collection for a variable packed XOR window -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow

open IntegerMultiplication Code Adic Strip Staff Loom Packed Controlled Controlled.PositionProgram Space XorReserve
open _root_.OAI.Computability.NearSquareRoot.Controlled (volume_of_count)

theorem store_cart {P k : ℕ} {U : Type} (u : Series U) (v : Input P k U) :
    stripe ((line 2 P).cart (line 2 k)) (fun z => strip u (v (prefixBit z.2) z.1)) = store u v := by
  rw [store,(prefixView (rfl : P+k = P+k)).packet]
  apply congrArg (stripe _)
  funext z
  exact (cell_at u v z.1 z.2).symm

/-- The head and tail programs are chosen on the whole semantic domain,
before any family of reserve guesses is introduced. -/
theorem rowEnds {X : Type} (r : Regime X) (P k : X → ℕ) (hP : Realizes r P) (hk : Realizes r k)
    {U : X → Type} (u : (x : X) → Series (U x)) (f g : (x : X) → Input (P x) (k x) (U x)) :
    ∃ (pre post : Cmd) (e : ℕ), ∀ {Y : Type} (select : Y → X) (B m Q : Y → ℕ),
      (∀ y, (u (select y)).count ≤ pack (B y) (m y)) → (∀ y, r.scale (select y) ≤ Q y) →
      (∀ y, 0 < m y) → (∀ y, payloadBits e (Q y) ≤ B y) →
      let V y := volume (P (select y)) (k (select y)) (B y) (m y)
      EffectiveBoundedTask.Runs pre V V
        (fun y => .fork (r.header (select y)) (store (u (select y)) (f (select y))))
        (beforeRows r P k hP u f ∘ select) ∧
      EffectiveBoundedTask.Runs post V V (afterRows P k u g ∘ select)
        (fun y => store (u (select y)) (g (select y))) := by
  let s x := line 2 (P x)
  let t x := line 2 (k x)
  let leaf (v : (x : X) → Input (P x) (k x) (U x)) (x : X) (z : Block 2 (P x) × Block 2 (k x)) :=
    strip (u x) (v x (prefixBit z.2) z.1)
  obtain ⟨d,rulersReady⟩ := packetRulers (Adic.terminal (p := 2) (by decide) P hP) (Adic.terminal (p := 2) (by decide) k hk)
  obtain ⟨h,headersReady⟩ := fixedHeaderCarries P hP
  let e := max d h
  let metaCost x := max (2^P x) (2^k x)*(r.scale x+1)^e
  let nested x := 2^P x*(2^k x*(2*(u x).count+2)+2)+1
  let cost x := metaCost x+nested x
  have rulers := rulersReady cost (fun x => by
    simp only [lineSize]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left d h))).trans (Nat.le_add_right ..))
  have heads := headersReady cost (fun x => (Nat.mul_le_mul (le_max_left ..)
    (Nat.pow_le_pow_right (by omega) (le_max_right d h))).trans (Nat.le_add_right ..))
  have sizeNested x : (afterRows P k u g x).count ≤ nested x := by
    simpa only [s,t,afterRows,nested,lineSize] using PrefixCommand.nested_size (s x) (t x) (u x)
      (fun z => g x (prefixBit z.2) z.1)
  have small x : (stripe ((s x).cart (t x)) (leaf f x)).count ≤ cost x := by
    have hx := PrefixCommand.flat_size (s x) (t x) (u x) (fun z => f x (prefixBit z.2) z.1)
    change (stripe ((s x).cart (t x)) (leaf f x)).count ≤ (s x).count*(t x).count*(2*(u x).count+2)+1 at hx
    rw [show (s x).count = 2^P x from lineSize ..,show (t x).count = 2^k x from lineSize ..] at hx
    refine hx.trans ((show _ ≤ nested x from ?_).trans (Nat.le_add_left ..))
    dsimp only [nested]
    rw [Nat.mul_assoc]
    gcongr
    omega
  have geo : ∃ E : ℕ, ∀ x, ((s x).count+1:ℝ)*((t x).count+1) ≤ (E:ℝ)*cost x := by
    refine ⟨4,fun x => ?_⟩
    simp only [s,t,lineSize]
    have hs := Nat.two_pow_pos (P x)
    have ht := Nat.two_pow_pos (k x)
    have area : 2^P x*2^k x ≤ nested x := by
      dsimp only [nested]
      have hx := Nat.le_mul_of_pos_right (2^k x) (by omega : 0 < 2*(u x).count+2)
      exact (Nat.mul_le_mul_left _ (hx.trans (Nat.le_add_right ..))).trans (Nat.le_succ _)
    exact_mod_cast (calc
      (2^P x+1)*(2^k x+1) ≤ (2*(2^P x))*(2*(2^k x)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4*(2^P x*2^k x) := by ring
      _ ≤ 4*cost x := Nat.mul_le_mul_left _ (area.trans (Nat.le_add_left ..)))
  have build := boundedOfCarries (prepareRowPackets s t (leaf f) rulers heads geo (volume_of_count small))
  have finish := boundedOfCarries (collectRowPackets s t (leaf g)
    (fun x => by exact_mod_cast (show 1 ≤ cost x from (Nat.succ_le_succ (Nat.zero_le _)).trans (Nat.le_add_left ..)))
    (volume_of_count (fun x => (sizeNested x).trans (Nat.le_add_left ..))))
  have build' := build.conform (fun _ => rfl) (fun _ => rfl) (fun x => congrArg (Tree.fork (r.header x)) (store_cart (u x) (f x))) (fun _ => rfl)
  have finish' := finish.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun x => store_cart (u x) (g x))
  obtain ⟨pre,runPre⟩ := build'
  obtain ⟨post,runPost⟩ := finish'
  refine ⟨pre,post,e,?_⟩
  intro Y select B m Q fits scale positive reserve V
  have cover (y : Y) : cost (select y)+1 ≤ 8*(V y+1) := by
    have metaBound : metaCost (select y) ≤ V y := metadata_le_volume (scale y) (positive y) (reserve y)
    have rowsBound := price (a := 2^P (select y)) (Nat.two_pow_pos (k (select y)))
      (Nat.mul_pos (Nat.two_pow_pos (B y)) (positive y)) (fits y)
    have volume_eq : 2^P (select y)*2^k (select y)*pack (B y) (m y) = V y := by
      dsimp only [V,XorReserve.volume,XorReserve.pack]
      rw [pow_add,pow_add]; ring
    change nested (select y) ≤ 6*(2^P (select y)*2^k (select y)*pack (B y) (m y))+1 at rowsBound
    rw [volume_eq] at rowsBound
    change metaCost (select y)+nested (select y)+1 ≤ 8*(V y+1)
    omega
  exact ⟨((show EffectiveBoundedTask.Runs pre cost cost _ _ from runPre).on select).bound 8 8 cover cover,
    ((show EffectiveBoundedTask.Runs post cost cost _ _ from runPost).on select).bound 8 8 cover cover⟩

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledMaskRowCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading adopted full-array addresses in the named high-row packet

The inner physical program reads low positions in least-significant-bit
order. Converting those bits back to their native row block lets the same
row evaluator act on any order-preserving adopted view of the full array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.MaskRowCommand

open IntegerMultiplication Code Adic Strip Loom NamedPacked PhysicalWalsh.XorWindow
open Controlled.PositionProgram
open _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow (store_cart)

variable {P n k : ℕ} {U : Type}

/-- Interpret a low Boolean coordinate and a high native block at the
corresponding address in the original unpartitioned series. -/
noncomputable def rowInput (join : Adopt ((line 2 P).cart (line 2 n)) (line 2 k))
    (f : Block 2 k → U → Bead) : Input P n U :=
  fun bits high => f (join.cast (high,(nativeWord n).symm bits))

@[simp] theorem rowInput_lookup (join : Adopt ((line 2 P).cart (line 2 n)) (line 2 k))
    (f : Block 2 k → U → Bead) (hi : Block 2 P) (lo : Block 2 n) :
    rowInput join f (prefixBit lo) hi = f (join.cast (hi,lo)) := by
  unfold rowInput
  rw [← nativeWord_apply,Equiv.symm_apply_apply]

theorem store_input (u : Series U) (join : Adopt ((line 2 P).cart (line 2 n)) (line 2 k))
    (f : Block 2 k → U → Bead) :
    store u (rowInput join f) = stripe (line 2 k) (fun a => strip u (f a)) := by
  rw [←store_cart, join.packet]
  apply congrArg (stripe _)
  funext a
  simp only [rowInput_lookup,Prod.mk.eta,Function.comp_apply]

end Controlled.MaskRowCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorOpcodeCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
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

/-- Preparation and collection specialize a joint world only after their
source files and metadata exponent have been fixed. -/
noncomputable def RowEndsAt (pre post : Cmd) (e : ℕ) (g : (x:X) → Input (P x) (k x) (U x)) := ∀{Y:Type}
    (s : Y→X) (B m Q : Y→ℕ), (∀y, (u (s y)).count ≤ pack (B y) (m y)) →
    (∀y, r.scale (s y) ≤ Q y) → (∀y, 0 < m y) → (∀y, payloadBits e (Q y) ≤ B y) →
    let V y := volume (P (s y)) (k (s y)) (B y) (m y)
    EffectiveBoundedTask.Runs pre V V (fun y => .fork (r.header (s y)) (store (u (s y)) (f (s y))))
      (beforeRows r P k hP u f ∘ s) ∧
    EffectiveBoundedTask.Runs post V V (afterRows P k u g ∘ s) (fun y => store (u (s y)) (g (s y)))

/-- A named local program with an arbitrary address action and scan factor. -/
noncomputable def LocalRowsAt (g : (x:X) → Input (P x) (k x) (U x)) (l : X → ℕ) (speed : X → ℝ) (native : Cmd) :=
  let rr := fixedRowRegime r P hP
  BreezeAt native (fun z : (x:X) × Block 2 (P x) => speed z.1) rr
    (fun z => (line 2 (k z.1)).count) (fun z => l z.1)
    (fun z => Tree.fork (rr.header z) (stripe (line 2 (k z.1)) (fun b => strip (u z.1) (f z.1 (prefixBit b) z.2))))
    (fun z => stripe (line 2 (k z.1)) (fun b => strip (u z.1) (g z.1 (prefixBit b) z.2)))

noncomputable def WindowAt (g : (x:X) → Input (P x) (k x) (U x)) (l : X → ℕ) (speed : X → ℝ) (D : ℕ) (cmd : Cmd) := ∀{Y:Type}
    (s : Y→X) (B m Q factor : Y→ℕ), (∀y, l (s y) ≤ pack (B y) (m y)) →
    (∀y, r.scale (s y) ≤ Q y) → (∀y, 0 < m y) → (∀y, payloadBits D (Q y) ≤ B y) →
    (∀y, 2*speed (s y) ≤ factor y) → (∀y, factor y ≤ 2^P (s y)) →
    let V y := volume (P (s y)) (k (s y)) (B y) (m y)
    EffectiveBoundedTask.Runs cmd (fun y => V y*(factor y+1)) V
      (fun y => .fork (r.header (s y)) (store (u (s y)) (f (s y))))
      (fun y => store (u (s y)) (g (s y)))

/-- Use the same named native command on every full high-prefix row.
The fixed setup and collection programs also apply to arbitrary data actions. -/
theorem rowsOnNamedWith {pre post native : Cmd} {e : ℕ} (g : (x:X) → Input (P x) (k x) (U x))
    {l : X → ℕ} {speed : X → ℝ} (fits : ∀ x, (u x).count ≤ l x)
    (ends : RowEndsAt r P k hP u f pre post e g)
    (row : LocalRowsAt r P k hP u f g l speed native) :
    ∃ D, WindowAt r P k u f g l speed D (opcodeCmd pre post native) := by
  obtain ⟨hmode,d,work⟩ := row
  refine ⟨max d e,fun {Y} s B m Q factor lengths scale pos low rate high => ?_⟩
  intro V
  have room (j : ℕ) (hj : j ≤ max d e) y : payloadBits j (Q y) ≤ B y :=
    (Nat.mul_le_mul_right _ hj).trans (low y)
  obtain ⟨before,after⟩ := ends s B m Q (fun y => (fits (s y)).trans (lengths y)) scale pos (room e (le_max_right ..))
  let A y := Block 2 (P (s y))
  let cells y := line 2 (P (s y))
  let w y := rowWidth (k (s y)) (B y) (m y)
  let src y (a:A y) := Tree.fork ((fixedRowRegime r P hP).header ⟨s y,a⟩)
    (stripe (line 2 (k (s y))) fun z => strip (u (s y)) (f (s y) (prefixBit z) a))
  let dst y (a:A y) := stripe (line 2 (k (s y))) fun z =>
    strip (u (s y)) (g (s y) (prefixBit z) a)
  let atRow (z : Sigma A) : (x:X) × Block 2 (P x) := ⟨s z.1,z.2⟩
  have charge (z : Sigma A) :
      runrate (fun z : (x:X) × Block 2 (P x) => speed z.1)
        (fixedRowRegime r P hP) (fun z => (line 2 (k z.1)).count) (fun z => l z.1) d
        (atRow z) ≤ (w z.1 * factor z.1 : ℕ) := by
    let y := z.1
    have cap := polynomial_le_pack (scale y) (pos y) (room d (le_max_left ..) y)
    have span : l (s y) + (r.scale (s y)+1)^d ≤ 2*pack (B y) (m y) := by have := lengths y; omega
    have mode : 0 ≤ speed (s y) := zero_le_one.trans (hmode (atRow z))
    have le := mul_le_mul_of_nonneg_left (rate y) (show 0 ≤ (rowWidth (k (s y)) (B y) (m y):ℝ) by positivity)
    have left := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_left (2^k (s y)) span) :
        (((2^k (s y))*(l (s y)+(r.scale (s y)+1)^d):ℕ):ℝ) ≤
          ((2^k (s y)*(2*pack (B y) (m y)):ℕ):ℝ)) mode
    change ((line 2 (k (s y))).count:ℝ)*(l (s y)+(r.scale (s y)+1:ℝ)^d)*speed (s y) ≤ _
    rw [lineSize]
    dsimp only [w,y,rowWidth] at le ⊢
    push_cast at left le ⊢
    nlinarith only [left,le]
  have run := (work.on atRow).bounds (fun z => w z.1 * factor z.1) charge
  have localRun : EffectiveTask.Runs native (fun z : Sigma A => w z.1*factor z.1)
      (fun z => src z.1 z.2) (fun z => dst z.1 z.2) := run
  obtain ⟨J,heads⟩ := before.task.endpointSize
  obtain ⟨H,tails⟩ := after.task.endpointSize
  have positive y : 0 < V y := Nat.mul_pos (Nat.two_pow_pos _) (pos y)
  have cap (n v : ℕ) (hv : 0<v) : n*(v+1) ≤ (2*n)*v :=
    (Nat.mul_le_mul_left _ (by omega : v+1 ≤ 2*v)).trans_eq (by ring)
  have full := RowCommandScan.seriesRows native cells src dst w V factor localRun (2*(J+H)) (fun y =>
    ((le_max_right ..).trans (heads y)).trans ((cap J _ (positive y)).trans (Nat.mul_le_mul_right _ (by omega))))
    (fun y => ((le_max_left ..).trans (tails y)).trans ((cap H _ (positive y)).trans (Nat.mul_le_mul_right _ (by omega))))
    (fun y => by dsimp [cells,w,V]; rw [lineSize,rows_volume]) (fun y => by simpa only [cells,lineSize] using high y)
  let t y := V y*(factor y+1)
  have inc y : V y ≤ t y := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact ((before.mono inc (fun _ => le_rfl)).sequence full).sequence (after.mono inc (fun _ => le_rfl))


end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorOpcodeTotal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unconditional execution of a native Walsh XOR instruction

The header and collection commands use a workspace chosen for the actual
descriptor. The row scan uses the largest clock of the finitely many actual
prefix rows, including the unique row of a zero-bit prefix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow

open IntegerMultiplication Code Adic Strip Staff Loom Packed
open Controlled Controlled.PositionProgram XorReserve NamedPacked PositionRows

variable {X : Type} (r : Regime X) (P k : X → ℕ) (hP : Realizes r P)
    {U : X → Type} (u : (x:X) → Series (U x)) (op : X → Op) (f : (x:X) → Input (P x) (k x) (U x))

/-- A finite execution on each high-prefix row, with its actual payload and
the given input and output layouts. -/
noncomputable def LocalRowsTotal (g : (x:X) → Input (P x) (k x) (U x)) (native : Cmd) : Prop :=
  let rr := fixedRowRegime r P hP
  ∃ t, EffectiveTask.Runs native t
    (fun z : (x:X) × Block 2 (P x) => Tree.fork (rr.header z)
      (stripe (line 2 (k z.1)) (fun b => strip (u z.1) (f z.1 (prefixBit b) z.2))))
    (fun z => stripe (line 2 (k z.1)) (fun b => strip (u z.1) (g z.1 (prefixBit b) z.2)))

theorem LocalRowsAt.total {g : (x:X) → Input (P x) (k x) (U x)}
    {l : X → ℕ} {speed : X → ℝ} {native : Cmd} (row : LocalRowsAt r P k hP u f g l speed native) :
    LocalRowsTotal r P k hP u f g native := by
  obtain ⟨_,_,carry⟩ := row
  obtain ⟨t,run,_⟩ := carry.work
  exact ⟨t,run⟩

set_option maxHeartbeats 800000 in
/-- The fixed disassembly and collection commands preserve the unrestricted
row execution. Workspace can depend on the actual descriptor and records. -/
theorem rowsOnNamedWithTotal {pre post native : Cmd} {e : ℕ} (g : (x:X) → Input (P x) (k x) (U x))
    (ends : RowEndsAt r P k hP u f pre post e g)
    (row : LocalRowsTotal r P k hP u f g native) :
    ∃ t s, EffectiveBoundedTask.Runs (opcodeCmd pre post native) t s
      (fun x => .fork (r.header x) (store (u x) (f x))) (fun x => store (u x) (g x)) := by
  classical
  let B x := payloadBits e (r.scale x)
  let m x := (u x).count+1
  have cellsFit (x:X) : (u x).count ≤ pack (B x) (m x) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  obtain ⟨before,after⟩ := ends id B m r.scale cellsFit (fun _ => le_rfl) (fun _ => Nat.succ_pos _) (fun _ => le_rfl)
  let A x := Block 2 (P x)
  let cells x := line 2 (P x)
  let src x (a : A x) := Tree.fork ((fixedRowRegime r P hP).header ⟨x,a⟩)
    (stripe (line 2 (k x)) fun z => strip (u x) (f x (prefixBit z) a))
  let dst x (a : A x) := stripe (line 2 (k x)) fun z => strip (u x) (g x (prefixBit z) a)
  obtain ⟨time,run⟩ := row
  let clock (x : X) := Finset.univ.sup (fun a : A x => time ⟨x,a⟩)
  have cost (z : Sigma A) : time z ≤ clock z.1 := Finset.le_sup (f:=fun a => time ⟨z.1,a⟩) (Finset.mem_univ z.2)
  have priced := run.bound (b:=fun z => clock z.1 * 1) 1 (fun z => by simpa using cost z)
  let vol x := max ((stripe (cells x) (src x)).count) (max ((stripe (cells x) (dst x)).count) ((cells x).count*clock x))
  have scan := RowCommandScan.seriesRows native cells src dst clock vol (fun _ => 1) priced 1
    (fun _ => by simpa only [Nat.one_mul] using (le_max_left ..))
    (fun _ => by simpa only [Nat.one_mul] using (le_trans (le_max_left ..) (le_max_right ..)))
    (fun _ => (le_max_right ..).trans (le_max_right ..))
    (fun x => by change 1 ≤ (line 2 (P x)).count; rw [lineSize]; exact Nat.two_pow_pos _)
  exact ⟨_,_,AgendaOps.compose (AgendaOps.compose before scan) after⟩

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorRowsCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running an arbitrary named native matrix row in each high-prefix block -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow

open IntegerMultiplication Code Adic Strip Staff Loom Packed
open Controlled XorReserve NamedPacked
open CommonRegisters GeneratorSyntax Filter

variable {X : Type} (r : Regime X) (P k : X → ℕ) (hP : Realizes r P) (hk : Realizes r k)
    {U : X → Type} (u : (x:X) → Series (U x))
    (f g : (x:X) → Input (P x) (k x) (U x))

noncomputable def windowRowsCmd (native : Cmd) :=
  let ends := rowEnds r P k hP hk u f g
  opcodeCmd ends.choose ends.choose_spec.choose native

theorem windowRowsCmd_effective {I : Type} [Primcodable I] {native : I → Cmd} (h : Effective ltr native) :
    Effective ltr (fun i => windowRowsCmd r P k hP hk u f g (native i)) := opcodeCmd_effective _ _ h

theorem windowRowsCmd_within : ∀ᶠ R : ℕ in atTop, ∀ n, Within R n → Within R (windowRowsCmd r P k hP hk u f g n) :=
  opcodeCmd_within _ _

theorem windowRowsOnNamed {native : Cmd} {l : X → ℕ} {speed : X → ℝ}
    (fits : ∀x,(u x).count ≤ l x) (row : LocalRowsAt r P k hP u f g l speed native) :
    ∃ D, WindowAt r P k u f g l speed D (windowRowsCmd r P k hP hk u f g native) := by
  let ends := rowEnds r P k hP hk u f g
  exact rowsOnNamedWith r P k hP u f g fits (e:=ends.choose_spec.choose_spec.choose)
    ends.choose_spec.choose_spec.choose_spec row

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshXorRowsTotal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unrestricted termination of the emitted window row command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.XorWindow

open IntegerMultiplication Code Adic Strip Staff Loom Packed

/-- Run the same native command on each actual high-prefix row and collect the
new physical store. Its clock and workspace may depend on every input cell. -/
theorem windowRowsOnNamedTotal {X : Type} (r : Regime X) (P k : X → ℕ) (hP : Realizes r P) (hk : Realizes r k)
    {U : X → Type} (u : (x:X) → Series (U x)) (f g : (x:X) → Input (P x) (k x) (U x))
    {native : Cmd} (row : LocalRowsTotal r P k hP u f g native) :
    ∃ t s, EffectiveBoundedTask.Runs (windowRowsCmd r P k hP hk u f g native) t s
      (fun x => .fork (r.header x) (store (u x) (f x))) (fun x => store (u x) (g x)) := by
  let ends := rowEnds r P k hP hk u f g
  exact rowsOnNamedWithTotal r P k hP u f g (e:=ends.choose_spec.choose_spec.choose)
    ends.choose_spec.choose_spec.choose_spec row

end PhysicalWalsh.XorWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledEffectiveMaskRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniformly generated controlled masks on whole fixed-prefix rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.Effective

open IntegerMultiplication Code Adic Strip Loom Packed NamedPacked Filter CommonRegisters
open PhysicalWalsh.XorWindow MaskRowCommand

/-- Use the same physical framing commands whether or not the low reserve
covers the row program's polynomial setup degree. -/
noncomputable def maskRowFrame {X : Type} (r : Regime X) (P n : X → ℕ)
    (hp : r.Has (tally ∘ P)) (hn : r.Has (tally ∘ n)) {U : X → Type} (u : (x : X) → Series (U x))
    (f g : (x : X) → Input (P x) (n x) (U x)) : Frame where
  apply := windowRowsCmd r P n hp hn u f g
  effective := windowRowsCmd_effective r P n hp hn u f g
  within R := by
    obtain ⟨S,hS,hw⟩ := ((eventually_gt_atTop R).and (windowRowsCmd_within r P n hp hn u f g)).exists
    exact ⟨S,by omega,fun c hc => hw c (RegisterSelect.within_mono hS.le _ hc)⟩

/-- The physical template for a complete controlled mask is fixed before the
rectangle implementation and its exponent are supplied. The row scanner pays
for the actual prefix control vector, with the remaining reserve in the low field. -/
theorem boundedReservedMaskRowsOnTotal {X : Type} {r : Regime X} {l : X → ℕ}
    (A H i : X → ℕ) (hA : r.Has (tally ∘ A)) {U : X → Type} (u : (x : X) → Series (U x))
    (ctrl : (x : X) → Block 2 (A x) → Fin (i x) → Bool)
    (hc : r.Has (tally ∘ extent H (fun _ => 0) i))
    (shape : r.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3*cap (i x) (H x) 0+1)*(32*i x) ≤ 2^width (H x) 0)
    (mask : (fixedRowRegime r A hA).Has fun w => List.ofFn (ctrl w.1 w.2))
    (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → Block 2 (A x + cap (i x) (H x) 0 + cap (i x) (H x) 0) → U x → Bead) :
    let h := extent H (fun _ => 0) i
    let K x := A x + h x + h x
    ∃ t : Template, ∀ c ρ, 0 ≤ ρ → rectContract c ρ →
    (∃ T S : X → ℕ, EffectiveBoundedTask.Runs (t.eval c) T S
      (together r.header (cloth (fun x => line 2 (K x)) u f))
      (cloth (fun x => line 2 (K x)) u (fun x a => f x (flatMask (A x) 0 0 (ctrl x) a)))) ∧
    ∃ D : ℕ, ∀ {Y : Type}
      (pick : Y → X) (B m Q factor : Y → ℕ),
      (∀ y, r.scale (pick y) ≤ Q y) → (∀ y, 0 < m y) →
      (∀ y, l (pick y) = 2^(B y)*m y) → (∀ y, payloadBits D (Q y) ≤ B y) →
      (∀ y, 2*Spindle.modes h (τ := ρ) (pick y) ≤ factor y) → (∀ y, factor y ≤ 2^(A (pick y))) →
      let V y := 2^(K (pick y)+B y)*m y
      EffectiveBoundedTask.Runs (t.eval c) (fun y => V y*(factor y+1)) V
        (together r.header (cloth (fun x => line 2 (K x)) u f) ∘ pick)
        (cloth (fun x => line 2 (K x)) u (fun x a => f x (flatMask (A x) 0 0 (ctrl x) a)) ∘ pick) := by
  intro h K
  let n (x : X) := 0 + h x + 0 + h x + 0
  let view x := prefixRowJoin (A x) 0 (h x) 0 0
  let perm x := flatMask (H := H x) (A x) 0 0 (ctrl x)
  let src x := rowInput (view x) (f x)
  let dst x := rowInput (view x) (f x ∘ perm x)
  have hn : r.Has (tally ∘ n) := by
    have add := (hc.pair hc).ez (Easy.append (X := Unit))
    convert add using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    simp only [Function.comp_apply,n,h,tally,Nat.zero_add,Nat.add_zero,List.replicate_add]
  let frame := maskRowFrame r A n hA hn u src dst
  obtain ⟨t,run⟩ := fixedHighMaskTemplate A H i hA u ctrl hc shape sparse mask z f
  refine ⟨.frame frame t,fun c ρ hρ rect => ?_⟩
  have step : LocalRowsAt r A n hA u src dst l (Spindle.modes h (τ := ρ)) (t.eval c) := by
    have q := run c ρ hρ rect
    change BreezeAt _ _ _ _ _ _ _ at q
    simpa only [LocalRowsAt,src,dst,rowInput_lookup,Function.comp_def,Spindle.modes,h,n,view,perm] using q
  constructor
  · obtain ⟨T,S,all⟩ := windowRowsOnNamedTotal r A n hA hn u src dst (LocalRowsAt.total r A n hA u src step)
    refine ⟨T,S,?_⟩
    change EffectiveBoundedTask.Runs (windowRowsCmd r A n hA hn u src dst (t.eval c)) _ _ _ _
    apply PhysicalWalsh.AgendaOps.conform all (fun _ => rfl) (fun _ => rfl)
    · intro x
      exact congrArg (Tree.fork _) (store_input (u x) (view x) (f x))
    · intro x
      exact store_input (u x) (view x) (f x ∘ perm x)
  · obtain ⟨D,go⟩ := windowRowsOnNamed r A n hA hn u src dst z step
    refine ⟨D,fun {Y} pick B m Q factor scale pos packed low rate high => ?_⟩
    have out := go pick B m Q factor (fun y => (packed y).le) scale pos low rate high
    change EffectiveBoundedTask.Runs (windowRowsCmd r A n hA hn u src dst (t.eval c)) _ _ _ _
    apply PhysicalWalsh.AgendaOps.conform out
    · intro y; simp only [PhysicalWalsh.XorReserve.volume,n,K,Nat.zero_add,Nat.add_zero,Nat.add_assoc]
    · intro y; simp only [PhysicalWalsh.XorReserve.volume,n,K,Nat.zero_add,Nat.add_zero,Nat.add_assoc]
    · intro y
      change Tree.fork _ (store _ (rowInput _ _)) = Tree.fork _ _
      exact congrArg (Tree.fork _) (store_input (u (pick y)) (view (pick y)) (f (pick y)))
    · intro y
      exact store_input (u (pick y)) (view (pick y)) (f (pick y) ∘ perm (pick y))

end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlatSwapSchedule
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded linear-space iteration of supplied two-position exchanges -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Strip
open IntegerMultiplication.Code NearSquareRoot.Space

noncomputable section

/-- Execute the supplied distinct-position swaps head to tail. Only one
intermediate array is parked as the table forest is scanned. -/
theorem boundedFlatSwapKeys {I : Type} (k V : I → ℕ)
    (moves : (i:I) → List (Fin (k i) × Fin (k i)))
    (distinct : ∀ i, ∀ a ∈ moves i, a.1 ≠ a.2)
    (f : (i:I) → Block 2 (k i) → Tree)
    (fileCap : ∀ i, (stripe (line 2 (k i)) (f i)).count ≤ V i)
    (tableCap : ∀ i, (send ((moves i).map (fun a =>
      (tally (k i), tally (max a.1 a.2).val, tally (min a.1 a.2).val)))).count ≤ V i) :
    BoundedTask (fun i => ((moves i).length + 1)*V i) V
      (fun i => .fork (send ((moves i).map (fun a =>
        (tally (k i), tally (max a.1 a.2).val, tally (min a.1 a.2).val))))
        (stripe (line 2 (k i)) (f i)))
      (fun i => stripe (line 2 (k i)) (f i ∘ swapsFlat (moves i))) := by
  let m i := (moves i).length
  let Q := (i:I) × Fin (m i)
  let pair (q:Q) := (moves q.1)[q.2.val]'q.2.isLt
  let fs i j := f i ∘ swapsFlat ((moves i).take j)
  let state i j := stripe (line 2 (k i)) (fs i j)
  have cap i (j:ℕ) : (state i j).count ≤ V i := by
    simpa only [state,fs,stripe_count_perm] using fileCap i
  have different (q:Q) : (pair q).1 ≠ (pair q).2 := distinct q.1 (pair q) (List.getElem_mem _)
  let hi (q:Q) := max (pair q).1 (pair q).2
  let lo (q:Q) := min (pair q).1 (pair q).2
  have ord (q:Q) : lo q < hi q := min_lt_max.mpr (different q)
  have step := flatGateFromPositions (fun q:Q => k q.1) (fun q => V q.1) hi lo ord
    (digitGate Prod.swap) (fun q => fs q.1 q.2.val) (fun q => cap q.1 q.2.val)
  have go := BoundedTask.indexedSweep m
    (fun i j => send (descriptorAt (k i) (moves i) j)) state V V V
    (step.conform (fun _ => rfl) (fun _ => rfl) (fun q => by
      rw [descriptor_exact (moves q.1) q.2]; rfl) (fun q => by
      dsimp only [state,fs]
      rw [List.take_succ_eq_append_getElem q.2.isLt,swapsFlat_append]
      apply congrArg _
      funext a
      change f q.1 (swapsFlat _ (flatGateAt (hi q) (lo q) (ord q) (digitGate Prod.swap) a)) =
        f q.1 (swapsFlat _ (swapFlat (pair q) a))
      rw [swapFlat_of_ne _ (different q)]))
    (fun i => (descriptor_forest (moves i)) ▸ tableCap i) (fun i j _ => cap i j)
  have bounded := go.bound (time' := fun i => ((moves i).length+1)*V i) (space' := V) 1 2
    (fun i => by simp [m,Nat.add_mul]) (fun i => by omega)
  exact bounded.conform (fun _ => rfl) (fun _ => rfl)
    (fun i => by rw [descriptor_forest]; rfl)
    (fun i => by simp only [state,fs,m,List.take_length])

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledFlatSwapList
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing a list of flat-address position exchanges from one compact table -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Strip
open IntegerMultiplication.Code NearSquareRoot.Space

noncomputable section

/-- A shared address width followed by pairs of unary bit positions suffices for both
directions. The number of pairs can vary, including the empty table. -/
theorem boundedFlatSwaps (backwards : Bool) {I : Type} (k V : I → ℕ)
    (moves : (i:I) → List (Fin (k i) × Fin (k i)))
    (distinct : ∀ i, ∀ a ∈ moves i, a.1 ≠ a.2)
    (D : ℕ) (hlen : ∀ i, (moves i).length ≤ D*(k i+1))
    (f : (i:I) → Block 2 (k i) → Tree)
    (inputCap : ∀ i, (stripe (line 2 (k i)) (f i)).count ≤ V i) :
    BoundedTask (fun i => ((moves i).length+1)*V i) V
      (fun i => .fork (send (flatSwapInput (k i) (moves i))) (stripe (line 2 (k i)) (f i)))
      (fun i => stripe (line 2 (k i)) (f i ∘ swapsFlat (if backwards then (moves i).reverse else moves i))) := by
  let active (i:I) := if backwards then (moves i).reverse else moves i
  have lengthEq i : (active i).length = (moves i).length := by cases backwards <;> simp [active]
  have hdis i : ∀ p ∈ active i, p.1 ≠ p.2 := by
    cases backwards <;> simpa [active] using distinct i
  have area i : 2^(k i) ≤ V i := by
    have hc := inputCap i
    rw [stripe,Task.forest_count,Series.card,lineSize] at hc
    omega
  obtain ⟨C,hC⟩ := flatSwapKeys_cap D
  let vol i := (C+1)*V i
  have fileCap i : (stripe (line 2 (k i)) (f i)).count ≤ vol i :=
    (inputCap i).trans (Nat.le_mul_of_pos_left _ (by omega))
  have forestCap i : (send (flatSwapKeys (k i) (active i))).count ≤ vol i := by
    exact (hC _ _ ((lengthEq i) ▸ hlen i)).trans
      ((Nat.mul_le_mul_left _ (area i)).trans (Nat.mul_le_mul_right _ (by omega)))
  have run := boundedFlatSwapKeys k vol active hdis f fileCap (fun i => by
    simpa only [flatSwapKeys,Fin.coe_max,Fin.coe_min] using forestCap i)
  have step := run.bound (time' := fun i => ((moves i).length+1)*V i) (space' := V)
    (C+1) (C+1) (fun i => by dsimp only [vol]; rw [lengthEq]; nlinarith) (fun i => by dsimp [vol] <;> nlinarith)
  let data i := stripe (line 2 (k i)) (f i)
  have prep : BoundedTask V V (fun i => .fork (send (flatSwapInput (k i) (moves i))) (data i))
      (fun i => .fork (send (flatSwapKeys (k i) (active i))) (data i)) := by
    cases backwards
    · exact prepareFlatSwapList k moves V data D hlen area inputCap
    · exact prepareFlatSwapListReverse k moves V data D hlen area inputCap
  have step' := step.conform (fun _ => rfl) (fun _ => rfl)
    (input' := fun i => .fork (send (flatSwapKeys (k i) (active i))) (data i))
    (fun i => by simp only [flatSwapKeys,Fin.coe_max,Fin.coe_min,data]) (fun _ => rfl)
  exact (prep.compose step').bound 2 1 (fun i => by
    have hsmall : V i ≤ ((moves i).length+1)*V i := Nat.le_mul_of_pos_left _ (by omega)
    omega) (fun i => by simp)

end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveSmallRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform elementary routing at bounded address width -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveSmall

open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code
open IntegerMultiplication.Strip NearSquareRoot.Space

noncomputable section

/-- Compile and execute both reflection matchings using one command for all
address widths. Its clock counts all elementary exchanges. -/
theorem boundedRunAllWidths {I : Type} {r : Regime I} (k V : I → ℕ)
    (p : ∀ i, Equiv.Perm (Fin (k i)))
    (f : ∀ i, Block 2 (k i) → Tree)
    (inputCap : ∀ i, (stripe (line 2 (k i)) (f i)).count ≤ V i)
    (scale : ∀ i, r.scale i ≤ k i) (tableHeader : r.Has fun i => Reflections.table (p i)) :
    BoundedTask (fun i => (2*k i+2)*V i) V
      (fun i => .fork (r.header i) (stripe (line 2 (k i)) (f i)))
      (fun i => stripe (line 2 (k i)) (f i ∘ flatBitPullback (p i))) := by
  have area (i : I) : 2^(k i) ≤ V i := by
    have h := inputCap i
    rw [stripe, Task.forest_count, Series.card, lineSize] at h
    omega
  have keys : r.Has (fun i => flatSwapInput (k i) (fullMoves (p i))) := by
    simpa only [fullHeader_spec] using tableHeader.thenDo poly_fullHeader
  have hh := keys.cooked (ReserveStage.ripeOfWidth scale area)
  have volume : Volume (fun i => (V i : ℝ)) (fun i => stripe (line 2 (k i)) (f i)) :=
    ⟨1,fun i => by simpa only [Nat.cast_one, one_mul] using Nat.cast_le.mpr (inputCap i)⟩
  have prep := boundedOfCarries (hh.first volume)
  have run := boundedFlatSwaps true k V (fun i => fullMoves (p i)) (fun i => fullMoves_distinct (p i))
    2 (fun i => by have := fullMoves_length (p i); omega) f inputCap
  have correct i : swapsFlat (fullMoves (p i)).reverse = flatBitPullback (p i) := by
    apply eq_flatBitPullback
    intro y j
    rw [swapsFlat_reverse_prefixBit, fullMoves_value]
  have done := (prep.compose run).conform (output' := fun i => stripe (line 2 (k i)) (f i ∘ flatBitPullback (p i)))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => by simp only [ite_true, if_true, correct i])
  apply done.mono _ (fun i => by simp)
  intro i
  calc
    _ = ((fullMoves (p i)).length+2)*V i := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right (fullMoves_length (p i)) 2)

end
end Controlled.ReserveSmall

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

noncomputable abbrev Data (s : TableShape) := Block 2 s.k → Fin s.width → Bead
noncomputable def packet (s : TableShape) (f : s.Data) := stripe (line 2 s.k) (fun a => stripe (Series.natural s.width) (send ∘ f a))

end TableShape

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveCutoff
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single position-routing command across the finite width cutoff -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReserveSmall

open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code
open IntegerMultiplication.Strip IntegerMultiplication.Loom NearSquareRoot.Space

noncomputable section

/-- For positive bead records the encoded cloth fits in a fixed multiple of the
bit volume, uniformly over all address widths. -/
theorem beadClothCap {I : Type} {U : I → Type} (k w : I → ℕ) (u : (i : I) → Series (U i))
    (f : (i : I) → Block 2 (k i) → U i → Bead)
    (pos : ∀ i, 0 < w i) (width : ∀ i, (u i).count ≤ w i) (i : I) :
    (cloth (fun i => line 2 (k i)) u f i).count ≤ 5*(2^(k i)*w i) := by
  have low (z) : (strip (u i) (f i z)).count ≤ 2*w i+1 :=
    (bulk (u i) (f i z)).trans (by have := width i; omega)
  have cap := stripe_size (line 2 (k i)) (fun z => strip (u i) (f i z)) _ low
  rw [lineSize] at cap
  change (stripe _ _).count ≤ _
  refine cap.trans ?_
  have hp : 1 ≤ 2^(k i) := Nat.two_pow_pos _
  have vol : 2^(k i) ≤ 2^(k i)*w i := Nat.le_mul_of_pos_right _ (pos i)
  nlinarith only [hp, vol]

end
end Controlled.ReserveSmall

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshParamLiterals
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing a physical Walsh command to two fixed parameters

The emitted prefix pushes the unary base and branching factor in register
zero and pairs them with the untouched run-time input. The cost constant
may depend on those two literals. All parameter choices use the same register
names as the joint interpreter together with register zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.ParamLiterals

open IntegerMultiplication Code CommonRegisters GeneratorSyntax EffectiveBoundedTask

noncomputable def literal (A W : ℕ) : Tree := send (tally A,tally W)

noncomputable def command (A W : ℕ) (core : Cmd) : Cmd :=
  PhysicalWalshCompile.withLiteral (literal A W) core

theorem effective (core : Cmd) : Effective ltr (fun p : ℕ×ℕ => command p.1 p.2 core) := by
  have a : Effective ltr (fun p : ℕ×ℕ => Task.prepare 0 (send (tally p.1))) := PhysicalWalshCompile.effective_tally_prepare.comp (Computable.fst (α := ℕ) (β := ℕ))
  have w : Effective ltr (fun p : ℕ×ℕ => Task.prepare 0 (send (tally p.2))) := PhysicalWalshCompile.effective_tally_prepare.comp (Computable.snd (α := ℕ) (β := ℕ))
  have fork := w.join (a.join (effective_const ltr (pack 0)))
  exact (fork.join (effective_const ltr (pack 0))).join (effective_const ltr core)

theorem within {R : ℕ} {core : Cmd} (Rpos : 0 < R) (h : Within R core) (A W : ℕ) :
    Within R (command A W core) :=
  ⟨⟨(RegisterWitness.prepare_within _).mpr Rpos,Rpos⟩,h⟩

end PhysicalWalsh.ParamLiterals

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandCutoff
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A named width guard for the position commands

The cutoff is emitted as a unary literal. The fixed comparison command reads
the actual table length and retains the original table and data for the
selected branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.Space
open CommonRegisters GeneratorSyntax EffectiveBoundedTask Filter
open Reflections (Table table)

noncomputable section

theorem effective_test {P : Type} [Primcodable P] {K : P → ℕ}
    (core : Cmd) (hk : Computable K) :
    Effective ltr (fun p => PhysicalWalsh.ParamLiterals.command (K p) 0 core) :=
  reindex (fun v : ℕ × ℕ => PhysicalWalsh.ParamLiterals.command v.1 v.2 core)
    (fun p => (K p,0)) (PhysicalWalsh.ParamLiterals.effective core) (hk.pair (Computable.const 0))

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named four-stage position program

Each physical stage consumes, in order, the innermost forward swap-list key,
the middle table and both geometry widths, and the inverse swap-list key.
The command emitter parks exactly the headers of the later stages.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.Space
open CommonRegisters GeneratorSyntax EffectiveBoundedTask KernelEffectiveFamily

variable {k lo hi : ℕ}

noncomputable def swapKey (s : ReserveStage k lo hi) : Tree := send (flatSwapInput k s.moves)

noncomputable def middleKey (s : ReserveStage k lo hi) : Tree :=
  send (tally hi,tally (k-lo-hi),tally lo,Reflections.table s.inner)

noncomputable def shell (s : ReserveStage k lo hi) (v : Tree) : Tree :=
  .fork (swapKey s) (.fork (middleKey s) (.fork (swapKey s) v))

variable {I : Type} {t v : I → ℕ} {src dst : I → Tree}

theorem park_runs {c : Cmd} (h : EffectiveBoundedTask.Runs c t v src dst) (spect : I → Tree)
    (room : ∀ i, v i ≤ t i) (C : ℕ) (hC : ∀ i, (spect i).count ≤ C*(v i+1)) :
    EffectiveBoundedTask.Runs (rightCmd c) t v
      (fun i => .fork (spect i) (src i)) (fun i => .fork (spect i) (dst i)) := by
  have right : EffectiveBoundedTask.Runs (rightCmd c) (fun i => (spect i).count+t i)
      (fun i => v i+(spect i).count) _ _ :=
    (
        Exists.intro (Classical.choose h + 100)
          fun (i : I) (env : Env) (r : Deck) (base : ℕ) (hr : ∀ (j : ℕ), (letters r j).length ≤ base) =>
          let z := spect i;
          let subcap := base + z.count + Classical.choose h * (v i + 1);
          let depth := (Classical.choose h + 100) * (v i + z.count + 1);
          let cap := base + depth;
          have sub :=
            Classical.choose_spec h i env (pile 1 z r) (base + z.count)
              (DeckCap.pile
                (have this := hr;
                this)
                1 z);
          id
            (fun
                (sub :
                  BoundedFits env c (pile 0 (src i) (pile 1 z r)) (pile 0 (dst i) (pile 1 z r)) (Classical.choose h * (t i + 1))
                    subcap (Classical.choose h * (v i + 1))) =>
              have run := (Exists.choose_spec sub).right;
              have initial := BoundedRun.start run;
              have finalCap := BoundedRun.finish run;
              have inputCap := initial;
              have outputCap := finalCap;
              have movedCap :=
                DeckCap.pile
                  (DeckCap.unpile
                    (Eq.mp
                      (congrArg (fun (_a : Deck) => DeckCap subcap _a)
                        (pile_comm 0 (src i) r 1 z ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                      inputCap))
                  0 z;
              have backCap :=
                DeckCap.pile
                  (DeckCap.unpile
                    (Eq.mp
                      (congrArg (fun (_a : Deck) => DeckCap subcap _a)
                        (pile_comm 0 (dst i) r 1 z ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                      outputCap))
                  0 z;
              have room :=
                id
                  (Eq.mpr
                    (id
                      (congr
                        (congrArg LE.le
                          (congrFun'
                            (congrArg HAdd.hAdd
                              (congrFun'
                                (congrArg HAdd.hAdd
                                  (congrFun'
                                    (congrArg HAdd.hAdd
                                      (congrArg (HAdd.hAdd (base + z.count))
                                        (Eq.trans (Nat.mul_add (Classical.choose h) (v i) 1)
                                          (congrArg (HAdd.hAdd (Classical.choose h * v i))
                                            (Nat.mul_one (Classical.choose h))))))
                                    z.count))
                                (42 * z.count)))
                            1))
                        (congrArg (HAdd.hAdd base)
                          (Eq.trans (Nat.mul_add (Classical.choose h + 100) (v i + z.count) 1)
                            (congr
                              (congrArg HAdd.hAdd
                                (Eq.trans (Nat.mul_add (Classical.choose h + 100) (v i) z.count)
                                  (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose h) 100 (v i)))
                                    (Nat.add_mul (Classical.choose h) 100 z.count))))
                              (Nat.mul_one (Classical.choose h + 100)))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : base + z.count + (Classical.choose h * v i + Classical.choose h) + z.count + 42 * z.count + 1 ≤ base + (Classical.choose h * v i + 100 * v i + (Classical.choose h * z.count + 100 * z.count) + (Classical.choose h + 100)))));
              have hrmove :=
                id
                  (Eq.mpr
                    (id
                      (congrArg (LE.le (42 * z.count + 1))
                        (Eq.trans (Nat.mul_add (Classical.choose h + 100) (v i + z.count) 1)
                          (congr
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose h + 100) (v i) z.count)
                                (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose h) 100 (v i)))
                                  (Nat.add_mul (Classical.choose h) 100 z.count))))
                            (Nat.mul_one (Classical.choose h + 100))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * z.count + 1 ≤ Classical.choose h * v i + 100 * v i + (Classical.choose h * z.count + 100 * z.count) + (Classical.choose h + 100))));
              have hrsub :=
                id
                  (Eq.mpr
                    (id
                      (congr
                        (congrArg LE.le
                          (congrFun'
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose h) (v i) 1)
                                (congrArg (HAdd.hAdd (Classical.choose h * v i)) (Nat.mul_one (Classical.choose h)))))
                            1))
                        (Eq.trans (Nat.mul_add (Classical.choose h + 100) (v i + z.count) 1)
                          (congr
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose h + 100) (v i) z.count)
                                (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose h) 100 (v i)))
                                  (Nat.add_mul (Classical.choose h) 100 z.count))))
                            (Nat.mul_one (Classical.choose h + 100))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose h * v i + Classical.choose h + 1 ≤ Classical.choose h * v i + 100 * v i + (Classical.choose h * z.count + 100 * z.count) + (Classical.choose h + 100))));
              have out :=
                BoundedFits.move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) z env (pile 0 (src i) r)
                  movedCap
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → subcap + z.count + 42 * z.count ≤ cap)
                    room)
                  le_rfl;
              have back :=
                BoundedFits.move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) z env (pile 0 (dst i) r)
                  (Eq.mp
                    (congrArg (fun (_a : Deck) => DeckCap subcap _a)
                      (pile_comm 0 (dst i) r 1 z ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                    outputCap)
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose h * (v i + 1) + 1 ≤ depth → subcap + 42 * z.count ≤ cap)
                    room hrsub)
                  le_rfl;
              have last :=
                BoundedFits.pack z (dst i) r 0 env
                  (DeckCap.mono (DeckCap.coverFork backCap)
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose h * (v i + 1) + 1 ≤ depth → subcap + z.count + 1 ≤ cap)
                      room hrsub));
              have first :=
                BoundedFits.mono sub le_rfl
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose h * (v i + 1) + 1 ≤ depth → subcap ≤ cap) room
                    hrsub)
                  le_rfl;
              have joined :=
                BoundedFits.join
                  (Eq.mp
                    (congrArg
                      (fun (_a : Deck) =>
                        BoundedFits env (move 0 1 2) (pile 0 z (pile 0 (src i) r)) _a (42 * z.count) cap (42 * z.count))
                      (pile_comm 1 z r 0 (src i) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                    out)
                  (BoundedFits.join first
                    (BoundedFits.join
                      (Eq.mp
                        (congrArg
                          (fun (_a : Deck) =>
                            BoundedFits env (move 1 0 2) _a (pile 0 z (pile 0 (dst i) r)) (42 * z.count) cap (42 * z.count))
                          (pile_comm 1 z r 0 (dst i) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                        back)
                      last hrmove)
                    hrsub)
                  hrmove;
              have all :=
                BoundedFits.pair joined
                  (DeckCap.mono (DeckCap.coverFork movedCap)
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose h * (v i + 1) + 1 ≤ depth → subcap + z.count + 1 ≤ cap)
                      room hrsub))
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose h * (v i + 1) + 1 ≤ depth → 1 ≤ depth) hrsub);
              BoundedFits.mono all
                (id
                  (Eq.mpr
                    (id
                      (congr
                        (congrArg LE.le
                          (congrFun'
                            (congrArg HAdd.hAdd
                              (congrFun'
                                (congrArg HAdd.hAdd
                                  (congrArg (HAdd.hAdd (42 * (spect i).count))
                                    (congrFun'
                                      (congrArg HAdd.hAdd
                                        (congrFun'
                                          (congrArg HAdd.hAdd
                                            (Eq.trans (Nat.mul_add (Classical.choose h) (t i) 1)
                                              (congrArg (HAdd.hAdd (Classical.choose h * t i))
                                                (Nat.mul_one (Classical.choose h)))))
                                          (42 * (spect i).count + 1 + 2)))
                                      2)))
                                2))
                            4))
                        (Eq.trans (Nat.mul_add (Classical.choose h + 100) ((spect i).count + t i) 1)
                          (congr
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose h + 100) (spect i).count (t i))
                                (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose h) 100 (spect i).count))
                                  (Nat.add_mul (Classical.choose h) 100 (t i)))))
                            (Nat.mul_one (Classical.choose h + 100))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * (spect i).count + (Classical.choose h * t i + Classical.choose h + (42 * (spect i).count + 1 + 2) + 2) + 2 + 4 ≤ Classical.choose h * (spect i).count + 100 * (spect i).count + (Classical.choose h * t i + 100 * t i) + (Classical.choose h + 100)))))
                le_rfl le_rfl)
            sub)
  apply right.bound (C+1) (C+1)
  · intro i
    have : (spect i).count ≤ C*(t i+1) := (hC i).trans (Nat.mul_le_mul_left C (Nat.succ_le_succ (room i)))
    rw [Nat.succ_mul]; omega
  · intro i
    have := hC i
    rw [Nat.succ_mul]; omega

variable {K L H : I → ℕ}

/-- The single constant for a parked key can absorb polynomial-width tables
even when successive candidates choose different packed payloads. -/
noncomputable def KeyBound (s : (i : I) → ReserveStage (K i) (L i) (H i)) (v : I → ℕ) : Prop :=
  ∃ C : ℕ, ∀ i, (swapKey (s i)).count ≤ C*(v i+1) ∧ (middleKey (s i)).count ≤ C*(v i+1)

theorem stage_runs {a b c : Cmd} (s : (i : I) → ReserveStage (K i) (L i) (H i))
    (room : ∀ i, v i ≤ t i) (keys : KeyBound s v) {d₁ d₂ : I → Tree}
    (forward : EffectiveBoundedTask.Runs a t v (fun i => .fork (swapKey (s i)) (src i)) d₁)
    (middle : EffectiveBoundedTask.Runs b t v (fun i => .fork (middleKey (s i)) (d₁ i)) d₂)
    (back : EffectiveBoundedTask.Runs c t v (fun i => .fork (swapKey (s i)) (d₂ i)) dst) :
    EffectiveBoundedTask.Runs (stageCmd a b c) t v (fun i => shell (s i) (src i)) dst := by
  obtain ⟨C,cap⟩ := keys
  have f := park_runs (park_runs forward _ room C (fun i => (cap i).2)) _ room C (fun i => (cap i).1)
  have m := park_runs middle _ room C (fun i => (cap i).1)
  exact (f.sequence m).sequence back

theorem under_runs {c : Cmd} (s : (i : I) → ReserveStage (K i) (L i) (H i))
    (h : EffectiveBoundedTask.Runs c t v src dst) (room : ∀ i, v i ≤ t i) (keys : KeyBound s v) :
    EffectiveBoundedTask.Runs (underCmd c) t v (fun i => shell (s i) (src i))
      (fun i => shell (s i) (dst i)) := by
  obtain ⟨C,cap⟩ := keys
  exact park_runs (park_runs (park_runs h _ room C (fun i => (cap i).1)) _ room C
    (fun i => (cap i).2)) _ room C (fun i => (cap i).1)

noncomputable def fullShell (s : (j : Fin 4) → ReserveStage k lo hi) (v : Tree) : Tree :=
  shell (s 3) (shell (s 2) (shell (s 1) (shell (s 0) v)))

theorem four_runs {row : Cmd} (s : (j : Fin 4) → (i : I) → ReserveStage (K i) (L i) (H i))
    (state : Fin 5 → I → Tree) (room : ∀ i, v i ≤ t i) (keys : ∀ j, KeyBound (s j) v)
    (step : ∀ j : Fin 4, EffectiveBoundedTask.Runs row t v
      (fun i => shell (s j i) (state j.castSucc i)) (state j.succ)) :
    EffectiveBoundedTask.Runs (fourCmd row) t v
      (fun i => fullShell (fun j => s j i) (state 0 i)) (state 4) := by
  have a := under_runs (s 3) (under_runs (s 2) (under_runs (s 1) (step 0) room (keys 1)) room (keys 2))
    room (keys 3)
  have b := under_runs (s 3) (under_runs (s 2) (step 1) room (keys 2)) room (keys 3)
  have c := under_runs (s 3) (step 2) room (keys 3)
  exact ((a.sequence b).sequence c).sequence (step 3)

end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandPrepare
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the twelve keys of the four-stage position command

A single bounded command accepts the unary reserve widths and permutation
table next to an arbitrary data tree. It leaves the stage headers nested in
the order in which the four framed commands consume them.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open NearSquareRoot.Space NearSquareRoot.CommonRegisters NearSquareRoot.GeneratorSyntax
open Reflections (Table table)

noncomputable section

noncomputable def PreCase.source (x : PreCase) : Tree := send (tally x.lo,tally x.hi,table x.perm)

noncomputable def PreCase.input (x : PreCase) : Tree := .fork x.source x.data

noncomputable def PreCase.output (x : PreCase) : Tree :=
  fullShell x.stage x.data

noncomputable def prepareRegime : Regime PreCase where
  scale := PreCase.k
  header := PreCase.source
  gauge := by
    refine ⟨2,8,?_⟩
    intro x
    change size (tally x.lo,tally x.hi,table x.perm) ≤ _
    simp only [size_prod,size_tally,tally_length]
    have h := x.cap
    have small : x.lo+x.hi ≤ x.k := by omega
    have ht := Reflections.table_size x.perm
    nlinarith

theorem tableWidth {I : Type} {r : Regime I} {n : I → ℕ} (p : ∀ i, Equiv.Perm (Fin (n i)))
    (h : r.Has fun i => table (p i)) : r.Has fun i => tally (n i) := by
  have v := h.ez (Easy.ruler Easy.identity)
  have eq i : ruler (table (p i)) = tally (n i) := by
    rw [← recover_tally (ruler _), ruler_length]
    simp [Reflections.table]
  simpa only [id_eq, eq] using v

attribute [local irreducible] ReserveProgram.atStage ReserveStage.four Reflections.table

theorem preparedKeys (j : Fin 4) :
    Carries (fun x : PreCase => (x.V : ℝ)) PreCase.source (fun x => swapKey (x.stage j)) ∧
    Carries (fun x : PreCase => (x.V : ℝ)) PreCase.source (fun x => middleKey (x.stage j)) := by
  have source : prepareRegime.Has (fun x => (tally x.lo,tally x.hi,table x.perm)) := Regime.self
  have lo := source.ez Easy.fst
  have hi := (source.ez Easy.snd).ez Easy.fst
  have tab := (source.ez Easy.snd).ez Easy.snd
  have all := ReserveProgram.compiler_uniform PreCase.k PreCase.lo PreCase.hi PreCase.perm PreCase.cap lo hi tab
  have desc : prepareRegime.Has (fun x => ReserveProgram.encode (x.stage j)) :=
    ReserveProgram.atStage_uniform (r := prepareRegime) PreCase.perm PreCase.cap all j
  have inner : prepareRegime.Has (fun x => table (x.stage j).inner) := desc.ez Easy.snd
  have sk : prepareRegime.Has (fun x => flatSwapInput x.k (x.stage j).moves) :=
    (tableWidth PreCase.perm tab).pair (desc.ez Easy.fst)
  have mk := hi.pair ((tableWidth (fun x => (x.stage j).inner) inner).pair (lo.pair inner))
  have ripe := ReserveStage.ripeOfWidth (r := prepareRegime) (k := PreCase.k)
    (V := PreCase.V) (fun _ => le_rfl) PreCase.array
  exact ⟨sk.cooked ripe, mk.cooked ripe⟩

/-- A uniform constant bounds every stored header on every runtime geometry. -/
theorem keys_count : ∃ C : ℕ, ∀ (x : PreCase) (j : Fin 4),
    (send (flatSwapInput x.k (x.stage j).moves)).count ≤ C*x.V ∧
    (send (tally x.hi,tally (x.k-x.lo-x.hi),tally x.lo,table (x.stage j).inner)).count ≤ C*x.V := by
  have bound (j : Fin 4) : ∃ C : ℕ, ∀ x : PreCase,
      (swapKey (x.stage j)).count + (middleKey (x.stage j)).count + 1 ≤ C*x.V := by
    obtain ⟨C,h⟩ := ((preparedKeys j).1.twice (preparedKeys j).2).out
    refine ⟨C,fun x => ?_⟩
    have hh := h x
    change (((swapKey (x.stage j)).count + (middleKey (x.stage j)).count + 1 : ℕ) : ℝ) ≤ C * (x.V : ℝ) at hh
    exact_mod_cast hh
  choose c hc using bound
  refine ⟨∑ j, c j,fun x j => ?_⟩
  have h := (hc j x).trans (Nat.mul_le_mul_right x.V (Finset.single_le_sum
    (f := c) (fun t _ => Nat.zero_le (c t)) (Finset.mem_univ j)))
  change (swapKey (x.stage j)).count ≤ _ ∧ (middleKey (x.stage j)).count ≤ _
  omega

theorem keyBound_on {I : Type} (select : I → PreCase) (j : Fin 4) :
    KeyBound (fun t => (select t).stage j) (PreCase.V ∘ select) := by
  obtain ⟨C,h⟩ := keys_count
  refine ⟨C,fun t => ?_⟩
  have s := h (select t) j
  have widen := Nat.mul_le_mul_left C (Nat.le_succ (select t).V)
  exact ⟨s.1.trans widen, s.2.trans widen⟩

theorem prepareTask : BoundedTask PreCase.V PreCase.V PreCase.input PreCase.output := by
  let w x := ((x : PreCase).V : ℝ)
  have base := (preparedKeys 0).1
  have vol : Volume w PreCase.data :=
    ⟨1,fun x => by simpa only [Nat.cast_one,one_mul] using Nat.cast_le.mpr x.fits⟩
  have source : Carries w PreCase.input PreCase.source := Carries.dropRight base.budget base.small vol
  have data : Carries w PreCase.input PreCase.data := Carries.dropLeft base.budget base.small vol
  have stage (j : Fin 4) {p : PreCase → Tree} (h : Carries w PreCase.input p) :
      Carries w PreCase.input (fun x => shell (x.stage j) (p x)) := by
    have get := source.chain (preparedKeys j).1
    exact get.twice ((source.chain (preparedKeys j).2).twice (get.twice h))
  exact boundedOfCarries (stage 3 (stage 2 (stage 1 (stage 0 data))))

noncomputable def prepareCmd : Cmd := prepareTask.choose

theorem prepare_runs : EffectiveBoundedTask.Runs prepareCmd PreCase.V PreCase.V PreCase.input PreCase.output :=
  prepareTask.choose_spec

theorem prepare_within : ∀ᶠ R : ℕ in Filter.atTop, Within R prepareCmd :=
  RegisterSelect.within_eventually _

theorem prepare_effective {J : Type} [Primcodable J] : Effective ltr (fun _ : J => prepareCmd) :=
  effective_const _ _

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandSwaps
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

noncomputable def SwapCase.input (x : SwapCase) : Tree :=
  .fork (send (flatSwapInput x.k x.moves)) (stripe (line 2 x.k) x.records)

noncomputable def SwapCase.output (backwards : Bool) (x : SwapCase) : Tree :=
  stripe (line 2 x.k) (x.records ∘ swapsFlat (if backwards then x.moves.reverse else x.moves))

theorem swapTask (backwards : Bool) :
    BoundedTask SwapCase.cost SwapCase.V SwapCase.input (SwapCase.output backwards) :=
  boundedFlatSwaps backwards SwapCase.k SwapCase.V SwapCase.moves SwapCase.distinct 1
    (fun x => by have := x.length_le; omega) SwapCase.records SwapCase.fits

noncomputable def swapCmd (backwards : Bool) : Cmd := (swapTask backwards).choose

theorem swap_all_runs (backwards : Bool) :
    Runs (swapCmd backwards) SwapCase.cost SwapCase.V SwapCase.input (SwapCase.output backwards) :=
  (swapTask backwards).choose_spec

theorem swap_runs (backwards : Bool) {I : Type} (k V : I → ℕ)
    (moves : (i : I) → List (Fin (k i) × Fin (k i)))
    (distinct : ∀ i, ∀ p ∈ moves i, p.1 ≠ p.2) (length_le : ∀ i, (moves i).length ≤ k i)
    (f : (i : I) → Block 2 (k i) → Tree)
    (fits : ∀ i, (stripe (line 2 (k i)) (f i)).count ≤ V i) :
    Runs (swapCmd backwards) (fun i => ((moves i).length+1)*V i) V
      (fun i => .fork (send (flatSwapInput (k i) (moves i))) (stripe (line 2 (k i)) (f i)))
      (fun i => stripe (line 2 (k i)) (f i ∘ swapsFlat (if backwards then (moves i).reverse else moves i))) :=
  (swap_all_runs backwards).on (fun i => ⟨k i,V i,moves i,distinct i,length_le i,f i,fits i⟩)

/-- Both fixed commands use one common finite set of registers. -/
theorem swap_within : ∀ᶠ R : ℕ in atTop, ∀ backwards, Within R (swapCmd backwards) := by
  filter_upwards [RegisterSelect.within_eventually (swapCmd false),
    RegisterSelect.within_eventually (swapCmd true)] with R f t b
  cases b <;> assumption

theorem swap_effective_const {J : Type} [Primcodable J] (backwards : Bool) :
    Effective ltr (fun _ : J => swapCmd backwards) := effective_const _ _

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionWindowRow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A uniform physical permutation of the interior bits of one row -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Adic IntegerMultiplication.Loom PositionProgram
noncomputable section

/-- One universal row instance. The record data never appears in its header. -/
structure Window where
  k : ℕ
  lo : ℕ
  hi : ℕ
  w : ℕ
  pos : 0 < w
  fit : lo + hi ≤ k
  perm : Equiv.Perm (Fin (k-lo-hi))
  record : Block 2 k → Fin w → Bead

namespace Window

noncomputable def mid (x : Window) := x.k-x.lo-x.hi

noncomputable def header (x : Window) :=
  (tally x.hi, tally x.mid, tally x.lo, Reflections.table x.perm)

noncomputable def regime : Regime Window where
  scale := k
  header x := send (header x)
  gauge := by
    refine ⟨2,13,fun x => ?_⟩
    change size (header x) ≤ _
    simp only [header,size_prod,size_tally,tally_length]
    have ht := Reflections.table_size x.perm
    have fit := x.fit
    have hm : x.mid ≤ x.k := by unfold mid; omega
    have e : 2*(x.mid+1)^2 ≤ 2*(x.k+1)^2 := by gcongr
    change size (Reflections.table x.perm) ≤ 2*(x.mid+1)^2 at ht
    nlinarith

theorem hasHeader : regime.Has header := regime.self

theorem hasHi : regime.Has (tally ∘ hi) := hasHeader.ez Easy.fst
theorem hasMid : regime.Has (tally ∘ mid) := hasHeader.ez (Easy.snd.compose Easy.fst)
theorem hasLo : regime.Has (tally ∘ lo) := hasHeader.ez (Easy.snd.compose (Easy.snd.compose Easy.fst))

theorem hasPerm : regime.Has (fun x => Reflections.table x.perm) :=
  hasHeader.ez (Easy.snd.compose (Easy.snd.compose Easy.snd))

noncomputable def outer (x : Window) : Adopt ((line 2 x.hi).cart (line 2 (x.mid+x.lo))) (line 2 x.k) :=
  prefixView (by have := x.fit; unfold mid; omega)

noncomputable def routed (x : Window) : Equiv.Perm (Block 2 x.k) :=
  ReserveTile.lift x.fit (flatBitPullback x.perm)

noncomputable abbrev Row := (x : Window) × Block 2 x.hi
noncomputable abbrev rowRegime := fixedRowRegime regime hi hasHi

noncomputable def src (z : Row) (b : Block 2 (z.1.mid+z.1.lo)) : Fin z.1.w → Bead :=
  z.1.record ((outer z.1).cast (z.2,b))

noncomputable def dst (z : Row) (b : Block 2 (z.1.mid+z.1.lo)) : Fin z.1.w → Bead :=
  z.1.record (routed z.1 ((outer z.1).cast (z.2,b)))

noncomputable def natural (z : Row) := Series.natural z.1.w

end Window
end
end Controlled.PositionRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandLow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed commands for low packing around a generated middle permutation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.RowCommandLow
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Loom
open IntegerMultiplication.Strip NearSquareRoot.Space CommonRegisters GeneratorSyntax
open PositionProgram Window

noncomputable section

noncomputable abbrev rowVolume (z : Window.Row) := 2^z.1.mid * (2^z.1.lo * z.1.w)

noncomputable abbrev rawIn := ReservePack.raw Window.natural (fun z : Window.Row => z.1.mid) (fun z => z.1.lo) Window.src
noncomputable abbrev input := together Window.rowRegime.header rawIn
noncomputable abbrev saved := ReservePack.restoreRulers Window.natural (fun z : Window.Row => z.1.mid) (fun z => z.1.lo)
noncomputable abbrev groupedIn := ReservePack.grouped Window.natural (fun z : Window.Row => z.1.mid) (fun z => z.1.lo) Window.src
noncomputable abbrev groupedOut := ReservePack.grouped Window.natural (fun z : Window.Row => z.1.mid) (fun z => z.1.lo) Window.dst
noncomputable abbrev middleInput := together (fun z : Window.Row => send (Reflections.table z.1.perm.symm)) groupedIn
noncomputable abbrev output := ReservePack.raw Window.natural (fun z : Window.Row => z.1.mid) (fun z => z.1.lo) Window.dst

/-- Before the low reserve pays for the header, each middle record carries
a polynomial overhead in the full address width. -/
noncomputable def preClock (d : ℕ) (z : Window.Row) :=
  2^z.1.mid * (2^z.1.lo*z.1.w+(z.1.k+1)^d)

theorem preBound : ∃ d : ℕ,
    BoundedTask (preClock d) (preClock d) input (together saved middleInput) := by
  have hm := fixedRowGlobal Window.hi Window.hasHi Window.hasMid
  have hb := fixedRowGlobal Window.hi Window.hasHi Window.hasLo
  have inv := ReserveProgram.inverseTable_has (fun x : Window => x.perm) Window.hasPerm
  have hh := fixedRowGlobal Window.hi Window.hasHi inv
  have live := ReservePack.raw_alive (r := Window.rowRegime) Window.natural (fun z : Window.Row => z.1.mid)
    (fun z => z.1.lo) Window.src (fun z => z.1.w) (fun z => z.1.pos) (fun z => by simp [Window.natural])
    1 (fun _ _ _ => le_rfl)
  obtain ⟨d,pre⟩ := ReservePack.prepare Window.natural (fun z : Window.Row => z.1.mid)
    (fun z => z.1.lo) Window.src (fun z => z.1.w) (fun z => z.1.pos) hm hb hh live
  refine ⟨d,boundedOfCarries ?_⟩
  have eq (z : Window.Row) : (preClock d z : ℝ) =
      mass Window.rowRegime (fun z : Window.Row => 2^z.1.mid) (fun z => 2^z.1.lo*z.1.w) d z := by
    change ((_ * (_ + (z.1.k+1)^d) : ℕ) : ℝ) = _ * (_ + (z.1.k+1 : ℝ)^d)
    push_cast
    rfl
  rw [show (fun z : Window.Row => (preClock d z : ℝ)) =
      mass Window.rowRegime (fun z => 2^z.1.mid) (fun z => 2^z.1.lo*z.1.w) d from funext eq]
  exact pre

noncomputable def degree := preBound.choose

/-- One command is chosen on every row, before any restriction on low width. -/
noncomputable def preCmd : Cmd := preBound.choose_spec.choose

theorem postTask : BoundedTask rowVolume rowVolume (together saved groupedOut) output :=
  ReservePack.restoreBounded Window.natural (fun z : Window.Row => z.1.mid)
    (fun z => z.1.lo) Window.dst (fun z => z.1.w) (fun z => z.1.pos) (fun z => by simp [Window.natural])
    1 (fun _ _ _ => le_rfl)

noncomputable def postCmd : Cmd := postTask.choose

theorem post_runs {Y : Type} (sel : Y → Window.Row) :
    EffectiveBoundedTask.Runs postCmd (rowVolume ∘ sel) (rowVolume ∘ sel)
      (together saved groupedOut ∘ sel) (output ∘ sel) :=
  (show EffectiveBoundedTask.Runs postCmd rowVolume rowVolume (together saved groupedOut) output
    from postTask.choose_spec).on sel

/-- Compose the generated middle command with two fixed low-suffix commands. -/
noncomputable def frameCmd (core : Cmd) := (preCmd.join (KernelEffectiveFamily.rightCmd core)).join postCmd

theorem frame_effective {J : Type} [Primcodable J] {core : J → Cmd} (h : Effective ltr core) :
    Effective ltr (fun j => frameCmd (core j)) :=
  ((effective_const _ _).join (KernelEffectiveFamily.effective_right h)).join (effective_const _ _)

theorem frame_within (R : ℕ) : ∃ R' : ℕ, 0 < R' ∧ ∀ c, Within R c → Within R' (frameCmd c) := by
  open Filter in
    obtain ⟨S,hS,h₃,hp,hq⟩ := ((eventually_gt_atTop R).and ((eventually_ge_atTop (3 : ℕ)).and
      ((RegisterSelect.within_eventually preCmd).and (RegisterSelect.within_eventually postCmd)))).exists
  exact ⟨S,by omega,fun c hc => ⟨⟨hp,KernelEffectiveFamily.within_right h₃
    (RegisterSelect.within_mono hS.le c hc)⟩,hq⟩⟩

end
end Controlled.PositionRows.RowCommandLow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandCaps
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Volumes of row packets for a table-driven position permutation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.Window.Packets

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Adic IntegerMultiplication.Loom

noncomputable section

noncomputable def vol (x : Window) := 2^x.k*x.w

noncomputable def rowIn (z : Row) : Tree :=
  .fork (rowRegime.header z) (ReservePack.raw natural (fun z => z.1.mid) (fun z => z.1.lo) src z)

noncomputable def rowOut : Row → Tree := ReservePack.raw natural (fun z => z.1.mid) (fun z => z.1.lo) dst

noncomputable def ins (x : Window) := stripe (line 2 x.hi) (fun a => rowIn ⟨x,a⟩)

noncomputable def outs (x : Window) := stripe (line 2 x.hi) (fun a => rowOut ⟨x,a⟩)

noncomputable def cells (x : Window) (z : Block 2 x.k) := strip (Series.natural x.w) (x.record z)

noncomputable def flat (x : Window) := stripe (line 2 x.k) (cells x)

noncomputable def result (x : Window) := stripe (line 2 x.k) (cells x ∘ x.routed)

theorem raw_size (f : (z : Row) → Block 2 (z.1.mid+z.1.lo) → Fin z.1.w → Bead) (z : Row) :
    (ReservePack.raw natural (fun z => z.1.mid) (fun z => z.1.lo) f z).count ≤
      5 * (2^(z.1.mid+z.1.lo)*z.1.w) :=
  ReserveSmall.beadClothCap (fun z : Row => z.1.mid+z.1.lo) (fun z => z.1.w)
    natural f (fun z => z.1.pos) (fun _ => (Series.count_natural _).le) z

theorem flat_size (x : Window) : (flat x).count ≤ 5*vol x :=
  ReserveSmall.beadClothCap k w (fun x => Series.natural x.w) record pos
    (fun _ => (Series.count_natural _).le) x

theorem pow_capacity {d D k n : ℕ} (h : d ≤ D) (cut : payloadBits D k ≤ n) :
    (k+1)^d ≤ 2^n :=
  (Nat.pow_le_pow_right (by omega : 0 < k+1) h).trans
    ((by simpa using payload_capacity D k 1 (by decide) : (k+1)^D ≤ 2^(payloadBits D k)).trans
      (Nat.pow_le_pow_right (by decide) cut))

/-- Low and high address reservations pay for both the per-row headers and the
polynomial setup attached to the larger of the row count and the row length. -/
theorem caps (d : ℕ) : ∃ D C : ℕ, ∀ x : Window,
    payloadBits D x.k ≤ x.lo → payloadBits D x.k ≤ x.hi →
    max (2^x.hi) (2^(x.mid+x.lo))*(x.k+1)^d ≤ C*vol x ∧
      (ins x).count ≤ C*vol x ∧ (outs x).count ≤ C*vol x ∧ (flat x).count ≤ C*vol x := by
  obtain ⟨p,B,head⟩ := rowRegime.gauge
  let D := max d p
  refine ⟨D,B+8,?_⟩
  intro x low high
  let H := 2^x.hi
  let N := 2^(x.mid+x.lo)
  let W := N*x.w
  have shape : H*W = vol x := by
    dsimp only [H,W,N,vol]
    rw [← Nat.mul_assoc, ← pow_add, show x.hi+(x.mid+x.lo) = x.k by
      have := x.fit; unfold mid; omega]
  have wpos : 0 < W := Nat.mul_pos (Nat.two_pow_pos _) x.pos
  have vpos : 0 < vol x := Nat.mul_pos (Nat.two_pow_pos _) x.pos
  have lowCapacity : 2^x.lo ≤ N := Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
  have records : N ≤ W := Nat.le_mul_of_pos_right _ x.pos
  have setup : max H N * (x.k+1)^d ≤ vol x := by
    rw [← shape, max_mul_of_nonneg _ _ (Nat.zero_le _)]
    apply max_le
    · exact Nat.mul_le_mul_left H ((pow_capacity (le_max_left ..) low).trans (lowCapacity.trans records))
    · calc
        _ ≤ N*H := Nat.mul_le_mul_left _ (pow_capacity (le_max_left ..) high)
        _ ≤ H*W := (Nat.mul_comm N H) ▸ Nat.mul_le_mul_left H records
  have header (a : Block 2 x.hi) : (rowRegime.header ⟨x,a⟩).count ≤ B*W :=
    (head ⟨x,a⟩).trans (Nat.mul_le_mul_left _ ((pow_capacity (le_max_right ..) low).trans
      (lowCapacity.trans records)))
  have pack (r : Block 2 x.hi → Tree) (hr : ∀ a, (r a).count ≤ (B+6)*W) :
      (stripe (line 2 x.hi) r).count ≤ (B+8)*vol x := by
    have cap := stripe_size (line 2 x.hi) r _ hr
    rw [lineSize] at cap
    refine cap.trans ?_
    have each : (B+6)*W+1 ≤ (B+7)*W := by rw [Nat.succ_mul (B+6)]; omega
    have whole := Nat.mul_le_mul_left H each
    rw [Nat.mul_left_comm H (B+7), shape] at whole
    change H*((B+6)*W+1)+1 ≤ (B+8)*vol x
    rw [Nat.succ_mul (B+7)]
    omega
  refine ⟨setup.trans (Nat.le_mul_of_pos_left _ (by omega)), pack _ ?_, pack _ ?_,
    (flat_size x).trans (Nat.mul_le_mul_right _ (by omega))⟩
  · intro a
    change (rowRegime.header ⟨x,a⟩).count + _ + 1 ≤ (B+6)*W
    have src_size := raw_size src ⟨x,a⟩
    change _ ≤ 5*W at src_size
    rw [Nat.add_mul]
    have := header a
    omega
  · intro a
    exact (raw_size dst ⟨x,a⟩).trans (Nat.mul_le_mul_right W (by omega))


end
end Controlled.PositionRows.Window.Packets

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandPackets
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed commands for carving and collecting the high-prefix row packets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.Window.Packets

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Adic IntegerMultiplication.Loom
open NearSquareRoot.Space NearSquareRoot.EffectiveBoundedTask

noncomputable section

noncomputable def rawWidth (x : Window) := x.mid + x.lo

theorem hasRawWidth : regime.Has (tally ∘ rawWidth) :=
  (show IntegerMultiplication.Staff.Realizes regime mid from hasMid).plus
    (show IntegerMultiplication.Staff.Realizes regime lo from hasLo)

theorem area (x : Window) : 2^x.hi * 2^(rawWidth x) ≤ vol x := by
  have fit : x.hi + rawWidth x = x.k := by have := x.fit; unfold rawWidth mid; omega
  rw [← pow_add, fit]
  exact Nat.le_mul_of_pos_right _ x.pos

theorem positive (x : Window) : 1 ≤ vol x := Nat.mul_pos (Nat.two_pow_pos _) x.pos

structure Program where
  degree : ℕ
  cap : ℕ
  cost : Window → ℕ
  pre : Cmd
  post : Cmd
  prepare : Runs pre cost cost (fun x => Tree.fork (regime.header x) (flat x)) ins
  gather : Runs post cost cost outs result
  paid : ∀ x, payloadBits degree x.k ≤ x.lo → payloadBits degree x.k ≤ x.hi →
    cost x ≤ cap*vol x ∧ (ins x).count ≤ cap*vol x ∧ (outs x).count ≤ cap*vol x

theorem program_exists : Nonempty Program := by
  obtain ⟨d, dims⟩ := packetRulers (Adic.terminal (p := 2) (by decide) hi hasHi)
    (Adic.terminal (p := 2) (by decide) rawWidth hasRawWidth)
  obtain ⟨e, heads⟩ := fixedHeaderCarries hi hasHi
  let setup (x : Window) := max (2^x.hi) (2^(rawWidth x))*(x.k+1)^(max d e)
  have powBound (x : Window) (j : ℕ) (h : j ≤ max d e) :=
    Nat.pow_le_pow_right (show 0 < x.k+1 by omega) h
  have dims0 := dims setup (fun x => by
    simp only [lineSize]
    exact Nat.mul_le_mul_left _ (powBound x d (le_max_left ..)))
  have heads0 := heads setup (fun x => Nat.mul_le_mul (le_max_left ..) (powBound x e (le_max_right ..)))
  let budget (x : Window) := max (vol x) (max (setup x) (max (flat x).count (outs x).count))
  let w (x : Window) := (budget x : ℝ)
  have vol_le (x : Window) : vol x ≤ budget x := le_max_left ..
  have pos (x : Window) : 1 ≤ w x := by
    change (1 : ℝ) ≤ (budget x : ℝ)
    exact_mod_cast (positive x).trans (vol_le x)
  have cover (x : Window) : (setup x : ℝ) ≤ w x := by
    change (setup x : ℝ) ≤ (budget x : ℝ)
    exact_mod_cast (show setup x ≤ budget x from (le_max_left ..).trans (le_max_right ..))
  let s (x : Window) := line 2 x.hi
  let t (x : Window) := line 2 (rawWidth x)
  let f (x : Window) (ab : Block 2 x.hi × Block 2 (rawWidth x)) :=
    cells x ((outer x).cast ab)
  let g (x : Window) (ab : Block 2 x.hi × Block 2 (rawWidth x)) :=
    cells x (routed x ((outer x).cast ab))
  have geometry : ∃ E : ℕ, ∀ x : Window, ((s x).count+1 : ℝ)*((t x).count+1) ≤ (E : ℝ)*w x := by
    refine ⟨4, fun x => ?_⟩
    change (((line 2 x.hi).count : ℝ)+1)*(((line 2 (rawWidth x)).count : ℝ)+1) ≤ (4 : ℕ)*(budget x : ℝ)
    simp only [lineSize]
    have h₁ := Nat.two_pow_pos x.hi
    have h₂ := Nat.two_pow_pos (rawWidth x)
    exact_mod_cast (calc
      (2^x.hi+1)*(2^(rawWidth x)+1) ≤ (2*2^x.hi)*(2*2^(rawWidth x)) :=
        Nat.mul_le_mul (by omega) (by omega)
      _ = 4*(2^x.hi*2^(rawWidth x)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 4 ((area x).trans (vol_le x)))
  have srcEq (x : Window) : stackRun (fun x => (s x).cart (t x)) f x = flat x :=
    ((outer x).packet (cells x)).symm
  have dstEq (x : Window) : stackRun (fun x => (s x).cart (t x)) g x = result x :=
    ((outer x).packet (cells x ∘ routed x)).symm
  have flatCap : Volume w (stackRun (fun x => (s x).cart (t x)) f) := by
    refine ⟨1, fun x => ?_⟩
    rw [srcEq]
    simp only [Nat.cast_one, one_mul]
    exact Nat.cast_le.mpr (show (flat x).count ≤ budget x from
      (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have outCap : Volume w outs := by
    refine ⟨1, fun x => ?_⟩
    simp only [Nat.cast_one, one_mul]
    exact Nat.cast_le.mpr (show (outs x).count ≤ budget x from
      (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have start := boundedOfCarries (prepareRowPackets s t f (dims0.larger cover)
    (heads0.larger cover) geometry flatCap)
  have stop := boundedOfCarries (collectRowPackets s t g pos outCap)
  have prep : BoundedTask budget budget (fun x => Tree.fork (regime.header x) (flat x)) ins :=
    start.conform (fun _ => rfl) (fun _ => rfl)
      (fun x => congrArg (Tree.fork (regime.header x)) (srcEq x)) (fun _ => rfl)
  have gather : BoundedTask budget budget outs result :=
    stop.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) dstEq
  obtain ⟨pre, hp⟩ := prep
  obtain ⟨post, hq⟩ := gather
  obtain ⟨D, C, bound⟩ := caps (max d e)
  refine ⟨⟨D, C+1, budget, pre, post, hp, hq, ?_⟩⟩
  intro x low high
  obtain ⟨metadata, cin, cout, cflat⟩ := bound x low high
  have hV : vol x ≤ (C+1)*vol x := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hC : C*vol x ≤ (C+1)*vol x := Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact ⟨max_le hV (max_le (metadata.trans hC) (max_le (cflat.trans hC) (cout.trans hC))),
    cin.trans hC, cout.trans hC⟩

noncomputable def program : Program := Classical.choice program_exists

noncomputable def preCmd : Cmd := program.pre
noncomputable def postCmd : Cmd := program.post

end
end Controlled.PositionRows.Window.Packets

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Wrapping a generated table command in a linear-space row scan

The high-prefix packet preparation and the low-field shims are fixed commands.
The row callback is the only part of the resulting source file that depends on
the candidate. Its clock may use a candidate-dependent polynomial slack degree.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.RowCommand
open IntegerMultiplication Code Adic Strip Loom PositionProgram
open CommonRegisters GeneratorSyntax Filter Window.Packets
open NearSquareRoot.Space

noncomputable section

/-- Carve the stream, scan the rows with low-field shims, and concatenate. -/
noncomputable def command (core : Cmd) : Cmd := (preCmd.join (RowCommandScan.scanCmd (RowCommandLow.frameCmd core))).join postCmd

theorem effective {P : Type} [Primcodable P] {c : P → Cmd} (h : Effective ltr c) :
    Effective ltr (fun p => command (c p)) :=
  ((effective_const _ _).join (RowCommandScan.effective (RowCommandLow.frame_effective h))).join
    (effective_const _ _)

theorem within (R : ℕ) : ∃ S : ℕ, 0 < S ∧ ∀ c, Within R c → Within S (command c) := by
  obtain ⟨A,hA,ha⟩ := RowCommandLow.frame_within R
  obtain ⟨S,hs,scan,h₁,h₂⟩ := ((eventually_ge_atTop A).and (RowCommandScan.within.and
    ((RegisterSelect.within_eventually preCmd).and (RegisterSelect.within_eventually postCmd)))).exists
  exact ⟨S,by omega,fun c hc => ⟨⟨h₁,scan _ (RegisterSelect.within_mono hs _ (ha c hc))⟩,h₂⟩⟩

/-- The timed contract of the supplied grouped core on its actual input tape.
The slack degree is a resource witness and does not enter the command. -/
noncomputable def GroupedRuns (core : Cmd) (ρ : ℝ) : Prop :=
  ∃ d : ℕ, ∀ {Y : Type} (select : Y → Window.Row),
    (∀ y, payloadBits d (select y).1.k ≤ (select y).1.lo) →
    EffectiveTask.Runs core (fun y => RowCommandLow.rowVolume (select y)*positionFactor ρ (select y).1.k)
      (RowCommandLow.middleInput ∘ select) (RowCommandLow.groupedOut ∘ select)

end
end Controlled.PositionRows.RowCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact native action of the generated four-stage position command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Adic
open IntegerMultiplication.Loom PositionProgram NearSquareRoot.Space KernelEffectiveFamily CommonRegisters
open EffectiveBoundedTask GeneratorSyntax ReserveStage PositionRows
noncomputable section

noncomputable def reserveCmd (core : Cmd) : Cmd :=
  prepareCmd.join (fourCmd (stageCmd (swapCmd false) (RowCommand.command core) (swapCmd true)))

theorem reserve_effective {P : Type} [Primcodable P] {core : P → Cmd} (h : Effective ltr core) :
    Effective ltr (fun p => reserveCmd (core p)) :=
  prepare_effective.join (four_effective (stage_effective (swap_effective_const false)
    (RowCommand.effective h) (swap_effective_const true)))

theorem reserve_within (R : ℕ) : ∃ S : ℕ, 0 < S ∧ ∀ c, Within R c → Within S (reserveCmd c) := by
  obtain ⟨A,_,ha⟩ := RowCommand.within R
  obtain ⟨S,hA,h3,hp,hs⟩ := ((Filter.eventually_ge_atTop A).and ((Filter.eventually_ge_atTop (3 : ℕ)).and
    (prepare_within.and swap_within))).exists
  exact ⟨S,by omega,fun c hc => ⟨hp, four_within h3 (stage_within h3 (hs false)
    (RegisterSelect.within_mono hA _ (ha c hc)) (hs true))⟩⟩

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandWidths
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the two reserve widths from the runtime position table -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Staff
open IntegerMultiplication.Carry IntegerMultiplication.Strip
open NearSquareRoot.GeneratorSyntax NearSquareRoot.CommonRegisters NearSquareRoot.KernelEffectiveFamily
open NearSquareRoot.EffectiveBoundedTask
open Reflections (Table table)

noncomputable section

noncomputable abbrev WidthInput := (Tally × Tally) × Table

/-- The two unary multipliers are decoded from the literal, and the logarithm is
computed from the length of the physical permutation table. -/
noncomputable def widthHeader (s : WidthInput) : Tally × Tally × Table :=
  (tally (payloadBits s.1.1.length s.2.length), tally (payloadBits s.1.2.length s.2.length), s.2)

theorem widthHeader_poly : Poly widthHeader := by
  let r : Regime WidthInput := ⟨size,send,Dom.base _⟩
  have data : r.Has (id : WidthInput → WidthInput) := Poly.identity
  have tab : r.Has (fun z => z.2) := data.ez Easy.snd
  have decode {s : WidthInput → Tally} (h : r.Has s) : Realizes r (fun z => (s z).length) := by
    simpa only [Realizes, Function.comp_def, recover_tally] using h
  have a := decode ((data.ez Easy.fst).ez Easy.fst)
  have b := decode ((data.ez Easy.fst).ez Easy.snd)
  have n : Realizes r (fun z => z.2.length) := by
    have h := decode (tab.ez (Easy.ruler Easy.identity))
    simpa only [id_eq, ruler_length] using h
  have log := (Figure.of_spoken (n.plus (Realizes.fix 1))).short_log
  exact (a.times log).pair ((b.times log).pair tab)

theorem coreProgram : ∃ c : Cmd, ∃ t : WidthInput → ℕ, Dom size t ∧
    EffectiveScale.TimedAt c t send (send ∘ widthHeader) := by
  obtain ⟨t, poly, c, exec⟩ := widthHeader_poly
  exact ⟨c,t,poly,exec⟩

/-- The program first emits its two unary degrees, then runs the same table scan
for all parameters. The right sibling contains the uninterpreted payload. -/
noncomputable def widthCmd (a b : ℕ) : Cmd := leftCmd (PhysicalWalsh.ParamLiterals.command a b coreProgram.choose)

theorem width_effective : Effective ltr (fun p : ℕ × ℕ => widthCmd p.1 p.2) :=
  effective_left (PhysicalWalsh.ParamLiterals.effective _)

theorem width_within : ∃ R : ℕ, 0 < R ∧ ∀ a b, Within R (widthCmd a b) := by
  obtain ⟨R, pos, h⟩ := ((Filter.eventually_gt_atTop 0).and (RegisterSelect.within_eventually coreProgram.choose)).exists
  exact ⟨R,pos,fun a b => within_left pos (PhysicalWalsh.ParamLiterals.within pos h a b)⟩

theorem width_effective_on {P : Type} [Primcodable P] {a b : P → ℕ}
    (ha : Computable a) (hb : Computable b) :
    Effective ltr (fun p => widthCmd (a p) (b p)) :=
  composedFile (fun q : ℕ × ℕ => widthCmd q.1 q.2) width_effective (fun p => (a p,b p)) (ha.pair hb)

theorem width_within_eventually : ∀ᶠ R : ℕ in Filter.atTop, ∀ a b, Within R (widthCmd a b) := by
  obtain ⟨r, _, hr⟩ := width_within
  filter_upwards [Filter.eventually_ge_atTop r] with R hR a b
  exact RegisterSelect.within_mono hR _ (hr a b)

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionSmallCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One named position-routing fallback for every cutoff -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Strip
open NearSquareRoot.Space CommonRegisters GeneratorSyntax EffectiveBoundedTask Filter

noncomputable section

/-- The universal input family includes all widths and encoded record arrays. -/
structure SmallCase where
  k : ℕ
  V : ℕ
  p : Equiv.Perm (Fin k)
  data : Block 2 k → Tree
  fits : (stripe (line 2 k) data).count ≤ V

noncomputable def SmallCase.input (x : SmallCase) :=
  Tree.fork (send (Reflections.table x.p)) (stripe (line 2 x.k) x.data)

noncomputable def SmallCase.output (x : SmallCase) :=
  stripe (line 2 x.k) (x.data ∘ flatBitPullback x.p)

theorem smallTask :
    BoundedTask (fun x : SmallCase => (2*x.k+2)*x.V) SmallCase.V SmallCase.input SmallCase.output := by
  let r : Regime SmallCase := ⟨SmallCase.k, fun x => send (Reflections.table x.p), 2, 2,
    fun x => Reflections.table_size x.p⟩
  exact ReserveSmall.boundedRunAllWidths (r := r) SmallCase.k SmallCase.V SmallCase.p
    SmallCase.data SmallCase.fits (fun _ => le_rfl) r.self

/-- The fallback reads the original table. Its syntax is independent of every cutoff. -/
noncomputable def smallCmd : Cmd := smallTask.choose

theorem small_within : ∀ᶠ R in atTop, Within R smallCmd := RegisterSelect.within_eventually _

theorem small_effective_const {J : Type} [Primcodable J] : Effective ltr (fun _ : J => smallCmd) :=
  effective_const _ _

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One position command for every address width

The command compares the length of the supplied permutation table with a
literal cutoff. Its small-width branch runs the elementary swaps. Its
large-width branch computes both reserve widths and runs the four-stage route.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code
open IntegerMultiplication.Strip IntegerMultiplication.Loom PositionProgram PositionRows
open CommonRegisters EffectiveBoundedTask GeneratorSyntax Filter

noncomputable section

/-- The natural clock and the literal input and output trees of a position command. -/
noncomputable def PositionRuns (c : Cmd) (ρ : ℝ) {I : Type} (k : I → ℕ) {U : I → Type}
    (u : (i : I) → Series (U i)) (p : (i : I) → Equiv.Perm (Fin (k i)))
    (f : (i : I) → Block 2 (k i) → U i → Bead) : Prop :=
  let V i := 2^(k i)*(u i).count
  Runs c (fun i => V i*(positionFactor ρ (k i)+1)) V
    (fun i => .fork (send (Reflections.table (p i))) (cloth (fun i => line 2 (k i)) u f i))
    (cloth (fun i => line 2 (k i)) u (fun i z => f i (flatBitPullback (p i) z)))

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionOpcodeCall
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical physical input for a named position opcode -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Strip
open IntegerMultiplication.Loom NamedPacked

theorem sizeRows (l : List Tally) (n : ℕ) (h : ∀ x ∈ l, x.length ≤ n) :
    size l ≤ l.length*(2*n+2)+1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h₀ := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [size_cons,size_tally,List.length_cons]
    rw [Nat.succ_mul l.length (2*n+2)]
    omega

theorem keySize (k : ℕ) (op : Op) (wf : WellFormed k (guardWidth k) op) :
    size (tally k,op) ≤ 128*(k+1)^2 := by
  have small (c d : Fin 3) : size (c,d) ≤ 64 := by decide +revert
  rcases op with ⟨c,d⟩ | (⟨r,t⟩ | (⟨s,d⟩ | ⟨s,d⟩))
  · simp only [size_prod,size_tally,tally_length,size_inl]
    have h := small c d; rw [size_prod] at h; nlinarith
  · obtain ⟨hr,read,rfl⟩ := wf
    have co : Nat.clog 2 (k+1) ≤ k := Nat.clog_le_of_le_pow (show k < 2^k from Nat.lt_two_pow_self)
    have hN := Nat.div_le_self k 3
    let code (j : Fin (k/3)) := tally (((read j).map Fin.val).getD (k/3))
    have table := sizeRows (List.ofFn code) (k/3) (by
      intro u hu; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
      unfold code
      cases h : read j with
      | none => simp
      | some s => simp [s.isLt.le])
    rw [List.length_ofFn] at table
    change size (tally k,packed (r,List.ofFn code)) ≤ _
    simp only [size_prod,size_tally,tally_length,size_inr,size_inl]
    unfold guardWidth at hr
    have h := Nat.mul_le_mul hN (show 2*(k/3)+2 ≤ 2*k+2 by omega)
    nlinarith
  · obtain ⟨ha,hb⟩ := wf
    simp only [size_prod,size_tally,tally_length,size_inr,size_inl]; have := Nat.div_le_self k 3; nlinarith
  · obtain ⟨ha,hb,_,_⟩ := wf
    simp only [size_prod,size_tally,tally_length,size_inr] <;> nlinarith

/-- All actual word widths, legal opcodes, payload widths, and payload contents are
in this same input family before choosing any environment-independent command. -/
structure Call {T : Type} (wrap : T → Op) where
  k : ℕ
  operand : T
  legal : WellFormed k (guardWidth k) (wrap operand)
  width : ℕ
  data : Block 2 k → Fin width → Bead

namespace Call

variable {T : Type} {wrap : T → Op}

noncomputable def key (x : Call wrap) := send (tally x.k,wrap x.operand)

noncomputable def regime (wrap : T → Op) : Regime (Call wrap) where
  scale := k
  header := key
  gauge := ⟨2,128,fun x => keySize x.k _ x.legal⟩

noncomputable def packet (x : Call wrap) (f : Block 2 x.k → Fin x.width → Bead) :=
  stripe (line 2 x.k) (fun a => strip (Series.natural x.width) (f a))

noncomputable def input (x : Call wrap) : Tree := .fork x.key (x.packet x.data)

noncomputable def output (x : Call wrap) : Tree :=
  x.packet (x.data ∘ nativeOp x.k (guardWidth x.k) (wrap x.operand))

theorem widthHas : (regime wrap).Has (tally ∘ k) := by
  exact (show (regime wrap).Has (fun x => (tally x.k,wrap x.operand)) from Regime.self).ez Easy.fst

theorem opcodeHas : (regime wrap).Has (fun x => wrap x.operand) := by
  exact (show (regime wrap).Has (fun x => (tally x.k,wrap x.operand)) from Regime.self).ez Easy.snd

end Call

noncomputable def OpAt {T : Type} (c : Cmd) (ρ : ℝ) (wrap : T → Op) : Prop :=
  BreezeAt c (Spindle.modes Call.k (τ:=ρ)) (Call.regime wrap)
    (fun x => (line 2 x.k).count) Call.width Call.input Call.output

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionEffectiveTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A generated P192 command for the complete position-table sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Strip
open IntegerMultiplication.Loom CommonRegisters GeneratorSyntax Reflections Filter
open EffectiveTask NamedPacked

noncomputable def HeaderRuns (c : Cmd) : Prop :=
  ∃ a B : ℕ, Runs c (fun i : (s : TableShape) × s.Data => B*(i.1.k+1)^a)
    (fun i => Tree.fork (send (table i.1.p)) (i.1.packet i.2))
    (fun i => Tree.fork (Task.forest i.1.key i.1.stream) (i.1.packet i.2))

theorem header_exists : ∃ c : Cmd, HeaderRuns c := by
  obtain ⟨b,⟨a,B,cap⟩,h⟩ := tableHeader_setup TableShape.k TableShape.p
  obtain ⟨c,run⟩ := ((h.mono cap).on (fun i : (s : TableShape) × s.Data => i.1)).left (fun i => i.1.packet i.2)
  exact ⟨c,a,B,run⟩

noncomputable def tablePrepCmd : Cmd := header_exists.choose

/-- The image-table compiler is a fixed command. Only the opcode callback
changes with the outer parameter. -/
noncomputable def tableCmd (c : Cmd) : Cmd := tablePrepCmd.join (sweepCmd c)

theorem tableCmd_effective {P : Type} [Primcodable P] {f : P → Cmd} (h : Effective ltr f) :
    Effective ltr (fun j => tableCmd (f j)) := (effective_const _ _).join (effective_sweepCmd h)

theorem tableCmd_within (R : ℕ) : ∃ S : ℕ, 0 < S ∧ ∀ c, Within R c → Within S (tableCmd c) := by
  obtain ⟨S,room,fixed⟩ := ((eventually_ge_atTop (max 3 R)).and (RegisterSelect.within_eventually tablePrepCmd)).exists
  have three : 3 ≤ S := (le_max_left ..).trans room
  have keep : R ≤ S := (le_max_right ..).trans room
  exact ⟨S,by omega,fun c hc => ⟨fixed,within_sweepCmd three (RegisterSelect.within_mono keep c hc)⟩⟩

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionNamedPacked
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single rectangular command template for the packed position opcode

The residue fit test uses only the input rulers. A fitting pass executes the
guarded XOR on the three low chunks. The high remainder is carried through
each invocation by the fixed prefix traversal.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication Code Strip Adic Loom Packed Staff NamedPacked Effective
open PositionPreparation

noncomputable section

theorem crossProgram {X : Type} {R : Regime X} {l : X → ℕ}
    (N G r k : X → ℕ) (read : (x : X) → Fin (N x) → Option (Fin (N x)))
    (hg : ∀ x, 0 < G x) (hn : Realizes R N) (hG : Realizes R G) (hr : Realizes R r)
    (tab : R.Has fun x => List.ofFn fun j => tally (((read x j).map Fin.val).getD (N x)))
    (hnk : ∀ x, N x ≤ k x) (guard : ∀ x, guardWidth (k x) ≤ G x)
    {U : X → Type} (u : (x : X) → Series (U x)) (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → Block 2 (crossWidth (N x)) → U x → Bead) :
    let flat x := line 2 (crossWidth (N x))
    Program rectContract k R (fun x => (flat x).count) l (together R.header (cloth flat u f))
      (cloth flat u fun x a => f x (crossResidueMask (r := r x) (hg x) (read x) a)) := by
  let flat x := line 2 (crossWidth (N x))
  have stat := terminal (p:=2) (by decide) (fun x => crossWidth (N x)) ((hn.plus hn).plus hn)
  have live := cloth_size flat u stat f z
  obtain ⟨tag,ready,tagged⟩ := hn.below (hr.plus hG)
  have both := (Rip.header (l:=l) stat.1 ready).left live
  have prep := both.split.1.twice both.again
  let Y := {x : X // tag x = false}
  let input := together R.header (cloth flat u f)
  let output := cloth flat u fun x a => f x (crossResidueMask (r := r x) (hg x) (read x) a)
  have fit (y : Y) : r y.val + G y.val ≤ N y.val := Nat.le_of_not_gt fun h => by
    have ht := (tagged y.val).1 h
    rw [y.property] at ht
    contradiction
  obtain ⟨yes,hy⟩ := crossFitTemplate (R := R.pull (Subtype.val : Y → X)) (l := l ∘ Subtype.val)
    (N ∘ Subtype.val) (G ∘ Subtype.val) (r ∘ Subtype.val) (fun x => read x) (fun x => hg x) fit
    (Task.BT.map hn _) (Task.BT.map hG _) (Task.BT.map hr _) (Task.BT.map tab _)
    (fun y => crossSparse (hg _) (fit y) (hnk _) (guard _)) (fun x => u x) (fun x => z x) (fun x => f x)
  obtain ⟨no,he⟩ := Program.ofRip (rect := rectContract) (width := k) both.split.2
  obtain ⟨pre,decode⟩ := namedBranch (u := input) (v := output) tag prep
  refine ⟨.branch pre yes no,fun c ρ hρ hc => decode (Spindle.modes k (τ:=ρ)) _ _ ?_ ?_⟩
  · apply (hy c ρ hρ hc).raise
    intro y
    have fits := crossFit (hg y.val) (fit y)
    have hnk' := hnk y.val
    have le : crossExtent (N y.val) (G y.val) (r y.val) ≤ k y.val := by unfold crossExtent; omega
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ le) hρ
  · let nofit := (Subtype.val : {x : X // tag x = true} → X)
    have h := (he c ρ hρ hc).on nofit
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    change stripe _ (fun a => strip _ (f x.val (crossResidueMask (r := r x.val) (hg x.val) (read x.val) a))) = _
    simp only [crossResidueMask,dite_eq_right (Nat.not_le_of_gt ((tagged x.val).2 x.property))]
    rfl

noncomputable def prefixFrame (H : Type) [Codec H] : Effective.Frame where
  apply := PrefixCommand.command H
  effective := PrefixCommand.command_effective H
  within := PrefixCommand.command_within H

open _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram (posGuard)

/-- The same syntax handles every native width, residue, legal selector table
and record array. An exponent is supplied only when instantiating the rectangle. -/
theorem packedProgram :
    Program rectContract Call.k (Call.regime packed) (fun x => (line 2 x.k).count) Call.width
      Call.input Call.output := by
  let X := Call packed
  let k : X → ℕ := Call.k
  let R := Call.regime packed
  let q : X → Tally × List Tally := Call.operand
  let l : X → ℕ := Call.width
  let u (x : X) := Series.natural x.width
  let head (x : X) := (tally x.k,packed x.operand)
  let p (x : X) := k x % 3
  let n (x : X) := crossWidth (k x / 3)
  let flat x := line 2 (k x)
  let move (x : X) := crossResidueMask (N := k x / 3) (r := (q x).1.length) (posGuard (k x)) (packedRead (q x).2)
  let f (x : X) := x.data
  let view x := prefixView (chunkFactor (k x))
  let Y := (x : X) × Block 2 (p x)
  let pr : Y → X := Sigma.fst
  let fs (v : Y) (a : Block 2 (n v.1)) := f v.1 ((view v.1).cast (v.2,a))
  have key (x : X) : R.header x = send (head x) := rfl
  have hk : Realizes R k := Call.widthHas
  have payload : R.Has q := packedPayload_has (Call.opcodeHas (wrap:=packed))
  have hN := third_realizes hk
  have hn : Realizes R n := (hN.plus hN).plus hN
  have hp : Realizes R p := thirdRemainder_realizes hk
  have hG := guardWidth_realizes hk
  have hr : Realizes R (fun x => (q x).1.length) := by
    have hd := payload.ez Easy.fst
    change R.Has (fun x => tally (q x).1.length)
    simpa only [recover_tally] using hd
  have ht : R.Has (fun x => List.ofFn (fun j : Fin (k x/3) =>
      tally (((packedRead (q x).2 j).map Fin.val).getD (k x/3)))) := by
    have valid (x : X) : WellFormed (k x) (guardWidth (k x)) (packed (q x)) := x.legal
    simpa only [packedRead_table (valid _)] using (payload.ez Easy.snd)
  have hu (x : X) : (u x).count ≤ l x := by simp [u,l]
  have inner := crossProgram (R := R.pull pr) (l := l ∘ pr)
    (fun y => k (pr y)/3) (fun y => guardWidth (k (pr y))) (fun y => (q (pr y)).1.length) (k ∘ pr)
    (fun y => packedRead (q (pr y)).2) (fun y => posGuard _) (Task.BT.map hN pr)
    (Task.BT.map hG pr) (Task.BT.map hr pr) (Task.BT.map ht pr) (fun y => Nat.div_le_self ..)
    (fun _ => le_rfl) (fun y => u (pr y)) (fun y => hu (pr y)) fs
  obtain ⟨low,run⟩ := inner
  have hh : R.Has head := Regime.self
  have dims := (hp.pair hn).pair hh
  have stat := terminal (p:=2) (by decide) k hk
  have prep := (Rip.header (l:=l) stat.1 dims).left (cloth_size flat u stat f hu)
  obtain ⟨front,pre⟩ := Program.ofRip (rect:=rectContract) (width:=k) prep
  have same (x : X) (a : Block 2 (k x)) : nativeOp (k x) (guardWidth (k x)) (packed (q x)) a =
      underPrefix (chunkFactor (k x)) (move x) a :=
    prefixBit_injective _ ((nativeOp_bits ..).trans (packedPass_bits (q x) x.legal a).symm)
  refine ⟨.next front (.frame (prefixFrame (Tally × Op)) low),fun c ρ hρ hc => ?_⟩
  have step := PrefixCommand.binaryPrefixPassFor (r := R) (width := l)
    (rate := Spindle.modes k (τ:=ρ)) p n k (fun x => chunkFactor (k x)) head key hp hn
    (Spindle.belly k hρ) u hu move f (run c ρ hρ hc)
  have out := (pre c ρ hρ hc).next step
  convert out using 1 <;> first | (with_reducible_and_instances rfl) | (try rfl)
  funext x
  change stripe _ (fun a => strip _ (x.data (nativeOp (k x) (guardWidth (k x)) (packed (q x)) a))) = _
  simp only [same]
  rfl

end
end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionNamedSingleton
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed native position commands for a singleton CNOT and a tail swap -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication Code Adic Staff Strip Loom
open _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram (nativeFrom)

theorem fixedOperand {T : Type} [Codec T] (wrap : T → Op) (op : OpFamily 0 wrap)
    (payload : (Call.regime wrap).Has Call.operand) :
    ∃ t : Effective.Template, ∀ c ρ, 0 ≤ ρ → Effective.rectContract c ρ → OpAt (t.eval c) ρ wrap := by
  apply Effective.Program.fixed
  have execute := op (R := Call.regime wrap) Call.k Call.operand Call.widthHas payload Call.legal
    (fun x => Series.natural x.width) (l := Call.width) (fun _ => (Series.count_natural _).le) Call.data
  exact execute

/-- A single command computes the upper singleton CNOT for every legal pair
of positions and every payload. -/
theorem highCnotTemplate :
    ∃ t : Effective.Template, ∀ c ρ, 0 ≤ ρ → Effective.rectContract c ρ → OpAt (t.eval c) ρ highCnot := by
  apply fixedOperand highCnot _ (highPayload_has Call.opcodeHas)
  intro X R l k q hk hq valid U u hu f
  have same (x : X) := nativeFrom (G := guardWidth (k x)) (k := k x) (highCnot (q x))
    (highCnotBlock (q x) (valid x)) (highCnotBlock_bits (q x) (valid x))
  simpa only [← same] using highCnotStage k q hk hq (fun x => guardWidth (k x)) valid 0 le_rfl u hu f

/-- A single command exchanges the two indicated tail positions while
retaining the order of the records at all other positions. -/
theorem tailSwapTemplate :
    ∃ t : Effective.Template, ∀ c ρ, 0 ≤ ρ → Effective.rectContract c ρ → OpAt (t.eval c) ρ tailSwap := by
  apply fixedOperand tailSwap _ (tailPayload_has Call.opcodeHas)
  intro X R l k q hk hq valid U u hu f
  have same (x : X) := nativeFrom (G := guardWidth (k x)) (k := k x) (tailSwap (q x))
    (tailBlock (q x) (valid x)) (tailBlock_bits (q x) (valid x))
  simpa only [← same] using tailStage k q hk hq (fun x => guardWidth (k x)) valid 0 le_rfl u hu f

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionNamedSum
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The named interpreter of a nested opcode sum -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Strip
open IntegerMultiplication.Loom NamedPacked

noncomputable abbrev OpcodeTemplate {A : Type} (wrap : A → Op) :=
  ∃ t : Effective.Template, ∀ c ρ, 0 ≤ ρ → Effective.rectContract c ρ → OpAt (t.eval c) ρ wrap

noncomputable def splitArg {A B : Type} [Codec A] [Codec B] : A ⊕ B → Bool × Tree
  | .inl a => (false,send a)
  | .inr b => (true,send b)

theorem callRegime_eq {A B X : Type} {p : A → Op} {q : B → Op}
    (l : X → Call p) (r : X → Call q) (k : ∀ x, (l x).k=(r x).k)
    (h : ∀ x, (l x).key = (r x).key) :
    (Call.regime p).pull l = (Call.regime q).pull r := by
  unfold Regime.pull
  congr 1
  · exact funext k
  · exact funext h

theorem opcodeTemplate_sum {A B : Type} [Codec A] [Codec B] (wrap : A ⊕ B → Op)
    (payload : (Call.regime wrap).Has Call.operand)
    (left : OpcodeTemplate (wrap ∘ Sum.inl)) (right : OpcodeTemplate (wrap ∘ Sum.inr)) :
    OpcodeTemplate wrap := by
  let X := Call wrap
  let tag (x : X) := (splitArg x.operand).1
  let L := {x : X // tag x = false}
  let H := {x : X // tag x = true}
  let reg := Call.regime wrap
  have pairCode (t : A ⊕ B) : send (splitArg t) = send t := by cases t <;> rfl
  have both : reg.Has (fun x => splitArg x.operand) := by
    unfold Regime.Has
    simpa only [Function.comp_def,pairCode] using (show reg.Small (send ∘ Call.operand) from payload)
  have know := both.ez Easy.fst
  have st := terminal (p:=2) (r:=reg) (by decide) Call.k Call.widthHas
  have live := cloth_size (fun x : X => line 2 x.k) (fun x => Series.natural x.width) st Call.data
    (l:=Call.width) (fun _ => by simp)
  have get : Rip reg (fun x => (line 2 x.k).count) Call.width Call.input (send ∘ tag) :=
    Drive.small st.1 live know
  obtain ⟨pre,branch⟩ := namedBranch (v:=Call.output) tag (get.twice get.again)
  obtain ⟨l,left⟩ := left
  obtain ⟨r,right⟩ := right
  refine ⟨.branch pre l r,?_⟩
  intro c ρ hr good
  apply branch (Spindle.modes Call.k (τ:=ρ))
  · have has (x : L) : ∃ a, x.val.operand = Sum.inl a := by
      have h := x.property
      cases e : x.val.operand with
      | inl a => exact ⟨a,rfl⟩
      | inr b => simp [tag,e,splitArg] at h
    choose val eq using has
    let pick (x : L) : Call (wrap ∘ Sum.inl) := ⟨x.val.k,val x,by
      change WellFormed _ _ (wrap (Sum.inl (val x)))
      rw [←eq]; exact x.val.legal,x.val.width,x.val.data⟩
    have key (x:L) : (pick x).key = x.val.key := by
      simp only [pick,Call.key,Function.comp_apply,eq]
    have rr := callRegime_eq pick (Subtype.val : L → X) (fun _ => rfl) key
    have run := (left c ρ hr good).on pick
    rw [rr] at run
    convert run using 1 <;> first | (with_reducible_and_instances rfl) | (try rfl)
    · funext x
      change Tree.fork (Call.key x.val) _ = Tree.fork ((pick x).key) _
      rw [key]
      rfl
    · funext x
      change x.val.packet (x.val.data ∘ nativeOp _ _ (wrap x.val.operand)) =
        x.val.packet (x.val.data ∘ nativeOp _ _ (wrap (.inl (val x))))
      rw [eq]
  · have has (x : H) : ∃ b, x.val.operand = Sum.inr b := by
      have h := x.property
      cases e : x.val.operand with
      | inl a => simp [tag,e,splitArg] at h
      | inr b => exact ⟨b,rfl⟩
    choose val eq using has
    let pick (x : H) : Call (wrap ∘ Sum.inr) := ⟨x.val.k,val x,by
      change WellFormed _ _ (wrap (Sum.inr (val x)))
      rw [←eq]; exact x.val.legal,x.val.width,x.val.data⟩
    have key (x:H) : (pick x).key = x.val.key := by
      simp only [pick,Call.key,Function.comp_apply,eq]
    have rr := callRegime_eq pick (Subtype.val : H → X) (fun _ => rfl) key
    have run := (right c ρ hr good).on pick
    rw [rr] at run
    convert run using 1 <;> first | (with_reducible_and_instances rfl) | (try rfl)
    · funext x
      change Tree.fork (Call.key x.val) _ = Tree.fork ((pick x).key) _
      rw [key]
      rfl
    · funext x
      change x.val.packet (x.val.data ∘ nativeOp _ _ (wrap x.val.operand)) =
        x.val.packet (x.val.data ∘ nativeOp _ _ (wrap (.inr (val x))))
      rw [eq]

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionNamedSwapView
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One physical rectangle for a chunk transposition with a spectator prefix -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication Code Strip Strip.Dims Adic Packed Loom

/-- Geometry of a three-chunk swap. The leading remainder of zero, one, or two bits is
absorbed into the prefix of the physical rectangle. -/
noncomputable abbrev swapStock (k : ℕ) (op : ChunkSwap) :=
  stock 2 (field 2 (k%3 + op.front (k/3))) (field 2 (op.gap (k/3))) (field 2 (op.back (k/3))) (k/3)

noncomputable def swapView (k : ℕ) (op : ChunkSwap) : Adopt (swapStock k op) (line 2 k) :=
  let n := k/3
  let hi := line 2 (k%3)
  let rest := (line 2 n).cart ((line 2 (op.gap n)).cart ((line 2 n).cart (line 2 (op.back n))))
  (((tile 2 (k%3) (op.front n)).back.split (Adopt.same rest)).thenDo
    (Adopt.rotate hi (line 2 (op.front n)) rest) |>.thenDo
    ((Adopt.same hi).split ((op.view n).thenDo (tripleView n)))).thenDo (prefixView (chunkFactor k))

theorem swapView_apply (k : ℕ) (q : Fin 3 × Fin 3)
    (a : SpanKey (field 2 (k%3+(swapOf q).front (k/3))) (field 2 ((swapOf q).gap (k/3)))
      (field 2 ((swapOf q).back (k/3))) (Block 2 (k/3))) :
    (swapView k (swapOf q)).cast (swapper _ _ _ a) = swapNative k q ((swapView k (swapOf q)).cast a) := by
  let n := k/3
  let op := swapOf q
  let ab := (tile 2 (k%3) (op.front n)).cast.symm a.1
  let low : SpanKey (field 2 (op.front n)) (field 2 (op.gap n)) (field 2 (op.back n)) (Block 2 n) := (ab.2,a.2)
  let v := prefixView (chunkFactor k)
  let t := tripleView n
  change v.cast (ab.1,t.cast ((op.view n).cast (swapper _ _ _ low))) =
    underPrefix (chunkFactor k) (tripleFlat q) (v.cast (ab.1,t.cast ((op.view n).cast low)))
  rw [underPrefix_pair,ChunkSwap.view_apply]
  simp only [tripleFlat, t, n, v, op, Equiv.symm_apply_apply]

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionNamedSwap
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named physical rectangle for a native full-width chunk swap -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication Code Strip Strip.Dims Adic Packed Loom Staff
open NamedPacked Effective InterchangeROMBinary

open _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram (measuredChunk)

variable {X : Type} {r : Regime X} (q : X → Fin 3 × Fin 3) (k : X → ℕ)

theorem dimensions (hq : r.Has q) (hk : Realizes r k) :
    Told r (fun x => field 2 (front q k x)) ∧ Told r (fun x => field 2 (gap q k x)) ∧
    Told r (fun x => field 2 (back q k x)) := by
  have n := hk.dividing (Realizes.fix 3)
  have F := measuredChunk hq n .middleRight ChunkSwap.front (by intro s k; cases s <;> rfl)
  have G := measuredChunk hq n .leftRight ChunkSwap.gap (by intro s k; cases s <;> rfl)
  have B := measuredChunk hq n .leftMiddle ChunkSwap.back (by intro s k; cases s <;> rfl)
  exact ⟨Told.carrier (by decide) _ ((hk.rem (Realizes.fix 3)).plus F), Told.carrier (by decide) _ G,
    Told.carrier (by decide) _ B⟩

theorem guard (x : X) (d : ℕ)
    (h : d ∈ field 2 (front q k x) ++ field 2 (gap q k x) ++ field 2 (back q k x)) :
    d ≤ Net.Shuttle.base := by
  simp only [List.mem_append] at h
  rcases h with (h|h)|h <;> exact ((ivory (p:=2) (by decide) d h).2).trans Net.Shuttle.base_large.le

variable {l : X → ℕ} {U : X → Type} (u : (x : X) → Series (U x))
  (f : (x : X) → Block 2 (k x) → U x → Bead)

theorem swapInput :
    cloth (fun x => line 2 (k x)) u f =
      cloth (fun x => swapStock (k x) (swapOf (q x))) u
        (fun x a => f x ((swapView (k x) (swapOf (q x))).cast a)) := by
  funext x
  exact (swapView (k x) (swapOf (q x))).packet _

theorem swapOutput :
    cloth (fun x => line 2 (k x)) u (fun x a => f x (swapNative (k x) (q x) a)) =
      cloth (fun x => swapStock (k x) (swapOf (q x))) u
        (fun x a => f x ((swapView (k x) (swapOf (q x))).cast (swapper _ _ _ a))) := by
  rw [swapInput q k]
  simp_rw [swapView_apply]

/-- Compile the header prelude_ once for the entire geometry family. The command
is shared by every payload width, payload, rectangle file, and exponent. -/
theorem swapNativeEmitter (hq : r.Has q) (hk : Realizes r k) :
    ∃ pre : Cmd, ∀ (l : X → ℕ) {U : X → Type} (u : (x : X) → Series (U x)),
      (∀ x, (u x).count ≤ l x) → ∀ (f : (x : X) → Block 2 (k x) → U x → Bead)
      (c : Cmd) (ρ : ℝ) (D : ℕ), 0 ≤ ρ → RectPhysical c ρ D →
      let t x := line 2 (k x)
      BreezeAt (pre.join c) (Spindle.modes k (τ := ρ)) r (fun x => (t x).count) l
        (together r.header (cloth t u f)) (cloth t u (fun x a => f x (swapNative (k x) (q x) a))) := by
  obtain ⟨F,G,B⟩ := dimensions q k hq hk
  let n x := k x / 3
  let op x := swapOf (q x)
  obtain ⟨pre,prep⟩ := prepareRect _ _ _ n (hk.dividing (Realizes.fix 3)) F G B
  refine ⟨pre,?_⟩
  intro l U u hu f c ρ D hρ hc t
  let v := fun x a => f x ((swapView (k x) (op x)).cast a)
  have body := native_beads hc hρ _ _ _ n (hk.dividing (Realizes.fix 3)) F G B (guard q k) l u hu v
  have run := (prep l u hu v ρ hρ).next body
  change BreezeAt _ _ _ (fun x => (line 2 (k x)).count) _ _ _
  rw [← funext (fun x => (swapView (k x) (op x)).cost), swapOutput q k u f, swapInput q k u f]
  apply run.raise
  intro x
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ (Nat.div_le_self (k x) 3)) hρ

/-- Instantiate the coarse transposition in the effective position-program template. -/
theorem swapNativeProgram (hq : r.Has q) (hk : Realizes r k) (hu : ∀ x, (u x).count ≤ l x) :
    let t x := line 2 (k x)
    Program rectContract k r (fun x => (t x).count) l
      (together r.header (cloth t u f)) (cloth t u (fun x a => f x (swapNative (k x) (q x) a))) := by
  obtain ⟨pre,go⟩ := swapNativeEmitter q k hq hk
  refine ⟨.next (.fixed pre) .rectangle,?_⟩
  rintro c ρ hρ ⟨D,rect⟩
  exact go l u hu f c ρ D hρ rect

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionNamedOpcode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single effective source for the native position instruction -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Strip
open IntegerMultiplication.Loom CommonRegisters GeneratorSyntax

theorem coarseTemplate : OpcodeTemplate swapChunks := by
  let X := Call swapChunks
  let r := Call.regime swapChunks
  have code : r.Has (fun x : X => (false,x.operand)) := Call.opcodeHas
  have run := swapNativeProgram (r:=r) (q:=fun x : X => x.operand) (k:=Call.k)
    (u:=fun x : X => Series.natural x.width) (l:=Call.width) (f:=Call.data)
    (code.ez Easy.snd) Call.widthHas (fun _ => by simp)
  have eq (x : X) (a : Block 2 x.k) :
      swapNative x.k x.operand a = nativeOp x.k (guardWidth x.k) (swapChunks x.operand) a := by
    apply prefixBit_injective x.k
    rw [nativeOp_bits]
    exact swapNative_bits x.k x.operand.1 x.operand.2 x.legal a
  obtain ⟨t,run⟩ := run
  refine ⟨t,?_⟩
  intro c ρ hρ ok
  have step := run c ρ hρ ok
  simp only [eq] at step
  exact step

/-- The same command tree handles every valid interchange backend. Each of its
three tests reads a sum-constructor bit from the physical instruction header. -/
theorem opcodeTemplate : OpcodeTemplate id := by
  apply opcodeTemplate_sum id Call.opcodeHas coarseTemplate
  refine opcodeTemplate_sum _ ?_ packedProgram ?_
  · have code : (Call.regime (id ∘ Sum.inr)).Has (fun x => (true,x.operand)) := Call.opcodeHas
    exact code.ez Easy.snd
  refine opcodeTemplate_sum _ ?_ highCnotTemplate tailSwapTemplate
  have code : (Call.regime ((id ∘ Sum.inr) ∘ Sum.inr)).Has (fun x => (true,true,x.operand)) := Call.opcodeHas
  exact code.ez (Easy.snd.compose Easy.snd)

noncomputable def opcodeCmd (rectangle : Cmd) : Cmd := opcodeTemplate.choose.eval rectangle

theorem opcodeCmd_effective {P : Type} [Primcodable P] {rect : P → Cmd} (h : GeneratorSyntax.Effective ltr rect) :
    GeneratorSyntax.Effective ltr (fun p => opcodeCmd (rect p)) := opcodeTemplate.choose.effective h

theorem opcodeCmd_within (R : ℕ) : ∃ B, 0 < B ∧ ∀ c, Within R c → Within B (opcodeCmd c) :=
  opcodeTemplate.choose.within R

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableInput
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem fieldStep_poly : Poly fieldStep := by
  let W := ParseState × ControlAxis
  let cut (p : W) := cutLists (p.2.1, p.1.1)
  have hc : Poly cut := (easy_cut (g := fun p : W => (p.2.1, p.1.1)) (by fun_prop)).poly
  let val (p : W) := fieldDecode (p.2.2, (cut p).1)
  have hv : Poly val := ((show Poly (fun p : W => p.2.2) by fun_prop).pair hc.fstCompose).compose
    fieldDecode_poly
  have hfull := (hc.fstCompose.pair (show Poly (fun p : W => p.2.1) by fun_prop)).compose
    (Iter.linked (X := Bool) (Y := Unit)).poly
  have hin := (hv.pair (show Poly (fun p : W => p.2.2) by fun_prop)).compose Iter.small_easy.poly
  have both : Poly (fun q : Bool × Bool => q.1 && q.2) := (Easy.finite _).poly
  have ho := (((show Poly (fun p : W => p.1.2.1) by fun_prop).pair hfull).compose both).pair hin
  exact hc.sndCompose.pair ((ho.compose both).pair
    ((hv.pair (show Poly (fun p : W => p.1.2.2) by fun_prop)).compose Poly.cons))

theorem fieldStep_size (s : ParseState) (a : ControlAxis) :
    size (fieldStep (s, a)) ≤ size s + size a := by
  simp only [fieldStep, cutLists, size_prod, size_cons, size_bit, size_tally, Bits.size_word,
    List.length_drop, fieldDecode_length]
  omega

theorem fieldsFold_poly :
    Poly (fun i : List ControlAxis × ParseState =>
      i.1.foldl (fun s a => fieldStep (s, a)) i.2) := by
  apply Poly.fold_left fieldStep_poly 1 1
  intro i l h
  have bound (s : ParseState) (axes : List ControlAxis) :
      size (axes.foldl (fun s a => fieldStep (s, a)) s) ≤ size s + size axes := by
    induction axes generalizing s with
    | nil => simp
    | cons a axes ih =>
      simp only [List.foldl_cons, size_cons]
      exact (ih _).trans (by have := fieldStep_size s a; omega)
  have hp := bound i.2 l
  obtain ⟨r,hr⟩ := h
  have hs := size_append_right l r
  rw [hr] at hs
  have hn := size_pos r
  change _ ≤ 1 * ((size i.1 + size i.2 + 1) + 1)^1
  simp only [one_mul, pow_one]
  omega

theorem parseControl_poly : Poly parseControl := by
  have hinit : Poly (fun i : List ControlAxis × List Bool => (i.1, i.2, true, ([] : List Tally))) := by
    fun_prop
  have h := hinit.compose fieldsFold_poly
  have he := (h.fstCompose.pair (IntegerMultiplication.Code.Poly.const (X := List ControlAxis × List Bool) ([] : Tally))).compose (Iter.linked (X := Bool) (Y := Unit)).poly
  exact ((h.sndCompose.fstCompose.pair he).compose (Easy.finite (fun p : Bool × Bool => p.1 && p.2)).poly).pair
    (Poly.rev h.sndCompose.sndCompose)

theorem ascendingControl_poly : Poly ascendingControl := by
  have h := (show Poly (fun i : List ControlAxis × List Bool => (i.1.reverse, i.2)) by fun_prop).compose
    parseControl_poly
  exact h.fstCompose.pair (Poly.rev h.sndCompose)

theorem prepareRows_poly : Poly prepareRows := by
  have h := (show Poly (fun i : ControlPacket => (i.1, i.2.2.2)) by fun_prop).compose ascendingControl_poly
  have hrow := (show Poly (fun i : ControlPacket => (i.1,i.2.1,
      (ascendingControl (i.1,i.2.2.2)).2,i.2.2.1)) from
    Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (h.sndCompose.pair (by fun_prop))))
  exact h.fstCompose.pair (hrow.compose rawRows_poly)

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableBatch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem sliceStep_easy : Easy sliceStep := by
  have hc := easy_cut (g := fun p : SliceState × LevelBlock => (leftRuler p.2, p.1.1))
    ((Easy.snd.compose leftRuler_easy).pair (by fun_prop))
  exact hc.sndCompose.pair
    ((((show Easy (fun p : SliceState × LevelBlock => p.2.1) by fun_prop).pair
      ((show Easy (fun p : SliceState × LevelBlock => p.2.2) by fun_prop).pair hc.fstCompose)).pair
      (by fun_prop)).compose Easy.cons)

theorem sliceStep_size (s : SliceState) (b : LevelBlock) :
    size (sliceStep (s,b)) ≤ size s + 4 * size b := by
  simp only [sliceStep, cutLists, size_prod, size_cons, Bits.size_word, List.length_take,
    List.length_drop]
  have := size_pos b.1
  have := size_pos b.2
  omega

theorem sliceFold_poly :
    Poly (fun i : List LevelBlock × SliceState =>
      i.1.foldl (fun s b => sliceStep (s,b)) i.2) := by
  apply Poly.fold_left sliceStep_easy.poly 4 1
  intro i l h
  have bound (s : SliceState) (bs : List LevelBlock) :
      size (bs.foldl (fun s b => sliceStep (s,b)) s) ≤ size s + 4 * size bs := by
    induction bs generalizing s with
    | nil => simp
    | cons b bs ih =>
      simp only [List.foldl_cons, size_cons]
      exact (ih _).trans (by have := sliceStep_size s b; omega)
  have hp := bound i.2 l
  obtain ⟨r,hr⟩ := h
  have hs := size_append_right l r
  rw [hr] at hs
  have hn := size_pos r
  change _ ≤ 4 * ((size i.1 + size i.2 + 1) + 1)^1
  simp only [pow_one]
  omega

theorem splitNodes_poly : Poly splitNodes := by
  exact ((show Poly (fun p : List LevelBlock × List Bool =>
    (p.1.reverse, p.2, ([] : List LocalControl))) by fun_prop).compose sliceFold_poly).sndCompose

theorem batchTables_poly {Y : Type} [Codec Y] {f : (Bool × LocalControl) → Y} (h : Poly f) :
    Poly (batchTables f) :=
  ((show Poly (fun i : LevelInput => i.1) by fun_prop).pair
    ((show Poly (fun i : LevelInput => i.2) by fun_prop).compose splitNodes_poly)).compose
      (Poly.push false ([],[],[]) h)

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableElimination
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem advanceRow_poly (h : Poly residualStep) : Poly advanceRow := by
  have coeffs : Poly (fun p : Tally × Row => p.2.2.2) := by fun_prop
  have head := coeffs.compose (Iter.leader ([] : Tally)).poly
  have params : Poly (fun p : Tally × Row =>
      (p.2.2.1, p.2.2.2.headD [], p.1, p.2.1)) :=
    (by fun_prop : Poly (fun p : Tally × Row => p.2.2.1)).pair
      (head.pair (by fun_prop))
  exact (by fun_prop : Poly (fun p : Tally × Row => p.2.1)).pair
    ((params.compose h).pair (coeffs.compose tail_easy.poly))

theorem eliminate_poly (h : Poly residualStep) : Poly eliminate := by
  have pivot := ((Iter.leader (([],[],[]) : Row)).poly).sndCompose.fstCompose
  exact (pivot.pair tail_easy.poly).compose
    (Poly.push ([] : Tally) (([],[],[]) : Row) (advanceRow_poly h))

theorem advanceRow_capacity (t : Tally) (r : Row) :
    capacity (advanceRow (t,r)) ≤ capacity r := by
  have hv : (residualStep (r.2.1, r.2.2.headD [], t, r.1)).length ≤
      max r.2.1.length r.1.length := by
    simp only [residualStep, tally_length]
    by_cases ha : r.1.length = 0
    · simp [ha]
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero ha)).le.trans (Nat.le_max_right ..)
  simp only [advanceRow, capacity, size_tally]
  have ht := tail_size_le r.2.2
  omega

theorem eliminate_volume (rs : List Row) : volume (eliminate rs) ≤ volume rs := by
  have map_le (t : Tally) (xs : List Row) :
      volume (xs.map (fun r => advanceRow (t,r))) ≤ volume xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, volume]
      have hc := advanceRow_capacity t x
      omega
  cases rs with
  | nil => rfl
  | cons r rs =>
    exact (map_le r.2.1 rs).trans (by simp only [volume]; omega)

/-- Every intermediate table has encoded size at most twice the initial
one, even when the rows presented to the program are malformed. -/
theorem residuals_size (p : Tally × List Row) : size (residuals p) ≤ 2 * size p.2 := by
  have nonincreasing (τ : Tally) (rs : List Row) :
      volume (residuals (τ,rs)) ≤ volume rs := by
    induction τ generalizing rs with
    | nil => rfl
    | cons u τ ih => exact (ih (eliminate rs)).trans (eliminate_volume rs)
  exact ((size_le_volume _).trans (nonincreasing ..)).trans (volume_le_size _)

theorem residuals_poly_of (h : Poly residualStep) : Poly residuals := by
  apply Poly.fold_left (f := fun p : List Row × Unit => eliminate p.1)
    (Easy.fst.poly.compose (eliminate_poly h)) 2 1
  intro s τ _
  refine (residuals_size (τ,s.2)).trans ?_
  simp only [size_prod, pow_one]
  omega

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableNode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

theorem residuals_poly : Poly residuals := by
  apply residuals_poly_of
  have eq : residualStep = subtractMul := by
    funext ⟨v,c,t,a⟩
    rw [← recover_tally (subtractMul (v,c,t,a)), subtractMul_length]
    rfl
  exact eq ▸ subtractMul_poly

theorem packet_poly : Poly initialPacket := by
  have g : Poly (fun q : NodeQuery => (q.2.1 ++ q.2.2.1).map Prod.snd) :=
    (Poly.app (by fun_prop) (by fun_prop)).compose (Poly.maps _ Easy.snd.poly)
  exact (by fun_prop : Poly (fun q : NodeQuery => q.2.1)).pair
    ((by fun_prop : Poly (fun q : NodeQuery => q.2.2.1)).pair
      ((g.compose coefficients_poly).pair (by fun_prop)))

theorem chooseShift_poly : Poly chooseShift := by
  unfold chooseShift
  apply IntegerMultiplication.Code.Poly.choose (by fun_prop) _ (IntegerMultiplication.Code.Poly.const ([] : Tally))
  exact Poly.choose (by fun_prop) (by fun_prop)
    ((show Poly (fun s : (Bool × Bool) × Descriptor × Row =>
      (s.2.2.2.1,s.2.1.2)) by fun_prop).compose inverseOffset_poly)

theorem emitAxis_poly : Poly emitAxis :=
  (chooseShift_poly.pair ((by fun_prop : Poly (fun s : (Bool × Bool) × Descriptor × Row =>
    s.2.1.2)).pair ((by fun_prop : Poly (fun s : (Bool × Bool) × Descriptor × Row =>
    s.2.1)).compose padded_poly))).compose rotation_poly

theorem targetRows_poly : Poly targetRows := by
  have l : Easy (fun q : NodeQuery => ruler q.2.1) := by fun_prop
  exact (l.poly.pair (packet_poly.compose prepareRows_poly).sndCompose).compose residuals_poly

theorem nodeTables_poly : Poly nodeTables := by
  have flags := (packet_poly.compose prepareRows_poly).fstCompose.pair
    (by fun_prop : Poly (fun q : NodeQuery => q.1))
  have rows := ((by fun_prop : Poly (fun q : NodeQuery => q.2.2.1)).pair targetRows_poly).compose
    (easy_zip (([],[]) : Descriptor) (([],[],[]) : Row)).poly
  exact (flags.pair rows).compose (Poly.push (false,false) (([],[]),([],[],[])) emitAxis_poly)

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableLevel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- Generate every local table from the box descriptors, the depth, and the
complete control word, charging the split and the per-node calls together. -/
theorem levelBatch_poly {Y : Type} [Codec Y] {f : (Bool × LocalControl) → Y}
    (h : Poly f) :
    Poly (fun p : Bool × Tally × List ControlAxis × List Bool =>
      batchTables f (p.1,levelBlocks (p.2.1,p.2.2.1),p.2.2.2)) := by
  have hb := (show Poly (fun p : Bool × Tally × List ControlAxis × List Bool =>
      (p.2.1,p.2.2.1)) by fun_prop).compose levelBlocks_poly
  exact ((show Poly (fun p : Bool × Tally × List ControlAxis × List Bool => p.1) by fun_prop).pair
    (hb.pair (by fun_prop))).compose (batchTables_poly h)

theorem levelTables_poly : Poly levelTables := levelBatch_poly nodeTables_poly

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableEntry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a physical CRT table at the current target coordinate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

variable {d : ℕ} (a : Fin d → ℕ) {E : Fin d → Type}

/-- Reading the stored unary output index at the current padded target
coordinate implements the actual forward or reverse shear of the CRT circuit. -/
theorem nodeTables_apply_shear [∀ j, NeZero (a j)] (w : Fin d → ℕ)
    (pad : ∀ j, E j → Fin (2^w j - a j))
    (hwidth : ∀ j, a j ≤ 2^w j) (hdense : ∀ j, 2^w j ≤ 2*a j)
    (hcop : Pairwise (fun i j => (a i).Coprime (a j))) (base : ℕ)
    (js rs : List (Fin d)) (hpos : ∀ (u : ℕ) (hu : u < (js ++ rs).length),
      (js ++ rs)[u].val = base + u)
    (p : CRT.BlockPerm a E js.toFinset) (hp : CRT.Computes p) (tp : CRT.PreservesTags p)
    (q : CRT.BlockPerm a E rs.toFinset) (tq : CRT.PreservesTags q)
    (hd : Disjoint js.toFinset rs.toFinset) (y : CRT.Address a E) (inv : Bool)
    (i : Fin rs.length) :
    let tables := nodeTables (paddedMergeQuery a w pad js rs y inv)
    let cross := CRT.shear hd (CRT.mergeOffset p) (CRT.mergeOffset_reads p)
    let g := rs[i.val]
    let v := coordinate (pad g) (y g)
    let tab := tables[i.val]?.getD []
    (tab[v]?.getD []).length =
      coordinate (pad g) (((bif inv then cross.perm.symm else cross.perm) y) g) := by
  let g := rs[i.val]
  have hg : g ∈ rs.toFinset := List.mem_toFinset.mpr (List.getElem_mem i.isLt)
  let val := coordinate (pad g) (y g)
  have hv : val < 2^w g := by
    dsimp only [val]
    cases hy : y g with
    | inl v => exact (ZMod.val_lt _).trans_le (hwidth g)
    | inr e =>
      change a g + (pad g e).val < 2^w g
      have := (pad g e).isLt
      omega
  let j : Fin (2^w g) := ⟨val,hv⟩
  have entry := (((nodeTables_paddedMerge a w pad hwidth hdense hcop base js rs hpos
    p hp tp q tq hd y inv).2 i).2 j)
  have trans := coordinate_translated (pad g) (y g) (CRT.mergeOffset p y g) inv
  refine entry.trans (trans.symm.trans ?_)
  cases inv <;> simp [CRT.shear, hg, g] at *

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableLevelEntry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- Three explicit list lookups select the node, target axis and padded target
coordinate in the physical program's output. -/
noncomputable def tableEntry (tables : List (List (List Tally))) (node axis address : ℕ) : ℕ :=
  let tablesAtNode := tables[node]?.getD []
  let targetTable := tablesAtNode[axis]?.getD []
  (targetTable[address]?.getD []).length

theorem levelTables_apply_shear [∀ j, NeZero (a j)] (hwidth : ∀ j, a j ≤ 2^w j)
    (hdense : ∀ j, 2^w j ≤ 2*a j) (hcop : Pairwise (fun i j => (a i).Coprime (a j)))
    (n : ℕ) (hn : n ≤ Nat.clog 2 d) (j : Fin (CRTTree.level n (List.finRange d)).length)
    (y : CRT.Address a E) (inv : Bool) :
    let node := (CRTTree.level n (List.finRange d))[j.val]
    ∀ (p : CRT.BlockPerm a E (CRTTree.left node).toFinset)
      (_ : CRT.Computes p) (_ : CRT.PreservesTags p)
      (q : CRT.BlockPerm a E (CRTTree.right node).toFinset) (_ : CRT.PreservesTags q)
      (hd : Disjoint (CRTTree.left node).toFinset (CRTTree.right node).toFinset)
      (i : Fin (CRTTree.right node).length),
      let g := (CRTTree.right node)[i.val]
      let cross := CRT.shear hd (CRT.mergeOffset p) (CRT.mergeOffset_reads p)
      tableEntry (levelTables (levelQuery a w pad n y inv)) j.val i.val
          (coordinate (pad g) (y g)) =
        coordinate (pad g) (((bif inv then cross.perm.symm else cross.perm) y) g) := by
  intro node p hp tp q tq hd i
  obtain ⟨base,hpos⟩ := level_node_consecutive (List.getElem_mem j.isLt)
  unfold tableEntry
  rw [levelTables_lookup a w pad n hn j y inv]
  exact nodeTables_apply_shear a w pad hwidth hdense hcop base
    (CRTTree.left node) (CRTTree.right node) hpos p hp tp q tq hd y inv i

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableBenesQuery
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

theorem targetDescriptor_poly : Poly targetDescriptor := by
  have blocks := (show Poly (fun t : TargetTag => t.2.2) by fun_prop).compose levelBlocks_poly
  have node := (blocks.pair (show Poly (fun t : TargetTag => t.1.1) by fun_prop)).compose
    (Iter.facile (([],[]) : LevelBlock)).poly
  exact ((node.compose Easy.snd.poly).pair (show Poly (fun t : TargetTag => t.1.2) by fun_prop)).compose
    (Iter.facile (([],[]) : ControlAxis)).poly

theorem selectTarget_easy : Easy selectTarget := by
  let X := (Tally × Tally) × List (List (List Tally))
  have node := (show Easy (fun p : X => (p.2,p.1.1)) by fun_prop).compose
    (Iter.facile ([] : List (List Tally)))
  exact (node.pair (show Easy (fun p : X => p.1.2) by fun_prop)).compose
    (Iter.facile ([] : List Tally))

theorem targetWordRows_poly : Poly targetWordRows := by
  let X := TargetTag × List Bool
  have tables := (show Poly (fun p : X => (p.1.2.1,p.1.2.2.1,p.1.2.2.2,p.2)) by fun_prop).compose
    levelTables_poly
  have target := ((show Poly (fun p : X => p.1.1) by fun_prop).pair tables).compose selectTarget_easy.poly
  have width := ((Easy.fst (X := TargetTag) (Y := List Bool)).poly.compose targetDescriptor_poly).compose
    Easy.fst.poly
  exact (width.pair target).compose wordRows_poly

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableStage
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

noncomputable def parent : CRT.BlockPerm a E s.node.toFinset :=
  (CRT.build (s.remaining + 1) s.node s.sorted s.capacity).val

noncomputable def cross : CRT.BlockPerm a E ((CRTTree.left s.node).toFinset ∪ (CRTTree.right s.node).toFinset) :=
  CRT.shear s.disjoint (CRT.mergeOffset (s.left a E)) (CRT.mergeOffset_reads (s.left a E))

omit [∀ i, NeZero (a i)] in
theorem perm_cast {l r : Finset (Fin d)} (h : l = r)
    (p : {q : CRT.BlockPerm a E r // CRT.Computes q}) :
    ((congrArg (fun t => {q : CRT.BlockPerm a E t // CRT.Computes q}) h).mpr p).val.perm =
      p.val.perm := by
  cases h
  rfl

/-- Forgetting the support of the computed parent permutation removes the cast
along the union of the two child intervals. -/
theorem parent_perm : (s.parent a E).perm =
    ((s.left a E).parallel (s.right a E) s.disjoint).perm.trans (s.cross a E).perm := by
  rw [parent, CRT.build.eq_2]
  apply perm_cast
  rw [← List.toFinset_append, CRTTree.append_halves]

end Stage
end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableFullLevel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed level tables acting as the gates of the balanced CRT tree -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

variable {d : ℕ} (a w : Fin d → ℕ) {E : Fin d → Type}
  (pad : ∀ g, E g → Fin (2^w g - a g))

/-- The actual table entry of a complete level, with the child permutations,
their disjointness, and their input interval supplied by the balanced tree. -/
theorem levelTables_apply_atLevel [∀ j, NeZero (a j)] (hwidth : ∀ j, a j ≤ 2^w j)
    (hdense : ∀ j, 2^w j ≤ 2*a j) (hcop : Pairwise (fun i j => (a i).Coprime (a j)))
    (n : ℕ) (hn : n < Nat.clog 2 d) (j : Fin (CRTTree.level n (List.finRange d)).length)
    (y : CRT.Address a E) (inv : Bool) :
    let s := Stage.atLevel d n hn j
    ∀ i : Fin (CRTTree.right s.node).length,
      let g := (CRTTree.right s.node)[i.val]
      tableEntry (levelTables (levelQuery a w pad n y inv)) j.val i.val
          (coordinate (pad g) (y g)) =
        coordinate (pad g) (((bif inv then (s.cross a E).perm.symm else (s.cross a E).perm) y) g) := by
  let s := Stage.atLevel d n hn j
  exact levelTables_apply_shear a w pad hwidth hdense hcop n hn.le j y inv
    (s.left a E) (s.left_computes a E) (s.left_preservesTags a E)
    (s.right a E) (CRT.build_preservesTags _ _ _ _) s.disjoint

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableLayerProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bottom-up execution of all balanced CRT shears

The layers at a parent pair the children's rows from the leaves upwards, and
finish with the parent's own shear. Pairing equally deep rows is correct
because every operation of either subtree reads and writes only its own axes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable.Stage

variable {d : ℕ}

variable (a : Fin d → ℕ) (E : Fin d → Type) [∀ i, NeZero (a i)]

noncomputable def layerPerm : List (Stage d) → Equiv.Perm (CRT.Address a E)
  | [] => Equiv.refl _
  | s :: ss => (s.cross a E).perm.trans (layerPerm ss)

noncomputable def layersPerm : List (List (Stage d)) → Equiv.Perm (CRT.Address a E)
  | [] => Equiv.refl _
  | row :: rows => (layerPerm a E row).trans (layersPerm rows)

theorem layerPerm_append (xs ys : List (Stage d)) : layerPerm a E (xs ++ ys) =
    (layerPerm a E xs).trans (layerPerm a E ys) := by
  induction xs with
  | nil => simp [layerPerm]
  | cons _ _ ih => simp [layerPerm, ih, Equiv.trans_assoc]

theorem layersPerm_append (xs ys : List (List (Stage d))) : layersPerm a E (xs ++ ys) =
    (layersPerm a E xs).trans (layersPerm a E ys) := by
  induction xs with
  | nil => simp [layersPerm]
  | cons _ _ ih => simp [layersPerm, ih, Equiv.trans_assoc]

variable {a E}

variable (a E)

theorem cross_actsOn (s : Stage d) : ActsOn a E s.node.toFinset (s.cross a E).perm := by
  have hu : s.node.toFinset = (CRTTree.left s.node).toFinset ∪ (CRTTree.right s.node).toFinset := by
    rw [← List.toFinset_append, CRTTree.append_halves]
  rw [hu]
  exact ⟨(s.cross a E).outside, (s.cross a E).reads⟩

theorem cross_symm_actsOn (s : Stage d) : ActsOn a E s.node.toFinset (s.cross a E).perm.symm := by
  have hu : s.node.toFinset = (CRTTree.left s.node).toFinset ∪ (CRTTree.right s.node).toFinset := by
    rw [← List.toFinset_append, CRTTree.append_halves]
  rw [hu]
  exact ⟨(s.cross a E).inverse_outside, (s.cross a E).inverseReads⟩

/-- A coordinate outside every gate in a row is untouched by the row. -/
theorem layerPerm_outside (row : List (Stage d)) (x : CRT.Address a E) (i : Fin d)
    (h : ∀ s ∈ row, i ∉ s.node) : layerPerm a E row x i = x i := by
  induction row generalizing x with
  | nil => rfl
  | cons s ss ih =>
    change layerPerm a E ss ((s.cross a E).perm x) i = x i
    rw [ih _ (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    exact (cross_actsOn a E s).outside x i (by simpa using h s (by simp))

theorem layerPerm_symm_outside (row : List (Stage d)) (x : CRT.Address a E) (i : Fin d)
    (h : ∀ s ∈ row, i ∉ s.node) : (layerPerm a E row).symm x i = x i := by
  induction row with
  | nil => rfl
  | cons s ss ih =>
    change (s.cross a E).perm.symm ((layerPerm a E ss).symm x) i = x i
    rw [(cross_symm_actsOn a E s).outside _ i (by simpa using h s (by simp))]
    exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht))

/-- On the axes of a selected node the full row acts as that node's shear. -/
theorem layerPerm_on (row : List (Stage d)) (hd : row.Pairwise (fun s t => s.node.Disjoint t.node))
    (s : Stage d) (hs : s ∈ row) (x : CRT.Address a E) (i : Fin d) (hi : i ∈ s.node) :
    layerPerm a E row x i = (s.cross a E).perm x i := by
  induction row generalizing x with
  | nil => cases hs
  | cons t ts ih =>
    obtain ⟨dis, rest⟩ := List.pairwise_cons.mp hd
    change layerPerm a E ts ((t.cross a E).perm x) i = (s.cross a E).perm x i
    rcases List.mem_cons.mp hs with rfl | hs
    · exact layerPerm_outside a E _ _ _ (fun u hu => dis u hu hi)
    · rw [ih rest hs]
      apply (cross_actsOn a E s).reads _ _ _ i (List.mem_toFinset.mpr hi)
      intro j hj
      apply (cross_actsOn a E t).outside
      exact fun h => dis s hs (List.mem_toFinset.mp h) (List.mem_toFinset.mp hj)

theorem layerPerm_symm_on (row : List (Stage d)) (hd : row.Pairwise (fun s t => s.node.Disjoint t.node))
    (s : Stage d) (hs : s ∈ row) (x : CRT.Address a E) (i : Fin d) (hi : i ∈ s.node) :
    (layerPerm a E row).symm x i = (s.cross a E).perm.symm x i := by
  induction row with
  | nil => cases hs
  | cons t ts ih =>
    obtain ⟨dis, rest⟩ := List.pairwise_cons.mp hd
    change (t.cross a E).perm.symm ((layerPerm a E ts).symm x) i = (s.cross a E).perm.symm x i
    rcases List.mem_cons.mp hs with rfl | hs
    · apply (cross_symm_actsOn a E s).reads _ _ _ i (List.mem_toFinset.mpr hi)
      intro j hj
      exact layerPerm_symm_outside a E _ _ _ (fun u hu => dis u hu (List.mem_toFinset.mp hj))
    · rw [(cross_symm_actsOn a E t).outside _ i (fun h => dis s hs (List.mem_toFinset.mp h) hi)]
      exact ih rest hs

theorem layersPerm_actsOn (support : Finset (Fin d)) (xs : List (List (Stage d)))
    (hx : ∀ row ∈ xs, ActsOn a E support (layerPerm a E row)) :
    ActsOn a E support (layersPerm a E xs) := by
  induction xs with
  | nil => exact ActsOn.refl _
  | cons row rows ih =>
    exact (hx row (by simp)).trans (ih (fun r hr => hx r (List.mem_cons_of_mem _ hr)))

theorem layersPerm_zipWith {l r : Finset (Fin d)} (hd : Disjoint l r)
    (xs ys : List (List (Stage d))) (hlen : xs.length = ys.length)
    (hl : ∀ row ∈ xs, ActsOn a E l (layerPerm a E row))
    (hr : ∀ row ∈ ys, ActsOn a E r (layerPerm a E row)) :
    layersPerm a E (List.zipWith (· ++ ·) xs ys) =
      (layersPerm a E xs).trans (layersPerm a E ys) := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp hlen.symm
    simp [hy, layersPerm]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hxt (row) (h : row ∈ xs) := hl row (List.mem_cons_of_mem _ h)
      have hyt (row) (h : row ∈ ys) := hr row (List.mem_cons_of_mem _ h)
      have commute := (hr y (by simp)).commute (layersPerm_actsOn a E l xs hxt) hd.symm
      simp only [List.zipWith_cons_cons, layersPerm, layerPerm_append,
        ih ys (by simpa using hlen) hxt hyt]
      rw [Equiv.trans_assoc, ← Equiv.trans_assoc (layerPerm a E y), commute]
      simp [Equiv.trans_assoc]

theorem row_actsOn (depth : ℕ) (xs : List (Fin d)) (hs hc)
    (row : List (Stage d)) (hr : row ∈ layers depth xs hs hc) :
    ActsOn a E xs.toFinset (layerPerm a E row) := by
  induction depth generalizing xs row with
  | zero => simp [layers] at hr
  | succ depth ih =>
    let s : Stage d := ⟨xs,depth,hs,hc⟩
    change row ∈ List.zipWith (· ++ ·) (layers _ _ s.sortedLeft s.capacityLeft)
      (layers _ _ s.sortedRight s.capacityRight) ++ [[s]] at hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp h
      rw [← heq, List.getElem_zipWith, layerPerm_append]
      apply ActsOn.trans
      · apply (ih _ _ _ _ (List.getElem_mem _)).mono
        intro j hj
        exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hj))
      · apply (ih _ _ _ _ (List.getElem_mem _)).mono
        intro j hj
        exact List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hj))
    · have eq : row = [s] := List.mem_singleton.mp h
      simpa [eq, layerPerm] using cross_actsOn a E s

/-- Evaluating the deepest row first through to the final root shear realizes
the exact recursively built permutation on all addresses, including padding. -/
theorem layersPerm_build (depth : ℕ) (xs : List (Fin d)) (hs hc) :
    layersPerm a E (layers depth xs hs hc) = (CRT.build depth xs hs hc).val.perm := by
  induction depth generalizing xs with
  | zero => rfl
  | succ depth ih =>
    let s : Stage d := ⟨xs,depth,hs,hc⟩
    change layersPerm a E (List.zipWith (· ++ ·) (layers _ _ s.sortedLeft s.capacityLeft)
      (layers _ _ s.sortedRight s.capacityRight) ++ [[s]]) = (s.parent a E).perm
    rw [layersPerm_append, layersPerm_zipWith a E s.disjoint
      (layers _ _ s.sortedLeft s.capacityLeft) (layers _ _ s.sortedRight s.capacityRight) (by simp)
      (row_actsOn a E _ _ _ _) (row_actsOn a E _ _ _ _), s.parent_perm, ih, ih]
    simp only [layersPerm, layerPerm, Equiv.trans_refl]
    rfl

/-- The complete padded CRT permutation has exactly ceiling-log-many layers
of local shears with the tree's powers-of-two partition. -/
theorem layersPerm_paddedPermutation :
    layersPerm a E (layers (Nat.clog 2 d) (List.finRange d) (List.sortedLT_finRange d).pairwise
      (by simpa using Nat.le_pow_clog (by decide : 1 < 2) d)) = CRT.paddedPermutation a E :=
  layersPerm_build a E _ _ _ _

end CRTTable.Stage

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableSchedule
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Padded CRT routing by the levels of physical lookup tables -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable.Stage

variable {d : ℕ} (a : Fin d → ℕ) (E : Fin d → Type) [∀ j, NeZero (a j)]

/-- The full bottom-up execution in lookup-table order is exactly the padded
equivalence constructed by the balanced CRT tree on all addresses. -/
theorem bottomUp_perm : layersPerm a E (bottomUp d) = CRT.paddedPermutation a E := by
  rw [bottomUp_eq_layers, layersPerm_paddedPermutation]

end CRTTable.Stage

namespace CRTTable

variable {d : ℕ} (a w : Fin d → ℕ) {E : Fin d → Type}
  (pad : ∀ g, E g → Fin (2^w g - a g))

/-- Each lookup in the generated level tables gives the coordinate after
executing the entire row in the forward or inverse direction. All other nodes
of the same row operate on disjoint axes. -/
theorem levelTables_apply_row [∀ j, NeZero (a j)] (hwidth : ∀ j, a j ≤ 2^w j)
    (hdense : ∀ j, 2^w j ≤ 2*a j) (hcop : Pairwise (fun i j => (a i).Coprime (a j)))
    (n : ℕ) (hn : n < Nat.clog 2 d) (j : Fin (CRTTree.level n (List.finRange d)).length)
    (y : CRT.Address a E) (inv : Bool) :
    let s := Stage.atLevel d n hn j
    let row := Stage.layerPerm a E (Stage.atDepth d n hn)
    ∀ i : Fin (CRTTree.right s.node).length,
      let g := (CRTTree.right s.node)[i.val]
      tableEntry (levelTables (levelQuery a w pad n y inv)) j.val i.val
          (coordinate (pad g) (y g)) =
        coordinate (pad g) (((bif inv then row.symm else row) y) g) := by
  intro s row i
  let g := (CRTTree.right s.node)[i.val]
  have hg : g ∈ s.node := (List.drop_sublist ..).subset (List.getElem_mem i.isLt)
  have hs : s ∈ Stage.atDepth d n hn := List.mem_map_of_mem (f := Stage.atLevel d n hn) (by simp)
  have entry := levelTables_apply_atLevel a w pad hwidth hdense hcop n hn j y inv i
  refine entry.trans (congrArg (coordinate (pad g)) ?_)
  cases inv
  · exact (Stage.layerPerm_on a E _ (Stage.atDepth_disjoint n hn) s hs y g hg).symm
  · exact (Stage.layerPerm_symm_on a E _ (Stage.atDepth_disjoint n hn) s hs y g hg).symm

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePackedLayer
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- All left coordinates used to compute a node's offset are external. -/
theorem representative_offset (n : ℕ) (hn : n < Nat.clog 2 d) (j : LevelNode d n)
    (y : CRT.Address a (AxisPadding a w)) :
    let s := Stage.atLevel d n hn j
    CRT.mergeOffset (s.left a (AxisPadding a w))
        (representative a w hwidth n ((packAddress a w hwidth n y).1)) =
      CRT.mergeOffset (s.left a (AxisPadding a w)) y := by
  intro s
  apply CRT.mergeOffset_reads
  intro g hg
  have he := (external_iff_mem_left d n g).mpr ⟨j, List.mem_toFinset.mp hg⟩
  exact representative_external a w hwidth n _ ⟨g,he⟩

theorem blockPerm_on (n : ℕ) (hn : n < Nat.clog 2 d) (inv : Bool)
    (y : CRT.Address a (AxisPadding a w)) (b : TargetIndex d n) :
    let s := Stage.atLevel d n hn b.1
    let g := targetAxis d n b
    let δ := CRT.mergeOffset (s.left a (AxisPadding a w)) y g
    let e := wordEquiv (w g)
    blockPerm a w hwidth n hn inv ((packAddress a w hwidth n y).1) b =
      e.symm.trans ((portPerm (hwidth g) (bif inv then -δ else δ)).trans e) := by
  dsimp only [blockPerm]
  rw [representative_offset a w hwidth n hn b.1 y]

omit hwidth in
theorem row_external (n : ℕ) (hn : n < Nat.clog 2 d) (inv : Bool)
    (y : CRT.Address a (AxisPadding a w)) (g : ExternalAxis d n) :
    let row := Stage.layerPerm a (AxisPadding a w) (Stage.atDepth d n hn)
    ((bif inv then row.symm else row) y) g.val = y g.val := by
  intro row
  obtain ⟨j,hj⟩ := (external_iff_mem_left d n g.val).mp g.property
  let s := Stage.atLevel d n hn j
  have hleft : g.val ∈ (CRTTree.left s.node).toFinset := List.mem_toFinset.mpr hj
  have hright := Finset.disjoint_left.mp s.disjoint hleft
  have hnode : g.val ∈ s.node := List.mem_of_mem_take hj
  have hs : s ∈ Stage.atDepth d n hn := List.mem_map_of_mem (f := Stage.atLevel d n hn) (by simp)
  cases inv with
  | false =>
    change row y g.val = y g.val
    rw [Stage.layerPerm_on a _ _ (Stage.atDepth_disjoint n hn) s hs y _ hnode]
    exact ite_eq_right hright
  | true =>
    change row.symm y g.val = y g.val
    rw [Stage.layerPerm_symm_on a _ _ (Stage.atDepth_disjoint n hn) s hs y _ hnode]
    exact ite_eq_right hright

theorem packedLayer_apply (hdense : ∀ g, 2^w g ≤ 2*a g)
    (hcop : Pairwise (fun i j => (a i).Coprime (a j)))
    (n : ℕ) (hn : n < Nat.clog 2 d) (inv : Bool) (y : CRT.Address a (AxisPadding a w)) :
    let row := Stage.layerPerm a (AxisPadding a w) (Stage.atDepth d n hn)
    packAddress a w hwidth n ((bif inv then row.symm else row) y) =
      Benes.controlledPerm (blockPerm a w hwidth n hn inv) (packAddress a w hwidth n y) := by
  intro row
  apply Prod.ext
  · exact funext fun g => row_external a w n hn inv y g
  · funext b
    let g := targetAxis d n b
    let s := Stage.atLevel d n hn b.1
    let z := (bif inv then row.symm else row) y
    let u := axisNumber (hwidth g) (y g)
    let δ := CRT.mergeOffset (s.left a (AxisPadding a w)) y g
    let π := portPerm (hwidth g) (bif inv then -δ else δ)
    let tabs := levelTables (levelQuery a w (fun _ => id) n y inv)
    have h₁ := levelTables_apply_row a w (fun _ => id) hwidth hdense hcop n hn b.1 y inv b.2
    have h₂ := (levelTables_portPerm a w (fun _ => id) hwidth hdense hcop n hn b.1 y inv b.2).2 u
    change tableEntry tabs b.1.val b.2.val (coordinate id (y g)) = coordinate id (z g) at h₁
    change tableEntry tabs b.1.val b.2.val u.val = (π u).val at h₂
    have hnum : axisNumber (hwidth g) (z g) = π u := by
      apply Fin.ext
      rw [axisNumber_val, ← h₁]
      simpa only [u, axisNumber_val] using h₂
    change wordEquiv (w g) (axisNumber (hwidth g) (z g)) =
      blockPerm a w hwidth n hn inv ((packAddress a w hwidth n y).1) b (wordEquiv (w g) u)
    rw [blockPerm_on a w hwidth n hn inv y b]
    change wordEquiv (w g) (axisNumber (hwidth g) (z g)) =
      wordEquiv (w g) (π ((wordEquiv (w g)).symm (wordEquiv (w g) u)))
    rw [Equiv.symm_apply_apply, hnum]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePackedRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- The complete sequence of switch layers computed from the generated tables
acts as the whole CRT shear row on the original padded address. -/
theorem packedStages_apply_row (hdense : ∀ j, 2^w j ≤ 2*a j)
    (hcop : Pairwise (fun i j => (a i).Coprime (a j)))
    (n : ℕ) (hn : n < Nat.clog 2 d) (inv : Bool) (D : ℕ) (width_le : ∀ g, w g ≤ D)
    (y : (g : Fin d) → AxisValue a w g) :
    let row := Stage.layerPerm a (fun g => Fin (2^w g-a g)) (Stage.atDepth d n hn)
    (Benes.executionOrder D).foldl
      (fun z t => Benes.packedStage (fun b => w (targetAxis d n b)) (packedTables a w hwidth n inv) t z)
      (packAddress a w hwidth n y) =
      packAddress a w hwidth n ((bif inv then row.symm else row) y) := by
  rw [Benes.packedStages_run _ _ _ (packedTables_represents a w hwidth hdense hcop n hn inv) D
    (fun b => width_le (targetAxis d n b))]
  exact (packedLayer_apply a w hwidth hdense hcop n hn inv y).symm

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePackedSchedule
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact execution of all compiled CRT switch layers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable

variable {d : ℕ} (a w : Fin d → ℕ) [∀ j, NeZero (a j)] (hwidth : ∀ j, a j ≤ 2^w j)

/-- A single switch stage, interpreted on the original address axes by the
typed packing equivalence for this particular depth. -/
noncomputable def switchPerm (inv : Bool) (s : Fin (Nat.clog 2 d) × Bool × ℕ) :
    Equiv.Perm ((g : Fin d) → AxisValue a w g) :=
  let n := s.1.val
  let e := packAddress a w hwidth n
  let f := Benes.packedStage (fun b => w (targetAxis d n b)) (packedTables a w hwidth n inv) s.2
  e.trans (f.trans e.symm)

theorem switchDepth (hdense : ∀ j, 2^w j ≤ 2*a j)
    (hcop : Pairwise (fun i j => (a i).Coprime (a j))) (n : Fin (Nat.clog 2 d))
    (inv : Bool) (D : ℕ) (bound : ∀ g, w g ≤ D) (x : (g : Fin d) → AxisValue a w g) :
    let row := Stage.layerPerm a (fun g => Fin (2^w g-a g)) (Stage.atDepth d n.val n.isLt)
    (Benes.executionOrder D).foldl (fun y t => switchPerm a w hwidth inv (n,t) y) x =
      (bif inv then row.symm else row) x := by
  apply (packAddress a w hwidth n.val).injective
  exact (fold_conjugate (packAddress a w hwidth n.val) (Benes.packedStage
    (fun b => w (targetAxis d n.val b)) (packedTables a w hwidth n.val inv))
    (Benes.executionOrder D) x).trans (packedStages_apply_row a w hwidth hdense hcop n.val n.isLt inv D bound x)

theorem foldRows (E : Fin d → Type) (rows : List (List (Stage d))) (x : CRT.Address a E)
    (inv : Bool) : (bif inv then rows.reverse else rows).foldl (fun y r =>
      (bif inv then (Stage.layerPerm a E r).symm else Stage.layerPerm a E r) y) x =
      (bif inv then (Stage.layersPerm a E rows).symm else Stage.layersPerm a E rows) x := by
  cases inv with
  | false =>
    change rows.foldl (fun y r => Stage.layerPerm a E r y) x = Stage.layersPerm a E rows x
    induction rows generalizing x with
    | nil => rfl
    | cons r rs ih => exact ih _
  | true =>
    change rows.reverse.foldl (fun y r => (Stage.layerPerm a E r).symm y) x = (Stage.layersPerm a E rows).symm x
    induction rows generalizing x with
    | nil => rfl
    | cons r rs ih => simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Stage.layersPerm, Equiv.symm_trans_apply, ih]

/-- The product of the binary switches obtained from actual serialized CRT
tables, including all padding and both directions, is the desired full
address permutation. The same schedule permits any padded common block
width greater than or equal to every axis width. -/
theorem switchOrder_run (hdense : ∀ j, 2^w j ≤ 2*a j)
    (hcop : Pairwise (fun i j => (a i).Coprime (a j))) (D : ℕ) (bound : ∀ g, w g ≤ D)
    (inv : Bool) (x : (g : Fin d) → AxisValue a w g) :
    (switchOrder d D inv).foldl (fun y t => switchPerm a w hwidth inv t y) x =
      (bif inv then (CRT.paddedPermutation a (fun g => Fin (2^w g - a g))).symm
        else CRT.paddedPermutation a (fun g => Fin (2^w g - a g))) x := by
  let E := fun g => Fin (2^w g-a g)
  let run := fun (y : (g : Fin d) → AxisValue a w g) (n : Fin (Nat.clog 2 d)) =>
    let row := Stage.layerPerm a E (Stage.atDepth d n.val n.isLt)
    (bif inv then row.symm else row) y
  have concat (ns : List (Fin (Nat.clog 2 d))) (y : (g : Fin d) → AxisValue a w g) :
      (ns.flatMap (fun n => (Benes.executionOrder D).map (fun t => (n,t)))).foldl
        (fun z t => switchPerm a w hwidth inv t z) y = ns.foldl run y := by
    induction ns generalizing y with
    | nil => rfl
    | cons n ns ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_map, List.foldl_cons, ih]
      rw [switchDepth a w hwidth hdense hcop n inv D bound]
  rw [switchOrder, concat, ← Stage.bottomUp_perm (d := d) a E]
  have h := foldRows a E (Stage.bottomUp d) x inv
  rw [← depthOrder_rows] at h ⊢
  cases inv <;> simpa only [Bool.cond_true, Bool.cond_false, ← List.map_reverse, List.foldl_map,run] using h

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePrefixProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem located_spec (width : α → ℕ) (xs : List α) (hn : xs.Nodup)
    (desc : α → ControlAxis) (hw : ∀ i ∈ xs, (desc i).1.length = width i) :
    located (xs.map desc) = xs.map (fieldDesc width xs) := by
  apply List.ext_getElem
  · simp [located, polyPush]
  · intro j h₁ h₂
    have hj : j < xs.length := by simpa using h₂
    simp only [located, polyPush, Iter.lineup, List.getElem_map, List.getElem_ofFn, locate,
      Iter.search (xs.map desc) ([],[]) j (by simpa using hj), cutLists, List.length_cons, tally_length,
      fieldDesc]
    apply Prod.ext
    · exact (recover_tally _).symm.trans (congrArg tally (hw _ (List.getElem_mem hj)))
    · dsimp only
      rw [← recover_tally (((xs.map desc).drop (j+1)).map Prod.fst).flatten,
        fieldOffset_suffix width xs hn j hj]
      congr 1
      simp only [List.length_flatten, List.map_map, ← List.map_drop]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      exact hw i (List.mem_of_mem_drop hi)

theorem positionRow_spec (width : α → ℕ) (xs : List α) (i : α) :
    positionRow (fieldDesc width xs i) =
      List.ofFn (fun k => tally (fieldPosition width xs i k)) := by
  simp only [positionRow, fieldDesc, Iter.lined, polyPush, List.map_ofFn]
  apply congrArg List.ofFn
  funext k
  dsimp only [Function.comp_apply]
  rw [← recover_tally (tally (fieldOffset width xs.reverse i) ++ tally k.val)]
  simp [fieldPosition]

theorem positionFields_spec (width : α → ℕ) (xs : List α) (hn : xs.Nodup)
    (desc : α → ControlAxis) (hw : ∀ i ∈ xs, (desc i).1.length = width i) :
    positionFields (xs.map desc) = xs.map (fun i =>
      List.ofFn (fun k => tally (fieldPosition width xs i k))) := by
  simp only [positionFields, located_spec width xs hn desc hw, List.map_map, Function.comp_def,
    positionRow_spec]

theorem externalPositions_spec (width : α → ℕ) (xs : List α) (hx : xs.Nodup)
    (desc : α → ControlAxis) (hw : ∀ i ∈ xs, (desc i).1.length = width i)
    (n : ℕ) (hn : n ≤ Nat.clog 2 xs.length) :
    externalPositions (tally n, xs.map desc) = levelPositions width xs n := by
  rw [externalPositions, located_spec width xs hx desc hw, levelBlocks_eq _ _ (by simpa using hn)]
  simp only [List.map_map, Function.comp_def, ← List.flatMap_def]
  change (((CRTTree.controls n (xs.map (fieldDesc width xs))).reverse.map positionRow).flatten) = _
  simp [CRTTree.controls_map, levelPositions, selectionPositions, List.map_reverse, List.map_map,
    List.flatMap_def, Function.comp_def, positionRow_spec]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableStageSlots
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem indexed_map {X Y : Type} (blank : Y) (xs : List X) (f : X → Y) :
    indexed blank (xs.map f) =
      (List.finRange xs.length).map (fun j => (tally j.val,f xs[j.val])) := by
  rw [indexed,zipFair_eq_zip _ _ _ _ (by simp)]
  apply List.ext_getElem <;> simp [Iter.lineup]

theorem ids_eq (xs : List ControlAxis) :
    ids xs = (List.finRange xs.length).map (fun j => (tally j.val,([] : Tally))) := by
  apply List.ext_getElem <;> simp [ids,Iter.lineup]

theorem nodeSlots_poly : Poly nodeSlots := by
  have body : Poly (fun p : Tally × (Tally × ControlAxis) => ((p.1,p.2.1),p.2.2.1)) := by fun_prop
  have indexed' := (show Poly (fun p : Tally × LevelBlock => p.2.2) by fun_prop).compose
    (indexed_poly (([],[]) : ControlAxis))
  exact (Easy.fst.poly.pair indexed').compose (Poly.push [] ([],[],[]) body)

theorem targetListing_poly : Poly targetListing := by
  have nodes := (Easy.fst.poly.pair (Easy.snd.poly.compose ids_poly)).compose levelBlocks_poly
  exact ((nodes.compose (indexed_poly (([],[]) : LevelBlock))).compose
    (Poly.maps nodeSlots nodeSlots_poly)).compose Easy.flatten.poly

theorem level_ids (d n : ℕ) (hn : n ≤ Nat.clog 2 d) :
    let f := fun j : Fin d => (tally j.val,([] : Tally))
    levelBlocks (tally n,(List.finRange d).map f) = (CRTTree.level n (List.finRange d)).map
      (fun z => ((CRTTree.left z).map f,(CRTTree.right z).map f)) := by
  dsimp only
  rw [levelBlocks_eq _ _ (by simpa using hn), CRTTree.level_map]
  simp [List.map_map, Function.comp_def, CRTTree.left, CRTTree.right]

noncomputable abbrev slotOf {d n : ℕ} (b : TargetIndex d n) : Slot :=
  ((tally b.1.val,tally b.2.val),tally (targetAxis d n b).val)

theorem targetListing_eq (xs : List ControlAxis) (n : ℕ) (hn : n ≤ Nat.clog 2 xs.length) :
    targetListing (tally n,xs) = (targetOrder xs.length n).map slotOf := by
  simp only [targetListing,ids_eq,level_ids _ _ hn,indexed_map,List.flatMap_map]
  unfold targetOrder List.sigma
  simp only [List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  simp [nodeSlots,polyPush,indexed_map,List.map_map,Function.comp_def,targetAxis]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableStageHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem blockHeader_poly : Poly blockHeader := by
  let X := HeaderFields × Slot
  have f := (show Poly (fun s : X => (s.1.2,s.2.2)) by fun_prop).compose
    (Iter.facile ([] : List Tally)).poly
  exact (show Poly (fun s : X => (s.2.1,s.1.1)) by fun_prop).pair
    ((f.compose (Easy.ruler Easy.identity).poly).pair f)

theorem stageHeader_poly : Poly stageHeader := by
  let X := HeaderSeed
  have depth := (show Poly (fun p : X => p.2.2) by fun_prop)
  have outer := depth.compose externalPositions_poly
  have fields := (show Poly (fun p : X => p.2.2.2) by fun_prop).compose positionFields_poly
  have ctx := (Easy.snd (X := Bool × Tally) (Y := Bool × Tally × List ControlAxis)).poly.pair fields
  have body := (ctx.pair (depth.compose targetListing_poly)).compose
    (Poly.push ((false,[],[]),[]) (([],[]),[]) blockHeader_poly)
  exact ((show Poly (fun p : X => p.1.1) by fun_prop).pair
    ((show Poly (fun p : X => p.1.2) by fun_prop).pair outer)).pair body

theorem listing_eq_of_length {d : ℕ} (xs : List ControlAxis) (he : xs.length = d) (n : ℕ)
    (hn : n ≤ Nat.clog 2 d) : targetListing (tally n,xs) = (targetOrder d n).map slotOf := by
  subst d
  exact targetListing_eq xs n hn

variable {d : ℕ} (a w : Fin d → ℕ)

/-- Relate each of the fields emitted by the single finite coded program
to the parameters of the physical masked-switch implementation. The list
of target ports enumerates every (node, local target) exactly once. -/
theorem stageHeader_makePlan (n : ℕ) (hn : n ≤ Nat.clog 2 d) (inv side : Bool) (stage : ℕ) :
    let slots := targetRank d n
    let g := fun b => targetAxis d n (slots b)
    stageHeader ((side,tally stage),inv,tally n,(List.finRange d).map (descriptor a w)) =
      Benes.makePlan side stage (levelPositions w (List.finRange d) n)
        (fun b => w (g b))
        (fun b => tagAt a w n (slots b).1.val (slots b).2.val inv)
        (fun b k => fieldPosition w (List.finRange d) (g b) k) := by
  let xs := List.finRange d
  let desc := descriptor a w
  have widths (j : Fin d) (_ : j ∈ xs) : (desc j).1.length = w j := by simp [desc,descriptor]
  have selected := listing_eq_of_length (xs.map desc) (show (xs.map desc).length = d by simp [xs]) n hn
  have fields := positionFields_spec w xs (List.nodup_finRange _) desc widths
  have outer := externalPositions_spec w xs (List.nodup_finRange _) desc widths n (by simpa [xs] using hn)
  dsimp only
  rw [stageHeader,outer,fields,selected]
  unfold Benes.makePlan
  congr 1
  simp only [polyPush,List.map_map]
  apply List.ext_getElem
  · simp
  · intro r hr hr'
    let b := (targetOrder d n)[r]'(by simpa using hr)
    let g := targetAxis d n b
    have pick := Iter.search (xs.map (fun v => List.ofFn (fun k => tally (fieldPosition w xs v k))))
      ([] : List Tally) g.val (by simp [xs])
    simp only [List.getElem_map] at pick
    have key : xs[g.val]'(by simp [xs]) = g := by simp [xs]
    rw [key] at pick
    simp only [List.getElem_map,List.getElem_ofFn]
    change ((_,_),ruler (Iter.pick _ (_,tally g.val)), Iter.pick _ (_,tally g.val)) = _
    rw [pick, ← recover_tally (ruler (List.ofFn (fun k => tally (fieldPosition w xs g k)))),
      ruler_length, List.length_ofFn]
    rfl

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableStageStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform generation of the full ordered stream of CRT stage headers -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication IntegerMultiplication.Code

noncomputable def unaryDepths (q : Bool × List ControlAxis) : List Tally :=
  let levels := Iter.lineup (Carry.light (Carry.born q.2.length))
  bif q.1 then levels else levels.reverse

theorem unaryDepths_poly : Poly unaryDepths := by
  let X := Bool × List ControlAxis
  have bin := (Easy.ruler (Easy.snd (X := Bool) (Y := List ControlAxis))).compose Carry.easy_chart
  have count : Poly (fun q : X => Carry.born q.2.length) := by simpa using bin.poly
  have levels := (count.compose Carry.lightPoly).compose Iter.poly_line
  exact Poly.choose Easy.fst.poly levels levels.rev

noncomputable def localOrder (t : Tally) : List (Bool × Tally) :=
  (Iter.lineup t).map (fun j => (false,j)) ++ (Iter.lineup t).reverse.map (fun j => (true,j))

theorem localOrder_poly : Poly localOrder := by
  exact (Iter.poly_line.compose (Poly.maps _ (show Poly (fun j : Tally => (false,j)) by fun_prop))).app
    (Iter.poly_line.rev.compose (Poly.maps _ (show Poly (fun j : Tally => (true,j)) by fun_prop)))

theorem lineup_range (v : ℕ) : Iter.lineup (tally v) = (List.range v).map tally := by
  apply List.ext_getElem <;> simp [Iter.lineup]

theorem localOrder_eq (D : ℕ) :
    localOrder (tally D) = (Benes.executionOrder D).map (fun t => (t.1,tally t.2)) := by
  rw [localOrder,lineup_range]
  simp [Benes.executionOrder,List.map_map,List.map_reverse,Function.comp_def]

theorem depthOrder_vals (d : ℕ) :
    (depthOrder d).map (fun j => tally j.val) = ((List.range (Nat.clog 2 d)).map tally).reverse := by
  apply List.ext_getElem <;> simp [depthOrder]

theorem unaryDepths_eq (inv : Bool) (ds : List ControlAxis) :
    unaryDepths (inv,ds) = (bif inv then (depthOrder ds.length).reverse else depthOrder ds.length).map
      (fun j => tally j.val) := by
  simp only [unaryDepths,Carry.light_v,Carry.birthValue,lineup_range]
  cases inv <;> simp [depthOrder_vals,List.map_reverse]

noncomputable abbrev LocalSeed := (Bool × List ControlAxis × List (Bool × Tally)) × Tally

noncomputable def emitDepth (q : LocalSeed) : List HeaderSeed :=
  polyPush (fun s : (Bool × Tally × List ControlAxis) × (Bool × Tally) => (s.2,s.1))
    ((q.1.1,q.2,q.1.2.1),q.1.2.2)

theorem emitDepth_poly : Poly emitDepth := by
  have init : Poly (fun q : LocalSeed => ((q.1.1,q.2,q.1.2.1),q.1.2.2)) := by fun_prop
  exact init.compose (Poly.push (false,[],[]) (false,[]) Easy.exchange.poly)

noncomputable abbrev StreamQuery := Bool × Tally × List ControlAxis

/-- Reuse the box descriptor on every depth and on every direction/bit stage
of that depth. The raw input gives the common padded width in unary. -/
noncomputable def seedStream (q : StreamQuery) : List HeaderSeed :=
  (polyPush emitDepth ((q.1,q.2.2,localOrder q.2.1),unaryDepths (q.1,q.2.2))).flatten

theorem seedStream_poly : Poly seedStream := by
  have localLayers := (show Poly (fun q : StreamQuery => q.2.1) by fun_prop).compose localOrder_poly
  have levels := (show Poly (fun q : StreamQuery => (q.1,q.2.2)) by fun_prop).compose unaryDepths_poly
  have ctx := (show Poly (fun q : StreamQuery => q.1) by fun_prop).pair
    ((show Poly (fun q : StreamQuery => q.2.2) by fun_prop).pair localLayers)
  exact ((ctx.pair levels).compose (Poly.push (false,[],[]) [] emitDepth_poly)).compose Easy.flatten.poly

theorem seedStream_eq (D : ℕ) (ds : List ControlAxis) (inv : Bool) :
    seedStream (inv,tally D,ds) = (switchOrder ds.length D inv).map
      (fun s => ((s.2.1,tally s.2.2),inv,tally s.1.val,ds)) := by
  simp [seedStream,unaryDepths_eq,localOrder_eq,polyPush,emitDepth,switchOrder,
    List.flatMap_def,List.map_map,Function.comp_def]

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableBoxRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correct ordered CRT switch programs for the generated mixed-radix box -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRTTable
open IntegerMultiplication.Code

/-- The switches really realize the full padded CRT or its inverse for every
such box. Density supplies the upper bound on the padding required by the
bounded unary program. -/
theorem boxSwitches_run {k l : ℕ} {box : List (ℕ × ℕ)} (h : BoxShape.Valid k l box) (inv : Bool) :
    let a := BoxFin.modulus box
    let w := axisWidth box
    letI : ∀ g, NeZero (a g) := BoxFin.modulus_neZero h
    ∀ x : (g : Fin box.length) → AxisValue a w g,
    (switchOrder box.length l inv).foldl (fun y s => switchPerm a w (fitsBox h) inv s y) x =
      (bif inv then (CRT.paddedPermutation a (fun g => Fin (BoxFin.padding box g))).symm
       else CRT.paddedPermutation a (fun g => Fin (BoxFin.padding box g))) x := by
  dsimp only
  let := BoxFin.modulus_neZero h
  exact switchOrder_run (BoxFin.modulus box) (axisWidth box) (fitsBox h)
    (fun g => axis_half_full h (List.get_mem box g)) (BoxFin.pairwise h) l
    (fun g => (h.axisBounds _ (List.get_mem box g)).2.1) inv

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableRelocate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- A directory only needs to cover the bit positions the batch actually
reads, including the external controls. The selected block list may use any
order, so independent groups can be staged separately. -/
theorem relocate_makePlan {N M : ℕ} (w : Fin N → ℕ) (tag : Fin N → TargetTag)
    (pos : (b : Fin N) → Fin (w b) → ℕ) (outer : List Tally) (dir : List Tally)
    (lift : ℕ → ℕ) (subset : Fin M → Fin N) (side : Bool) (stage : ℕ)
    (ho : ∀ k ∈ outer, Iter.pick [] (dir,k) = tally (lift k.length))
    (hi : ∀ (b : Fin M) (k : Fin (w (subset b))),
      Iter.pick [] (dir,tally (pos (subset b) k)) = tally (lift (pos (subset b) k))) :
    relocate (Benes.makePlan side stage outer w tag pos,dir,List.ofFn (fun b => tally (subset b).val)) =
      Benes.makePlan side stage (outer.map (fun k => tally (lift k.length)))
        (w ∘ subset) (tag ∘ subset) (fun b k => lift (pos (subset b) k)) := by
  have external : remapPositions (dir,outer) = outer.map (fun k => tally (lift k.length)) :=
    List.map_congr_left ho
  simp only [relocate, Benes.makePlan,external,polyPush,List.map_ofFn]
  congr 2
  funext b
  simp only [Function.comp_apply, Iter.entry, remapBlock,remapPositions,polyPush,List.map_ofFn]
  exact congrArg (fun f => (tag (subset b),tally (w (subset b)),List.ofFn f)) (funext (hi b))

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTablePrepared
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

theorem preparedPlan_poly : Poly preparedPlan :=
  (((Easy.fst (X := HeaderSeed) (Y := List Tally × List Tally)).poly.compose stageHeader_poly).pair
    Easy.snd.poly).compose relocate_poly

/-- Literal header used at a charged stage after physical placement. -/
theorem preparedPlan_makePlan {d m : ℕ} (a w : Fin d → ℕ) (n : ℕ)
    (hn : n ≤ Nat.clog 2 d) (inv side : Bool) (stage : ℕ)
    (dir : List Tally) (lift : ℕ → ℕ) (subset : Fin m → Fin (targetOrder d n).length)
    (ho : ∀ k ∈ levelPositions w (List.finRange d) n, Iter.pick [] (dir,k) = tally (lift k.length))
    (hi : ∀ b : Fin m, let g := targetAxis d n (targetRank d n (subset b))
      ∀ k : Fin (w g), Iter.pick [] (dir,tally (fieldPosition w (List.finRange d) g k)) =
        tally (lift (fieldPosition w (List.finRange d) g k))) :
    let chosen := fun b => targetRank d n (subset b)
    let g := fun b => targetAxis d n (chosen b)
    preparedPlan (((side,tally stage),inv,tally n,(List.finRange d).map (descriptor a w)),
        dir,List.ofFn fun b => tally (subset b).val) =
      Benes.makePlan side stage ((levelPositions w (List.finRange d) n).map (fun k => tally (lift k.length)))
        (fun b => w (g b)) (fun b => tagAt a w n (chosen b).1.val (chosen b).2.val inv)
        (fun b k => lift (fieldPosition w (List.finRange d) (g b) k)) := by
  dsimp only
  rw [preparedPlan,stageHeader_makePlan a w n hn inv side stage]
  exact relocate_makePlan _ _ _ _ dir lift subset side stage ho hi

end CRTTable

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableNativePlan
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

theorem naturalPlan_poly : Poly naturalPlan :=
  ((show Poly (fun x : Seed => x.1) by fun_prop).pair
    (((show Poly (fun x : Seed => x.2.2.1) by fun_prop).compose Iter.poly_line).rev.pair
      (show Poly (fun x : Seed => x.2.2.2) by fun_prop))).compose preparedPlan_poly

theorem placement_poly : Poly placement :=
  ((show Poly (fun x : Seed => x.2.2.1) by fun_prop).pair
    ((show Poly (fun x : Seed => x.2.1) by fun_prop).pair (naturalPlan_poly.compose banks_poly))).compose
      directory_poly

theorem prepare_poly : Poly prepare :=
  placement_poly.fstCompose.pair (((show Poly (fun x : Seed => x.1) by fun_prop).pair
    (placement_poly.sndCompose.rev.pair (show Poly (fun x : Seed => x.2.2.2) by fun_prop))).compose
      preparedPlan_poly)

theorem rowMask_poly : Poly rowMask :=
  (Benes.buildBatch_poly (([],[]),false,[],[]) targetWordRows targetWordRows_poly).compose
    (Poly.maps _ Benes.queryBit_poly)

/-- The global regime supplies the CRT seed. A fixed high row supplies its
own prefix bits, so its machine computes the whole control vector. -/
theorem mask_has {X : Type} {r : Regime X} (A : X → ℕ) (hA : r.Has (tally ∘ A))
    {seed : X → Seed} (hs : r.Has seed) :
    (fixedRowRegime r A hA).Has (fun z => rowMask ((prepare (seed z.1)).2,List.ofFn (Controlled.prefixBit z.2))) :=
  ((fixedRowGlobal A hA (hs.thenDo prepare_poly.sndCompose)).pair (fixedRowBits A hA)).thenDo rowMask_poly

theorem prepare_has {X : Type} {r : Regime X} {seed : X → Seed} (hs : r.Has seed) :
    r.Has (prepare ∘ seed) := hs.thenDo prepare_poly

end CRTTable.Native

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTTableNativePlanSpec
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header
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

theorem reverse_lookup {k : ℕ} (f : Fin k → Tally) {p : ℕ} (hp : p < k) :
    Iter.pick [] ((List.ofFn f).reverse,tally p) = f (⟨p,hp⟩ : Fin k).rev := by
  rw [Iter.search _ _ p (by simpa using hp), List.getElem_reverse, List.getElem_ofFn]
  apply congrArg f
  apply Fin.ext
  simp [Fin.val_rev]
  omega

variable {box : List (ℕ × ℕ)} {k L b n : ℕ} (hb : BoxShape.Valid k L box)

variable (sel : Fin b → Fin (targetOrder box.length n).length) (side inv : Bool) (j G low : ℕ)

include k box n sel side inv j G low in
noncomputable def seed : Seed :=
  (((side,tally j),inv,tally n,(List.finRange box.length).map (descriptor (BoxFin.modulus box) (axisWidth box))),
    (tally low,tally G),tally k,List.ofFn fun q => tally (sel q).val)

/-- A directory indexed in numeric low-bit order becomes the MSF table-reader's
directory by reversal. Only bit positions belonging to actual fields are read. -/
theorem prepared_spec (hn : n ≤ Nat.clog 2 box.length) (lift : Fin k → ℕ) :
    preparedPlan ((seed (k:=k) sel side inv j G low).1,
      (List.ofFn fun g => tally (lift g)).reverse,(seed (k:=k) sel side inv j G low).2.2.2) =
      model hb sel side inv j lift := by
  let w := axisWidth box
  let axes := List.finRange box.length
  let transport (p : ℕ) := if h : p < k then lift (⟨p,h⟩ : Fin k).rev else 0
  have read (p : ℕ) (hp : p < k) :
      Iter.pick [] ((List.ofFn fun g => tally (lift g)).reverse,tally p) = tally (transport p) := by
    rw [reverse_lookup _ hp]
    simp [transport,hp]
  have slot (g : Fin box.length) (i : Fin (w g)) :
      transport (fieldPosition w (List.finRange box.length) g i) = lift (finite hb g i) := by
    have hlt : fieldPosition w (List.finRange box.length) g i < k := position_lt hb g i
    dsimp only [transport]
    rw [dite_eq_left hlt]
    apply congrArg lift
    apply Fin.ext
    simpa [Fin.val_rev, Nat.sub_sub, Nat.add_comm] using complement hb g i
  have H := preparedPlan_makePlan (BoxFin.modulus box) w n hn inv side j
    ((List.ofFn fun g => tally (lift g)).reverse) transport sel
  have outer (u : Tally) (hu : u ∈ levelPositions w axes n) : u.length < k := by
    rw [externalSlots_eq] at hu
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
    simpa only [tally_length] using position_lt hb p.1 p.2
  have out := H (fun u hu => by simpa only [recover_tally] using read u.length (outer u hu))
    (fun q i => read _ (position_lt hb _ _))
  refine out.trans ?_
  simp only [model, externalSlots_eq, List.map_map, Function.comp_def, tally_length,slot]
  rfl

theorem naturalPlan_spec (hn : n ≤ Nat.clog 2 box.length) :
    naturalPlan (seed (k:=k) sel side inv j G low) = model hb sel side inv j Fin.val := by
  simpa only [seed,naturalPlan,Iter.lined] using prepared_spec hb sel side inv j G low hn Fin.val

theorem split_rows (w : Fin box.length → ℕ) (f : (g : Fin box.length) → Fin (w g) → ℕ)
    (tag : Fin b → TargetTag) (outer : List Tally)
    (wide : ∀ q, j < w (Chosen sel q)) :
    banks (Benes.makePlan side j outer (w ∘ Chosen sel) tag (fun q => f (Chosen sel q))) =
      (List.ofFn (fun q => tally (f (Chosen sel q) ⟨j,wide q⟩)),
        outer ++ (localSlots w sel j).map (fun z => tally (f z.1 z.2))) := by
  let row (q : Fin b) := (List.finRange (w (Chosen sel q))).eraseIdx j
  have split (q : Fin b) :
      Benes.FieldDirectory.split (tally j,List.ofFn (fun i => tally (f (Chosen sel q) i))) =
        ([tally (f (Chosen sel q) ⟨j,wide q⟩)], (row q).map fun r => tally (f (Chosen sel q) r)) := by
    rw [split_active _ _ (by simpa using wide q), List.getElem_ofFn, ← List.eraseIdx_eq_take_drop_succ]
    congr 1
    simp only [List.ofFn_eq_map, List.eraseIdx_map, row]
  simp only [List.ofFn_eq_map] at split
  simp [banks,Benes.makePlan,polyPush,localSlots,List.sigma,List.flatMap_def,List.map_map,
    Function.comp_def,List.ofFn_eq_map,split,row]
  induction List.finRange b with
  | nil => rfl
  | cons q qs ih => simp [ih]


theorem bank_spec (wide : ∀ q, j < axisWidth box (Chosen sel q)) :
    banks (model hb sel side inv j Fin.val) =
      (List.ofFn (fun q => tally (targets _ (total hb) sel j wide q).val),
        List.ofFn fun i => tally (controls _ (total hb) sel j i).val) := by
  dsimp only [model]
  refine (split_rows sel side j _ (fun g i => (finite hb g i).val) _ _ wide).trans ?_
  congr 1
  let ps := controlSlots (axisWidth box) sel j
  change _ = List.ofFn (fun i => tally ((finitePort _ (total hb)) (ps.get i)).val)
  calc
    _ = ps.map (fun p => tally (finite hb p.1 p.2).val) := (List.map_append ..).symm
    _ = _ := by
      conv_lhs => rw [← List.ofFn_get ps, List.map_ofFn]
      rfl

/-- The two generated address tables move precisely the selected target bits
and the required control bits into their physical locations. Their prepared
row plan addresses the prefix using the inverse permutation. -/
theorem prepare_spec (hn : n ≤ Nat.clog 2 box.length) (hinj : Function.Injective sel)
    (wide : ∀ q, j < axisWidth box (Chosen sel q))
    (pos : 0 < G) (fit : low + 2*((b+1)*G) + (controlSlots (axisWidth box) sel j).length ≤ k) :
    ∃ π : Equiv.Perm (Fin k),
      (∀ q, π (targetPos pos fit q) = targets _ (total hb) sel j wide q) ∧
      (∀ i, π (controlPos fit i) = controls _ (total hb) sel j i) ∧
      (∀ i, offset π G low b (controls _ (total hb) sel j i) = i.val) ∧
      prepare (seed (k:=k) sel side inv j G low) =
        ((Reflections.table π,Reflections.table π.symm),model hb sel side inv j (offset π G low b)) := by
  obtain ⟨π,ht,hc,ho,hd⟩ := directory_spec (targets_injective _ (total hb) sel j hinj wide)
    (controls_injective _ (total hb) sel j hinj) (targets_ne_controls _ (total hb) sel j wide) pos fit
  refine ⟨π,ht,hc,ho,?_⟩
  have actual : placement (seed (k:=k) sel side inv j G low) =
      ((Reflections.table π,Reflections.table π.symm),List.ofFn fun i => tally (offset π G low b i)) := by
    unfold placement
    rw [naturalPlan_spec hb sel side inv j G low hn, bank_spec hb sel side inv j wide]
    exact hd
  rw [prepare,actual]
  exact congrArg (Prod.mk _) (prepared_spec hb sel side inv j G low hn (offset π G low b))

end CRTTable.Native

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineNative
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

variable [DecidableEq J] [NeZero b]

noncomputable def comparison (ord : J ≃ Fin n) (P G B : Tape) (validP : solid P) (validG : solid G)
    (validB : solid B) (hb : 2 ≤ b) (x y : Spot J) (h : InterchangeAffineMask.Header Word) : Comparison :=
  ⟨selected (f:=f) ord P G B validP validG validB hb x,
    selected (f:=f) ord P G B validP validG validB hb y,
    (oneStop ord x (p:=b) (j:=f) (P:=P) (G:=G) (B:=B)).view.cost.symm.trans
      (oneStop ord y (p:=b) (j:=f) (P:=P) (G:=G) (B:=B)).view.cost,
    h⟩

omit [NeZero b] in
theorem input (x y : Spot J) (h : InterchangeAffineMask.Header Word) :
    (comparison (f:=f) ord P G B validP validG validB hb x y h).desc =
      (h, projection (location ord b x, header f P G B),
          projection (location ord b y, header f P G B)) := by
  rw [projection_correct,projection_correct]
  rfl

theorem answer (x y : Spot J) (h : InterchangeAffineMask.Header Word) :
    (comparison (f:=f) ord P G B validP validG validB hb x y h).result =
      stripe (arrays ord (line b f) P G B) (fun z =>
        send (inspect (h,born (number (ask z x)),born (number (ask z y))))) := by
  let a := oneStop ord x (p:=b) (j:=f) (P:=P) (G:=G) (B:=B)
  let b' := oneStop ord y (p:=b) (j:=f) (P:=P) (G:=G) (B:=B)
  let c := comparison (f:=f) ord P G B validP validG validB hb x y h
  refine (a.view.packet (fun z => send (inspect (c.query z)))).trans ?_
  apply congrArg (stripe _)
  funext z
  have eA := (one_use ord x z (ask z x)).1
  have eB := (one_use ord y z (ask z y)).1
  change (a.view.cast z).2.1 = _ at eA
  change (b'.view.cast z).2.1 = _ at eB
  let aR := Board (preamble ord P G (field b f) x) (line b f) (appendix ord G B (field b f) x)
  let bR := Board (preamble ord P G (field b f) y) (line b f) (appendix ord G B (field b f) y)
  have iA := cast_index a.view z
  have iB := cast_index b'.view z
  have position : Fin.cast c.aligned (aR.index (a.view.cast z)) = bR.index (b'.view.cast z) := by
    rw [iA,iB]
    rfl
  have right : bR.follow (Fin.cast c.aligned (aR.index (a.view.cast z))) = b'.view.cast z := by
    exact (congrArg bR.follow position).trans (bR.follow_index _)
  have left : aR.follow (Fin.cast rfl (aR.index (a.view.cast z))) = a.view.cast z := by
    exact aR.follow_index _
  change send (inspect (h,born (((line b f).index (aR.follow (Fin.cast rfl (aR.index (a.view.cast z)))).2.1)).val,
    born (((line b f).index (bR.follow (Fin.cast c.aligned (aR.index (a.view.cast z)))).2.1)).val)) = _
  rw [left,right,rank_number,rank_number,eA,eB]

end AffineAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineLanes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The affine address tests produce the physical masks of each opcode -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace AffineAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Carry
  IntegerMultiplication.Bits IntegerMultiplication.Strip IntegerMultiplication.Adic
  IntegerMultiplication.Port IntegerMultiplication.Loom IntegerMultiplication.Strip.Dims
open InterchangeROMAddress InterchangeAffineMask

variable {J : Type} [DecidableEq J] {n b f : ℕ} [NeZero b]
    (ord : J ≃ Fin n) (P G S : Tape) (hp : solid P) (hg : solid G) (hs : solid S)
    (hb : 2 ≤ b)

noncomputable def nativeFaces (x y : Spot J) (A B : Row ℕ) (k : Class ℕ) :
    Comparison × Comparison :=
  (comparison (f:=f) ord P G S hp hg hs hb x y (literal (b^f) A B k),
    comparison (f:=f) ord P G S hp hg hs hb x y (literal (b^f) B A k.swap))

theorem nativeFaces_masks (x y : Spot J) (A B : Row ℕ) (k : Class ℕ) :
    pairMasks Comparison.result (nativeFaces (f:=f) ord P G S hp hg hs hb x y A B k) =
    send (maskRows (arrays ord (line b f) P G S) (b^f) A B k
      (fun z => born (number (ask z x))) (fun z => born (number (ask z y)))) := by
  simp only [nativeFaces,pairMasks,answer,stripe_eq',maskRows,send_prod]

/-- The signed width starts with its optional mirror; `v` is the stream
presented to the positive carry-lane pass after that mirror. -/
noncomputable def widthBank (x : Spot J) (a : Span b) (v : Keys P G S J (Block b f) → Tree) :
    BankInput Comparison Comparison.result where
  rows := slotRows (oneStop ord x) a v
  faces := fun k => let w := widthRows a.neg a.top.count a.down.count
    nativeFaces ord P G S hp hg hs hb x x w.1 w.2 k (f:=f)
  correct k _ := by
    change pairMasks _ (nativeFaces (f:=f) ord P G S hp hg hs hb x x _ _ k) = _
    rw [nativeFaces_masks,slotRows_masks]
    have read : (oneStop (p:=b) (j:=f) (P:=P) (G:=G) (B:=S) ord x).read =
        fun z => ask z x := funext fun z => (one_use ord x z (ask z x)).1
    rw [read]

/-- Both faces of every shear color use the earlier and later coordinates
of the actual native view in physical order. -/
noncomputable def gatherBank (x y : Spot J) (early : Lag.early (ranking ord) x y) (a : Pinpoint b)
    (v : Keys P G S J (Block b f) → Tree) : BankInput Comparison Comparison.result where
  rows := axisRows (twoStops ord x y early) a v
  faces := fun k => nativeFaces (f:=f) ord P G S hp hg hs hb x y (pinRows a).1 (pinRows a).2 k
  correct k _ := by
    rw [nativeFaces_masks,axisRows_masks]
    have xy : (twoStops (p:=b) (j:=f) (P:=P) (G:=G) (B:=S) ord x y early).pair =
        fun z => (ask z x,ask z y) := funext fun z => (two_use ord x y early z (ask z x) (ask z y)).1
    rw [xy]

end AffineAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetSuffix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The packed spectator suffix of a Beneš mask -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Packed
open IntegerMultiplication.Code IntegerMultiplication.Loom IntegerMultiplication.Strip IntegerMultiplication.Strip.Dims

theorem append_suffix {p h g B : ℕ}
    (a : SpanKey (field 2 p) (field 2 g) (field 2 0) (Block 2 h)) (s : Block 2 B) :
    (tile 2 (p+h+g+h) B).cast ((flatSpan p h g 0).cast a,s) =
      (flatSpan p h g B).cast (a.1,a.2.1,a.2.2.1,a.2.2.2.1,s) := by
  have empty : most a.2.2.2.2 = [] := List.length_eq_zero_iff.mp (by simp)
  apply Adic.distinct
  rw [tile_most,flatSpan_most,flatSpan_most]
  simp only [empty,List.append_nil,List.append_assoc]

/-- Appending the same low word before or after the physical XOR yields
the same full address, including leading zeros in the low word. -/
theorem flatMask_suffix {p i H g B : ℕ} (ctrl : Block 2 p → Fin i → Bool)
    (word : Block 2 (p+cap i H 0+g+cap i H 0)) (s : Block 2 B) :
    flatMask (H := H) p g B ctrl ((tile 2 _ B).cast (word,s)) =
      (tile 2 _ B).cast (flatMask (H := H) p g 0 ctrl word,s) := by
  obtain ⟨a,rfl⟩ := (flatSpan p (cap i H 0) g 0).cast.surjective word
  rw [append_suffix]
  simp only [flatMask,Equiv.symm_apply_apply]
  exact (append_suffix (p := p) (g := g) (h := cap i H 0) (a.1,maskBlock (ctrl a.1) a.2.1,a.2.2) s).symm

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationNativeEnvelope
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unrestricted and reserve-priced runs of the same native mask frames -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.ReservePack

open IntegerMultiplication Code Adic Strip Packed Loom Dims Space EffectiveBoundedTask

/-- Select the physical preparation and restoration commands on all inputs.
When the low reserve pays the descriptor overhead, the same preparation runs
in linear time and workspace. Both commands retain unconditional correctness. -/
theorem nativeEnvelope {X Z : Type} [Codec Z] {r : Regime X} {U : X → Type}
    (u : (x : X) → Series (U x)) (n B m : X → ℕ)
    (f g : (x : X) → Block 2 (n x+B x) → U x → Z)
    (hm : ∀ x, 0 < m x) (hu : ∀ x, (u x).count ≤ m x)
    (hn : r.Has (tally ∘ n)) (hB : r.Has (tally ∘ B))
    {head : X → Tree} (hh : r.Small head) (C : ℕ)
    (symbolF : ∀ x a j, (send (f x a j)).count ≤ C)
    (symbolG : ∀ x a j, (send (g x a j)).count ≤ C) :
    ∃ (d : ℕ) (pre post : Cmd),
      Runs pre (envelopeClock r n B m d) (envelopeClock r n B m d)
        (together r.header (raw u n B f)) (together (restoreRulers u n B) (together head (grouped u n B f))) ∧
      Runs post (volume n B m) (volume n B m)
        (together (restoreRulers u n B) (grouped u n B g)) (raw u n B g) ∧
      ∀ {Y : Type} (select : Y → X) (Q : Y → ℕ), (∀ y, r.scale (select y) ≤ Q y) →
        (∀ y, payloadBits d (Q y) ≤ B (select y)) →
      Runs pre (volume n B m ∘ select) (volume n B m ∘ select)
        (together r.header (raw u n B f) ∘ select)
        (together (restoreRulers u n B) (together head (grouped u n B f)) ∘ select) := by
  have live := raw_alive (r:=r) u n B f m hm hu C symbolF
  obtain ⟨d,forward⟩ := prepare u n B f m hm hn hB hh live
  have all : BoundedTask (envelopeClock r n B m d) (envelopeClock r n B m d)
      (together r.header (raw u n B f)) (together (restoreRulers u n B) (together head (grouped u n B f))) := by
    apply boundedOfCarries
    have price : (fun x => (envelopeClock r n B m d x : ℝ)) = mass r (records n) (packed B m) d := by
      funext x
      simp only [envelopeClock,mass,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
    rw [price]
    exact forward
  obtain ⟨pre,runPre⟩ := all
  obtain ⟨post,runPost⟩ := restoreBounded u n B g m hm hu C symbolG
  refine ⟨d,pre,post,runPre,runPost,?_⟩
  intro Y select Q scale low
  have cap (y : Y) : (r.scale (select y)+1)^d ≤ packed B m (select y) :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ (scale y)) d).trans
      ((payload_capacity d (Q y) (m (select y)) (hm _)).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (low y))))
  have bound (y : Y) : envelopeClock r n B m d (select y)+1 ≤ 2*(volume n B m (select y)+1) := by
    unfold envelopeClock volume
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    have := Nat.mul_le_mul_left (records n (select y)) (cap y)
    omega
  exact ((show Runs pre _ _ _ _ from runPre).on select).bound 2 2 bound bound

end Controlled.ReservePack

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationNativeCompiled
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One generated native switch program with total and fast executions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.Effective
open IntegerMultiplication Code Adic Strip Packed Loom Dims Staff Space
open PhysicalWalsh.AgendaOps

noncomputable section

theorem rules_le {X : Type} {U : X → Type} (u : (x : X) → Series (U x)) (n B m : X → ℕ)
    (hm : ∀ x, 0 < m x) (hu : ∀ x, (u x).count ≤ m x) (x : X) :
    (ReservePack.restoreRulers u n B x).count ≤ 7 * ReservePack.volume n B m x := by
  have hp : 0 < ReservePack.volume n B m x :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _) (hm x))
  have array : 2^(n x) * 2^(B x) ≤ ReservePack.volume n B m x := by
    unfold ReservePack.volume ReservePack.records ReservePack.packed
    rw [← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (hm x)
  have bits : (u x).count ≤ ReservePack.volume n B m x :=
    (hu x).trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))
  change size (tally ((line 2 (n x)).cart (line 2 (B x))).count) +
    size (tally (u x).count) + 1 ≤ 7*ReservePack.volume n B m x
  simp only [size_tally,tally_length,Series.count_cart,lineSize]
  omega

/-- Compute the sparse switch on the original, ungrouped array. Every admissible
rectangle command gives a terminating execution at every literal reserve parameter.
When the prescribed storage pays the polynomial setup, the identical emitted instructions
have the advertised fast clock and linear peak. -/
theorem nativePreparedMaskTemplate {X : Type} {r : Regime X} (A H i B m : X → ℕ)
    (hA : Realizes r A) (hB : Realizes r B)
    {U : X → Type} (u : (x : X) → Series (U x))
    (ctrl : (x : X) → Block 2 (A x) → Fin (i x) → Bool)
    (hc : Realizes r (extent H (fun _ => 0) i))
    (shape : r.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3*cap (i x) (H x) 0+1)*(32*i x) ≤ 2^width (H x) 0)
    (mask : (fixedRowRegime r A hA).Has fun w => List.ofFn (ctrl w.1 w.2))
    (hm : ∀ x, 0 < m x) (hu : ∀ x, (u x).count ≤ m x)
    (f : (x : X) → Block 2 (A x + cap (i x) (H x) 0 + cap (i x) (H x) 0 + B x) → U x → Bead) :
    let h := extent H (fun _ => 0) i
    let k x := A x+h x+h x+B x
    let src := together r.header (cloth (fun x => line 2 (k x)) u f)
    let dst := cloth (fun x => line 2 (k x)) u (fun x a => f x (flatMask (A x) 0 (B x) (ctrl x) a))
    ∃ t : Template, ∀ c ρ, 0 ≤ ρ → rectContract c ρ →
      (∃ T S : X → ℕ, EffectiveBoundedTask.Runs (t.eval c) T S src dst) ∧
      ∃ d : ℕ, ∀ {Y : Type} (pick : Y → X) (Q factor : Y → ℕ),
        (∀ y, r.scale (pick y) ≤ Q y) → (∀ y, payloadBits d (Q y) ≤ B (pick y)) →
        (∀ y, 2*Spindle.modes h (τ:=ρ) (pick y) ≤ factor y) → (∀ y, factor y ≤ 2^(A (pick y))) →
        let V y := 2^k (pick y)*m (pick y)
        EffectiveBoundedTask.Runs (t.eval c) (fun y => V y*(factor y+1)) V (src ∘ pick) (dst ∘ pick) := by
  intro h k src dst
  let n x := A x+h x+h x
  let mid x := (line 2 (B x)).cart (u x)
  let leaf x (a : Block 2 (n x)) (z : Block 2 (B x) × U x) := f x ((tile 2 (n x) (B x)).cast (a,z.1)) z.2
  let g x a := f x (flatMask (A x) 0 (B x) (ctrl x) a)
  have ready := (hA.plus hc).plus hc
  obtain ⟨dp,pre,post,start,finish,fast⟩ := ReservePack.nativeEnvelope u n B m f g hm hu ready hB
    (head:=r.header) Regime.self 1 (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
  let l x := 2^B x*m x
  have z (x : X) : (mid x).count ≤ l x := by
    simp only [mid,Series.count_cart,lineSize,l]
    exact Nat.mul_le_mul_left _ (hu x)
  obtain ⟨body,law⟩ := boundedReservedMaskRowsOnTotal A H i hA mid ctrl hc shape sparse mask z leaf
  have out (x : X) : cloth (fun x => line 2 (n x)) mid
      (fun x a => leaf x (flatMask (A x) 0 0 (ctrl x) a)) x = ReservePack.grouped u n B g x := by
    apply congrArg (stripe _)
    funext a
    apply congrArg (strip _)
    funext s
    exact congrArg (fun a => f x a s.2) (flatMask_suffix (p:=A x) (i:=i x) (H:=H x) (g:=0) (B:=B x) (ctrl x) a s.1).symm
  refine ⟨NativeFrame.wrap pre post body,fun c ρ hρ rect => ?_⟩
  obtain ⟨⟨T,S,hr⟩,db,sharp⟩ := law c ρ hρ rect
  have raw := conform hr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) out
  refine ⟨NativeFrame.arbitrary body start raw finish,max dp db,?_⟩
  intro Y pick Q factor scale room rate high
  have pfit (y) : payloadBits dp (Q y) ≤ B (pick y) := (Nat.mul_le_mul_right _ (le_max_left ..)).trans (room y)
  have bfit (y) : payloadBits db (Q y) ≤ B (pick y) := (Nat.mul_le_mul_right _ (le_max_right ..)).trans (room y)
  have ins := sharp pick (B ∘ pick) (m ∘ pick) Q factor scale (fun y => hm (pick y)) (fun _ => rfl) bfit rate high
  let V y := 2^(k (pick y))*m (pick y)
  have vol (y : Y) : ReservePack.volume n B m (pick y) = V y := by
    simp only [ReservePack.volume,ReservePack.records,ReservePack.packed,V,k,n,pow_add,Nat.mul_assoc]
  have core := conform ins (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun y => out (pick y))
  have wrap := NativeFrame.fitted body (conform (fast pick Q scale pfit) vol vol (fun _ => rfl) (fun _ => rfl))
    core (conform (finish.on pick) vol vol (fun _ => rfl) (fun _ => rfl))
    (fun y => (rules_le u n B m hm hu (pick y)).trans (Nat.mul_le_mul_left 7 (vol y).le)) (fun _ => le_rfl)
  apply wrap.bound 2 1
  · intro y
    have hv : V y ≤ V y*(factor y+1) := Nat.le_mul_of_pos_right _ (by omega)
    change V y+V y*(factor y+1)+1 ≤ 2*(V y*(factor y+1)+1)
    omega
  · intro y
    change V y+1 ≤ 1*(V y+1)
    simp

end
end Controlled.Effective

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepPlace
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Execute a bit-position placement or its inverse from the shared physical header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PermutationLayout
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Loom
open IntegerMultiplication.Strip PositionProgram NearSquareRoot.Space

noncomputable section

theorem nativePullback {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permuteNative π = flatBitPullback π :=
  eq_flatBitPullback _ _ (fun a j => congrFun (permuteNative_bits π a) j)

theorem nativeUnplace {k : ℕ} (π : Equiv.Perm (Fin k)) :
    (permuteNative π).symm = flatBitPullback π.symm :=
  eq_flatBitPullback _ _ (fun a j => congrFun (permuteNative_symm_bits π a) j)

end
end Controlled.PermutationLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectiveChoice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

/-- All data accessed by the native machine comes from the literal header.
This choice packages correctness witnesses for its physically read tables. -/
noncomputable def placement (p : PassPoint) : Placement p := Classical.choice (show Nonempty (Placement p) from by
  let _ := BoxFin.modulus_neZero p.budget.valid
  obtain ⟨e,π,ctrl,mat,flags,_,pull,_⟩ := RealizesBatch.pull p.budget.valid p.long p.realizes
  exact ⟨⟨e,π,ctrl,mat,flags,fun a => pull (id : PackedAddress Unit p.fields → _) a⟩⟩)

noncomputable def nativePayload (s : Input) (a : Block 2 s.1.nativeWidth) :=
  Dusk.stock (s.2 (s.1.rank (castWord s.1.placement.width a)))

end
end Benes.PackedBatchHeader.PassPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationPassProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth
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

noncomputable abbrev source (s : Input) := Tree.fork (send s.1.descriptor) (beads s)

end
end Benes.PackedBatchHeader.PassPoint

end NearSquareRoot
end Computability
end OAI
end


