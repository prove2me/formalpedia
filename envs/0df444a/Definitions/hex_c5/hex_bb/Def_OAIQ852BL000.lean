-- Prove2me | Definitions.hex_c5.hex_bb.Def_OAIQ852BL000
-- name    : OAIQ852BL000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-18T01:39:58.106815+00:00
-- url     : https://prove2.me/theorems/c5bb1c99-eebf-5e6a-9f19-3d2b1ebf1a76
-- title:
--   Definitions bundle OAIQ852BL000 of the split of OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math) at commit d8a83e9, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1712 declarations of OpenAI's Lean: 369 definitions, 53 inductive types or structures, 48 instances, 1241 theorems and 1 other declaration. The definitions and types are `BealConjecture.bealConjecture`, `Multiset.encoderOfCardBound`, `Multiset.tab`, `OAI.Combinatorics.WeakComposition`, `OAI.Combinatorics.WeakComposition.more`, `OAI.NumberTheory.ABC.Witt.W`, `OAI.NumberTheory.ABC.Witt.W.Starts`, `OAI.NumberTheory.ABC.Witt.W.base`, `OAI.NumberTheory.ABC.Witt.W.final`, `OAI.NumberTheory.ABC.Witt.W.final_op`, `OAI.NumberTheory.ABC.Witt.W.ghost`, `OAI.NumberTheory.ABC.Witt.W.ghostFun`, `OAI.NumberTheory.ABC.Witt.W.ghost_op`, `OAI.NumberTheory.ABC.Witt.W.ideal`, `OAI.NumberTheory.ABC.Witt.W.late`, `OAI.NumberTheory.ABC.Witt.W.map`, `OAI.NumberTheory.ABC.Witt.W.mathEquiv`, `OAI.NumberTheory.ABC.Witt.W.mathRingEquiv`, `OAI.NumberTheory.ABC.Witt.W.mul_op`, `OAI.NumberTheory.ABC.Witt.W.ofDesc`, `OAI.NumberTheory.ABC.Witt.W.ofFull`, `OAI.NumberTheory.ABC.Witt.W.setup`, `OAI.NumberTheory.ABC.Witt.W.shape`, `OAI.NumberTheory.ABC.Witt.W.single`, `OAI.NumberTheory.ABC.Witt.W.slotEquiv`, `OAI.NumberTheory.ABC.Witt.W.teich`, `OAI.NumberTheory.ABC.Witt.W.trunc`, `OAI.NumberTheory.ABC.Witt.W.trunc_op`, `OAI.NumberTheory.ABC.Witt.WP`, `OAI.NumberTheory.ABC.Witt.wx`, `OAI.NumberTheory.ABC.logRootDiscriminant`, `OAI.NumberTheory.Beal.Angle`, `OAI.NumberTheory.Beal.Angle.cut`, `OAI.NumberTheory.Beal.Angle.leaf`, `OAI.NumberTheory.Beal.Angle.side`, `OAI.NumberTheory.Beal.Asymptotic`, `OAI.NumberTheory.Beal.Asymptotic.Near`, `OAI.NumberTheory.Beal.Asymptotic.Pre`, `OAI.NumberTheory.Beal.Asymptotic.Tracks`, `OAI.NumberTheory.Beal.Asymptotic.const` and 382 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory, in whole or in part: `ABC_LogRootDiscriminant`, `ABC_Witt_Basic`, `ABC_Witt_Defs`, `ABC_Witt_Eval`, `ABC_Witt_Shape`, `ABC_Witt_Vec`, `Beal_Angle`, `Beal_Asymptotic`, `Beal_Asymptotic_Iteration`, `Beal_Band`, `Beal_Bose_Query`, `Beal_Cone_AtSite`, `Beal_Cone_Back`, `Beal_Cone_Batch`, `Beal_Cone_Body`, `Beal_Cone_Concentration`, `Beal_Cone_Convexity`, `Beal_Cone_Costs`, `Beal_Cone_Deficit`, `Beal_Cone_Entropy`, `Beal_Cone_Environment`, `Beal_Cone_Family`, `Beal_Cone_Frame`, `Beal_Cone_Geometry`, `Beal_Cone_Hold`, `Beal_Cone_Leg`, `Beal_Cone_Limit`, `Beal_Cone_Mix`, `Beal_Cone_Ordinary`, `Beal_Cone_Price`, `Beal_Cone_PriceModel`, `Beal_Cone_Projection`, `Beal_Cone_Rear`, `Beal_Cone_Sector`, `Beal_Cone_Separation`, `Beal_Cone_Shear`, `Beal_Cone_Slide`, `Beal_Cone_Tap`, `Beal_Cone_Wire`, `Beal_Cut`, `Beal_Degree_Power`, `Beal_GCD`, `Beal_Gauss_Diagonal`, `Beal_Gauss_Power`, `Beal_Jets_LateGhost`, `Beal_LocalModel`, `Beal_Packet`, `Beal_ProbeCalculus_Attachment`, `Beal_ProbeCalculus_Constructors`, `Beal_ProbeCalculus_Context`, `Beal_ProbeCalculus_Decoupling`, `Beal_ProbeCalculus_Definitions`, `Beal_ProbeCalculus_Frames`, `Beal_ProbeCalculus_FreeProbes`, `Beal_ProbeCalculus_Occurrence`, `Beal_ProbeCalculus_Partition`, `Beal_ProbeCalculus_ProbeAngular`, `Beal_ProbeCalculus_ProbeBasic`, `Beal_ProbeCalculus_ProbeDefect`, `Beal_ProbeCalculus_ProbeDisplacement`, `Beal_ProbeCalculus_ProbeElementary`, `Beal_ProbeCalculus_ProbeFocus`, `Beal_ProbeCalculus_ProbeLattice`, `Beal_ProbeCalculus_ProbeLinear`, `Beal_ProbeCalculus_ProbePort`, `Beal_ProbeCalculus_ProbeRestriction`, `Beal_ProbeCalculus_ProbeShift`, `Beal_ProbeCalculus_ProbeSplice`, `Beal_ProbeCalculus_ProbeTap`, `Beal_ProbeCalculus_ProbeValuation`, `Beal_ProbeCalculus_RawProbes`, `Beal_ProbeCalculus_RawProducts`, `Beal_ProbeCalculus_ReadBounds`, `Beal_ProbeCalculus_ReadBridge`, `Beal_ProbeCalculus_ReadComap`, `Beal_ProbeCalculus_ReadEvaluation`, `Beal_ProbeCalculus_ReadInterpolation`, `Beal_ProbeCalculus_ReadLogic`, `Beal_ProbeCalculus_ReadModel`, `Beal_ProbeCalculus_ReadPack`, `Beal_ProbeCalculus_ReadRealization`, `Beal_ProbeCalculus_ReadSplit`, `Beal_ProbeCalculus_ReadTap`, `Beal_ProbeCalculus_SaturationAssignments`, `Beal_ProbeCalculus_SaturationChart`, `Beal_ProbeCalculus_SaturationDiamond`, `Beal_ProbeCalculus_SaturationSamples`, `Beal_ProbeCalculus_SaturationSupplies`, `Beal_ProbeCalculus_SaturationTransport`, `Beal_ProbeCalculus_SaturationTyping`, `Beal_ProbeCalculus_SaturationWorld`, `Beal_ProbeCalculus_Sector`, `Beal_ProbeCalculus_Series`, `Beal_ProbeCalculus_SeriesProducts`, `Beal_ProbeCalculus_Validity`, `Beal_Profile_Band`, `Beal_Profile_Covers`, `Beal_Profile_LogHaar`, `Beal_Profile_Radial`, `Beal_Profile_Shape`, `Beal_WindowPrice_Test`, `Beal_WindowProtocol_Near`, `ExtendedRiemannHypothesis_Price_Basic`, `ExtendedRiemannHypothesis_Price_Defs`, `ExtendedRiemannHypothesis_Price_Joint_Convex`, `ExtendedRiemannHypothesis_Price_Joint_Coupling`, `ExtendedRiemannHypothesis_Price_Joint_Cut`, `ExtendedRiemannHypothesis_Price_Joint_Exterior`, `ExtendedRiemannHypothesis_Price_Joint_Split`, `ExtendedRiemannHypothesis_Price_Movement`, `ExtendedRiemannHypothesis_Price_Soft`, `ExtendedRiemannHypothesis_Price_Sum`, `ExtendedRiemannHypothesis_Price_View_Basic`, `ExtendedRiemannHypothesis_Price_View_Defs`, `ExtendedRiemannHypothesis_Price_View_Expansion`, `ExtendedRiemannHypothesis_Price_View_Pure`, `ExtendedRiemannHypothesis_Price_View_Push`, `Transcendence_PeriodRelations_Score_Basic`, `Transcendence_PeriodRelations_Score_Sectors`, `Transcendence_Shared_GaussianAbsolute`, `Transcendence_Shared_MvPolynomial_Coefficient`, `Transcendence_Shared_MvPolynomial_Support`, `Transcendence_Tensor_Diagonal_GrammarSocket`, `Transcendence_Tensor_Diagonal_Soup`, `Transcendence_Tensor_Flat_Defs`, `Transcendence_Tensor_Flat_Geometry`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Layout_Basic`, `Transcendence_Tensor_Layout_Restrictions`, `Transcendence_Tensor_Price`, `Transcendence_Tensor_Price_Basic`, `Transcendence_Tensor_Price_Sums`, `Transcendence_Tensor_Tropical_Crossing`, `WeakComposition`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ852BL005`, `OAIQ852BL006`, `OAIQ852BL007`, `OAIQ852BL008` and `OAIQ852BL009`; the statements `OAI_NumberTheory_Beal_Band_lid_zero`, `OAI.NumberTheory.Beal.Band.lid_zero_q852`, `OAI_NumberTheory_Beal_Calibration_State_Regular_q_pos`, `OAI_NumberTheory_Beal_Calibration_State_Regular_top_pos`, `OAI_NumberTheory_Beal_Calibration_State_denom_pos`, `OAI_NumberTheory_Beal_Calibration_movesAPI`, `OAI_NumberTheory_Beal_ProbeCalculus_Read_UB_sup_left`, `OAI_NumberTheory_Beal_ProbeCalculus_Read_cost_tap_id_atom_up`, `OAI_NumberTheory_Beal_ProbeCalculus_World_sees_finset_sup` and `OAI_NumberTheory_Beal_bose`; the proofs of `Beal_Conjecture`, `OAI_NumberTheory_Beal_Band_lid_zero`, `OAI.NumberTheory.Beal.Band.lid_zero_q852`, `OAI_NumberTheory_Beal_Calibration_State_denom_pos`, `OAI_NumberTheory_Beal_Calibration_movesAPI`, `OAI.NumberTheory.Beal.Cyclic.Fiber.valid_three_q852`, `OAI.NumberTheory.Beal.Cyclic.degreeSix_of_global_q852`, `OAI_NumberTheory_Beal_Mordell_Chunk_all`, `OAI.NumberTheory.Beal.Mordell.Chunk.all_q852`, `OAI_NumberTheory_Beal_ProbeCalculus_World_sees_finset_sup`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.ite_q852`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_optionElim`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.optionElim_q852`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_sumElim`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.sumElim_q852`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.tag_q852`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Emits_test_zero`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.Emits.test_zero_q852`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_sum_mask` and `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Starter_sum_mask_q852`.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory, lean/OAI/Combinatorics, lean/OAI/SetTheory at commit d8a83e9

import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Positive.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Northcott
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval

section
-- module Solutions.OAIQ852BL.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h
/-- Mathlib d13f23b's `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean): the product structure
(InvariantIsing, q251). Explicitly named: the platform's `Def_InvariantIsing` declares an anonymous copy of the same
instance. -/
instance _root_.Matrix.compatMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs <| MeasurableSpace (m → n → α)
/-- Mathlib d13f23b's `BorelSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean; InvariantIsing, q258). -/
instance _root_.Matrix.compatBorelSpace {m n α : Type*} [Countable m] [Countable n] [MeasurableSpace α]
    [TopologicalSpace α] [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
  inferInstanceAs <| BorelSpace (m → n → α)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ852BL.ABC_LogRootDiscriminant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The logarithmic root discriminant -/

section

noncomputable section

namespace OAI.NumberTheory.ABC

open NumberField Real

/-- The logarithmic root discriminant. -/
def logRootDiscriminant (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / Module.finrank ℚ K

end OAI.NumberTheory.ABC
end
end
end

section
-- module Solutions.OAIQ852BL.ABC_Witt_Vec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A wrapper around truncated Witt vectors

Mathlib's truncated Witt vectors are definitionally ordinary functions,
so truncated Witt vector operations and pointwise operations (and the
operations for different primes) coexist on defeq types. Our wrapper is a
structure, and the ring operations are kept opaque. We provide explicit
maps on coefficients, a quotient map from the infinite Witt vectors
and a ring equivalence back to Mathlib's type.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt

/-- Truncated Witt vectors of length `s`. -/
structure W (p s : ℕ) (R : Type*) where
  slot : Fin s → R

namespace W

variable {p s : ℕ} {R S : Type*}

@[ext] theorem ext {x y : W p s R} (h : ∀ j, x.slot j = y.slot j) : x = y := by
  cases x; cases y; exact congrArg mk (funext h)

/-- Equivalence with the slots. -/
def slotEquiv : W p s R ≃ (Fin s → R) :=
  ⟨slot, mk, fun _ => rfl, fun _ => rfl⟩

/-- Forgetful equivalence with Mathlib. -/
def mathEquiv : W p s R ≃ TruncatedWittVector p s R :=
  ⟨fun x => .mk p x.slot, fun x => mk fun j => x.coeff j, fun _ => rfl, fun _ => rfl⟩

variable [Fact p.Prime] [CommRing R] [CommRing S]

/-- Opaque implementation to avoid unfolding Witt operations. -/
opaque setup : { _c : CommRing (W p s R) //
    letI := _c
    (∀ x y : W p s R, mathEquiv (x + y) = mathEquiv x + mathEquiv y) ∧
    ∀ x y : W p s R, mathEquiv (x * y) = mathEquiv x * mathEquiv y } :=
  ⟨mathEquiv.commRing, fun _ _ => rfl, fun _ _ => rfl⟩

instance instCommRing : CommRing (W p s R) := setup.val

/-- Ring equivalence with Mathlib. -/
def mathRingEquiv : W p s R ≃+* TruncatedWittVector p s R where
  toEquiv := mathEquiv
  map_add' := setup.property.1
  map_mul' := setup.property.2

/-- Quotient map from full Witt vectors. -/
def ofFull : WittVector p R →+* W p s R :=
  mathRingEquiv.symm.toRingHom.comp (WittVector.truncate s)

@[simp] theorem slot_ofFull (x : WittVector p R) (j : Fin s) :
    (ofFull x).slot j = x.coeff j := rfl

theorem ofFull_surjective : Function.Surjective (ofFull (p := p) (R := R) (s := s)) :=
  mathRingEquiv.symm.surjective.comp (WittVector.truncate_surjective _ _ _)


/-- A constructor for homomorphisms out of `W`. -/
def ofDesc (f : W p s R → S) (g : WittVector p R →+* S)
    (h : ∀ x, f (ofFull x) = g x) : W p s R →+* S where
  toFun := f
  map_one' := by rw [← map_one ofFull, h, map_one]
  map_zero' := by rw [← map_zero ofFull, h, map_zero]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_add, h, map_add, h, h]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_mul, h, map_mul, h, h]

/-- Apply a ring map slot-wise. -/
def map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    W p s R →+* W p s S :=
  ofDesc (fun x => mk fun j => f (x.slot j)) (ofFull.comp (WittVector.map (f : R →+* S)))
    (by intro x; ext j; simp)

/-- Base slot as a ring homomorphism. -/
def base [NeZero s] : W p s R →+* R :=
  ofDesc (fun x => x.slot 0) WittVector.constantCoeff (fun _ => rfl)


/-- Teichmüller lift. -/
def teich : R →*₀ W p s R := {
  ofFull.toMonoidHom.comp (WittVector.teichmuller p) with
  map_zero' := by simp }

/-- Truncate to shorter length. -/
def trunc {t : ℕ} (h : t ≤ s) : W p s R →+* W p t R :=
  ofDesc (fun x => mk fun j => x.slot (Fin.castLE h j)) ofFull (fun _ => rfl)

/-- Lower bound for the index of the first nonzero slot. -/
def Starts (n : ℕ) (x : W p s R) : Prop :=
  ∀ j : Fin s, j.val < n → x.slot j = 0

@[simp] theorem slot_zero (j : Fin s) : (0 : W p s R).slot j = 0 := by
  rw [← map_zero ofFull, slot_ofFull, WittVector.zero_coeff]

@[simp] theorem slot_map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (x : W p s R) (j : Fin s) :
    (map f x).slot j = f (x.slot j) := rfl

@[simp] theorem slot_teich (r : R) (j : Fin s) :
    (teich (p := p) r).slot j = if j.val = 0 then r else 0 := by
  change (WittVector.teichmuller p r).coeff j.val = _
  cases j.val <;> simp

@[simp] theorem slot_trunc {t : ℕ} (h : t ≤ s) (x : W p s R) (j : Fin t) :
    (trunc h x).slot j = x.slot (Fin.castLE h j) := rfl

end W
end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ852BL.ABC_Witt_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic identities of Witt vectors

This file covers the pure-slot formulas and basic ring consequences
in §2 of the paper, for the truncated wrapper `W`. We record:
* Disjoint addition and decomposition as sum of single slots.
* Teichmüller multiplication (arbitrary ring).
* Pure-slot multiplication in characteristic `p`.
* API for the filtration by vanishing initial slots.
* Unit criterion and description of multiplication by `p`.

We use Mathlib's full Witt vectors and in particular the projection
and Verschiebung formulas from
`Mathlib.RingTheory.WittVector.Identities`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt.W

variable {p s : ℕ} {R : Type*} [CommRing R]

/-- Vector with one possibly nonzero slot. The index need not
be in range, to allow a simpler multiplication formula. -/
@[expose] def single (i : ℕ) (r : R) : W p s R :=
  mk fun j => if j.val = i then r else 0

@[simp] theorem slot_single (i : ℕ) (r : R) (j : Fin s) :
    (single (p := p) i r).slot j = if j.val = i then r else 0 := rfl

variable [Fact p.Prime]

/-! ## Full Witt vector auxiliary formulas -/

section
open WittVector MvPolynomial

theorem teich_pow_isPoly (k : ℕ) :
    IsPoly p (fun _ _ x => teichmuller p ((x.coeff 0)^k)) := by
  refine ⟨fun j => if j = 0 then X 0^k else 0, ?_⟩
  intro A _ x
  ext j
  cases j with
  | zero => rw [teichmuller_coeff_zero]; simp
  | succ j => rw [teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ j)]; simp

theorem frob_teich (r : R) :
    WittVector.frobenius (teichmuller p r) = teichmuller p (r^p) := by
  have hi := IsPoly.comp (hg := frobenius_isPoly p) (hf := teich_pow_isPoly 1)
  have := hi.ext (teich_pow_isPoly p) (by
    intro A _ x n
    simp only [Function.comp_apply, ghostComponent_frobenius, ghostComponent_teichmuller,
      pow_one, pow_succ' p n, pow_mul]) R (teichmuller p r)
  simpa using this

theorem iterate_frob_teich (r : R) (n : ℕ) :
    WittVector.frobenius^[n] (teichmuller p r) = teichmuller p (r^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, frob_teich, pow_succ, pow_mul]

theorem single_eq_full (i : ℕ) (r : R) :
    single (p := p) (s := s) i r =
    ofFull (verschiebung^[i] (teichmuller p r)) := by
  ext j
  rw [slot_single, slot_ofFull]
  generalize j.val = n
  by_cases h : n < i
  · rw [ite_eq_right (ne_of_lt h), iterate_verschiebung_coeff_eq_zero _ h]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt h)
  rw [iterate_verschiebung_coeff]
  cases k with
  | zero => simp
  | succ k => rw [ite_eq_right (by omega), teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ k)]

end

/-! ## Disjoint addition -/

theorem ofFull_full (x : W p s R) :
    ofFull (s := s) (mathEquiv x).out = x := by
  ext; rw [slot_ofFull, TruncatedWittVector.coeff_out]; rfl

theorem slot_add_of_disjoint (x y : W p s R)
    (h : ∀ j, x.slot j = 0 ∨ y.slot j = 0) (i : Fin s) :
    (x + y).slot i = x.slot i + y.slot i := by
  rw [← ofFull_full x, ← ofFull_full y, ← map_add]
  simp only [slot_ofFull]
  apply WittVector.coeff_add_of_disjoint
  intro n
  unfold TruncatedWittVector.out
  dsimp only
  split
  · exact h _
  · exact Or.inl rfl

theorem slot_sum_single (t : Finset (Fin s)) (f : Fin s → R) (i : Fin s) :
    (∑ j ∈ t, single (p := p) j.val (f j)).slot i = if i ∈ t then f i else 0 := by
  induction t using Finset.induction_on generalizing i with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, slot_add_of_disjoint]
    · by_cases h : i = j
      · subst i; simp [ih, hj]
      · simp [ih, h, (mt Fin.ext h)]
    intro k
    rw [slot_single, ih]
    split
    next h =>
      obtain rfl := Fin.ext h
      exact Or.inr (ite_eq_right hj)
    · exact Or.inl rfl

theorem sum_single (x : W p s R) :
    (∑ j : Fin s, single j.val (x.slot j)) = x := by
  ext; simp [slot_sum_single]

/-! ## Pure-slot formulas -/

@[simp] theorem single_zero (i : ℕ) :
    single (p := p) (s := s) i (0 : R) = 0 := by ext; simp

theorem teich_mul_single (r : R) (i : ℕ) (t : R) :
    teich (p := p) (s := s) r * single i t = single i (r^(p^i) * t) := by
  change ofFull (WittVector.teichmuller p r) * _ = _
  rw [mul_comm, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul_left, iterate_frob_teich, ← map_mul,
    mul_comm t]

/-- Multiplication by a Teichmüller representative acts diagonally. -/
theorem slot_teich_mul (r : R) (x : W p s R) (j : Fin s) :
    (teich r * x).slot j = r^(p^j.val) * x.slot j := by
  conv_lhs => rw [← sum_single x, Finset.mul_sum]
  simp only [teich_mul_single]
  rw [slot_sum_single, ite_eq_left (Finset.mem_univ _)]

/-! ## Vanishing initial slots -/

variable {m n : ℕ} {x y : W p s R}

/-- Kernel of truncation to length `n` (zero ideal when `n ≥ s`). -/
@[expose] def ideal (n : ℕ) : Ideal (W p s R) :=
  RingHom.ker (trunc (min_le_right n s))

theorem mem_ideal : x ∈ ideal n ↔ Starts n x := by
  rw [ideal, RingHom.mem_ker]
  constructor
  · intro h j hj
    have := congrArg (fun z => z.slot ⟨j.val, lt_min hj j.isLt⟩) h
    rw [slot_trunc, slot_zero] at this
    exact this
  · intro h
    ext j
    rw [slot_trunc, slot_zero]
    exact h _ (lt_of_lt_of_le j.isLt (min_le_left _ _))

namespace Starts

theorem add (hx : Starts n x) (hy : Starts n y) : Starts n (x + y) :=
  mem_ideal.mp (add_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))

open WittVector in
theorem iff_v : Starts n x ↔
    ∃ z, x = ofFull (verschiebung^[n] z) := by
  constructor
  · intro h
    refine ⟨⟨fun k => (mathEquiv x).out.coeff (k+n)⟩, ?_⟩
    ext ⟨j, hj⟩
    rw [slot_ofFull]
    by_cases hj' : j < n
    · rw [iterate_verschiebung_coeff_eq_zero _ hj']
      exact h _ hj'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hj')
    rw [Fin.val_mk, iterate_verschiebung_coeff]
    exact ((mathEquiv x).coeff_out ⟨_,hj⟩).symm
  · rintro ⟨z,rfl⟩ i hi
    rw [slot_ofFull, iterate_verschiebung_coeff_eq_zero _ hi]

open WittVector in
theorem slot_add (i : Fin s) (hx : Starts i.val x) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  have h (z : WittVector p R) : (verschiebung^[i.val] z).coeff i = z.coeff 0 := by
    simpa using iterate_verschiebung_coeff z i.val 0
  rw [← map_add, ← iterate_map_add, slot_ofFull, slot_ofFull, slot_ofFull, h, h, h,
    add_coeff_zero]

end Starts

/-- If one summand vanishes in earlier slots, addition is ordinary on
the given slot. -/
theorem slot_add_of_starts (x : W p s R) (i : Fin s) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  let a : W p s R := mk fun j => if j.val < i.val then x.slot j else 0
  let b : W p s R := mk fun j => if j.val < i.val then 0 else x.slot j
  have hb : Starts i.val b := by intro j hj; simp [b,hj]
  have he {c : W p s R} (hc : Starts i.val c) :=
    slot_add_of_disjoint a c (fun j => by
      by_cases h : j.val < i.val
      · exact Or.inr (hc _ h)
      · exact Or.inl (by simp [a,h]))
  have hx : a + b = x := by
    ext j
    rw [he hb]
    by_cases h : j.val < i.val <;> simp [a,b,h]
  rw [← hx, add_assoc, he (hb.add hy), he hb, hb.slot_add i hy, add_assoc]

end OAI.NumberTheory.ABC.Witt.W
end
end
end

section
-- module Solutions.OAIQ852BL.ABC_Witt_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Witt variables, Witt jets

Scalar polynomials `WP σ s R` on `σ` many Witt variables of length `s`
are ordinary multivariate polynomials on the slots, indexed by
`σ × Fin s`. We evaluate with `waeval` at a tuple of Witt vectors,
and put the variables themselves together as `wx` to construct Witt
vectors of polynomials.

`Jet` encodes congruence of two such polynomials through a weight.
`invDeriv` is the corresponding invariant derivative. `wt`, `scaledWt`
and `energy` are weights on the slots. Sum with multiplicity on monomials
using `Finsupp.weight`, and express degree bounds with `Deg`, etc.

See §2, in particular "Witt polynomials and jets" and "Substitution
and translation".
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

/-- Scalar polynomial. -/
abbrev WP (σ : Type*) (s : ℕ) (R : Type*) [CommSemiring R] :=
  MvPolynomial (σ × Fin s) R

variable {p s : ℕ} {σ τ R A : Type*} [CommRing R] [CommRing A]

/-- Witt variable. -/
def wx (i : σ) : W p s (WP σ s R) :=
  W.mk fun j => X (i, j)

end OAI.NumberTheory.ABC.Witt
end
end
end

section
-- module Solutions.OAIQ852BL.ABC_Witt_Eval
attribute [-simp] _root_.OAI.NumberTheory.ABC.Witt.W.single_zero _root_.OAI.NumberTheory.ABC.Witt.W.slot_single
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Evaluation and composition on Witt variables

The basic method of proving polynomial identities is mapping to
another coefficient ring, in particular a polynomial ring. For example,
to simplify `g (waeval (...) f)`:
* apply `algHom_waeval` (or `ringHom_waeval`),
* push the resulting `W.map g` through Witt operations with `map_mul`
  etc.,
* simplify on `wx` and on `W.map C`.

We use `[simp]` for elementary formulas such as `map_waeval_wx`,
but not for composition formulas like `algHom_waeval`.
-/

section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} {σ τ R A B : Type*}
variable [CommRing R] [CommRing A] [CommRing B]

/-! ## Basic evaluation -/

@[simp] theorem slot_wx (i : σ) (j : Fin s) :
    (wx (p := p) (R := R) i).slot j = X (i, j) := rfl

variable [Fact p.Prime]

/-! ## Mapping Witt vectors -/

namespace W

@[simp] theorem map_id (x : W p s R) : map (RingHom.id R) x = x := rfl

@[simp] theorem base_map [NeZero s] {F : Type*} [FunLike F R A] [RingHomClass F R A]
    (f : F) (x : W p s R) :
    base (map f x) = f (base x) := rfl

@[simp] theorem map_teich {F : Type*} [FunLike F R A] [RingHomClass F R A]
    (f : F) (x : R) :
    map (p := p) (s := s) f (teich x) = teich (f x) := by
  ext j; simp only [slot_map, slot_teich]; split
  · rfl
  · exact map_zero _

@[simp] theorem algHom_map_C [Algebra R A] (g : MvPolynomial τ R →ₐ[R] A)
    (x : W p s R) :
    map g (map C x) = map (algebraMap R A) x := by
  ext j
  simp only [slot_map]
  exact g.commutes _

end W

@[simp] theorem map_map_wx (g : R →+* A) (i : σ) :
    W.map (p := p) (s := s) (map g) (wx i) = wx i := by ext; simp

@[simp] theorem map_map_map_C (g : R →+* A) (x : W p s R) :
    W.map (map (σ := σ) g) (W.map C x) = W.map C (W.map g x) := by ext; simp

/-! ## Composing with evaluation -/

/-! ## Translations -/

/-! ## Evaluating a Witt ring polynomial -/

@[simp] theorem base_wx [NeZero s] (i : σ) :
    W.base (wx (p := p) (s := s) (R := R) i) = X (i, 0) := rfl

end OAI.NumberTheory.ABC.Witt
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Shape
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile

/-- A positively graded additive group functor whose elements have
unrestricted coordinates over every ring. -/
structure Shape where
  X : Type → Type
  [group (R : Type) [CommRing R] : AddCommGroup (X R)]
  D : Type
  [finite : Finite D]
  w : D → ℕ
  pos : ∀ d, 0 < w d
  coord {R : Type} [CommRing R] : X R ≃ (D → R)
  map {R A : Type} [CommRing R] [CommRing A] : (R →+* A) → (X R →+ X A)
  scale {R : Type} [CommRing R] : R → (X R →+ X R)
  coord_map {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (x : X R) (d : D) : coord (map f x) d = f (coord x d)
  coord_scale {R : Type} [CommRing R] (c : R) (x : X R) (d : D) :
    coord (scale c x) d = c ^ w d * coord x d

attribute [instance] Shape.group Shape.finite
attribute [simp] Shape.coord_map Shape.coord_scale

namespace Shape

variable {R A : Type} [CommRing R] [CommRing A] (S : Shape)

instance instFiniteX [Finite R] : Finite (S.X R) := Finite.of_equiv _ S.coord.symm

@[simp]
lemma coord_zero (d : S.D) : S.coord (0 : S.X R) d = 0 := by
  simpa [zero_pow (S.pos d).ne'] using S.coord_scale (0 : R) 0 d

abbrev id : Shape where
  X R := R
  group := by intros; infer_instance
  D := Unit
  w _ := 1
  pos _ := Nat.zero_lt_succ _
  coord := (Equiv.funUnique _ _).symm
  map f := f.toAddMonoidHom
  scale c := AddMonoidHom.mulLeft c
  coord_map _ _ _ := rfl
  coord_scale _ _ _ := by rw [pow_one]; rfl

/-- A homogeneous additive map of weighted degree `n/m`. -/
structure Unary (m n : ℕ) (S T : Shape) where
  f {R : Type} [CommRing R] : S.X R →+ T.X R
  map_f {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) (x : S.X R) :
    T.map φ (f x) = f (S.map φ x)
  f_scale {R : Type} [CommRing R] (c : R) (x : S.X R) :
    f (S.scale (c ^ m) x) = T.scale (c ^ n) (f x)

/-- A bilinear map of weighted degree one in each variable. -/
structure Bilin (S T U : Shape) where
  f {R : Type} [CommRing R] : S.X R →+ T.X R →+ U.X R
  map_f {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) (x : S.X R) (y : T.X R) :
    U.map φ (f x y) = f (S.map φ x) (T.map φ y)
  scale_l {R : Type} [CommRing R] (c : R) (x : S.X R) (y : T.X R) :
    f (S.scale c x) y = U.scale c (f x y)
  scale_r {R : Type} [CommRing R] (c : R) (x : S.X R) (y : T.X R) :
    f x (T.scale c y) = U.scale c (f x y)

/-- Criterion for exactness under pullback of a unary map:
each input coordinate occurs as some output coordinate with matching weights. -/
def Unary.Reflects {m n : ℕ} {S T : Shape} (g : Unary m n S T) : Prop :=
  ∀ i, ∃ j, m * S.w i = n * T.w j ∧
    ∀ {R : Type} [CommRing R] (x : S.X R), T.coord (g.f x) j = S.coord x i

end Shape
end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.ABC_Witt_Shape
attribute [-simp] _root_.OAI.NumberTheory.ABC.Witt.W.algHom_map_C _root_.OAI.NumberTheory.ABC.Witt.W.base_map _root_.OAI.NumberTheory.ABC.Witt.W.map_id _root_.OAI.NumberTheory.ABC.Witt.W.map_teich _root_.OAI.NumberTheory.ABC.Witt.base_wx _root_.OAI.NumberTheory.ABC.Witt.map_map_map_C _root_.OAI.NumberTheory.ABC.Witt.map_map_wx _root_.OAI.NumberTheory.ABC.Witt.slot_wx
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

open OAI.NumberTheory.Beal.Profile

namespace OAI.NumberTheory.ABC.Witt.W

variable {R T : Type} [CommRing R] [CommRing T]
variable {p : ℕ} [Fact p.Prime] {m n : ℕ}

/-! ## Truncated operations -/

@[simp] lemma trunc_ofFull (h : m ≤ n) (x : WittVector p R) :
    trunc h (ofFull x) = ofFull x := rfl

lemma trunc_surjective (h : m ≤ n) :
    Function.Surjective (trunc (p := p) (R := R) h) := by
  rintro x
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  exact ⟨ofFull x, rfl⟩

@[simp] lemma trunc_teich (h : m ≤ n) (x : R) :
    trunc (p := p) h (teich x) = teich x := rfl

@[simp] lemma trunc_refl (x : W p n R) :
    trunc le_rfl x = x := rfl

/-- Embedding into the final coordinate of W of length n+1. -/
def final : R →+ W p (n+1) R where
  toFun := single n
  map_zero' := single_zero _
  map_add' x y := by
    ext j
    rw [slot_add_of_starts]
    · rw [slot_single, slot_single, slot_single]; split <;> simp
    · intro k hk
      rw [slot_single, ite_eq_right (by omega)]

@[simp] lemma slot_final (x : R) (j : Fin (n+1)) :
    (final (p := p) x).slot j = if j.val = n then x else 0 := rfl

@[simp] lemma map_final (f : R →+* T) (x : R) :
    map (p := p) (s := n+1) f (final x) = final (f x) := by
  ext
  simp [apply_ite f]

lemma exact_final :
    Function.Exact final (trunc (p := p) (R := R) (n.le_succ)) := by
  intro x
  constructor
  · intro hx
    refine ⟨x.slot (Fin.last n), ?_⟩
    ext j
    rw [slot_final]; split
    · rename_i hj; rw [show Fin.last n = j from Fin.ext hj.symm]
    · let k : Fin n := ⟨j, by omega⟩
      rw [← show (k.castLE n.le_succ) = j from rfl, ← slot_trunc, hx, slot_zero]
  · rintro ⟨x,rfl⟩
    ext
    rw [slot_trunc, slot_final, Fin.val_castLE, ite_eq_right (by omega), slot_zero]

def ghostFun (x : W p (n+1) R) :=
  ∑ j : Fin (n+1), (p : R) ^ j.val * x.slot j ^ (p ^ (n - j.val))

lemma ghostFun_ofFull (x : WittVector p R) :
    ghostFun (n := n) (ofFull x) = WittVector.ghostComponent n x := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The final ghost map. -/
@[no_expose] def ghost : W p (n+1) R →+* R :=
  ofDesc ghostFun (WittVector.ghostComponent _) ghostFun_ofFull

lemma ghost_ofFull (x : WittVector p R) :
    ghost (n := n) (ofFull x) = WittVector.ghostComponent n x :=
  ghostFun_ofFull _

lemma ghost_def' (x : W p (n+1) R) : ghost x = ghostFun x := rfl

lemma ghost_def (x : W p (n+1) R) :
    ghost x = ∑ j : Fin (n+1), (p : R) ^ j.val * x.slot j ^ (p ^ (n - j.val)) := ghost_def' x

@[simp] lemma ghost_teich (x : R) :
    ghost (n := n) (p := p) (teich x) = x ^ (p ^ n) := by
  change ghost (n := n) (ofFull (WittVector.teichmuller p x)) = _
  rw [ghost_ofFull, WittVector.ghostComponent_teichmuller]

lemma ghost_map (f : R →+* T) (x : W p (n+1) R) :
    ghost (map f x) = f (ghost x) := by
  simp [ghost_def]

instance instFinite [Finite R] : Finite (W p n R) := Finite.of_equiv _ slotEquiv.symm

/-! ## Weighted shape -/

variable (p n)

/-- W with the usual positive grading. -/
abbrev shape : Shape where
  X := W p n
  group := by intros; infer_instance
  D := Fin n
  w i := p ^ i.val
  pos i := pow_pos (Fact.out (p := p.Prime)).pos _
  coord := slotEquiv
  map f := (map f).toAddMonoidHom
  scale r := AddMonoidHom.mulLeft (teich r)
  coord_map _ _ _ := rfl
  coord_scale := slot_teich_mul

@[simp] lemma card_shape : Nat.card (shape p n).D = n :=
  Nat.card_fin n

abbrev final_op : Shape.Unary (p^n) 1 .id (shape p (n+1)) where
  f := final
  map_f := map_final
  f_scale c x := by
    rw [pow_one]
    exact (teich_mul_single c n x).symm

lemma reflects_final : (final_op p n).Reflects := by
  intro _
  refine ⟨Fin.last n, ?_, fun x => ite_eq_left rfl⟩
  exact (mul_one _).trans (one_mul _).symm

abbrev ghost_op : Shape.Unary 1 (p^n) (shape p (n+1)) .id where
  f := ghost.toAddMonoidHom
  map_f f x := (ghost_map f x).symm
  f_scale c x := by
    change ghost (teich (c ^ 1) * x) = c ^ (p ^ n) * ghost x
    rw [map_mul, ghost_teich, pow_one]

abbrev mul_op : Shape.Bilin (shape p n) (shape p n) (shape p n) where
  f := AddMonoidHom.mul
  map_f f := map_mul (map f)
  scale_l c := mul_assoc (teich c)
  scale_r c x := mul_left_comm x (teich c)

variable {n}

abbrev trunc_op (h : m ≤ n) : Shape.Unary 1 1 (shape p n) (shape p m) where
  f := (trunc h).toAddMonoidHom
  map_f _ _ := rfl
  f_scale c x := map_mul (trunc h) (teich (c ^ 1)) x

end OAI.NumberTheory.ABC.Witt.W
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Layout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Layouts for finite tensors

Our tensors are arrays `X → K` where `X` is typically built from products,
dependent function types, etc. The layout describes how to interpret `X` as
a product over sites, while retaining convenient indices.

For example the same matrix `T : A × B → K` can live at sites `s,t` with
layout `(Layout.atom s A).prod (Layout.atom t B)`, including when the
sites coincide. `L.rel s x y` says `x,y` agree at site `s`; these tests are
usually easy by simp. Thus we can move, regroup, tensor, etc., without
depending on heterogeneous equalities.

For nonempty `X` the conditions mean `X` is exactly a product over sites:
the map into the product of the site quotients is bijective. We permit empty
tensor formats even on the empty site set (where this description need not
hold). We permit infinite site sets; a finite tensor format then has finite
layout support.

This file gives the definitions including restrictions and some basic API.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

structure Layout (S X : Type) where
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  separate : ∀ {x y}, (∀ s, rel s x y) → x = y
  glue : ∀ (_ : X) (f : S → X), ∃ x, ∀ s, rel s x (f s)

variable {S S' X Y Z I K : Type}

namespace Layout

@[ext]
theorem ext {L M : Layout S X} (h : ∀ s x y, L.rel s x y ↔ M.rel s x y) : L = M := by
  have : L.rel = M.rel := by funext s x y; exact propext (h s x y)
  cases L; cases M; cases this; rfl

@[simp, refl]
theorem refl (L : Layout S X) (s : S) (x : X) : L.rel s x x :=
  (L.equivalence s).refl x

theorem symm (L : Layout S X) {s : S} {x y : X} (h : L.rel s x y) : L.rel s y x :=
  (L.equivalence s).symm h

theorem trans (L : Layout S X) {s : S} {x y z : X}
    (h : L.rel s x y) (k : L.rel s y z) : L.rel s x z :=
  (L.equivalence s).trans h k

/-- Everything at a single site. -/
def atom (s : S) (X : Type) : Layout S X where
  rel t x y := t = s → x = y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  separate h := h s rfl
  glue _ f := ⟨_, fun _ e => congrArg f e.symm⟩

@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl

/-- Canonical layout on trivial formats. -/
def subsingle (S X : Type) [Subsingleton X] : Layout S X where
  rel _ _ _ := True
  equivalence _ := ⟨fun _ => ⟨⟩, id, fun _ => id⟩
  separate _ := Subsingleton.elim ..
  glue x _ := ⟨x, fun _ => ⟨⟩⟩

def prod (L : Layout S X) (M : Layout S Y) : Layout S (X × Y) where
  rel s a b := L.rel s a.1 b.1 ∧ M.rel s a.2 b.2
  equivalence s :=
    ⟨fun a => ⟨L.refl s a.1, M.refl s a.2⟩,
      fun h => ⟨L.symm h.1, M.symm h.2⟩,
      fun h k => ⟨L.trans h.1 k.1, M.trans h.2 k.2⟩⟩
  separate h := Prod.ext (L.separate fun s => (h s).1) (M.separate fun s => (h s).2)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue a.1 fun s => (f s).1
    obtain ⟨y,hy⟩ := M.glue a.2 fun s => (f s).2
    exact ⟨(x,y), fun s => ⟨hx s, hy s⟩⟩

def pi {A : I → Type} (L : ∀ i, Layout S (A i)) : Layout S (∀ i, A i) where
  rel s a b := ∀ i, (L i).rel s (a i) (b i)
  equivalence s :=
    ⟨fun a i => (L i).refl s (a i),
      fun h i => (L i).symm (h i),
      fun h k i => (L i).trans (h i) (k i)⟩
  separate h := funext fun i => (L i).separate fun s => h s i
  glue a f := by
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice fun i => (L i).glue (a i) fun s => f s i
    exact ⟨x, fun s i => hx i s⟩

/-- Change tensor index presentation. -/
def comap (L : Layout S X) (e : Y ≃ X) : Layout S Y where
  rel s a b := L.rel s (e a) (e b)
  equivalence s := ⟨fun a => L.refl s (e a), fun h => L.symm h, fun h k => L.trans h k⟩
  separate h := e.injective (L.separate h)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue (e a) fun s => e (f s)
    exact ⟨e.symm x, by simpa only [Equiv.apply_symm_apply]⟩

/-- Rename or merge sites. -/
def map (L : Layout S X) (f : S → S') : Layout S' X where
  rel t x y := ∀ s, f s = t → L.rel s x y
  equivalence t :=
    ⟨fun x s _ => L.refl s x,
      fun h s e => L.symm (h s e),
      fun h k s e => L.trans (h s e) (k s e)⟩
  separate h := L.separate fun s => h (f s) s rfl
  glue x g := by
    obtain ⟨y,hy⟩ := L.glue x fun s => g (f s)
    exact ⟨y, fun t s e => e ▸ hy s⟩

abbrev pow (L : Layout S X) (n : ℕ) : Layout S (Fin n → X) := pi (fun _ => L)

abbrev wire (s t : S) (X : Type) := (atom s X).prod (atom t X)

abbrev shared (f : I → S) (X : Type) := pi (fun i => atom (f i) X)

variable (L : Layout S X) (M : Layout S Y)

@[simp]
theorem rel_subsingle [Subsingleton X] (s : S) (x y : X) :
    (subsingle S X).rel s x y := trivial

@[simp]
theorem rel_prod (s : S) (a b : X × Y) :
    (L.prod M).rel s a b ↔ L.rel s a.1 b.1 ∧ M.rel s a.2 b.2 := Iff.rfl

@[simp]
theorem rel_pi {A : I → Type} (Ls : ∀ i, Layout S (A i)) (s : S) (a b : ∀ i, A i) :
    (pi Ls).rel s a b ↔ ∀ i, (Ls i).rel s (a i) (b i) := Iff.rfl

@[simp]
theorem rel_comap (e : Y ≃ X) (s : S) (a b : Y) :
    (L.comap e).rel s a b ↔ L.rel s (e a) (e b) := Iff.rfl

@[simp]
theorem rel_map (f : S → S') (t : S') (x y : X) :
    (L.map f).rel t x y ↔ ∀ s, f s = t → L.rel s x y := Iff.rfl

def supp : Set S := {s | ∃ x y, ¬ L.rel s x y}

theorem rel_of_notMem {s : S} (h : s ∉ L.supp) (x y : X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩

/-- A function depending only on the site `s`. -/
def At (s : S) (f : X → K) : Prop :=
  ∀ x y, L.rel s x y → f x = f y

/-- A reindexing function that acts independently at each site. -/
def Local (f : X → Y) : Prop :=
  ∀ s, ∀ ⦃x y⦄, L.rel s x y → M.rel s (f x) (f y)

/-- A pure (simple) tensor: a finite product of site-local functions
times a scalar. Includes the zero tensor. -/
def Pure [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x

/-- Restriction in the direction `T` → `U`: apply a product of site-local
linear maps to `T`. For finite formats (as intended) `∑ᶠ` is just `∑`.
Using `∑ᶠ` keeps this definition independent of choices of `Fintype`s. -/
def Res (L : Layout S X) [CommSemiring K] (T : X → K)
    (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x,y)

theorem res_iff [Fintype X] [CommSemiring K] (T : X → K) (U : Y → K) :
    L.Res T M U ↔ ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x,y) := by
  simp only [Res, finsum_eq_sum_of_fintype]

end Layout

/-! ## Tensor products -/

def tmul [Mul K] (T : X → K) (U : Y → K) : X × Y → K :=
  fun p => T p.1 * U p.2

def tpi [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) : (∀ i, A i) → K :=
  fun x => ∏ i, T i (x i)

abbrev tpow [CommMonoid K] (T : X → K) (n : ℕ) : (Fin n → X) → K :=
  tpi (fun _ => T)

@[simp] theorem tmul_apply [Mul K] (T : X → K) (U : Y → K) (p : X × Y) :
    tmul T U p = T p.1 * U p.2 := rfl

@[simp] theorem tpi_apply [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) (x : ∀ i, A i) :
    tpi T x = ∏ i, T i (x i) := rfl

theorem tpow_apply [CommMonoid K] (T : X → K) (n : ℕ) (x : Fin n → X) :
    tpow T n x = ∏ i, T (x i) := rfl

/-! ## Shared labels -/

open Classical

def wire (X K : Type) [Zero K] [One K] : X × X → K :=
  fun p => if p.1 = p.2 then 1 else 0

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Price
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor price bounds

We use a **synthetic supply** predicate `TP` for tensor price upper bounds,
rather than committing to a particular dual price function.

Roughly, `TP L T p` means that tensor powers can be supplied by short sums of
wire networks at asymptotic cost at most `p` per copy. This is deliberately a
weak requirement. Each summand can have its own wires, cost allocation,
auxiliary sites and local tensors. Restrictions are exact but the magnitudes
and fields of definition of coefficients are not controlled.

This module defines the predicate and associated data. Rules (including
sharp sum bounds) and obstructions are developed separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {S X : Type}

/-- Format size in bits. For empty (or infinite) types this defaults to 0. -/
def bits (X : Type) : ℝ := Real.logb 2 (Nat.card X)

/-- Half the perimeter. -/
def perim3 [Dist S] (a b c : S) := (dist a b + dist b c + dist c a)/2

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Flat_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordinary flat prices for arithmetic transfer in EP

These definitions are for Paper 3 ("EP", e and π) transfer results,
also Paper 4's specialized transfer. For ordinary flat prices we use
`SensorTwo.FlatTest` (also applicable in Paper 1). As we'll detail
separately, these are exactly ordinary flat prices: the direct sum convention
with common formats is harmless by zero-padding; the axioms force all normalizations.
`FTP` is an upper bound on price, i.e., the supremum of log prices.
We use it at nonempty finite layouts.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical

/-- Gaussian mean width in the normalization of EP. -/
def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Sector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

export OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory ProbabilityTheory

/-- Closed slope interval of positive length. -/
@[ext] structure Sector where
  lo : ℝ
  hi : ℝ
  lt : lo < hi

namespace Sector

variable {I J : Sector}

instance instInhabited : Inhabited Sector := ⟨⟨0,1,zero_lt_one⟩⟩

instance instSetLikeReal : SetLike Sector ℝ where
  coe I := Set.Icc I.lo I.hi
  coe_injective := by
    intro I J h
    obtain ⟨hl, hh⟩ := (Set.Icc_eq_Icc_iff I.lt.le).mp h
    exact Sector.ext hl hh

instance instPartialOrder : PartialOrder Sector := PartialOrder.lift _ SetLike.coe_injective

theorem le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Set.Icc_subset_Icc_iff I.lt.le

@[simp] theorem lo_mem (I : Sector) : I.lo ∈ I := ⟨le_rfl,I.lt.le⟩
@[simp] theorem hi_mem (I : Sector) : I.hi ∈ I := ⟨I.lt.le,le_rfl⟩

instance instSemilatticeSup : SemilatticeSup Sector where
  sup I J := ⟨min I.lo J.lo, max I.hi J.hi,
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le I.lt (le_max_left _ _))⟩
  le_sup_left _ _ := le_iff.mpr ⟨min_le_left .., le_max_left ..⟩
  le_sup_right _ _ := le_iff.mpr ⟨min_le_right .., le_max_right ..⟩
  sup_le _ _ _ hi hj := by
    rw [le_iff] at *
    exact ⟨le_min hi.1 hj.1, max_le hi.2 hj.2⟩

@[simp] theorem lo_sup : (I ⊔ J).lo = min I.lo J.lo := rfl
@[simp] theorem hi_sup : (I ⊔ J).hi = max I.hi J.hi := rfl

end Sector

/-- The vertical line. -/
def up (h : ℝ) : Plane := PiLp.single 2 1 h

/-- Temperature in direction (s, 1). -/
def temp (s : ℝ) (a : Plane) : ℝ := a 0 * s + a 1

/-- Highest temperature (zero if no sites). -/
def topTemp (S : Finset Plane) (s : ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h (temp s) else 0

/-- Slope measure (probability measure on the line). -/
def slopeVol : Measure ℝ :=
  ((stdGaussian Plane).withDensity (fun g => ENNReal.ofReal (Real.sqrt (2 * Real.pi) * g 1))).map
    fun g => g 0 / g 1

def Sector.mass (I : Sector) : ℝ := slopeVol.real I

def Sector.width (I : Sector) (f : ℝ → ℝ) : ℝ := ∫ s in (I : Set ℝ), f s ∂slopeVol

/-- Sectorial width of a finite set of sites. -/
def Sector.w (I : Sector) (S : Finset Plane) : ℝ := I.width (topTemp S)

def Sector.dot (I : Sector) (a : Plane) : ℝ := I.width (fun s => temp s a)

variable (s h k c : ℝ) (a b : Plane)

@[simp] theorem temp_up : temp s (up h) = h := by simp [temp, up]

@[simp] theorem up_zero : up 0 = 0 := by simp [up]

theorem up_add : up (h+k) = up h + up k := by
  ext i; simp [up, PiLp.single_apply]; split <;> simp
theorem up_mul (c h : ℝ) : up (c*h) = c • up h := by
  ext i; simp [up, PiLp.single_apply]

@[simp] theorem temp_zero : temp s 0 = 0 := by simp [temp]
@[simp] theorem temp_add : temp s (a + b) = temp s a + temp s b := by simp [temp] <;> ring
@[simp] theorem temp_neg : temp s (-a) = -temp s a := by simp [temp] <;> ring
@[simp] theorem temp_sub : temp s (a - b) = temp s a - temp s b := by simp [sub_eq_add_neg]
@[simp] theorem temp_smul : temp s (c • a) = c * temp s a := by simp [temp] <;> ring

end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Angle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open Cone

/-- The sectors about a bilinear gate. All slopes in `[-1,1]`. Left, right
and middle sectors have equal mass, and collisions taking left and right
directions to middle use almost equal shares. A backup slightly enlarged
middle sector contains the symmetric means strictly.
-/
structure Angle where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1/10
  ω : ℝ
  omega_eq : ω = η^2 / 100
  all : Sector
  left : Sector
  right : Sector
  mid : Sector
  wide : Sector
  left_le : left ≤ all
  right_le : right ≤ all
  mid_le_wide : mid ≤ wide
  wide_le : wide ≤ all
  all_lo : -1 ≤ all.lo
  all_hi : all.hi ≤ 1
  left_lt_wide : left.hi < wide.lo
  wide_lt_right : wide.hi < right.lo
  mass_left : left.mass = ω
  mass_right : right.mass = ω
  mass_mid : mid.mass = ω
  mass_wide_le : wide.mass ≤ (1+η)*ω
  mean_lo : wide.lo < (left.lo + right.lo) / 2
  mean_hi : (left.hi + right.hi) / 2 < wide.hi
  radii_wide {x y z r₁ r₂ r : ℝ} (hx : x ∈ left) (hy : y ∈ right)
      (hz : z ∈ wide) (hr : 0 ≤ r) (he : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
      r₁ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) ∧ r₂ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r)

namespace Angle
variable (g : Angle)

lemma mid_le : g.mid ≤ g.all := g.mid_le_wide.trans g.wide_le

lemma radii {x y z r₁ r₂ r : ℝ} (hx : x ∈ g.left) (hy : y ∈ g.right) (hz : z ∈ g.mid)
    (hr : 0 ≤ r) (he : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
    r₁ ∈ Set.Icc ((1-g.η)/2*r) ((1+g.η)/2*r) ∧ r₂ ∈ Set.Icc ((1-g.η)/2*r) ((1+g.η)/2*r) :=
  g.radii_wide hx hy (g.mid_le_wide hz) hr he hv

attribute [simp] mass_left mass_right mass_mid

/-- Inputs numbered zero (`false`) and one (`true`). -/
def side (b : Bool) : Sector := cond b g.right g.left

@[simp] lemma side_false : g.side false = g.left := rfl
@[simp] lemma side_true : g.side true = g.right := rfl

lemma side_le (b) : g.side b ≤ g.all := by
  cases b
  · exact g.left_le
  · exact g.right_le

@[simp] lemma mass_side (b) : (g.side b).mass = g.ω := by cases b <;> simp

end Angle
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Asymptotic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prices modulo vanishing errors

The ordered real vector space `OAI.NumberTheory.Beal.Asymptotic u` treats inequalities between
possibly divergent quantities up to errors going to zero along the ultrafilter
`u`. All elements between real constants are real constants.
-/

section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Beal

variable {ι : Type*} (u : Ultrafilter ι)

def vanishing : Submodule ℝ (ι → ℝ) where
  carrier := {f | Tendsto f u (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' {f g} hf hg := by
    show Tendsto (fun i => f i + g i) u (𝓝 0)
    simpa using Tendsto.add hf hg
  smul_mem' c f hf := by
    show Tendsto (fun i => c * f i) u (𝓝 0)
    simpa using Tendsto.const_mul c hf

/-- Families of reals modulo differences converging to zero. -/
def Asymptotic := (ι → ℝ) ⧸ vanishing u

namespace Asymptotic

@[no_expose]
instance instAddCommGroup : AddCommGroup (Asymptotic u) := inferInstanceAs (AddCommGroup (_ ⧸ vanishing u))
@[no_expose]
instance instModuleReal : Module ℝ (Asymptotic u) := inferInstanceAs (Module ℝ (_ ⧸ vanishing u))

/-- Pass to the asymptotic class. -/
def mk : (ι → ℝ) →ₗ[ℝ] Asymptotic u := (vanishing u).mkQ

theorem mk_surjective : Function.Surjective (mk u) := (vanishing u).mkQ_surjective

/-- The class of a constant sequence. -/
def const : ℝ →ₗ[ℝ] Asymptotic u := (mk u).comp (LinearMap.pi fun _ => .id)

theorem mk_const (a : ℝ) : mk u (fun _ => a) = const u a := by rw [const]; rfl

variable {u} {f g : ι → ℝ} {a b : ℝ}

theorem mk_eq :
    mk u f = mk u g ↔ Tendsto (fun i => f i - g i) u (𝓝 0) :=
  Submodule.Quotient.eq _ (x := f) (y := g)

theorem mk_eq_const : mk u f = const u a ↔ Tendsto f u (𝓝 a) := by
  rw [← mk_const, mk_eq, tendsto_sub_nhds_zero_iff]

theorem mk_congr (h : f =ᶠ[u] g) : mk u f = mk u g := by
  apply mk_eq.mpr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with i hi
  simp [hi]

@[simp]
theorem const_inj : const u a = const u b ↔ a = b := by
  constructor
  · rw [← mk_const u a, mk_eq_const]
    exact tendsto_nhds_unique tendsto_const_nhds
  · exact congrArg _

@[simp]
theorem const_eq_zero : const u a = 0 ↔ a = 0 := by
  simpa only [map_zero] using const_inj (u := u) (a := a) (b := 0)

/-- An arbitrary representative. -/
def rep (x : Asymptotic u) : ι → ℝ := (mk_surjective u x).choose

@[simp]
theorem mk_rep (x : Asymptotic u) : mk u x.rep = x := (mk_surjective u x).choose_spec

def Pre (u : Ultrafilter ι) (f g : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, f i ≤ g i + ε

theorem pre_eq (h : mk u f = mk u g) : Pre u f g := by
  intro ε hε
  filter_upwards [(mk_eq.mp h).eventually (ge_mem_nhds hε)] with i hi
  change f i - g i ≤ ε at hi
  linarith

theorem pre_ev (h : f ≤ᶠ[u] g) : Pre u f g := by
  intro ε hε
  filter_upwards [h] with i hi
  linarith

theorem Pre.trans {k : ι → ℝ} (h : Pre u f g) (h' : Pre u g k) : Pre u f k := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with i hi hi'
  linarith

@[no_expose]
instance instLinearOrder : LinearOrder (Asymptotic u) where
  le x y := Pre u x.rep y.rep
  le_refl _ := pre_eq rfl
  le_trans _ _ _ := Pre.trans
  le_antisymm x y h h' := by
    rw [← mk_rep x, ← mk_rep y]
    apply mk_eq.mpr
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with i hi hi'
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  le_total x y := by
    have : x.rep ≤ᶠ[u] y.rep ∨ y.rep ≤ᶠ[u] x.rep :=
      Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total _ _)
    exact this.imp pre_ev pre_ev
  toDecidableLE := Classical.decRel _

theorem mk_le :
    mk u f ≤ mk u g ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, f i ≤ g i + ε := by
  change Pre u _ _ ↔ Pre u f g
  exact ⟨fun h => ((pre_eq (mk_rep _).symm).trans h).trans (pre_eq (mk_rep _)),
    fun h => ((pre_eq (mk_rep _)).trans h).trans (pre_eq (mk_rep _).symm)⟩

theorem mk_mono (h : f ≤ᶠ[u] g) : mk u f ≤ mk u g :=
  mk_le.mpr (pre_ev h)

theorem monotone_mk : Monotone (mk u) :=
  fun _ _ h => mk_mono (Eventually.of_forall h)

theorem mk_lt :
    mk u f < mk u g ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in u, f i + ε < g i := by
  rw [← not_le, mk_le]
  push Not
  simp only

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (Asymptotic u) where
  add_le_add_left x y h z := by
    obtain ⟨f, rfl⟩ := mk_surjective _ x
    obtain ⟨g, rfl⟩ := mk_surjective _ y
    obtain ⟨k, rfl⟩ := mk_surjective _ z
    rw [← map_add, ← map_add, mk_le]
    intro ε hε
    filter_upwards [mk_le.mp h ε hε] with i hi
    simp only [Pi.add_apply]
    linarith

theorem smul_pos_aux (ha : 0 < a) (x : Asymptotic u) (hx : 0 < x) : 0 < a • x := by
  obtain ⟨f, rfl⟩ := mk_surjective _ x
  rw [← map_zero (mk u), mk_lt] at hx
  obtain ⟨ε, hε, hm⟩ := hx
  rw [← map_smul, ← map_zero (mk u), mk_lt]
  refine ⟨a * ε, mul_pos ha hε, ?_⟩
  filter_upwards [hm] with i hi
  simpa using mul_lt_mul_of_pos_left hi ha

instance instIsStrictOrderedModuleReal : IsStrictOrderedModule ℝ (Asymptotic u) where
  smul_lt_smul_of_pos_left _ ha _ _ h := by
    rw [← sub_pos, ← smul_sub]
    exact smul_pos_aux ha _ (sub_pos.mpr h)
  smul_lt_smul_of_pos_right _ hx _ _ h := by
    rw [← sub_pos, ← sub_smul]
    exact smul_pos_aux (sub_pos.mpr h) _ hx

theorem const_strictMono : StrictMono (const u) := by
  intro a b hab
  refine lt_of_le_of_ne ?_ (fun h => hab.ne (const_inj.mp h))
  rw [← mk_const, ← mk_const]
  exact monotone_mk fun _ => hab.le

@[simp]
theorem const_le : const u a ≤ const u b ↔ a ≤ b := const_strictMono.le_iff_le

@[simp]
theorem const_lt : const u a < const u b ↔ a < b := const_strictMono.lt_iff_lt

@[simp]
theorem const_nonneg : 0 ≤ const u a ↔ 0 ≤ a := by rw [← map_zero (const u), const_le]

@[simp]
theorem const_nonpos : const u a ≤ 0 ↔ a ≤ 0 := by rw [← map_zero (const u), const_le]

@[simp]
theorem const_pos : 0 < const u a ↔ 0 < a := by rw [← map_zero (const u), const_lt]

instance instNontrivial : Nontrivial (Asymptotic u) :=
  ⟨⟨_, _, (const_pos.mpr one_pos).ne⟩⟩

variable {x y : Asymptotic u}

/-- Real perturbations detect weak order. -/
theorem le_of_forall_le_add_const (h : ∀ ε : ℝ, 0 < ε → x ≤ y + const u ε) : x ≤ y := by
  obtain ⟨f, rfl⟩ := mk_surjective _ x
  obtain ⟨g, rfl⟩ := mk_surjective _ y
  apply mk_le.mpr
  intro ε hε
  specialize h _ (half_pos hε)
  rw [← mk_const, ← map_add, mk_le] at h
  filter_upwards [h _ (half_pos hε)] with i hi
  simp only [Pi.add_apply] at hi
  linarith

/-- Between constants, all elements are constants. -/
theorem exists_eq_const (hx : const u a ≤ x) (hx' : x ≤ const u b) :
    ∃ c : ℝ, x = const u c := by
  obtain ⟨f, rfl⟩ := mk_surjective _ x
  rw [← mk_const, mk_le] at hx hx'
  have : (u.map f : Filter ℝ) ≤ 𝓟 (Set.Icc (a-1) (b+1)) := by
    rw [le_principal_iff]
    change ∀ᶠ i in u, f i ∈ Set.Icc (a-1) (b+1)
    filter_upwards [hx _ one_pos, hx' _ one_pos] with i hi hi'
    exact ⟨by linarith, hi'⟩
  obtain ⟨c, -, hc⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (u.map f) this
  exact ⟨c, mk_eq_const.mpr hc⟩

/-- Real part. Agrees with the inverse of `const` on bounded elements;
junk (linear but not monotone) on unbounded elements. -/
def st : Asymptotic u →ₗ[ℝ] ℝ := (const u).leftInverse

@[simp]
theorem st_const (a : ℝ) : st (const u a) = a :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr const_strictMono.injective) _

theorem const_st (hx : const u a ≤ x) (hx' : x ≤ const u b) :
    const u (st x) = x := by
  obtain ⟨c, rfl⟩ := exists_eq_const hx hx'
  simp

theorem const_st_of_nonneg (hx : 0 ≤ x) (hx' : x ≤ const u b) :
    const u (st x) = x := const_st (a := 0) (by simpa using hx) hx'

theorem mk_add (f g : ι → ℝ) :
    mk u (fun i => f i + g i) = mk u f + mk u g := map_add (mk u) f g

theorem mk_sub (f g : ι → ℝ) :
    mk u (fun i => f i - g i) = mk u f - mk u g := map_sub (mk u) f g

theorem mk_const_mul (a : ℝ) (f : ι → ℝ) :
    mk u (fun i => a * f i) = a • mk u f := map_smul (mk u) a f

theorem mk_sum {J : Type*} (s : Finset J) (f : J → ι → ℝ) :
    mk u (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, mk u (f j) := by
  rw [← map_sum]
  simp [← Finset.sum_apply]

end Asymptotic

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Asymptotic_Iteration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

set_option autoImplicit false

open Filter

namespace OAI.NumberTheory.Beal

variable {ι κ : Type*} (u : Ultrafilter ι) (v : Ultrafilter κ)

/-- Tensor product ultrafilter (first is outer, second inner). -/
@[expose]
def tensor : Ultrafilter (ι × κ) :=
  u.bind fun i => v.map (Prod.mk i)

theorem eventually_tensor {p : ι × κ → Prop} :
    (∀ᶠ ik in tensor u v, p ik) ↔ ∀ᶠ i in u, ∀ᶠ k in v, p (i,k) := Iff.rfl

namespace Asymptotic

theorem iterMono {f g : ι × κ → ℝ}
    (h : ∀ᶠ i in u, mk v (fun k => f (i,k)) ≤ mk v (fun k => g (i,k))) :
    mk (tensor u v) f ≤ mk (tensor u v) g :=
  mk_le.mpr fun ε hε => (eventually_tensor ..).mpr (h.mono fun _ hi => mk_le.mp hi ε hε)

theorem iterEq {f g : ι × κ → ℝ}
    (h : ∀ i, mk v (fun k => f (i,k)) = mk v (fun k => g (i,k))) :
    mk (tensor u v) f = mk (tensor u v) g :=
  le_antisymm (iterMono _ _ (.of_forall fun i => (h i).le))
    (iterMono _ _ (.of_forall fun i => (h i).ge))

/-- Flatten an iteration of asymptotic prices. -/
def pack : (ι → Asymptotic v) →ₗ[ℝ] Asymptotic (tensor u v) where
  toFun x := mk (tensor u v) fun ik => (x ik.1).rep ik.2
  map_add' x y := by
    rw [← map_add]
    apply iterEq
    intro i
    simp [mk_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [← map_smul]
    apply iterEq
    intro i
    simp [mk_const_mul]

theorem pack_mk (f : ι → κ → ℝ) :
    pack u v (fun i => mk v (f i)) = mk (tensor u v) (fun ik => f ik.1 ik.2) :=
  iterEq _ _ (fun i => mk_rep (mk v (f i)))

@[simp]
theorem pack_const_const (a : ℝ) :
    pack u v (fun _ => const v a) = const _ a := by
  simp_rw [← mk_const, pack_mk]

variable {u v} {x y : ι → Asymptotic v}

theorem pack_mono (h : x ≤ᶠ[u] y) : pack u v x ≤ pack u v y :=
  iterMono _ _ (by simp; exact h)

theorem pack_lt_eventually (h : pack u v x < pack u v y) : ∀ᶠ i in u, x i < y i :=
  (Ultrafilter.eventually_or.mp (.of_forall fun i => lt_or_ge (x i) (y i))).resolve_right
    (fun hh => h.not_ge (pack_mono hh))

theorem pack_le :
    pack u v x ≤ pack u v y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, x i ≤ y i + const v ε := by
  constructor
  · intro h ε hε
    have hh : pack u v x < pack u v (y + fun _ => const v ε) := by
      rw [map_add, pack_const_const]
      exact h.trans_lt (lt_add_of_pos_right _ (const_pos.mpr hε))
    exact (pack_lt_eventually hh).mono fun _ hi => hi.le
  · intro h
    apply le_of_forall_le_add_const
    intro ε hε
    rw [← pack_const_const, ← map_add]
    exact pack_mono (h ε hε)

variable (u v)

theorem pack_const_le {f g : ι → ℝ} :
    pack u v (fun i => const v (f i)) ≤ pack u v (fun i => const v (g i)) ↔
    mk u f ≤ mk u g := by
  simp_rw [pack_le, mk_le, ← map_add, const_le]

def outerFn (z : Asymptotic u) : Asymptotic (tensor u v) :=
  pack u v (fun i => const v (z.rep i))

theorem outerFn_mk (f : ι → ℝ) :
    outerFn u v (mk u f) = mk (tensor u v) (fun ik => f ik.1) := by
  have : outerFn u v (mk u f) = pack u v (fun i => const v (f i)) := by
    rw [outerFn, le_antisymm_iff, pack_const_le, pack_const_le, mk_rep]
    exact ⟨le_rfl, le_rfl⟩
  simp_rw [this, ← mk_const, pack_mk]

/-- Embed the prices indexed by the outer variable alone. -/
def outer : Asymptotic u →ₗ[ℝ] Asymptotic (tensor u v) where
  toFun := outerFn u v
  map_add' z t := by
    obtain ⟨f,rfl⟩ := mk_surjective _ z
    obtain ⟨g,rfl⟩ := mk_surjective _ t
    rw [← map_add, outerFn_mk, outerFn_mk, outerFn_mk, ← map_add]
    rfl
  map_smul' c z := by
    obtain ⟨f,rfl⟩ := mk_surjective _ z
    rw [← map_smul, outerFn_mk, outerFn_mk, ← map_smul]
    rfl

variable {u v} {z t : Asymptotic u}

@[simp]
theorem outer_le : outer u v z ≤ outer u v t ↔ z ≤ t := by
  change outerFn .. ≤ outerFn .. ↔ _
  rw [outerFn, outerFn, pack_const_le, mk_rep, mk_rep]

@[simp]
theorem outer_inj : outer u v z = outer u v t ↔ z = t := by
  rw [le_antisymm_iff, outer_le, outer_le, ← le_antisymm_iff]

end Asymptotic
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Band
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal

@[ext] structure Band where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  lt : lo < hi

namespace Band

instance instInhabited : Inhabited Band := ⟨⟨1, 2, zero_lt_one, one_lt_two⟩⟩

instance instSetLikeReal : SetLike Band ℝ where
  coe I := Set.Ico I.lo I.hi
  coe_injective := by
    intro I J h
    obtain ⟨h1, h2⟩ := (Set.Ico_eq_Ico_iff (.inl I.lt)).mp h
    exact Band.ext h1 h2

instance instPartialOrder : PartialOrder Band := PartialOrder.lift _ SetLike.coe_injective

instance instIsConcreteLEReal : IsConcreteLE Band ℝ := ⟨Iff.rfl⟩

variable {I J : Band} {r : ℝ}

theorem mem_iff : r ∈ I ↔ I.lo ≤ r ∧ r < I.hi := Iff.rfl

theorem le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Set.Ico_subset_Ico_iff I.lt

variable (I)

theorem coe_eq : (I : Set ℝ) = Set.Ico I.lo I.hi := rfl

@[simp] theorem lo_mem : I.lo ∈ I := ⟨le_rfl, I.lt⟩

theorem hi_pos : 0 < I.hi := I.pos.trans I.lt

theorem mem_pos (h : r ∈ I) : 0 < r := I.pos.trans_le h.1

/-- Length in logarithmic frequency, integrating `dr/r`. -/
def len : ℝ := Real.log (I.hi / I.lo)

theorem len_eq : I.len = Real.log I.hi - Real.log I.lo :=
  Real.log_div I.hi_pos.ne' I.pos.ne'

@[simp] theorem exp_len : Real.exp I.len = I.hi / I.lo :=
  Real.exp_log (div_pos I.hi_pos I.pos)

/-- Width in reciprocal frequency, integrating `dr/r²`. -/
def width : ℝ := 1 / I.lo - 1 / I.hi

variable (c : ℝ) (hc : 0 < c)

def scale (c : ℝ) (hc : 0 < c) : Band :=
  ⟨c * I.lo, c * I.hi, mul_pos hc I.pos, mul_lt_mul_of_pos_left I.lt hc⟩

@[simp] theorem lo_scale : (I.scale c hc).lo = c * I.lo := rfl
@[simp] theorem hi_scale : (I.scale c hc).hi = c * I.hi := rfl

theorem mem_scale : r ∈ I.scale c hc ↔ r/c ∈ I := by
  simp only [mem_iff, lo_scale, hi_scale, le_div_iff₀' hc, div_lt_iff₀' hc]

@[simp] theorem mul_mem_scale : c*r ∈ I.scale c hc ↔ r ∈ I := by
  rw [mem_scale, mul_div_cancel_left₀ _ hc.ne']

@[simp] theorem len_scale : (I.scale c hc).len = I.len := by
  rw [len, hi_scale, lo_scale, mul_div_mul_left _ _ hc.ne']
  rfl

@[simp] theorem width_scale : (I.scale c hc).width = I.width / c := by
  simp [width, div_eq_mul_inv, sub_mul]

@[simp] theorem scale_one : I.scale 1 zero_lt_one = I := by
  ext <;> simp

end Band
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

/-- Logarithm in `WithBot ℝ`, bot if input zero. Used for nonnegative
arguments. -/
def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x

/-- Inverse operation, 0 at bot. -/
def expBot (x : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x

/-- Strict scaling, sending bot to bot regardless of the factor. -/
def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (a * ·)

/-- LogSumExp in `WithBot ℝ` at nonnegative width `w`. -/
def soft {I : Type*} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i, expBot (scaleBot w⁻¹ (c i))))

/-- Disjoint support at **each** of the sites `s`. -/
def IsBlock {S X K : Type} [Zero K] {I : Type*} (s : Finset S)
    (L : Layout S X) (T : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j

/-- Price without a direct sum law. Local operations are monotone
non-increasing if operator norm (max entry) ≤ 1; using arbitrary
pure kernels as in `Layout.Res` to encompass changes of format
and simultaneous operations. -/
structure FlexPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = logBot (v c) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Finite Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
      (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    val M U ≤ val L T

/-- Price on an arbitrary site type. -/
structure Price {S K : Type} [Field K] (W : Finset S → ℝ) (v : AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s : Finset S) (hs : s.Nonempty) : 0 ≤ W s
  width_singleton (a : S) : W {a} = 0
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    val L (∑ i, T i) = soft (W s) (fun i => val L (T i))

/-- Real value, default zero for the zero tensor. -/
def FlexPrice.real {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (P : FlexPrice S v) [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0

/-- Price on the plane. -/
abbrev PlanePrice {K : Type} [Field K] (v : AbsoluteValue K ℝ) := Price Flat.width v

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_PriceModel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis

structure PriceAt (K : Type) [Field K] where
  av : AbsoluteValue K ℝ
  price : PlanePrice av
  onto : ∀ x : ℝ, 0 < x → ∃ a, av a = x

structure PriceModel where
  K : Type
  [field : Field K]
  core : PriceAt K

attribute [instance] PriceModel.field

namespace PriceAt
variable {K : Type} [Field K] (p : PriceAt K)

theorem ultra : IsNonarchimedean p.av := p.price.ultra

/-- The subring of integers. -/
def int : Subring K where
  carrier := {a | p.av a ≤ 1}
  one_mem' := (map_one p.av).le
  mul_mem' {a b} ha hb := (map_mul p.av a b).le.trans <| (mul_le_of_le_one_left (p.av.nonneg _) ha).trans hb
  zero_mem' := (map_zero p.av).le.trans zero_le_one
  add_mem' {a b} ha hb := (p.ultra a b).trans (max_le ha hb)
  neg_mem' {a} ha := (p.av.map_neg a).le.trans ha

abbrev lab : PriceModel := ⟨K, p⟩

end PriceAt

namespace PriceModel
variable (L : PriceModel)

abbrev av : AbsoluteValue L.K ℝ := L.core.av
abbrev price : PlanePrice L.av := L.core.price
abbrev int : Subring L.K := L.core.int

theorem onto : ∀ x : ℝ, 0 < x → ∃ a, L.av a = x := L.core.onto

end PriceModel
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Leg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone
open scoped Classical

/-- A leg. The requirement that `1` (constant one observation) be available allows
dropping a leg by a local map. Contains no bound on the magnitudes of observations.
Addition corresponds to juxtaposition, i.e., multiplication of modules. -/
@[ext] structure Leg (L : PriceModel) (X : Type) where
  space : Submodule L.int (X → L.K)
  fg : space.FG
  one : 1 ∈ space

namespace Leg
variable {L : PriceModel} {X Y Z I J : Type}

instance instPartialOrder : PartialOrder (Leg L X) := PartialOrder.lift space (fun _ _ => Leg.ext)

instance instZero : Zero (Leg L X) :=
  ⟨⟨1, by rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton _,
    Submodule.one_le.mp le_rfl⟩⟩

instance instAdd : Add (Leg L X) :=
  ⟨fun M N => ⟨M.space * N.space, M.fg.mul N.fg, by
    simpa using Submodule.mul_mem_mul M.one N.one⟩⟩

@[simp] theorem space_zero : (0 : Leg L X).space = 1 := rfl
@[simp] theorem space_add (M N : Leg L X) : (M + N).space = M.space * N.space := rfl

instance instAddCommMonoid : AddCommMonoid (Leg L X) where
  add_assoc M N P := Leg.ext (mul_assoc M.space N.space P.space)
  zero_add M := Leg.ext (one_mul M.space)
  add_zero M := Leg.ext (mul_one M.space)
  add_comm M N := Leg.ext (mul_comm M.space N.space)
  nsmul := nsmulRec

@[simp] theorem nonneg (M : Leg L X) : 0 ≤ M := Submodule.one_le.mpr M.one

def precompHom (L : PriceModel) (g : Y → X) : (X → L.K) →ₐ[L.int] (Y → L.K) :=
  .pi fun y => Pi.evalAlgHom _ _ (g y)

/-- Pull a leg back along a function on assignments. -/
def comap (M : Leg L X) (g : Y → X) : Leg L Y where
  space := M.space.map (precompHom L g).toLinearMap
  fg := M.fg.map _
  one := ⟨1, M.one, rfl⟩

@[simp] theorem comap_zero (g : Y → X) : (0 : Leg L X).comap g = 0 :=
  Leg.ext (Submodule.map_one _)

@[simp] theorem comap_add (M N : Leg L X) (g : Y → X) :
    (M + N).comap g = M.comap g + N.comap g :=
  Leg.ext (Submodule.map_mul _ _ _)

/-- `M` is generated by the observations `f`. -/
def Gen (M : Leg L X) (f : I → X → L.K) : Prop :=
  Submodule.span L.int (Set.range f) = M.space

def span (L : PriceModel) [Finite I] (f : I → X → L.K)
    (h : 1 ∈ Submodule.span L.int (Set.range f)) : Leg L X :=
  ⟨_, Submodule.fg_span (Set.finite_range f), h⟩

variable {M N : Leg L X} {f : I → X → L.K} {g : J → X → L.K}

theorem Gen.mem (h : M.Gen f) (i : I) : f i ∈ M.space := by
  rw [← h]
  exact Submodule.subset_span ⟨_,rfl⟩

theorem exists_gen (M : Leg L X) : ∃ (n : ℕ) (f : Fin n → X → L.K), M.Gen f :=
  Submodule.fg_iff_exists_fin_generating_family.mp M.fg

/-! ### A tap leg -/

def tapSpace (L : PriceModel) (v : X → Y) : Submodule L.int (X → L.K) where
  carrier := {f | (∀ x, f x ∈ L.int) ∧ ∀ x x', v x = v x' → f x = f x'}
  zero_mem' := ⟨fun _ => L.int.zero_mem, fun _ _ _ => rfl⟩
  add_mem' hf hg := ⟨fun x => L.int.add_mem (hf.1 x) (hg.1 x),
    fun x x' h => congrArg₂ (· + ·) (hf.2 x x' h) (hg.2 x x' h)⟩
  smul_mem' a _ hf := ⟨fun x => L.int.mul_mem a.2 (hf.1 x),
    fun x x' h => congrArg (a • ·) (hf.2 x x' h)⟩

theorem tapSpace_ind {v : X → Y} (y : Y) :
    (fun x => if v x = y then 1 else 0) ∈ tapSpace L v := by
  constructor
  · intro x; dsimp only; split <;> simp
  · intro x x' h; dsimp only; rw [h]

variable [Finite X] {v : X → Y}

theorem tapSpace_span :
    Submodule.span L.int
      (Set.range (fun i : Set.range v => (fun x => if v x = i then 1 else 0 : X → L.K)))
      = tapSpace L v := by
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    exact fun i => tapSpace_ind _
  · intro u hu
    let := Fintype.ofFinite (Set.range v)
    choose r hr using fun i : Set.range v => i.2
    let c (i : Set.range v) : L.int := ⟨u (r i), hu.1 _⟩

    have h : u = ∑ i, c i • (fun x => if v x = i then 1 else 0 : X → L.K) := by
      funext x
      rw [Finset.sum_apply, Finset.sum_eq_single (Set.rangeFactorization v x)]
      · rw [Pi.smul_apply, ite_eq_left (show v x = (Set.rangeFactorization v x).1 from rfl)]
        change u x = u (r (Set.rangeFactorization v x)) * 1
        exact (hu.2 _ _ (hr (Set.rangeFactorization v x)).symm).trans (mul_one _).symm
      · intro i _ hne
        rw [Pi.smul_apply, ite_eq_right, smul_zero]
        exact fun he => hne (Subtype.ext he.symm)
      · simp
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

/-- The leg tapping `v`. -/
def tap (L : PriceModel) (v : X → Y) : Leg L X where
  space := tapSpace L v
  fg := by rw [← tapSpace_span]; exact Submodule.fg_span (Set.finite_range _)
  one := ⟨fun _ => L.int.one_mem, fun _ _ _ => rfl⟩

theorem gen_tap_range :
    (tap L v).Gen (fun i : Set.range v => fun x => if v x = i then 1 else 0) :=
  tapSpace_span

theorem gen_tap :
    (tap L v).Gen (fun y x => if v x = y then 1 else 0) := by
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    exact fun y => tapSpace_ind y
  · rw [← gen_tap_range]
    exact Submodule.span_mono (Set.range_subset_iff.mpr (fun i => ⟨i.1,rfl⟩))

end Leg
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Power
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

open Real
open scoped Classical

namespace PriceModel

variable (L : PriceModel)

/-- A scalar with specified valuation. -/
def scl (t : ℝ) : L.K :=
  if t = 0 then 1 else (L.onto _ (exp_pos (-t))).choose

@[simp] theorem scl_zero : L.scl 0 = 1 := by simp [scl]

@[simp] theorem av_scl (t : ℝ) : L.av (L.scl t) = exp (-t) := by
  by_cases h : t = 0
  · simp [h]
  · simpa only [scl, ite_eq_right h] using (L.onto _ (exp_pos (-t))).choose_spec

@[simp] theorem scl_ne_zero (t : ℝ) : L.scl t ≠ 0 :=
  L.av.pos_iff.mp ((L.av_scl t).symm ▸ exp_pos _)

variable {X : Type} {M : Submodule L.int (X → L.K)} {f : X → L.K}

/-- Multiply by an integral scalar. -/
theorem smul_mem {a} (ha : L.av a ≤ 1) (hf : f ∈ M) : a • f ∈ M :=
  M.smul_mem ⟨a, ha⟩ hf

/-! ## Monic reduction -/

end PriceModel

namespace Leg

variable {L : PriceModel} {X Y I : Type}

/-- Closure under multiplication, expressed as idempotence. -/
def Closed (M : Leg L X) : Prop := M + M = M

variable {M N : Leg L X} {f g : X → L.K}

theorem Closed.mul_mem (h : M.Closed) (hf : f ∈ M.space) (hg : g ∈ M.space) :
    f * g ∈ M.space :=
  (congrArg space h).le (Submodule.mul_mem_mul hf hg)

@[simp] theorem closed_zero : Closed (0 : Leg L X) := zero_add _

theorem const_mem (M : Leg L X) (a : L.K) (ha : L.av a ≤ 1) : (fun _ : X => a) ∈ M.space := by
  have : a • (1 : X → L.K) = fun _ => a := funext fun _ => mul_one _
  exact this ▸ L.smul_mem ha M.one

/-- The subalgebra of observations available on a closed leg. -/
def Closed.subalgebra (h : M.Closed) : Subalgebra L.int (X → L.K) where
  carrier := M.space
  add_mem' := M.space.add_mem
  mul_mem' := h.mul_mem
  algebraMap_mem' a := M.const_mem a.val a.2

def Closed.subring (h : M.Closed) : Subring (X → L.K) := h.subalgebra.toSubring

@[simp] theorem Closed.mem_subalgebra (h : M.Closed) :
    f ∈ h.subalgebra ↔ f ∈ M.space := Iff.rfl

@[simp] theorem Closed.mem_subring (h : M.Closed) :
    f ∈ h.subring ↔ f ∈ M.space := Iff.rfl

/-! ## Series and powers -/

variable [Finite X] {pen : ℕ → ℝ}

theorem series_one (L : PriceModel) (f : X → L.K) (h : pen 0 = 0) :
    1 ∈ Submodule.span L.int
      (Set.range (fun i : Fin (Nat.card X) => L.scl (pen i.val) • f ^ i.val)) := by
  cases isEmpty_or_nonempty X
  · exact Subsingleton.elim (1 : X → L.K) 0 ▸ Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨0,Nat.card_pos⟩, by simp [h]⟩

/-- The leg of powers with penalties, indexed from 0 to (but not including) the
number of assignments. Dummy zero if the initial penalty is not zero. -/
def series (L : PriceModel) (f : X → L.K) (pen : ℕ → ℝ) : Leg L X :=
  if h : pen 0 = 0 then span L _ (series_one L f h) else 0

/-- The power leg, for an integral observation. Dummy zero otherwise. -/
def power (L : PriceModel) (f : X → L.K) : Leg L X :=
  if ∀ x, L.av (f x) ≤ 1 then series L f 0 else 0

end Leg
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_LocalModel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal
noncomputable section

open Cone Filter

namespace LocalModel
open scoped Classical

/-- Inner stage; the finite set will allow approximation sequences, not just constants. -/
def ι (B : Type) : Type := ℕ × Finset (ℕ → B)

/-- Exhaustion ultrafilter. -/
def U (B : Type) : Ultrafilter (ι B) :=
  (Ultrafilter.of atTop : Ultrafilter (ℕ × Finset (ℕ → B)))

variable {B : Type}

def prec (i : ι B) : ℕ := i.1 + 1

end LocalModel

open LocalModel in
/-- Data needed for an inner lab. -/
structure LocalModel (B : Type) [Field B] [CharZero B] (p : Nat.Primes)
    extends PriceAt B where
  av_p_lt : av p.val < 1
  hasQbar : Nonempty (AlgebraicClosure ℚ →+* B)
  /-- Lab scalars (includes strict integers and all algebraic local integers). -/
  O : Subring B
  O_le_int : O ≤ toPriceAt.int
  mem_O_of_lt : ∀ {x}, av x < 1 → x ∈ O
  mem_O_of_alg : ∀ {x}, av x ≤ 1 → IsAlgebraic ℚ x → x ∈ O
  /-- Stage subrings included in the lab scalars; exhaustion even for sequences indexed
  by precision. -/
  S : ι B → Subring B
  S_le_O : ∀ i, S i ≤ O
  eventually_mem_S_seq : ∀ (x : ℕ → B), (∀ n, x n ∈ O) →
    ∀ᶠ i in U B, x (prec i) ∈ S i
  /-- Finite ring at this precision. -/
  R : ι B → Type
  [commRing : ∀ i, CommRing (R i)]
  [finite : ∀ i, Finite (R i)]
  π : ∀ i, S i →+* R i
  π_surj : ∀ i, Function.Surjective (π i)
  π_eq_zero : ∀ {i} (x : S i), π i x = 0 ↔ av x ≤ av p.val ^ prec i

attribute [instance] LocalModel.commRing LocalModel.finite

namespace LocalModel
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p) {i : ι B} {x y : B}
open scoped Classical

/-- Reduction of general elements, outside `S` dummy. -/
def red (i : ι B) (x : B) : L.R i :=
  if h : x ∈ L.S i then L.π i ⟨x, h⟩ else 0

theorem red_of_mem (hx : x ∈ L.S i) : L.red i x = L.π i ⟨x, hx⟩ :=
  dite_eq_left hx

@[simp] theorem red_coe (x : L.S i) : L.red i x = L.π i x :=
  L.red_of_mem x.property

@[simp] theorem red_zero (i : ι B) : L.red i 0 = 0 :=
  (L.red_of_mem (L.S i).zero_mem).trans (map_zero (L.π i))

@[simp] theorem red_one (i : ι B) : L.red i 1 = 1 :=
  (L.red_of_mem (L.S i).one_mem).trans (map_one (L.π i))

@[simp] theorem red_natCast (i : ι B) (n : ℕ) : L.red i (n : B) = n := by
  simpa using (L.red_coe (n : L.S i)).trans (map_natCast (L.π i) n)

@[simp] theorem red_intCast (i : ι B) (n : ℤ) : L.red i (n : B) = n := by
  simpa using (L.red_coe (n : L.S i)).trans (map_intCast (L.π i) n)

theorem lift_aux (i : ι B) (x : L.R i) :
    ∃ y ∈ L.S i, L.red i y = x ∧ (x = 0 → y = 0) := by
  by_cases hx : x = 0
  · exact ⟨0, (L.S i).zero_mem, (L.red_zero _).trans hx.symm, fun _ => rfl⟩
  obtain ⟨y, hy⟩ := L.π_surj i x
  exact ⟨y, y.property, (L.red_coe y).trans hy, fun h => (hx h).elim⟩

/-- Chosen lift to the lab integers. -/
def lift (i : ι B) (x : L.R i) : B := (L.lift_aux i x).choose

@[simp] theorem red_lift (x : L.R i) : L.red i (L.lift i x) = x :=
  (L.lift_aux i x).choose_spec.2.1

@[simp] theorem lift_zero (i : ι B) : L.lift i 0 = 0 :=
  (L.lift_aux i 0).choose_spec.2.2 rfl

end LocalModel

end
end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Layout_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Layout operations, locality and product decomposition -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))

/-! ## Supports -/

theorem supp_atom (s : S) (X : Type) : (atom s X).supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  change t = s
  exact Classical.byContradiction fun h' => h fun e => (h' e).elim

theorem supp_prod : (L.prod M).supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1 : L.rel s x.1 y.1
  · exact Or.inr ⟨x.2, y.2, fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1, y.1, h1⟩

theorem supp_pi : (pi D).supp ⊆ ⋃ i, (D i).supp := by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i, x i, y i, hi⟩

theorem supp_pow (n : ℕ) : (L.pow n).supp ⊆ L.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.rfl)

@[simp]
theorem supp_comap (e : Y ≃ X) : (L.comap e).supp = L.supp := by
  ext s
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x, e.symm y, by simpa⟩

@[simp]
theorem supp_map (f : S → S') : (L.map f).supp = f '' L.supp := by
  ext t
  constructor
  · rintro ⟨x,y,h⟩
    rw [rel_map] at h
    obtain ⟨s,hs⟩ := not_forall.mp h
    obtain ⟨he, hn⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x,y,hn⟩, he⟩
  · rintro ⟨s,⟨x,y,h⟩,rfl⟩
    exact ⟨x,y, fun h' => h (h' s rfl)⟩

/-- Support sites can be told apart by their agreement tests. -/
theorem injOn_rel : Set.InjOn L.rel L.supp := by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x fun i => if i = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have ht : L.rel s z y := by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)

theorem finite_supp [Finite X] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel

/-! ## Map identities -/

@[simp] theorem map_id : L.map id = L := by
  ext s x y
  simp

theorem map_comp (f : S → S') (g : S' → S'') : L.map (g ∘ f) = (L.map f).map g := by
  ext s x y
  constructor
  · intro h t ht u hu
    exact h u ((congrArg g hu).trans ht)
  · intro h u hu
    exact h (f u) hu u rfl

@[simp]
theorem map_atom (s : S) (X : Type) (f : S → S') :
    (atom s X).map f = atom (f s) X := by
  ext t x y
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))

@[simp]
theorem map_prod (f : S → S') :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  ext s x y
  exact ⟨fun h => ⟨fun t e => (h t e).1, fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e, h.2 t e⟩⟩

@[simp]
theorem map_pi (f : S → S') :
    (pi D).map f = pi (fun i => (D i).map f) := by
  ext s x y
  exact ⟨fun h i t e => h t e i, fun h t e i => h i t e⟩

@[simp]
theorem map_comap (f : S → S') (e : Y ≃ X) :
    (L.comap e).map f = (L.map f).comap e := by
  ext; exact Iff.rfl

theorem map_congr {f g : S → S'} (h : Set.EqOn f g L.supp) : L.map f = L.map g := by
  ext s x y
  constructor
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).trans e)
    · exact L.rel_of_notMem ht x y
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).symm.trans e)
    · exact L.rel_of_notMem ht x y

/-! ## Local maps -/

theorem local_id : L.Local L id := fun _ _ _ => id

theorem local_const (y : Y) : L.Local M (fun _ => y) := fun s _ _ _ => M.refl s y

theorem local_fst : (L.prod M).Local L Prod.fst := fun _ _ _ h => h.1

theorem local_snd : (L.prod M).Local M Prod.snd := fun _ _ _ h => h.2

theorem local_eval (i : I) : (pi D).Local (D i) (fun x => x i) := fun _ _ _ h => h i

theorem local_comap (e : Y ≃ X) : (L.comap e).Local L e := fun _ _ _ => id

theorem local_atom_iff (s : S) (f : X → Y) : L.Local (atom s Y) f ↔ L.At s f := by
  constructor
  · exact fun h x y e => h s e rfl
  · rintro h _ _ _ e rfl
    exact h _ _ e

theorem at_atom (s : S) (f : X → Y) : (atom s X).At s f :=
  fun _ _ e => congrArg f (e rfl)

section
variable {L M N D}

theorem At.local_atom {s : S} {f : X → Y} (h : L.At s f) : L.Local (atom s Y) f :=
  (L.local_atom_iff s f).mpr h

theorem Local.comp {g : Y → Z} {f : X → Y} (hg : M.Local N g) (hf : L.Local M f) :
    L.Local N (fun x => g (f x)) :=
  fun s _ _ e => hg s (hf s e)

theorem At.pull {s : S} {g : Y → K} {f : X → Y} (hg : M.At s g) (hf : L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)

theorem At.then_apply {s : S} {f : X → Y} (hf : L.At s f) (g : Y → Z) :
    L.At s (fun x => g (f x)) := fun _ _ e => congrArg g (hf _ _ e)

theorem Local.prod {f : X → Y} {g : X → Z} (hf : L.Local M f) (hg : L.Local N g) :
    L.Local (M.prod N) (fun x => (f x, g x)) :=
  fun s _ _ e => ⟨hf s e, hg s e⟩

theorem local_pi {f : X → ∀ i, A i} (h : ∀ i, L.Local (D i) (fun x => f x i)) :
    L.Local (pi D) f :=
  fun s _ _ e i => h i s e

theorem At.map {s : S} {f : X → K} (h : L.At s f) (g : S → S') :
    (L.map g).At (g s) f := fun _ _ e => h _ _ (e s rfl)

/-- An injective local function also reflects agreement at each site. -/
theorem Local.rel_iff {f : X → Y} (h : L.Local M f) (hf : Function.Injective f)
    (s : S) (x y : X) :
    M.rel s (f x) (f y) ↔ L.rel s x y := by
  refine ⟨?_, fun e => h s e⟩
  intro e
  classical
  obtain ⟨z,hz⟩ := L.glue x fun t => if t = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have he : f z = f y := by
    apply M.separate
    intro t
    by_cases et : t = s
    · subst t
      exact M.trans (h s hs) e
    · apply h t
      simpa [et] using hz t
  rw [← hf he]
  exact L.symm hs

theorem Local.symm {e : X ≃ Y} (h : L.Local M e) : M.Local L e.symm := by
  intro s x y he
  simpa [← h.rel_iff e.injective]

theorem local_equiv_iff (e : X ≃ Y) : L.Local M e ↔ L = M.comap e := by
  constructor
  · intro h
    ext s x y
    exact (h.rel_iff e.injective s x y).symm
  · rintro rfl
    exact M.local_comap e

end

/-! ## Decomposition into site indices -/

def setoid (s : S) : Setoid X := ⟨_, L.equivalence s⟩

/-- The actual index at one site: quotient by agreement there. -/
abbrev Leg (s : S) := Quotient (L.setoid s)

def coord (s : S) (x : X) : L.Leg s := Quotient.mk _ x

@[simp]
theorem coord_eq_iff (s : S) (x y : X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩

theorem at_coord (s : S) : L.At s (L.coord s) := fun x y => (L.coord_eq_iff s x y).mpr

variable {L} in
def At.lift {s : S} {f : X → K} (h : L.At s f) : L.Leg s → K :=
  Quotient.lift f h

variable {L} in
@[simp]
theorem At.lift_coord {s : S} {f : X → K} (h : L.At s f) (x : X) :
    h.lift (L.coord s x) = f x := rfl

theorem coord_out (s : S) (x : L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _

instance instNonemptyLeg [Nonempty X] (s : S) : Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩

/-- Product decomposition, explicit when the format is nonempty. -/
def legEquiv [Nonempty X] : X ≃ ∀ s, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩ := L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x, funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)

@[simp] theorem legEquiv_apply [Nonempty X] (x : X) (s : S) :
    L.legEquiv x s = L.coord s x := rfl

/-- Decomposition over a site subset containing the support. -/
def legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    X ≃ ∀ s : B, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs : s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s : S) : L.Leg s := if hs : s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩ := L.legEquiv.surjective g
      exact ⟨x, funext fun s => by simpa [g, s.property] using congrFun e s.val⟩)

@[simp] theorem legEquivOn_apply [Nonempty X] (B : Set S) (hB : L.supp ⊆ B)
    (x : X) (s : B) :
    L.legEquivOn B hB x s = L.coord s x := rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_View_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- A system of site-local views, specified by the equivalence relation
of having the same local data. -/
structure View (S X : Type) where
  /-- At each site, agreement of the available information. -/
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  fin : Set.Finite {s | ∃ x y, ¬ rel s x y}

namespace View

variable {S S' X Y : Type} {A : Type*}

@[ext]
theorem ext {V W : View S X} (h : ∀ s x y, V.rel s x y ↔ W.rel s x y) : V = W := by
  have e : V.rel = W.rel := by funext s x y; exact propext (h ..)
  cases V; cases W; cases e; rfl

/-- Sites with some information. -/
def supp (V : View S X) : Set S := {s | ∃ x y, ¬ V.rel s x y}

theorem finite_supp (V : View S X) : V.supp.Finite := V.fin

theorem rel_of_notMem (V : View S X) {s : S} (h : s ∉ V.supp) (x y : X) :
    V.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x, y, hn⟩

@[refl, simp]
theorem refl (V : View S X) (s : S) (x : X) : V.rel s x x :=
  (V.equivalence s).refl x

@[symm]
theorem symm (V : View S X) {s : S} {x y : X} (h : V.rel s x y) : V.rel s y x :=
  (V.equivalence s).symm h

theorem trans (V : View S X) {s : S} {x y z : X}
    (h : V.rel s x y) (k : V.rel s y z) : V.rel s x z :=
  (V.equivalence s).trans h k

/-- The value is available at `s`: a function of the local data. -/
def Has (V : View S X) (s : S) (f : X → A) : Prop :=
  ∀ ⦃x y⦄, V.rel s x y → f x = f y

/-- Knowing the views at all sites recovers the original data. -/
def Separates (V : View S X) : Prop :=
  ∀ ⦃x y⦄, (∀ s, V.rel s x y) → x = y

/-- Weak to strong information order. -/
instance instPartialOrder : PartialOrder (View S X) where
  le V W := ∀ ⦃s x y⦄, W.rel s x y → V.rel s x y
  le_refl _ _ _ _ := id
  le_trans _ _ _ h k _ _ _ l := h (k l)
  le_antisymm _ _ h k := ext fun _ _ _ => ⟨fun l => k l, fun l => h l⟩

/-- Bottom: no information. -/
instance instOrderBot : OrderBot (View S X) where
  bot :=
    { rel := fun _ _ _ => True
      equivalence := fun _ => ⟨fun _ => ⟨⟩, fun _ => ⟨⟩, fun _ _ => ⟨⟩⟩
      fin := by simp }
  bot_le _ _ _ _ _ := trivial

@[simp]
theorem rel_bot (s : S) (x y : X) : (⊥ : View S X).rel s x y := trivial

/-- Supremum: combined information. -/
instance instSemilatticeSup : SemilatticeSup (View S X) where
  sup V W :=
    { rel := fun s x y => V.rel s x y ∧ W.rel s x y
      equivalence := fun _ =>
        ⟨fun x => ⟨V.refl _ x, W.refl _ x⟩,
         fun h => ⟨V.symm h.1, W.symm h.2⟩,
         fun h k => ⟨V.trans h.1 k.1, W.trans h.2 k.2⟩⟩
      fin := (V.fin.union W.fin).subset (by
        rintro s ⟨x, y, h⟩
        rcases not_and_or.mp h with h | h
        · exact Or.inl ⟨x, y, h⟩
        · exact Or.inr ⟨x, y, h⟩) }
  le_sup_left _ _ _ _ _ := And.left
  le_sup_right _ _ _ _ _ := And.right
  sup_le _ _ _ h k _ _ _ l := ⟨h l, k l⟩

@[simp]
theorem rel_sup (V W : View S X) (s : S) (x y : X) :
    (V ⊔ W).rel s x y ↔ V.rel s x y ∧ W.rel s x y := Iff.rfl

/-- Supremum over a finite type. The local relation reduces definitionally
to `∀ i, ...`. -/
def join {I : Sort*} [Finite I] (V : I → View S X) : View S X where
  rel s x y := ∀ i, (V i).rel s x y
  equivalence _ :=
    ⟨fun _ i => (V i).refl ..,
     fun h i => (V i).symm (h i),
     fun h k i => (V i).trans (h i) (k i)⟩
  fin := (Set.finite_iUnion fun i => (V i).fin).subset (by
    rintro s ⟨x, y, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Set.mem_iUnion.mpr ⟨i, x, y, hi⟩)

@[simp]
theorem rel_join {I : Sort*} [Finite I] (V : I → View S X) (s : S) (x y : X) :
    (join V).rel s x y ↔ ∀ i, (V i).rel s x y := Iff.rfl

/-- A single site gets a signal. -/
def copy (s : S) (f : X → A) : View S X where
  rel t x y := t = s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := (Set.finite_singleton s).subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)

@[simp]
theorem rel_copy (s : S) (f : X → A) (t : S) (x y : X) :
    (copy s f).rel t x y ↔ (t = s → f x = f y) := Iff.rfl

/-- A finite set of sites all get a signal. -/
def copies (s : Finset S) (f : X → A) : View S X where
  rel t x y := t ∈ s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := s.finite_toSet.subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)

@[simp]
theorem rel_copies (s : Finset S) (f : X → A) (t : S) (x y : X) :
    (copies s f).rel t x y ↔ (t ∈ s → f x = f y) := Iff.rfl

/-- Relabel the data via a function. -/
def comap (V : View S X) (f : Y → X) : View S Y where
  rel s x y := V.rel s (f x) (f y)
  equivalence _ :=
    ⟨fun _ => V.refl .., fun h => V.symm h, fun h k => V.trans h k⟩
  fin := V.fin.subset (by
    rintro s ⟨x, y, h⟩
    exact ⟨_, _, h⟩)

@[simp]
theorem rel_comap (V : View S X) (f : Y → X) (s : S) (x y : Y) :
    (V.comap f).rel s x y ↔ V.rel s (f x) (f y) := Iff.rfl

/-- Rename/merge sites. -/
def map (V : View S X) (f : S → S') : View S' X where
  rel t x y := ∀ s, f s = t → V.rel s x y
  equivalence _ :=
    ⟨fun _ _ _ => V.refl .., fun h s e => V.symm (h s e),
     fun h k s e => V.trans (h s e) (k s e)⟩
  fin := (V.fin.image f).subset (by
    rintro t ⟨x, y, h⟩
    obtain ⟨s, hs⟩ := not_forall.mp h
    obtain ⟨e, n⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x, y, n⟩, e⟩)

@[simp]
theorem rel_map (V : View S X) (f : S → S') (t : S') (x y : X) :
    (V.map f).rel t x y ↔ ∀ s, f s = t → V.rel s x y := Iff.rfl

/-- Product labels. -/
def prod (V : View S X) (W : View S Y) : View S (X × Y) :=
  V.comap Prod.fst ⊔ W.comap Prod.snd

@[simp]
theorem rel_prod (V : View S X) (W : View S Y) (s : S) (x y : X × Y) :
    (V.prod W).rel s x y ↔ V.rel s x.1 y.1 ∧ W.rel s x.2 y.2 := Iff.rfl

/-- A factor computable as a product of local factors. -/
def Pure (V : View S X) {K : Type} [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, V.Has i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S X : Type}

/-- Every finite layout gives a view. -/
def view [Finite X] (L : Layout S X) : OAI.NumberTheory.ExtendedRiemannHypothesis.View S X where
  rel := L.rel
  equivalence := L.equivalence
  fin := L.finite_supp

@[simp]
theorem rel_view [Finite X] (L : Layout S X) (s : S) (x y : X) :
    L.view.rel s x y ↔ L.rel s x y := Iff.rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_View_Expansion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Layout completion of a view

The tensor determined by a view V on X and coefficients T : X → K
is the sum over X of the coefficients times the basis vectors indexed at
each site by the local information there. Here we give the precise
construction. This yields a tensor on the free combination of the data
at each site. It is typically sparse when V carries redundant shares;
if V doesn't separate then some X terms can contribute to the same entry.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S X Y K : Type}

variable (V : View S X)

/-- Each local coordinate is indexed by what can be observed at its site. -/
def setoid (s : S) : Setoid X := ⟨V.rel s, V.equivalence s⟩

/-- The product space of independently possible observations. -/
def Space : Type := ∀ s, Quotient (V.setoid s)

instance instFiniteSpace [Finite X] : Finite V.Space := by
  let g : V.Space → (∀ s : V.supp, Quotient (V.setoid s)) :=
    fun x s => x s
  have := V.finite_supp.fintype
  apply Finite.of_injective g
  intro x y h
  funext s
  by_cases hs : s ∈ V.supp
  · exact congrFun h ⟨s, hs⟩
  exact Quotient.inductionOn₂ (x s) (y s) fun _ _ => Quotient.sound (V.rel_of_notMem hs _ _)

/-- Sitewise observation of a label. -/
def encode (x : X) : V.Space := fun s => Quotient.mk (V.setoid s) x

/-- Completion to a layout, the product layout on the tuple of observations. -/
def layout : Layout S V.Space where
  rel s x y := x s = y s
  equivalence _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  separate h := funext h
  glue _ f := ⟨fun s => f s s, fun _ => rfl⟩

@[simp]
theorem rel_layout_encode (s : S) (x y : X) :
    V.layout.rel s (V.encode x) (V.encode y) ↔ V.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound X (V.setoid s) x y⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Layout_Restrictions
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restrictions

Pure tensors are closed under local pullback, pointwise multiplication, and
contraction (summing out variables of a product layout). These give a
calculus of restrictions on finite formats.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}

section Monoid
variable [CommMonoid K]

theorem Pure.congr (h : L.Pure T) (e : ∀ x, T x = T' x) : L.Pure T' :=
  funext e ▸ h

theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩

theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl

theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e, hg i x y e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp

theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K}
    (h : ∀ i ∈ s, L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩

theorem Pure.tmul (h : L.Pure T) (k : M.Pure U) :
    (L.prod M).Pure (tmul T U) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))

theorem pure_tpi {A : I → Type} [Fintype I] {D : ∀ i, Layout S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (D i).Pure (T i)) : (pi D).Pure (tpi T) :=
  pure_prod (fun i _ => (h i).pull (local_eval D i))

theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)

theorem Pure.hom [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : L.Pure T) (f : F) :
    L.Pure (fun x => f (T x)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).then_apply f,
    fun x => by simp only [e, map_mul, _root_.map_prod]⟩

/-- Factor over any finite site set containing the support. -/
theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s) :
    ∃ (c : K) (f : S → X → K),
      (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c, f, hf, fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v, f i a, fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v, f i a = ∏ i ∈ v, f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj, hi⟩)) a x
    dsimp only
    rw [e, hv, Finset.prod_ite_mem, mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]

end Monoid

/-- Equality tests between indices computed locally are themselves pure. -/
theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g) :
    L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi : i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul, Finset.prod_boole, he]

variable [CommSemiring K]

/-- Sum over a finite tensor index factors into sums over leg indices. -/
theorem sum_factor [Fintype X] [Nonempty X] (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i)) :
    ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl), Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)

/-- Pure tensors remain pure when we sum out an index. -/
theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T) :
    L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x : X) (i : S) (y : Y) := if i ∈ s then f i (x,y) else (1 : K)
  refine ⟨s', c, fun i x => ∑ᶠ z : M.Leg i, g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g, hf i (x,z.out) (x',z.out) ⟨he, M.refl ..⟩]
  · intro x
    have hs' : M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i, M.At i (g x i) := by
      intro i y y' he
      simp only [g, hf i (x,y) (x,y') ⟨L.refl .., he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g, e, Finset.prod_ite_mem]
    simp [s']

/-! ## Restriction calculus -/

/-- Pull back along a local map, multiply by a pure tensor and sum out
an index. -/
theorem res_pull_contract [Finite X] [Fintype Z] (T : X → K)
    {f : Y × Z → X} {g : Y × Z → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z, T (f (y,z)) * g (y,z)) := by
  classical
  let := Fintype.ofFinite X
  rw [res_iff]
  let a (p : (X × Y) × Z) := p.1.1
  let b (p : (X × Y) × Z) := (p.1.2, p.2)
  have ha : ((L.prod M).prod N).Local L a := fun _ _ _ h => h.1.1
  have hb : ((L.prod M).prod N).Local (M.prod N) b := fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_, ((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
  intro y
  simp only [a, b, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x z => T x * _)]
  simp

theorem res_pull_mul [Finite X] (T : X → K) {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) :
    L.Res T M (fun y => T (f y) * g y) := by
  have h := M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)

theorem res_mul [Finite X] (T : X → K) (h : L.Pure T') :
    L.Res T L (fun x => T x * T' x) :=
  res_pull_mul T L.local_id h

/-! ## Multiplexing restrictions -/

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Family
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

/-- A family of placed tensors, indexed by assignments `X`,
sharing a single layout. -/
structure Fam (K X : Type) where
  idx : Type
  [finite : Finite idx]
  lay : Layout Plane idx
  coeff : X → idx → K

attribute [instance] Fam.finite

namespace Fam
variable {K K' X Y I : Type}

/-- Pull back in assignments. -/
abbrev comap (t : Fam K X) (f : Y → X) : Fam K Y :=
  ⟨t.idx, t.lay, fun y => t.coeff (f y)⟩

/-- Change sites. -/
abbrev map (t : Fam K X) (f : Plane → Plane) : Fam K X :=
  ⟨t.idx, t.lay.map f, t.coeff⟩

abbrev unit (K X : Type) [One K] : Fam K X :=
  ⟨Unit, .subsingle .., fun _ _ => 1⟩

/-- Place a list of observations, indexed by `I`, at a single site. -/
abbrev atom [Finite I] (a : Plane) (f : I → X → K) : Fam K X :=
  ⟨I, .atom a I, fun x i => f i x⟩

abbrev basis [Zero K] [One K] [Finite I] (D : Layout Plane I) (e : X → I) : Fam K X :=
  ⟨I, D, fun x i => if e x = i then 1 else 0⟩

/-- Place taps as specified by a view. -/
abbrev view (K : Type) [Zero K] [One K] [Finite X] (V : View Plane X) : Fam K X :=
  basis V.layout V.encode

/-- Juxtapose two families, sharing assignments. -/
abbrev tmul [Mul K] (t u : Fam K X) : Fam K X :=
  ⟨_, t.lay.prod u.lay, fun x p => t.coeff x p.1 * u.coeff x p.2⟩

abbrev tpi [Fintype I] [CommMonoid K] (t : I → Fam K X) : Fam K X :=
  ⟨_, Layout.pi (fun i => (t i).lay), fun x p => ∏ i, (t i).coeff x (p i)⟩

/-- The total, intended for finite `X`. -/
def total [AddCommMonoid K] (t : Fam K X) : t.idx → K :=
  fun i => ∑ᶠ x, t.coeff x i

theorem total_apply [AddCommMonoid K] [Fintype X] (t : Fam K X) (i) :
    t.total i = ∑ x, t.coeff x i := finsum_eq_sum_of_fintype _

variable [CommRing K] {R : Subring K} {t u v : Fam K X}

/-- Simultaneous local simulation over `R`. -/
def Sim (R : Subring K) (t u : Fam K X) : Prop :=
  ∃ f : t.idx × u.idx → R, (t.lay.prod u.lay).Pure f ∧
    ∀ x j, u.coeff x j = ∑ᶠ i, t.coeff x i * f (i,j)

theorem sim_iff [Fintype t.idx] :
    t.Sim R u ↔ ∃ f : t.idx × u.idx → R, (t.lay.prod u.lay).Pure f ∧
      ∀ x j, u.coeff x j = ∑ i, t.coeff x i * f (i,j) := by
  simp only [Sim, finsum_eq_sum_of_fintype]

theorem Sim.trans (h : t.Sim R u) (k : u.Sim R v) : t.Sim R v := by
  let := Fintype.ofFinite t.idx
  let := Fintype.ofFinite u.idx
  rw [sim_iff] at h k ⊢
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := k
  let a (p : (t.idx × v.idx) × u.idx) := (p.1.1, p.2)
  let b (p : (t.idx × v.idx) × u.idx) := (p.2, p.1.2)
  have ha : ((t.lay.prod v.lay).prod u.lay).Local (t.lay.prod u.lay) a :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have hb : ((t.lay.prod v.lay).prod u.lay).Local (u.lay.prod v.lay) b :=
    fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro x j
  simp only [e', e, a, b, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem sim_pull (e : u.idx → t.idx) (hl : u.lay.Local t.lay e)
    (hc : ∀ x j, u.coeff x j = t.coeff x (e j)) :
    t.Sim R u := by
  let := Fintype.ofFinite t.idx
  refine sim_iff.mpr ⟨_, Layout.pure_eq (t.lay.local_fst u.lay)
    (hl.comp (t.lay.local_snd u.lay)), fun x j => ?_⟩
  simp [hc, apply_ite (fun x : R => (x : K))]

@[refl] theorem sim_refl (t : Fam K X) : t.Sim R t :=
  sim_pull id (fun _ _ _ h => h) (fun _ _ => rfl)

theorem Sim.comap (h : t.Sim R u) (f : Y → X) : (t.comap f).Sim R (u.comap f) := by
  obtain ⟨k,hk,e⟩ := h
  exact ⟨k,hk,fun y => e (f y)⟩

theorem Sim.map (h : t.Sim R u) (f : Plane → Plane) : (t.map f).Sim R (u.map f) := by
  obtain ⟨k,hk,e⟩ := h
  have hk' := hk.map f
  rw [Layout.map_prod] at hk'
  exact ⟨k,hk',e⟩

theorem Sim.tmul {v w : Fam K X} (h : t.Sim R u) (k : v.Sim R w) :
    (t.tmul v).Sim R (u.tmul w) := by
  let := Fintype.ofFinite t.idx
  let := Fintype.ofFinite v.idx
  rw [sim_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,d⟩ := k
  let D := (t.tmul v).lay.prod (u.tmul w).lay
  have hl : D.Local (t.lay.prod u.lay) (fun x => (x.1.1,x.2.1)) :=
    fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hr : D.Local (v.lay.prod w.lay) (fun x => (x.1.2,x.2.2)) :=
    fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull hl).mul (hg.pull hr), ?_⟩
  intro x j
  simp only [Fam.tmul, Fintype.sum_prod_type, e, d, Finset.sum_mul_sum, Subring.coe_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
    mul_mul_mul_comm _ _ _ _

/-- The body is allowed to be dropped: can simulate the constant 1. -/
def Init (R : Subring K) (t : Fam K X) : Prop := t.Sim R (unit K X)

theorem init_unit : (unit K X).Init R := sim_refl _

theorem init_coord (i : t.idx) (h : ∀ x, t.coeff x i = 1) : t.Init R :=
  sim_pull (fun _ => i) (fun _ _ _ _ => t.lay.refl ..) (fun x _ => (h x).symm)

theorem Init.tmul (h : t.Init R) (k : u.Init R) : (t.tmul u).Init R :=
  (Sim.tmul h k).trans (init_coord ((),()) (fun _ => mul_one _))

theorem Init.comap (h : t.Init R) (f : Y → X) : (t.comap f).Init R :=
  Sim.comap h f

theorem Init.map (h : t.Init R) (f : Plane → Plane) : (t.map f).Init R :=
  (Sim.map h f).trans (init_coord () (fun _ => rfl))

/-- Local reindexing gives simulation both ways. -/
theorem sim_equiv (e : t.idx ≃ u.idx)
    (hl : ∀ a i j, t.lay.rel a i j ↔ u.lay.rel a (e i) (e j))
    (hc : ∀ x i, t.coeff x i = u.coeff x (e i)) :
    t.Sim R u ∧ u.Sim R t := by
  refine ⟨sim_pull e.symm ?_ ?_, sim_pull e (fun _ _ _ => (hl ..).mp) hc⟩
  · intro a i j
    rw [hl]
    simp
  · intro x i
    rw [hc, e.apply_symm_apply]

end Fam
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Body
attribute [-instance] _root_.OAI.NumberTheory.Beal.Cone.Leg.instAdd _root_.OAI.NumberTheory.Beal.Cone.Leg.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Leg.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Leg.instZero
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.comap_add _root_.OAI.NumberTheory.Beal.Cone.Leg.comap_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.nonneg _root_.OAI.NumberTheory.Beal.Cone.Leg.space_add _root_.OAI.NumberTheory.Beal.Cone.Leg.space_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

/-- Bodies (finite families of placed tensors modulo mutual simulation).
We consider families that can be dropped by local integral maps, i.e.,
can produce constant one. -/
structure Body (L : PriceModel) (X : Type) where
  lower : Set (Fam L.K X)
  principal : ∃ t : Fam L.K X, lower = {s | t.Sim L.int s}
  init : Fam.unit _ _ ∈ lower

namespace Body
variable {L : PriceModel} {X Y Z : Type}
variable {b c d : Body L X} {t u : Fam L.K X}

/-- `b` is represented by `t`. -/
def Gen (b : Body L X) (t : Fam L.K X) := b.lower = {s | t.Sim L.int s}

def out (b : Body L X) : Fam L.K X := b.principal.choose

theorem out_gen (b : Body L X) : b.Gen b.out := b.principal.choose_spec

theorem lower_injective : Function.Injective (lower (L := L) (X := X)) := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl

instance instPartialOrder : PartialOrder (Body L X) := PartialOrder.lift lower lower_injective

theorem Gen.mem (h : b.Gen t) : t ∈ b.lower := by rw [h]; exact Fam.sim_refl _

theorem Gen.sim (h : b.Gen t) (hu : u ∈ b.lower) : t.Sim L.int u := by
  rw [h] at hu
  exact hu

theorem Gen.init (h : b.Gen t) : t.Init L.int := h.sim b.init

theorem Gen.le_iff (h : b.Gen t) (k : c.Gen u) :
    b ≤ c ↔ u.Sim L.int t := by
  change b.lower ⊆ c.lower ↔ _
  refine ⟨fun hle => k.sim (hle h.mem), fun hs => ?_⟩
  rw [h,k]
  exact fun _ hv => hs.trans hv

theorem Gen.eq_iff (h : b.Gen t) (k : c.Gen u) :
    b = c ↔ t.Sim L.int u ∧ u.Sim L.int t := by
  rw [le_antisymm_iff, h.le_iff k, k.le_iff h, and_comm]

theorem Gen.unique (h : b.Gen t) (k : c.Gen t) : b = c :=
  lower_injective (Eq.trans h (Eq.symm k))

theorem Gen.change (h : b.Gen t) (hs : t.Sim L.int u) (hr : u.Sim L.int t) : b.Gen u := by
  rw [Gen,h]
  exact Set.ext fun _ => ⟨fun hv => hr.trans hv, fun hv => hs.trans hv⟩

theorem Gen.reindex (h : b.Gen t) (e : t.idx ≃ u.idx)
    (hl : ∀ a i j, t.lay.rel a i j ↔ u.lay.rel a (e i) (e j))
    (hc : ∀ x i, t.coeff x i = u.coeff x (e i)) : b.Gen u :=
  h.change (Fam.sim_equiv e hl hc).1 (Fam.sim_equiv e hl hc).2

def ofFam (L : PriceModel) (t : Fam L.K X) (h : t.Init L.int) : Body L X :=
  ⟨_, ⟨t,rfl⟩, h⟩

theorem ofFam_gen (h : t.Init L.int) : (ofFam L t h).Gen t := rfl

instance instZero : Zero (Body L X) := ⟨ofFam L _ Fam.init_unit⟩

theorem zero_gen : (0 : Body L X).Gen (Fam.unit _ _) := rfl

@[simp] theorem nonneg (b : Body L X) : 0 ≤ b :=
  (zero_gen.le_iff b.out_gen).mpr b.out_gen.init

instance instAdd : Add (Body L X) :=
  ⟨fun b c => ofFam L _ (b.out_gen.init.tmul c.out_gen.init)⟩

theorem Gen.add (h : b.Gen t) (k : c.Gen u) : (b + c).Gen (t.tmul u) :=
  (show (b + c).Gen (b.out.tmul c.out) from rfl).change
    ((b.out_gen.sim h.mem).tmul (c.out_gen.sim k.mem))
    ((h.sim b.out_gen.mem).tmul (k.sim c.out_gen.mem))

instance instAddCommMonoid : AddCommMonoid (Body L X) where
  zero_add b := by
    refine (zero_gen.add b.out_gen).eq_iff b.out_gen |>.mpr ?_
    apply Fam.sim_equiv (Equiv.uniqueProd _ _)
    · intro a i j; exact and_iff_right trivial
    · exact fun _ _ => one_mul _
  add_zero b := by
    refine (b.out_gen.add zero_gen).eq_iff b.out_gen |>.mpr ?_
    apply Fam.sim_equiv (Equiv.prodUnique _ _)
    · intro a i j; exact and_iff_left trivial
    · exact fun _ _ => mul_one _
  add_assoc b c d :=
    (((b.out_gen.add c.out_gen).add d.out_gen).eq_iff
      (b.out_gen.add (c.out_gen.add d.out_gen))).mpr <|
      Fam.sim_equiv (Equiv.prodAssoc ..) (fun _ _ _ => and_assoc) (fun _ _ => mul_assoc ..)
  add_comm b c :=
    ((b.out_gen.add c.out_gen).eq_iff (c.out_gen.add b.out_gen)).mpr <|
      Fam.sim_equiv (Equiv.prodComm ..) (fun _ _ _ => and_comm) (fun _ _ => mul_comm ..)
  nsmul := nsmulRec

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (Body L X) where
  add_le_add_left b c h d :=
    ((b.out_gen.add d.out_gen).le_iff (c.out_gen.add d.out_gen)).mpr
      (((b.out_gen.le_iff c.out_gen).mp h).tmul (Fam.sim_refl d.out))

theorem le_add (b c : Body L X) : b ≤ b + c := le_add_of_nonneg_right c.nonneg

/-- Pull back along an assignment map. -/
def comap (b : Body L X) (f : Y → X) : Body L Y := ofFam L _ (b.out_gen.init.comap f)

theorem Gen.comap (h : b.Gen t) (f : Y → X) : (b.comap f).Gen (t.comap f) :=
  (ofFam_gen _).change ((b.out_gen.sim h.mem).comap f) ((h.sim b.out_gen.mem).comap f)

theorem comap_mono (h : b ≤ c) (f : Y → X) : b.comap f ≤ c.comap f :=
  ((b.out_gen.comap f).le_iff (c.out_gen.comap f)).mpr
    (((b.out_gen.le_iff c.out_gen).mp h).comap f)

@[simp] theorem comap_zero (f : Y → X) : (0 : Body L X).comap f = 0 :=
  (zero_gen.comap f).unique zero_gen

@[simp] theorem comap_add (b c : Body L X) (f : Y → X) :
    (b+c).comap f = b.comap f + c.comap f :=
  ((b.out_gen.add c.out_gen).comap f).unique
    ((b.out_gen.comap f).add (c.out_gen.comap f))

@[simp] theorem comap_id (b : Body L X) : b.comap id = b :=
  (b.out_gen.comap id).unique b.out_gen

@[simp] theorem comap_comap (b : Body L X) (f : Y → X) (g : Z → Y) :
    (b.comap f).comap g = b.comap (f ∘ g) :=
  ((b.out_gen.comap f).comap g).unique (b.out_gen.comap (f ∘ g))

/-- Change sites. -/
def map (b : Body L X) (f : Plane → Plane) : Body L X := ofFam L _ (b.out_gen.init.map f)

theorem Gen.map (h : b.Gen t) (f : Plane → Plane) : (b.map f).Gen (t.map f) :=
  (ofFam_gen _).change ((b.out_gen.sim h.mem).map f) ((h.sim b.out_gen.mem).map f)

theorem map_mono (h : b ≤ c) (f : Plane → Plane) : b.map f ≤ c.map f :=
  ((b.out_gen.map f).le_iff (c.out_gen.map f)).mpr
    (((b.out_gen.le_iff c.out_gen).mp h).map f)

@[simp] theorem zero_map (f : Plane → Plane) : (0 : Body L X).map f = 0 := by
  apply ((zero_gen.map f).eq_iff zero_gen).mpr
  exact Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩)
    (fun _ _ => rfl)

@[simp] theorem add_map (b c : Body L X) (f : Plane → Plane) :
    (b+c).map f = b.map f + c.map f := by
  apply ((b.out_gen.add c.out_gen).map f).unique
  dsimp only [Fam.map,Fam.tmul]
  rw [Layout.map_prod]
  exact (b.out_gen.map f).add (c.out_gen.map f)

@[simp] theorem map_id (b : Body L X) : b.map id = b := by
  apply (b.out_gen.map id).unique
  unfold Fam.map
  rw [Layout.map_id]
  exact b.out_gen

@[simp] theorem map_map (b : Body L X) (f g : Plane → Plane) :
    (b.map f).map g = b.map (g ∘ f) := by
  apply ((b.out_gen.map f).map g).unique
  dsimp only [Fam.map]
  rw [← Layout.map_comp]
  exact b.out_gen.map (g ∘ f)

@[simp] theorem comap_map (b : Body L X) (f : Plane → Plane) (g : Y → X) :
    (b.map f).comap g = (b.comap g).map f :=
  ((b.out_gen.map f).comap g).unique ((b.out_gen.comap g).map f)

/-- Translate sites. -/
def shift (b : Body L X) (a : Plane) : Body L X := b.map (· + a)

theorem shift_mono (h : b ≤ c) (a : Plane) : b.shift a ≤ c.shift a :=
  map_mono h _

@[simp] theorem shift_zero (b : Body L X) : b.shift 0 = b := by
  unfold shift
  rw [show (· + (0 : Plane)) = id from funext fun _ => add_zero _, map_id]

@[simp] theorem zero_shift (a : Plane) : (0 : Body L X).shift a = 0 :=
  zero_map _

@[simp] theorem add_shift (b c : Body L X) (a : Plane) :
    (b+c).shift a = b.shift a + c.shift a :=
  add_map ..

@[simp] theorem comap_shift (b : Body L X) (a : Plane) (f : Y → X) :
    (b.shift a).comap f = (b.comap f).shift a :=
  comap_map ..

@[simp] theorem shift_shift (b : Body L X) (a a' : Plane) :
    (b.shift a).shift a' = b.shift (a+a') := by
  unfold shift
  rw [map_map, show (· + a') ∘ (· + a) = (· + (a+a')) from funext fun _ => add_assoc ..]

variable {I : Type*}

@[simp] theorem comap_sum (s : Finset I) (b : I → Body L X) (f : Y → X) :
    (∑ i ∈ s, b i).comap f = ∑ i ∈ s, (b i).comap f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, comap_add, ih]

@[simp] theorem sum_map (s : Finset I) (b : I → Body L X) (f : Plane → Plane) :
    (∑ i ∈ s, b i).map f = ∑ i ∈ s, (b i).map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, add_map, ih]

@[simp] theorem sum_shift (s : Finset I) (b : I → Body L X) (a : Plane) :
    (∑ i ∈ s, b i).shift a = ∑ i ∈ s, (b i).shift a :=
  sum_map ..

end Body
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_View_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}

/-! ## Suprema -/

@[simp]
theorem rel_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (s : S) (x y : X) :
    (t.sup V).rel s x y ↔ ∀ j ∈ t, (V j).rel s x y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t _ ih => simp [ih]

@[simp]
theorem join_le_iff [Finite I] {V : I → View S X} {W : View S X} :
    join V ≤ W ↔ ∀ i, V i ≤ W :=
  ⟨fun h i _ _ _ k => h k i, fun h _ _ _ k i => h i k⟩

theorem join_eq_sup {J : Type*} [Fintype J] (V : J → View S X) :
    join V = Finset.univ.sup V := by
  ext; simp

@[simp]
theorem join_const [Finite I] [Nonempty I] (V : View S X) :
    join (fun _ : I => V) = V := by
  ext; simp

/-! ## Signals held -/

variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

@[simp]
theorem copy_le_iff :
    copy s f ≤ V ↔ V.Has s f :=
  ⟨fun h _ _ k => h k rfl, fun h _ _ _ k e => h (e ▸ k)⟩

@[simp]
theorem copies_le_iff {t : Finset S} :
    copies t f ≤ V ↔ ∀ s ∈ t, V.Has s f :=
  ⟨fun h _ hs _ _ k => h k hs, fun h _ _ _ k e => h _ e k⟩

@[simp]
theorem has_copy (s : S) (f : X → A) : (copy s f).Has s f :=
  copy_le_iff.mp le_rfl

theorem has_copies {t : Finset S} (hs : s ∈ t) (f : X → A) : (copies t f).Has s f :=
  copies_le_iff.mp le_rfl _ hs

@[simp]
theorem has_const (V : View S X) (s : S) (a : A) : V.Has s (fun _ => a) :=
  fun _ _ _ => rfl

theorem Has.copy_le (h : V.Has s f) : copy s f ≤ V :=
  copy_le_iff.mpr h

@[gcongr]
theorem copies_mono {t u : Finset S} (htu : t ⊆ u) (f : X → A) :
    copies t f ≤ copies u f :=
  fun _ _ _ k hs => k (htu hs)

theorem copies_eq_sup (t : Finset S) (f : X → A) :
    copies t f = t.sup (copy · f) := by
  ext s
  simp only [rel_copies, rel_finset_sup, rel_copy]
  exact ⟨fun h _ hs e => h (e ▸ hs), fun h hs => h s hs rfl⟩

@[simp]
theorem copies_empty (f : X → A) : copies (∅ : Finset S) f = ⊥ := by
  ext; simp

@[simp]
theorem copies_singleton (s : S) (f : X → A) : copies {s} f = copy s f := by
  ext; simp

theorem copies_union [DecidableEq S] (t u : Finset S) (f : X → A) :
    copies (t ∪ u) f = copies t f ⊔ copies u f := by
  simp [copies_eq_sup, Finset.sup_union]

@[simp]
theorem copy_const (s : S) (a : A) : copy s (fun _ : X => a) = ⊥ := by
  ext; simp

/-! ## Label changes and site changes -/

@[gcongr]
theorem comap_mono (h : V ≤ W) (r : Y → X) : V.comap r ≤ W.comap r :=
  fun _ _ _ k => h k

@[simp]
theorem comap_id (V : View S X) : V.comap id = V := rfl

@[simp]
theorem comap_bot (r : Y → X) : (⊥ : View S X).comap r = ⊥ := rfl

@[gcongr]
theorem map_mono (h : V ≤ W) (p : S → S') : V.map p ≤ W.map p :=
  fun _ _ _ k s e => h (k s e)

@[simp]
theorem map_id (V : View S X) : V.map id = V := by
  ext; simp

@[simp]
theorem map_bot (p : S → S') : (⊥ : View S X).map p = ⊥ := by
  ext; simp

theorem map_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (p : S → S') :
    (t.sup V).map p = t.sup fun j => (V j).map p := by
  ext
  simp only [rel_map, rel_finset_sup]
  exact ⟨fun h _ hj s e => h s e _ hj, fun h s e _ hj => h _ hj s e⟩

theorem map_copy (s : S) (f : X → A) (p : S → S') :
    (copy s f).map p = copy (p s) f :=
  ext fun _ _ _ =>
    ⟨fun h e => h s e.symm rfl,
     fun h _ e es => h (e.symm.trans (congrArg p es))⟩

theorem map_copies [DecidableEq S'] (t : Finset S) (f : X → A) (p : S → S') :
    (copies t f).map p = copies (t.image p) f := by
  simp [copies_eq_sup, map_finset_sup, map_copy, Function.comp_def]

/-! ## Products -/

@[gcongr]
theorem prod_mono (h : V ≤ W) {V' W' : View S Y} (h' : V' ≤ W') :
    V.prod V' ≤ W.prod W' :=
  sup_le_sup (comap_mono h _) (comap_mono h' _)

/-! ## Centering -/

/-! ## Separation -/

@[simp]
theorem separates_map_iff (V : View S X) (p : S → S') :
    (V.map p).Separates ↔ V.Separates :=
  ⟨fun h _ _ k => h fun _ s _ => k s, fun h _ _ k => h fun s => k (p s) s rfl⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Support -/

variable {S S' X Y : Type} {A : Type*}

@[simp]
theorem supp_bot : (⊥ : View S X).supp = ∅ := by
  simp [supp]

@[gcongr]
theorem supp_mono {V W : View S X} (h : V ≤ W) : V.supp ⊆ W.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨x, y, fun k => hn (h k)⟩

theorem supp_copies (t : Finset S) (f : X → A) :
    (copies t f).supp ⊆ t := by
  rintro s ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1

@[simp]
theorem supp_sup (V W : View S X) : (V ⊔ W).supp = V.supp ∪ W.supp := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (supp_mono le_sup_left) (supp_mono le_sup_right))
  rintro s ⟨x, y, hn⟩
  rcases not_and_or.mp hn with hn | hn
  · exact Or.inl ⟨x, y, hn⟩
  · exact Or.inr ⟨x, y, hn⟩

@[simp]
theorem supp_map (V : View S X) (p : S → S') :
    (V.map p).supp = p '' V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, hn⟩
    obtain ⟨s, hn⟩ := not_forall.mp hn
    obtain ⟨e, hn⟩ := Classical.not_imp.mp hn
    exact ⟨s, ⟨x, y, hn⟩, e⟩
  · rintro ⟨s, ⟨x, y, hn⟩, rfl⟩
    exact ⟨x, y, fun h => hn (h s rfl)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S S' X Y : Type} [Finite X] [Finite Y]

@[simp]
theorem separates_view (L : Layout S X) : L.view.Separates := fun _ _ => L.separate

@[simp]
theorem supp_view (L : Layout S X) : L.view.supp = L.supp := rfl

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_View_Pure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pure factors on views

A product of local factors is called pure. Adapts parts of
`OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions` to views.

Warning: a pure factor with integral values need not be pure over
the subring; the view may not have all combinations. Use purity over
the intended scalar type.
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' X Y K : Type} {V : View S X} {W : View S Y}

/-! ## Extending a local function -/

/-- If a signal is held in a comap, extend it to a signal on the original view. -/
theorem Has.exists_extend {A : Type*} [Nonempty A] {s : S}
    {f : X → Y} {g : X → A} (h : (W.comap f).Has s g) :
    ∃ g' : Y → A, W.Has s g' ∧ ∀ x, g' (f x) = g x := by
  classical
  let e (y : Y) : Quotient (W.setoid s) := W.encode y s
  have he (y z : Y) : e y = e z ↔ W.rel s y z := W.rel_layout_encode ..
  let k (q : Quotient (W.setoid s)) : A :=
    if hq : ∃ x, e (f x) = q then g hq.choose else Classical.ofNonempty
  refine ⟨fun y => k (e y), fun _ _ h => congrArg k ((he ..).mpr h), ?_⟩
  intro x
  have hx : ∃ x', e (f x') = e (f x) := ⟨x, rfl⟩
  exact (dite_eq_left hx : k (e (f x)) = g hx.choose).trans (h ((he ..).mp hx.choose_spec))

/-! ## Closure operations -/

section Monoid
variable [CommMonoid K] {T U : X → K}

theorem pure_const (V : View S X) (c : K) : V.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ => has_const .., by simp⟩

theorem Pure.exists_extend {f : X → Y} (h : (W.comap f).Pure T) :
    ∃ T', W.Pure T' ∧ ∀ x, T' (f x) = T x := by
  obtain ⟨s, c, g, hg, e⟩ := h
  obtain ⟨g', hg'⟩ := Classical.axiomOfChoice fun i => (hg i).exists_extend
  refine ⟨fun y => c * ∏ i ∈ s, g' i y, ⟨s, c, g', fun i => (hg' i).1, fun _ => rfl⟩, ?_⟩
  intro x
  simp only [e, fun i => (hg' i).2 x]

end Monoid

/-- Equality between quantities computable locally in each component. -/
theorem pure_eq [CommMonoidWithZero K] [DecidableEq Y] (hs : W.Separates)
    {f g : X → Y} (hf : W.comap f ≤ V) (hg : W.comap g ≤ V) :
    V.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := W.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if W.rel i (f x) (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    have he : W.rel i (f x) (g x) ↔ W.rel i (f y) (g y) :=
      ⟨fun h => W.trans (W.symm (hf e)) (W.trans h (hg e)),
       fun h => W.trans (hf e) (W.trans h (W.symm (hg e)))⟩
    simp only [he]
  · intro x
    have he : (∀ i ∈ s, W.rel i (f x) (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply hs
        intro i
        by_cases hi : i ∈ W.supp
        · exact h i (by simpa [s])
        · exact W.rel_of_notMem hi _ _
      · intro h
        simp [h]
    simp only [one_mul, Finset.prod_boole, he]

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_View_Push
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushforward and expansion identities
-/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {X Y Z X' Y' K : Type}


/-! ## Expansion -/

variable {S : Type}

theorem Separates.injective {V : View S X} (h : V.Separates) : Function.Injective V.encode :=
  fun x y he => h fun s => (V.rel_layout_encode s x y).mp (congrFun he s)

@[simp]
theorem comap_encode [Finite X] (V : View S X) :
    V.layout.view.comap V.encode = V := by
  ext; simp

@[simp]
theorem supp_layout (V : View S X) : V.layout.supp = V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, h⟩
    change x s ≠ y s at h
    generalize x s = a at h
    generalize y s = b at h
    revert h
    exact Quotient.inductionOn₂ a b fun x y h => ⟨x, y, fun k => h (Quotient.sound k)⟩
  · rintro ⟨x, y, h⟩
    exact ⟨V.encode x, V.encode y, fun k => h ((V.rel_layout_encode ..).mp k)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Tap
attribute [-instance] _root_.OAI.NumberTheory.Beal.Cone.Leg.instAdd _root_.OAI.NumberTheory.Beal.Cone.Leg.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Leg.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Leg.instZero
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.comap_add _root_.OAI.NumberTheory.Beal.Cone.Leg.comap_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.nonneg _root_.OAI.NumberTheory.Beal.Cone.Leg.space_add _root_.OAI.NumberTheory.Beal.Cone.Leg.space_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {X Y I J : Type}

namespace Fam
variable {K : Type} [CommRing K] {R : Subring K}
variable [Finite I] {D : Layout Plane I} {e : X → I}

theorem sim_basis_kernel {t : Fam K X} {k : X × t.idx → R}
    (hk : ((D.view.comap e).prod t.lay.view).Pure k)
    (h : ∀ x j, t.coeff x j = k (x,j)) :
    (basis D e).Sim R t := by
  change ((D.prod t.lay).view.comap (Prod.map e id)).Pure k at hk
  obtain ⟨g,hg,he⟩ := hk.exists_extend
  let := Fintype.ofFinite I
  refine sim_iff.mpr ⟨g,hg, fun x j => ?_⟩
  rw [h, ← he]
  simp [basis]

theorem init_basis : (basis D e).Init R :=
  sim_basis_kernel (View.pure_const _ 1) (fun _ _ => rfl)

theorem sim_basis [Finite J] {D' : Layout Plane J} {g : X → J}
    (h : D'.view.comap g ≤ D.view.comap e) :
    (basis D e).Sim R (basis D' g) := by
  apply sim_basis_kernel (k := fun p => if g p.1 = p.2 then 1 else 0)
  · exact View.pure_eq D'.separates_view (fun _ _ _ k => h k.1) le_sup_right
  · intro x j
    dsimp only [basis]
    split <;> rfl

end Fam

namespace Body
variable (L : PriceModel) [Finite X]

/-- Taps according to an arbitrary view. -/
def view (V : View Plane X) : Body L X := ofFam L (Fam.view _ V) Fam.init_basis

def tap (a : Plane) (f : X → Y) : Body L X := view L (.copy a f)

def taps (S : Finset Plane) (f : X → Y) : Body L X := view L (.copies S f)

variable (V W : View Plane X)

theorem view_gen : (view L V).Gen (Fam.view _ V) := rfl

theorem view_mono {V W : View Plane X} (h : V ≤ W) : view L V ≤ view L W :=
  ((view_gen L _).le_iff (view_gen L _)).mpr
    (Fam.sim_basis (by rwa [View.comap_encode, View.comap_encode]))

/-- In any realization, `view` gives basis vectors. -/
theorem view_gen_basis [Finite I] (D : Layout Plane I) (e : X → I)
    (h : D.view.comap e = V) :
    (view L V).Gen (Fam.basis D e) :=
  (view_gen L V).change (Fam.sim_basis (by rw [View.comap_encode,h]))
    (Fam.sim_basis (by rw [View.comap_encode,h]))

@[simp] theorem view_bot : view L (⊥ : View Plane X) = 0 := by
  let D := Layout.subsingle Plane Unit
  have hg := view_gen_basis L (⊥ : View Plane X) D (fun _ => ()) (View.ext fun _ _ _ => Iff.rfl)
  apply (hg.eq_iff zero_gen).mpr
  refine Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  simp [Fam.basis]

theorem view_sup : view L (V ⊔ W) = view L V + view L W := by
  let D := V.layout.prod W.layout
  let e : X → V.Space × W.Space := fun x => (V.encode x, W.encode x)
  have h : D.view.comap e = V ⊔ W := by
    ext
    simp [D,e]
  apply ((view_gen_basis L _ D e h).eq_iff ((view_gen L V).add (view_gen L W))).mpr
  refine Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  rintro x ⟨i,j⟩
  by_cases hi : V.encode x = i <;> simp [Fam.tmul,Fam.view,Fam.basis,e,hi]
  split <;> simp_all

@[simp] theorem view_add_self : view L V + view L V = view L V := by
  rw [← view_sup,sup_idem]

theorem view_join {I : Type*} [Fintype I] (v : I → View Plane X) :
    view L (.join v) = ∑ i, view L (v i) := by
  rw [View.join_eq_sup]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sup_insert, view_sup, ih, Finset.sum_insert h]

@[simp] theorem comap_view [Finite Y] (f : Y → X) :
    (view L V).comap f = view L (V.comap f) :=
  ((view_gen L V).comap f).unique <|
    view_gen_basis L _ V.layout (V.encode ∘ f) (by ext; simp)

@[simp] theorem map_view (p : Plane → Plane) : (view L V).map p = view L (V.map p) :=
  ((view_gen L V).map p).unique <|
    view_gen_basis L _ (V.layout.map p) V.encode (by ext; simp)

@[simp] theorem shift_view (a : Plane) :
    (view L V).shift a = view L (V.map (· + a)) := map_view ..

variable {Z : Type} (a : Plane) (S T : Finset Plane) (f : X → Y)

@[simp] theorem tap_add_self : tap L a f + tap L a f = tap L a f := view_add_self ..
@[simp] theorem taps_add_self : taps L S f + taps L S f = taps L S f := view_add_self ..

theorem tap_mono {f : X → Y} {g : X → Z} (h : ∀ x x', g x = g x' → f x = f x') :
    tap L a f ≤ tap L a g :=
  view_mono L (fun _ _ _ k ha => h _ _ (k ha))

theorem taps_mono {S T : Finset Plane} {f : X → Y} {g : X → Z} (hs : S ⊆ T)
    (h : ∀ x x', g x = g x' → f x = f x') :
    taps L S f ≤ taps L T g :=
  view_mono L (fun _ _ _ k ha => h _ _ (k (hs ha)))

theorem tap_pair (g : X → Z) :
    tap L a (fun x => (f x, g x)) = tap L a f + tap L a g := by
  unfold tap
  rw [← view_sup]
  exact congrArg _ (View.ext fun _ _ _ => by simp [imp_and])

@[simp] theorem tap_const (y : Y) : tap L a (fun _ : X => y) = 0 := by
  unfold tap; rw [← view_bot]
  exact congrArg _ (View.ext fun _ _ _ => by simp)

@[simp] theorem taps_empty : taps L ∅ f = 0 := by simp [taps]

@[simp] theorem taps_singleton : taps L {a} f = tap L a f := by simp [taps,tap]

theorem taps_union : taps L (S ∪ T) f = taps L S f + taps L T f := by
  simp only [taps,View.copies_union,view_sup]

theorem tap_le_taps {a : Plane} {S : Finset Plane} (ha : a ∈ S) : tap L a f ≤ taps L S f :=
  view_mono L (View.has_copies ha f).copy_le

@[simp] theorem comap_tap [Finite Z] (g : Z → X) :
    (tap L a f).comap g = tap L a (f ∘ g) := comap_view ..

@[simp] theorem comap_taps [Finite Z] (g : Z → X) :
    (taps L S f).comap g = taps L S (f ∘ g) := comap_view ..

@[simp] theorem map_tap (p : Plane → Plane) :
    (tap L a f).map p = tap L (p a) f := by simp only [tap,map_view,View.map_copy]

@[simp] theorem map_taps (p : Plane → Plane) :
    (taps L S f).map p = taps L (S.image p) f := by simp only [taps,map_view,View.map_copies]

@[simp] theorem shift_tap (p : Plane) : (tap L a f).shift p = tap L (a+p) f :=
  map_tap L _ _ (· + p)

@[simp] theorem shift_taps (p : Plane) :
    (taps L S f).shift p = taps L (S.image (· + p)) f := map_taps ..

end Body
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_AtSite
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Leg
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y I J : Type}
variable {M N : Leg L X} {f : I → X → L.K} {g : J → X → L.K}

theorem Gen.sim [Finite I] [Finite J] (hf : M.Gen f) (a : Plane)
    (hg : ∀ j, g j ∈ M.space) : (Fam.atom a f).Sim L.int (Fam.atom a g) := by
  let := Fintype.ofFinite I
  rw [← hf] at hg
  choose k hk using fun j => (Submodule.mem_span_range_iff_exists_fun _).mp (hg j)
  refine Fam.sim_iff.mpr ⟨(fun p => k p.2 p.1), Layout.At.pure (s := a) ?_, ?_⟩
  · intro p q h; dsimp only; rw [h.1 rfl, h.2 rfl]
  · intro x j
    dsimp only [Fam.atom]
    rw [← hk,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm (k j i : L.K) _

theorem Gen.init [Finite I] (hf : M.Gen f) (a : Plane) : (Fam.atom a f).Init L.int :=
  (hf.sim (g := fun _ : Unit => 1) a (fun _ => M.one)).trans
    (Fam.init_coord () (fun _ => rfl))

theorem exists_body (M : Leg L X) (a : Plane) :
    ∃ b : Body L X, ∀ (I : Type) [Finite I] (f : I → X → L.K),
      M.Gen f → b.Gen (Fam.atom a f) := by
  obtain ⟨_,_,hg⟩ := M.exists_gen
  exact ⟨Body.ofFam L _ (hg.init a), fun _ _ _ hf =>
    (Body.ofFam_gen _).change (hg.sim a hf.mem) (hf.sim a hg.mem)⟩

/-- Place a leg at `a`. -/
def atSite (M : Leg L X) (a : Plane) : Body L X := (exists_body M a).choose

theorem Gen.atSite [Finite I] (hf : M.Gen f) (a : Plane) :
    (M.atSite a).Gen (Fam.atom a f) :=
  (exists_body M a).choose_spec _ _ hf

@[simp] theorem map_atSite (M : Leg L X) (a : Plane) (p : Plane → Plane) :
    (M.atSite a).map p = M.atSite (p a) := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  apply ((hf.atSite a).map p).unique
  dsimp only [Fam.map,Fam.atom]
  rw [Layout.map_atom]
  exact hf.atSite (p a)

@[simp] theorem shift_atSite (M : Leg L X) (a p : Plane) :
    (M.atSite a).shift p = M.atSite (a+p) := map_atSite ..

@[simp] theorem tap_atSite [Finite X] (a : Plane) (v : X → Y) :
    (tap L v).atSite a = Body.tap L a v := by
  let D := Layout.atom a (Set.range v)
  let e := Set.rangeFactorization v
  have h : (Body.tap L a v).Gen (Fam.basis D e) :=
    Body.view_gen_basis _ _ _ _ (by ext; simp [D,e])
  refine ((gen_tap_range.atSite a).eq_iff h).mpr <|
    Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  simp [Fam.atom,Fam.basis,e,Subtype.ext_iff]

end OAI.NumberTheory.Beal.Cone.Leg
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Environment
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone

/-- An explicit product presentation for an environment. -/
structure Rows (X : Type) where
  ι : Type
  [fintype : Fintype ι]
  α : ι → Type
  tag : ι → Sector
  equiv : X ≃ ∀ i, α i

attribute [instance] Rows.fintype

variable {X Y Z W κ : Type} {I J : Sector}

def Rows.rel (R : Rows X) (I : Sector) (x x' : X) : Prop :=
  ∀ i, R.tag i ≤ I → R.equiv x i = R.equiv x' i

/-- Independent variables tagged with sectors. `X` is the type of assignments. -/
structure Env (X : Type) where
  /-- `rel I x x'` if `x` and `x'` agree on all variables tagged by subsectors of `I`. -/
  rel : Sector → X → X → Prop
  valid : ∃ R : Rows X, R.rel = rel

@[ext] theorem Env.ext {A B : Env X} (h : ∀ I x x', A.rel I x x' ↔ B.rel I x x') : A = B := by
  have h : A.rel = B.rel := funext fun I => funext fun x => funext fun x' => propext (h I x x')
  cases A; cases B; congr

namespace Rows
variable (R : Rows X)

def env : Env X := ⟨R.rel, R, rfl⟩

instance instNonemptyα [Nonempty X] (i : R.ι) : Nonempty (R.α i) := ⟨R.equiv (Classical.arbitrary _) i⟩

instance instFiniteαOfNonempty [Finite X] [Nonempty X] (i : R.ι) : Finite (R.α i) :=
  .of_surjective _ ((Function.surjective_eval i).comp R.equiv.surjective)

def atom (I : Sector) (X : Type) : Rows X where
  ι := Unit
  α _ := X
  tag _ := I
  equiv := (Equiv.funUnique Unit X).symm

theorem atom_rel {x x' : X} :
    (atom I X).rel J x x' ↔ (I ≤ J → x = x') :=
  ⟨fun h => h (), fun h _ => h⟩

def prod (S : Rows Y) : Rows (X × Y) where
  ι := R.ι ⊕ S.ι
  α := Sum.elim R.α S.α
  tag := Sum.elim R.tag S.tag
  equiv := (R.equiv.prodCongr S.equiv).trans
    (Equiv.sumPiEquivProdPi (Sum.elim R.α S.α)).symm

theorem prod_rel (S : Rows Y) {x x' : X × Y} :
    (R.prod S).rel I x x' ↔ R.rel I x.1 x'.1 ∧ S.rel I x.2 x'.2 := by
  refine ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩, fun h i => ?_⟩
  cases i with
  | inl i => exact h.1 i
  | inr j => exact h.2 j

def pi [Fintype κ] {X : κ → Type} (R : ∀ i, Rows (X i)) : Rows (∀ i, X i) where
  ι := Σ i, (R i).ι
  α p := (R p.1).α p.2
  tag p := (R p.1).tag p.2
  equiv := (Equiv.piCongrRight fun i => (R i).equiv).trans
    (Equiv.piCurry fun i => (R i).α).symm

theorem pi_rel [Fintype κ] {X : κ → Type} (R : ∀ i, Rows (X i)) {x x' : ∀ i, X i} :
    (pi R).rel I x x' ↔ ∀ i, (R i).rel I (x i) (x' i) :=
  ⟨fun h i j => h ⟨i,j⟩, fun h p => h p.1 p.2⟩

end Rows

namespace Env

theorem rows_exists (A : Env X) : ∃ R : Rows X, R.env = A := by
  obtain ⟨R,hR⟩ := A.valid
  exact ⟨R, ext fun I x x' => by rw [← hR]; rfl⟩

def rows (A : Env X) : Rows X := A.rows_exists.choose

@[simp] theorem rows_env (A : Env X) : A.rows.env = A := A.rows_exists.choose_spec

def atom (I : Sector) (X : Type) : Env X where
  rel J x x' := I ≤ J → x = x'
  valid := ⟨Rows.atom I X, funext fun _ => funext fun _ => funext fun _ =>
    propext Rows.atom_rel⟩

@[simp] theorem atom_rel {x x' : X} :
    (atom I X).rel J x x' ↔ (I ≤ J → x = x') := Iff.rfl

def prod (A : Env X) (B : Env Y) : Env (X × Y) where
  rel I x x' := A.rel I x.1 x'.1 ∧ B.rel I x.2 x'.2
  valid := by
    obtain ⟨R,rfl⟩ := A.rows_exists
    obtain ⟨S,rfl⟩ := B.rows_exists
    exact ⟨R.prod S, funext fun _ => funext fun _ => funext fun _ => propext (R.prod_rel S)⟩

@[simp] theorem prod_rel {A : Env X} {B : Env Y} {x x' : X × Y} :
    (A.prod B).rel I x x' ↔ A.rel I x.1 x'.1 ∧ B.rel I x.2 x'.2 := Iff.rfl

def pi [Finite κ] {X : κ → Type} (A : ∀ i, Env (X i)) : Env (∀ i, X i) where
  rel I x x' := ∀ i, (A i).rel I (x i) (x' i)
  valid := by
    let := Fintype.ofFinite κ
    choose R hR using fun i => (A i).valid
    refine ⟨Rows.pi R, ?_⟩
    funext I x x'
    simp only [Rows.pi_rel, hR]

@[simp] theorem pi_rel [Finite κ] {X : κ → Type} {A : ∀ i, Env (X i)} {x x' : ∀ i, X i} :
    (pi A).rel I x x' ↔ ∀ i, (A i).rel I (x i) (x' i) := Iff.rfl

/-- `f` only depends on variables tagged within `I`. -/
def Typed (A : Env X) (I : Sector) (f : X → Y) : Prop :=
  ∀ ⦃x x'⦄, A.rel I x x' → f x = f x'

/-- Type-preserving map. -/
def Local (A : Env X) (B : Env Y) (f : X → Y) : Prop :=
  ∀ ⦃I x x'⦄, A.rel I x x' → B.rel I (f x) (f x')

def IsIso (A : Env X) (B : Env Y) (f : X ≃ Y) : Prop :=
  ∀ I x x', A.rel I x x' ↔ B.rel I (f x) (f x')

theorem rel_equivalence (A : Env X) (I : Sector) : Equivalence (A.rel I) := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  exact ⟨fun _ _ _ => rfl, fun h i hi => (h i hi).symm,
    fun h k i hi => (h i hi).trans (k i hi)⟩

variable {A : Env X} {B : Env Y} {C : Env Z}
variable {f : X → Y} {g : Y → Z} {x x' : X}

@[simp] theorem rel_refl : A.rel I x x := (A.rel_equivalence I).refl x

theorem rel_anti (hle : I ≤ J) (h : A.rel J x x') : A.rel I x x' := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  exact fun i hi => h i (hi.trans hle)

theorem typed_exists (A : Env X) : ∃ I, A.Typed I id := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨I,hI⟩ := Finite.exists_le R.tag
  exact ⟨I, fun _ _ h => R.equiv.injective (funext fun i => h i (hI i))⟩

theorem Typed.mono (hf : A.Typed I f) (hle : I ≤ J) : A.Typed J f :=
  fun _ _ h => hf (rel_anti hle h)

theorem Typed.post (hf : A.Typed I f) (g : Y → Z) : A.Typed I (g ∘ f) :=
  fun _ _ h => congrArg g (hf h)

theorem Typed.comp (hg : B.Typed I g) (hf : A.Local B f) : A.Typed I (g ∘ f) :=
  fun _ _ h => hg (hf h)

theorem Local.comp (hg : B.Local C g) (hf : A.Local B f) : A.Local C (g ∘ f) :=
  fun _ _ _ h => hg (hf h)

@[simp] theorem local_atom : A.Local (atom I Y) f ↔ A.Typed I f :=
  ⟨fun h _ _ k => h k le_rfl, fun h _ _ _ k hle => h.mono hle k⟩

@[simp] theorem typed_atom : (atom I X).Typed I f := fun _ _ h => congrArg f (h le_rfl)

@[simp] theorem local_id : A.Local A id := fun _ _ _ h => h

@[simp] theorem local_fst : (A.prod B).Local A Prod.fst := fun _ _ _ h => h.1
@[simp] theorem local_snd : (A.prod B).Local B Prod.snd := fun _ _ _ h => h.2

variable {e : X ≃ Y} {d : Y ≃ Z}

theorem IsIso.local (he : A.IsIso B e) : A.Local B e := fun _ _ _ => (he ..).mp

theorem IsIso.symm (he : A.IsIso B e) : B.IsIso A e.symm := by
  intro I y y'
  rw [he I]
  simp

theorem isIso_iff : A.IsIso B e ↔ A.Local B e ∧ B.Local A e.symm := by
  refine ⟨fun h => ⟨h.local, h.symm.local⟩, fun h I x x' => ⟨fun k => h.1 k, fun k => ?_⟩⟩
  simpa using h.2 k

end Env

namespace Rows

@[simp] theorem env_atom : (atom I X).env = Env.atom I X :=
  Env.ext fun _ _ _ => atom_rel

@[simp] theorem env_prod (R : Rows X) (S : Rows Y) :
    (R.prod S).env = R.env.prod S.env :=
  Env.ext fun _ _ _ => R.prod_rel S

@[simp] theorem env_pi [Fintype κ] {X : κ → Type} (R : ∀ i, Rows (X i)) :
    (pi R).env = Env.pi (fun i => (R i).env) :=
  Env.ext fun _ _ _ => pi_rel _

end Rows
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Separation
attribute [-instance] _root_.OAI.NumberTheory.Beal.Cone.Leg.instAdd _root_.OAI.NumberTheory.Beal.Cone.Leg.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Leg.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Leg.instZero
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.comap_add _root_.OAI.NumberTheory.Beal.Cone.Leg.comap_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.nonneg _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.space_add _root_.OAI.NumberTheory.Beal.Cone.Leg.space_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {L : PriceModel} {X Y Z : Type} [Finite X]
variable {b c : Body L X} {V : View Plane X} {f : X → Y}

/-- `b` carries taps jointly determining `f`. -/
def Encodes (b : Body L X) (f : X → Y) : Prop :=
  ∃ V : View Plane X, b + view L V ≤ b ∧
    ∀ x x', (∀ a, V.rel a x x') → f x = f x'

def Sep (b : Body L X) : Prop := b.Encodes id

theorem Encodes.mono {g : X → Z} (h : b.Encodes f)
    (hf : ∀ x x', f x = f x' → g x = g x') : b.Encodes g := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V,hb,fun x y k => hf x y (hV x y k)⟩

theorem Encodes.add_right (h : b.Encodes f) (c : Body L X) : (b+c).Encodes f := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V,by rw [add_right_comm]; exact add_le_add hb le_rfl,hV⟩

theorem Encodes.add_left (h : b.Encodes f) (c : Body L X) : (c+b).Encodes f := by
  rw [add_comm]; exact h.add_right c

theorem Encodes.pair {g : X → Z} (h : b.Encodes f) (k : b.Encodes g) :
    b.Encodes (fun x => (f x, g x)) := by
  obtain ⟨V,hb,hV⟩ := h
  obtain ⟨W,hc,hW⟩ := k
  refine ⟨V ⊔ W, ?_, fun x y r => Prod.ext (hV x y (fun a => (r a).1))
    (hW x y (fun a => (r a).2))⟩
  rw [view_sup, ← add_assoc]
  exact (add_le_add hb le_rfl).trans hc

theorem Encodes.comap [Finite Z] (h : b.Encodes f) (r : Z → X) :
    (b.comap r).Encodes (f ∘ r) := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V.comap r, by simpa using comap_mono hb r, fun _ _ => hV _ _⟩

theorem Encodes.map (h : b.Encodes f) (p : Plane → Plane) : (b.map p).Encodes f := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V.map p, by simpa using map_mono hb p, fun x y r => hV x y (fun a => r _ a rfl)⟩

theorem encodes_pi {I : Type} [Finite I] {Y : I → Type} {f : X → ∀ i, Y i}
    (h : ∀ i, b.Encodes (fun x => f x i)) : b.Encodes f := by
  choose V hb hV using h
  refine ⟨.join V, ?_, fun x y r => funext fun i => hV i x y (fun a => r a i)⟩
  let := Fintype.ofFinite I
  rw [view_join]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, ← add_assoc]
    exact (add_le_add (hb i) le_rfl).trans ih

theorem Sep.add_right (h : b.Sep) (c : Body L X) : (b+c).Sep :=
  Encodes.add_right h c

theorem Sep.add_left (h : b.Sep) (c : Body L X) : (c+b).Sep :=
  Encodes.add_left h c

theorem Sep.encodes_comap [Finite Y] (h : b.Sep) (r : Y → X) : (b.comap r).Encodes r :=
  Encodes.comap h r

theorem Sep.comap [Finite Y] (h : b.Sep) {r : Y → X} (hr : Function.Injective r) :
    (b.comap r).Sep :=
  (h.encodes_comap r).mono (fun _ _ e => hr e)

theorem Sep.map (h : b.Sep) (p : Plane → Plane) : (b.map p).Sep :=
  Encodes.map h p

theorem Sep.shift (h : b.Sep) (a : Plane) : (b.shift a).Sep := h.map _

theorem Sep.prod [Finite Y] {c : Body L Y} (h : b.Sep) (k : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).Sep :=
  ((h.encodes_comap Prod.fst).add_right _).pair ((k.encodes_comap Prod.snd).add_left _)

theorem sep_pi {I : Type} [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)]
    {b : ∀ i, Body L (Y i)} (h : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, Y i => x i)).Sep := by
  apply encodes_pi
  intro i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact ((h i).encodes_comap _).add_right _

theorem sep_view (h : V.Separates) : (view L V).Sep :=
  ⟨V, (view_add_self ..).le, fun _ _ e => h e⟩

@[simp] theorem encodes_tap (a : Plane) (f : X → Y) : (tap L a f).Encodes f :=
  ⟨.copy a f, (view_add_self ..).le, fun _ _ k => k a rfl⟩

@[simp] theorem sep_tap (a : Plane) : (tap L a (id : X → X)).Sep := encodes_tap _ _

theorem encodes_taps {S : Finset Plane} (h : S.Nonempty) (f : X → Y) :
    (taps L S f).Encodes f :=
  ⟨.copies S f, (view_add_self ..).le, fun _ _ k => k _ h.choose_spec⟩

theorem sep_taps {S : Finset Plane} (h : S.Nonempty) :
    (taps L S (id : X → X)).Sep :=
  encodes_taps h _

end OAI.NumberTheory.Beal.Cone.Body
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Price
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Classical

variable {L : PriceModel} {X Y : Type}

/-! ### Backs -/

/-- Rear chain on one side. Up to reflection this is the path from (0,-1),
straight towards (1,0), then continuing vertically. We cut it off at
the ray of temperature zero for slope `s`, and use the vertices. -/
def Sector.rearSide (sign s : ℝ) : Finset Plane :=
  let x := (1 + max s 0)⁻¹
  { !₂[sign * x, x - 1], !₂[sign * x, -s * x] }

def Sector.rear (I : Sector) : Finset Plane :=
  insert (up (-1)) (Sector.rearSide 1 I.hi ∪ Sector.rearSide (-1) (-I.lo))

/-- The rear taps at scale `r`. -/
def Rows.backs (R : Rows X) (r : ℝ) : View Plane X :=
  (View.join (fun i => View.copies (R.tag i).rear (fun x => R.equiv x i))).map (r • ·)

theorem Rows.backs_has (R : Rows X) (r : ℝ) : (R.backs r).Has (up (-r)) id := by
  have h : r • up (-1) = up (-r) := by rw [← up_mul]; simp
  intro x y k
  exact R.equiv.injective (funext fun i => k _ h i (Finset.mem_insert_self ..))

theorem Rows.backs_separates (R : Rows X) (r : ℝ) : (R.backs r).Separates :=
  fun _ _ h => R.backs_has r (h _)

/-- Ordinary width budget for backs and origin taps at scale one. -/
def Rows.base (R : Rows X) : ℝ :=
  ∑ i, Flat.width (insert 0 (R.tag i).rear) * Real.log (Nat.card (R.α i))

/-- Translation cost. -/
def Rows.drift (R : Rows X) (a : Plane) : ℝ :=
  ∑ i, (R.tag i).dot a * Real.log (Nat.card (R.α i))

def Env.drift (A : Env X) (a : Plane) : ℝ := A.rows.drift a

namespace Body

/-- Ordinary price of the total. Intended with sep, nonempty finite assignments. -/
def ord (b : Body L X) : ℝ := L.price.real b.out.lay b.out.total

/-- Add backs. -/
def backed [Finite X] (b : Body L X) (R : Rows X) (r : ℝ) : Body L X :=
  b + view L (R.backs r)

theorem sep_backed [Finite X] (b : Body L X) (R : Rows X) (r : ℝ) : (b.backed R r).Sep :=
  (sep_view (R.backs_separates r)).add_left b

/-- Cone price. Dummy off separated bodies and nonempty assignments. -/
def cost [Finite X] (b : Body L X) (A : Env X) : ℝ :=
  limUnder atTop (fun r => (b.backed A.rows r).ord - r * A.rows.base)

/-- Adding `b` costs at most `d` more than adding `c`, universally in
ordinary-price contexts with separation. Implies a corresponding
statement for cone prices (even when separation uses added bodies,
since with backs assignment taps are automatic). -/
def FrameLE (b c : Body L X) (d : ℝ) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] [Nonempty Y] (f : Y → X) (s : Body L Y), s.Sep →
    (s + b.comap f).ord ≤ (s + c.comap f).ord + d

theorem FrameLE.trans {b c e : Body L X} {d d' : ℝ} (h : b.FrameLE c d) (k : c.FrameLE e d') :
    b.FrameLE e (d+d') := by
  intro Y _ _ f s hs
  rw [add_comm d, ← add_assoc]
  exact (h f s hs).trans (add_le_add (k f s hs) le_rfl)

theorem FrameLE.add_left {b c : Body L X} {d : ℝ} (h : b.FrameLE c d) (a : Body L X) :
    (a+b).FrameLE (a+c) d := by
  intro Y _ _ f s hs
  simp only [comap_add, ← add_assoc]
  exact h _ _ (hs.add_right _)

theorem FrameLE.add_right {b c : Body L X} {d : ℝ} (h : b.FrameLE c d) (a : Body L X) :
    (b+a).FrameLE (c+a) d := by
  rw [add_comm b,add_comm c]
  exact h.add_left a

theorem FrameLE.add {b c b' c' : Body L X} {d d' : ℝ} (h : b.FrameLE c d)
    (k : b'.FrameLE c' d') :
    (b+b').FrameLE (c+c') (d+d') :=
  (h.add_right _).trans (k.add_left _)

theorem FrameLE.comap {b c : Body L X} {d : ℝ} (h : b.FrameLE c d) (f : Y → X) :
    (b.comap f).FrameLE (c.comap f) d := by
  intro Z _ _ g s hs
  simpa only [comap_comap] using h (f ∘ g) s hs

/-- A formal interpolation. `Slide t b₀ b₁ bm` implies
`price(bm) ≤ (1-t) price(b₀) + t price(b₁)` when `0 ≤ t ≤ 1`.
One can move legs together and charge diagonal penalties interpolating
log-affinely in norm while doing so. -/
inductive Slide {L : PriceModel} (t : ℝ) : {X : Type} → Body L X → Body L X → Body L X → Prop where
  | refl {X : Type} (b : Body L X) : Slide t b b b
  | add {X : Type} {b c e b' c' e' : Body L X} (h : Slide t b c e) (k : Slide t b' c' e') :
      Slide t (b+b') (c+c') (e+e')
  | comap {X Y : Type} {b c e : Body L X} (h : Slide t b c e) (f : Y → X) :
      Slide t (b.comap f) (c.comap f) (e.comap f)
  | shift {X : Type} {b c e : Body L X} (h : Slide t b c e) (a p : Plane) :
      Slide t (b.shift a) (c.shift p) (e.shift ((1-t) • a + t • p))
  | leg {X I : Type} [Finite I] {M₀ M₁ Mm : Leg L X} (f : I → X → L.K)
      (c₀ c₁ cm : I → L.K) (a p : Plane)
      (n₀ : ∀ i, c₀ i ≠ 0) (n₁ : ∀ i, c₁ i ≠ 0) (nm : ∀ i, cm i ≠ 0)
      (g₀ : M₀.Gen (fun i x => c₀ i * f i x))
      (g₁ : M₁.Gen (fun i x => c₁ i * f i x))
      (gm : Mm.Gen (fun i x => cm i * f i x))
      (h : ∀ i, Real.log (L.av (cm i)) =
        (1-t) * Real.log (L.av (c₀ i)) + t * Real.log (L.av (c₁ i))) :
      Slide t (M₀.atSite a) (M₁.atSite p) (Mm.atSite ((1-t) • a + t • p))

theorem slide_tap [Finite X] (t : ℝ) (f : X → Y) (a p : Plane) :
    Slide t (tap L a f) (tap L p f) (tap L ((1-t) • a + t • p) f) := by
  simpa using (Slide.refl (t := t) (tap L 0 f)).shift a p

theorem slide_sum {I : Type*} {t : ℝ} (s : Finset I) {b c e : I → Body L X}
    (h : ∀ i ∈ s, Slide t (b i) (c i) (e i)) :
    Slide t (∑ i ∈ s, b i) (∑ i ∈ s, c i) (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .refl _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

/-- Restrict a product power to words in `s`. -/
def batch (b : Body L X) {n : ℕ} (s : Finset (Fin n → X)) : Body L s :=
  ∑ i : Fin n, b.comap (fun x => x.val i)

end Body
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Costs
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open Body Filter
open scoped Classical Topology

class Costs : Prop where
  /-- Evaluate ordinary price using any generating family. -/
  ord_eq {L : PriceModel} {X : Type} [Finite X] {b : Body L X} {t : Fam L.K X}
    (h : b.Gen t) : b.ord = L.price.real t.lay t.total

  total_ne_zero {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    {t : Fam L.K X} (h : b.Gen t) (hb : b.Sep) : t.total ≠ 0

  ord_shift {L : PriceModel} {X : Type} [Finite X] (b : Body L X) (a : Plane) :
    (b.shift a).ord = b.ord

  ord_prod {L : PriceModel} {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {b : Body L X} {c : Body L Y} (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).ord = b.ord + c.ord

  ord_pi {L : PriceModel} {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).ord = ∑ i, (b i).ord

  ord_equiv {L : PriceModel} {X Y : Type} [Finite X] [Finite Y]
    (b : Body L Y) (e : X ≃ Y) : (b.comap e).ord = b.ord

  ord_mono {L : PriceModel} {X : Type} [Finite X] [Nonempty X]
    {b c : Body L X} (hb : b.Sep) (h : b ≤ c) : b.ord ≤ c.ord

  /-- Rear formula and existence of limit, in any product presentation. -/
  tendsto_cost {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    (R : Rows X) (hb : b.Sep) :
    Tendsto (fun r => (b.backed R r).ord - r * R.base) atTop (𝓝 (b.cost R.env))

  /-- The limit is approached from above. -/
  cost_le_stage {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    (R : Rows X) (hb : b.Sep) {r : ℝ} (hr : 0 ≤ r) :
    b.cost R.env ≤ (b.backed R r).ord - r * R.base

  cost_shift {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {b : Body L X}
    (A : Env X) (hb : b.Sep) (a : Plane) :
    (b.shift a).cost A = b.cost A + A.drift a

  drift (L : PriceModel) {X : Type} [Finite X] [Nonempty X] (R : Rows X) (a : Plane) :
    R.env.drift a = R.drift a

  drift_mix {X : Type} [Finite X] [Nonempty X] (A : Env X) (s t : ℝ) (a p : Plane) :
    A.drift (s • a + t • p) = s * A.drift a + t * A.drift p

  cost_tap_zero (L : PriceModel) {X : Type} [Finite X] [Nonempty X] (A : Env X) :
    (tap L 0 id).cost A = 0

  cost_iso {L : PriceModel} {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {A : Env X} {B : Env Y} {e : X ≃ Y} {b : Body L Y} (he : A.IsIso B e) (hb : b.Sep) :
    (b.comap e).cost A = b.cost B

  cost_prod {L : PriceModel} {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    {b : Body L X} {c : Body L Y} (A : Env X) (B : Env Y) (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).cost (A.prod B) = b.cost A + c.cost B

  cost_pi {L : PriceModel} {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (A : ∀ i, Env (X i)) (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).cost (.pi A)
      = ∑ i, (b i).cost (A i)

  cost_atom (L : PriceModel) (X : Type) [Finite X] [Nonempty X] (I : Sector)
    {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S id).cost (.atom I X) = I.w S * Real.log (Nat.card X)

  /-- Cost of copying, cross entropy form. -/
  cost_taps_le {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] {b : Body L X}
    {A : Env X} {I : Sector} {S : Finset Plane} {f : X → Y} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (c : Y → ℝ)
    (hc : ∀ y : Finset Y, (y : Set Y) ⊆ Set.range f → ∑ z ∈ y, Real.exp (-c z) ≤ 1) :
    (b + taps L T f).cost A ≤ b.cost A +
      (I.w (S ∪ T) - I.w S) * ((∑' x, c (f x)) / Nat.card X)

  /-- Copies that don't increase support in sector directions are free. -/
  cost_taps_eq {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] {b : Body L X}
    {A : Env X} {I : Sector} {S : Finset Plane} {f : X → Y} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (ht : ∀ s ∈ I, ∀ a ∈ T, temp s a ≤ topTemp S s) :
    (b + taps L T f).cost A = b.cost A

  /-- Sufficiently cold taps of the assignment are free, uniformly through
  additions and well-typed substitutions. -/
  free_low {L : PriceModel} {X : Type} [Finite X] {b : Body L X} (hb : b.Sep) (I : Sector) :
    ∃ h : ℝ, ∀ {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y} {f : Y → X},
      A.Typed I f → ∀ c : Body L Y, (c + b.comap f).Sep → ∀ T : Finset Plane,
      (∀ a ∈ T, ∀ s ∈ I, temp s a ≤ h) →
      (c + b.comap f + taps L T f).cost A = (c + b.comap f).cost A

  cost_slide {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {t : ℝ} {b₀ b₁ bm : Body L X}
    (A : Env X) (h : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1)
    (h₀ : b₀.Sep) (h₁ : b₁.Sep) (hm : bm.Sep) :
    bm.cost A ≤ (1-t) * b₀.cost A + t * b₁.cost A

  /-- Ordinary stage convexity. -/
  ord_slide {L : PriceModel} {X : Type} [Finite X] [Nonempty X] {t : ℝ} {b₀ b₁ bm : Body L X}
    (h : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1)
    (h₀ : b₀.Sep) (h₁ : b₁.Sep) (hm : bm.Sep) :
    bm.ord ≤ (1-t) * b₀.ord + t * b₁.ord

  /-- Send a leg from its controlling tap; weighted wire cost. -/
  wire {L : PriceModel} {X Y I : Type} [Finite X] [Fintype I]
    {M : Leg L X} {f : I → X → L.K} (hg : M.Gen f) (v : X → Y)
    (hv : ∀ x x', v x = v x' → ∀ i, f i x = f i x')
    (s : I → ℝ) (hs : ∀ i x, L.av (f i x) ≤ Real.exp (-s i))
    {a p : Plane} (hne : a ≠ p) :
    (tap L a v + M.atSite p).FrameLE (tap L a v)
      (dist a p * Real.log (∑ i, Real.exp (-s i / dist a p)))

  /-- Discounted inclusion of legs. -/
  leg_discount {L : PriceModel} {X : Type} {M N : Leg L X}
    (a : Plane) (u : L.K) (hu : u ≠ 0)
    (h : ∀ f ∈ M.space, u • f ∈ N.space) :
    (M.atSite a).FrameLE (N.atSite a) (-Real.log (L.av u))

  /-- The other direction for wires: extract a diagonal. -/
  ord_diag_le {L : PriceModel} {X I : Type} [Fintype X] [Nonempty X]
    [Fintype I] [Nonempty I] [DecidableEq I]
    (M : Leg L X) (f g : I → X → L.K) (d : I → L.K)
    (hf : ∀ i, f i ∈ M.space)
    (hg : ∀ i x, g i x ∈ L.int)
    (hd : ∀ i, d i ≠ 0)
    (h : ∀ i j, ∑ x, g i x * f j x = if i = j then d i else 0)
    {a p : Plane} (hne : a ≠ p) :
    dist a p * Real.log (∑ i, Real.exp (Real.log (L.av (d i)) / dist a p)) ≤
      (tap L a id + M.atSite p).ord

  /-- Lower bound allowing approximate shear. -/
  cost_ge_ord {L : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    (b : Body L X) (I : Sector) (p : Plane) (ε : ℝ)
    (hzero : b + tap L 0 id ≤ b)
    (hle : b ≤ tap L 0 id + tap L p id)
    (hshear : (b.comap Prod.fst + b.comap (fun x : X × X => x.1 + x.2)).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε) :
    b.ord ≤ b.cost (.atom I X)
      + (dist 0 p - I.w {0, p}) * Real.log (Nat.card X) + ε

  /-- Projection of a power to a subset of assignment words (with backs). -/
  ord_batch_le {L : PriceModel} {X : Type} [Finite X] [Nonempty X] (b : Body L X)
    (R : Rows X) (r : ℝ) {n : ℕ} {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    ((b.backed R r).batch s).ord ≤ n * (b.backed R r).ord

  /-- Empirical concentration: some power projection retains all but ε
  per copy, while nonnegative assignment payoffs on every retained word
  total at most n · (1+ε) · mean. -/
  concentration {L : PriceModel} {X : Type} [Fintype X] [Nonempty X]
    {b : Body L X} (R : Rows X) (hb : b.Sep) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∃ (n : ℕ) (s : Finset (Fin n → X)),
      0 < n ∧ s.Nonempty ∧
      n * ((b.backed R r).ord - ε) ≤ ((b.backed R r).batch s).ord ∧
      ∀ w ∈ s, ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
        ∑ i, f (w i) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X)

variable [Costs]
variable {L : PriceModel} {X Y : Type} {b c : Body L X}

theorem Body.frameLE_of_le (h : b ≤ c) : b.FrameLE c 0 := by
  intro Y _ _ f s hs
  rw [add_zero]
  exact Costs.ord_mono (hs.add_right _) (add_le_add le_rfl (comap_mono h f))

theorem Body.FrameLE.shift {d : ℝ} (h : b.FrameLE c d) (a : Plane) :
    (b.shift a).FrameLE (c.shift a) d := by
  intro Y _ _ f s hs
  have k := h f _ (hs.shift (-a))
  rw [← Costs.ord_shift (_ + b.comap f) a, ← Costs.ord_shift (_ + c.comap f) a] at k
  simpa using k

variable [Finite X] [Nonempty X]

omit [Costs] in
theorem Body.FrameLE.stage {d : ℝ} (h : b.FrameLE c d) (R : Rows X) (r : ℝ) :
    (b.backed R r).ord ≤ (c.backed R r).ord + d := by
  simpa only [comap_id, backed, add_comm (view L _)] using
    h id _ (sep_view (R.backs_separates r))

theorem Body.FrameLE.cost {d : ℝ} (h : b.FrameLE c d) (A : Env X)
    (hb : b.Sep) (hc : c.Sep) : b.cost A ≤ c.cost A + d := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  refine le_of_tendsto_of_tendsto' (Costs.tendsto_cost R hb)
    ((Costs.tendsto_cost R hc).add_const d) ?_
  intro r
  rw [sub_add_eq_add_sub]
  exact sub_le_sub_right (h.stage R r) _

theorem Costs.cost_mono (A : Env X) (hb : b.Sep) (hc : c.Sep) (h : b ≤ c) :
    b.cost A ≤ c.cost A := by
  simpa using (frameLE_of_le h).cost A hb hc

theorem Costs.drift_tap (L : PriceModel) (A : Env X) (a : Plane) :
    (tap L a id).cost A = A.drift a := by
  simpa [cost_tap_zero] using cost_shift A (sep_tap (L := L) 0) a

end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Hold
attribute [-instance] _root_.OAI.NumberTheory.Beal.Cone.Leg.instAdd _root_.OAI.NumberTheory.Beal.Cone.Leg.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Leg.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Leg.instZero
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.comap_add _root_.OAI.NumberTheory.Beal.Cone.Leg.comap_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.nonneg _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.space_add _root_.OAI.NumberTheory.Beal.Cone.Leg.space_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y Z : Type} {b c d : Body L X}

/-- `b` holds `c`, i.e., absorbs a copy. -/
@[expose] def Holds (b c : Body L X) : Prop := b+c ≤ b

theorem Holds.eq (h : Holds b c) : b+c = b := le_antisymm h (b.le_add c)

theorem Holds.mono (h : Holds b c) (hd : d ≤ c) : Holds b d :=
  (add_le_add le_rfl hd).trans h

theorem Holds.add (h : Holds b c) (k : Holds b d) : Holds b (c+d) := by
  rw [Holds,← add_assoc,h.eq]; exact k

theorem Holds.left (h : Holds b c) (d : Body L X) : Holds (d+b) c := by
  rw [Holds,add_assoc,h.eq]

theorem Holds.right (h : Holds b c) (d : Body L X) : Holds (b+d) c := by
  rw [add_comm]; exact h.left _

theorem Holds.comap (h : Holds b c) (f : Y → X) : Holds (b.comap f) (c.comap f) := by
  rw [Holds,← comap_add,h.eq]

theorem Holds.shift (h : Holds b c) (p : Plane) : Holds (b.shift p) (c.shift p) := by
  rw [Holds,← add_shift,h.eq]

theorem Holds.in_sum {I : Type*} {s : Finset I} {v : I → Body L X}
    {i : I} (h : Holds (v i) c) (hi : i ∈ s) :
    Holds (∑ i ∈ s, v i) c := by
  rw [← Finset.add_sum_erase _ _ hi]; exact h.right _

variable [Finite X] {p : Plane} {S : Finset Plane} {f : X → Y}

theorem holds_view {V : View Plane X} : Holds (view L V) (view L V) :=
  (view_add_self ..).le

theorem holds_tap : Holds (tap L p f) (tap L p f) := holds_view

theorem holds_taps : Holds (taps L S f) (taps L S f) := holds_view

theorem Holds.sep (h : Holds b c) (hc : c.Sep) : b.Sep := by
  rw [← h.eq]; exact hc.add_left _

theorem Holds.at_mem (h : Holds b (taps L S f)) (hp : p ∈ S) :
    Holds b (tap L p f) := h.mono (tap_le_taps _ _ hp)

theorem Holds.union {T : Finset Plane} (h : Holds b (taps L S f)) (k : Holds b (taps L T f)) :
    Holds b (taps L (S ∪ T) f) := by
  rw [taps_union]; exact h.add k

/-- On-site interchange under side information. -/
theorem Holds.swap {g g' : X → Z} (h : Holds b (taps L S f))
    (he : ∀ x y, f x = f y → (g x = g y ↔ g' x = g' y)) :
    b + taps L S g = b + taps L S g' := by
  rw [← h.eq, add_assoc, add_assoc]
  simp only [taps, ← view_sup]
  apply congrArg (fun V => b + view L V)
  ext p x y
  simp only [View.rel_sup, View.rel_copies, ← imp_and]
  exact imp_congr_right fun _ => and_congr_right (he x y)

theorem Holds.swap_tap {g g' : X → Z} (h : Holds b (tap L p f))
    (he : ∀ x y, f x = f y → (g x = g y ↔ g' x = g' y)) :
    b + tap L p g = b + tap L p g' := by
  rw [← taps_singleton] at h
  simpa using h.swap he

theorem taps_congr {g : X → Z} (he : ∀ x y, f x = f y ↔ g x = g y) :
    taps L S f = taps L S g :=
  le_antisymm (taps_mono _ Finset.Subset.rfl (fun x y => (he x y).mpr))
    (taps_mono _ Finset.Subset.rfl (fun x y => (he x y).mp))

theorem taps_split {I : Type} [Fintype I] {Z : I → Type} (g : ∀ i, X → Z i)
    (h : ∀ x y, f x = f y ↔ ∀ i, g i x = g i y) :
    taps L S f = ∑ i, taps L S (g i) := by
  simp only [taps, ← view_join]
  apply congrArg
  ext p x y
  simp only [View.rel_copies,h,View.rel_join]
  exact forall_comm

theorem taps_insert (p : Plane) (S : Finset Plane) (f : X → Y) :
    taps L (insert p S) f = tap L p f + taps L S f := by
  rw [← Finset.singleton_union,taps_union,taps_singleton]

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Batch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K X I : Type}

theorem Body.gen_sum {L : PriceModel} [Fintype I] {b : I → Body L X} {t : I → Fam L.K X}
    (h : ∀ i, (b i).Gen (t i)) : (∑ i, b i).Gen (Fam.tpi t) := by
  induction he : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl hempty =>
      rw [Fintype.sum_empty]
      let e : Unit ≃ (Fam.tpi t).idx :=
        ⟨fun _ i => isEmptyElim i, fun _ => (), fun _ => rfl,
          fun _ => funext fun i => isEmptyElim i⟩
      apply zero_gen.reindex e
      · exact fun _ _ _ => ⟨fun _ i => isEmptyElim i, fun _ => trivial⟩
      · exact fun _ _ => (Fintype.prod_empty ..).symm
    | inr hn =>
      let i := Classical.choice hn
      have h' := ih _ (he ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
        (I := {j // j ≠ i}) (b := fun j => b j) (t := fun j => t j) (fun j => h j) rfl
      rw [Fintype.sum_eq_add_sum_subtype_ne b i]
      let t' := (t i).tmul (Fam.tpi (fun j : {j // j ≠ i} => t j))
      have hs : (Fam.tpi t).Sim L.int t' ∧ t'.Sim L.int (Fam.tpi t) := by
        refine Fam.sim_equiv (Equiv.piSplitAt i _) ?_ ?_
        · intro a p q
          refine ⟨fun h => ⟨h i, fun j => h j⟩, fun h j => ?_⟩
          by_cases e : j = i
          · subst j; exact h.1
          exact h.2 ⟨j,e⟩
        · exact fun x p => Fintype.prod_eq_mul_prod_subtype_ne _ i
      exact ((h i).add h').change hs.2 hs.1

namespace Fam
variable [CommSemiring K] [Finite X] {V : View Plane X}

theorem total_view_tmul_encode (t : Fam K X) (h : V.Separates) (x : X) (j : t.idx) :
    ((view K V).tmul t).total (V.encode x, j) = t.coeff x j := by
  let := Fintype.ofFinite X
  simp [total_apply, view, tmul, basis, h.injective.eq_iff]

end Fam
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Joint_Coupling
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coupling motions

An abstract bootstrapping lemma used to prove simultaneous convexity of price.
For a family of cost landscapes (functions of the placements of the moving legs),
we postulate the *splitting property* (`Splits`). In one leg, with endpoints
`a` and `b`, we can pass to a new landscape `g`; it is bounded above in two ways:
by the old landscape, and by “pulling” the leg to an endpoint and paying a
fraction of a shift `c` (if endpoint `b`) or `-c` (if endpoint `a`). Either
endpoint alone suffices; the shift can be prescribed, the endpoint need not be.
Importantly, `g` is as favorable as the old landscape (up to arbitrarily small
loss) at a prescribed target point.

Coupling follows the paper at `r:jointplacement` in its general-`t` form (not only
midpoints); cf. also the two-leg proof in `Crossing`. Balance the two branches
at the target to get separate convexity. To add a moving leg to the induction,
first combine separately to get a four-corner bound. Iterate: splitting (at the
same target) halves each off-diagonal coefficient of any such universal bound,
redistributing to the diagonal. Thus the bound with synchronized endpoints follows.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open Function Filter Topology
open scoped Classical

variable {S M : Type} {d : S → S → ℝ} {a b x : S} {t : ℝ}

section

/-- Between-ness at fraction `t`. -/
def Between (d : S → S → ℝ) (a b x : S) (t : ℝ) :=
  d a x = t * d a b ∧ d x b = (1 - t) * d a b

/-- Upper bounds on the branch pulling leg `i` to `b` with shift `c`. -/
def Pull (d : S → S → ℝ) (i : M) (a b : S) (c : ℝ) (f g : (M → S) → ℝ) :=
  ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 → Between d a b (z i) t →
    g z ≤ f z ∧ g z ≤ f (update z i b) + (1 - t) * c

/-- Can split any leg, prescribing the shift and (up to ε) preserving the
price at the target placement. -/
def Splits (d : S → S → ℝ) (F : ((M → S) → ℝ) → Prop) :=
  ∀ ⦃f⦄, F f → ∀ (i : M) (a b : S) (z : M → S) (c : ℝ) ⦃ε : ℝ⦄, 0 < ε →
    ∃ g, F g ∧ f z ≤ g z + ε ∧ (Pull d i a b c f g ∨ Pull d i b a (-c) f g)

end

lemma Between.swap (dsymm : ∀ x y, d x y = d y x) (h : Between d a b x t) :
    Between d b a x (1 - t) := by
  rw [Between, dsymm b x, dsymm x a, dsymm b a, sub_sub_cancel]
  exact ⟨h.2, h.1⟩

variable {F : ((M → S) → ℝ) → Prop} {f g : (M → S) → ℝ} {i : M} {z : M → S}
variable (splitter : Splits d F) (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)

include splitter dsymm in
lemma single (hf : F f) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : Between d a b (z i) t) :
    f z ≤ (1 - t) * f (update z i a) + t * f (update z i b) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, _, h, hp|hp⟩ :=
    splitter hf i a b z (f (update z i a) - f (update z i b)) hε
  · linarith only [h, (hp z t ht hz).2]
  · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    linarith only [h, (hp z _ ht' (hz.swap dsymm)).2]

include dself in
lemma Pull.start {c : ℝ} (h : Pull d i a b c f g) (hz : z i = a) :
    g z ≤ f z ∧ g z ≤ f (update z i b) + c := by
  simpa only [sub_zero, one_mul] using
    h z 0 (Set.left_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])

include dself in
lemma Pull.stop {c : ℝ} (h : Pull d i a b c f g) (hz : z i = b) :
    g z ≤ f z :=
  (h z 1 (Set.right_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])).1

include splitter dself in
lemma couple (hf : F f) (i : M) (p q z : M → S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, F g ∧ f z ≤ g z + ε ∧
      g p ≤ f p ∧ g q ≤ f q ∧
      g (update q i (p i)) + g (update p i (q i)) ≤
        (f p + f q + f (update q i (p i)) + f (update p i (q i))) / 2 := by
  have e₁ := update_self i (p i) q
  have e₂ := update_self i (q i) p
  obtain ⟨g,hg,h,hp|hp⟩ := splitter hf i (p i) (q i) z
    ((f p - f (update p i (q i)) + f (update q i (p i)) - f q) / 2) hε
  · refine ⟨_, hg, h, (hp.start dself rfl).1, hp.stop dself rfl, ?_⟩
    have h₁ := (hp.start dself e₁).2
    rw [update_idem, update_eq_self] at h₁
    linarith only [h₁, hp.stop dself e₂]
  · refine ⟨_, hg, h, hp.stop dself rfl, (hp.start dself rfl).1, ?_⟩
    have h₂ := (hp.start dself e₂).2
    rw [update_idem, update_eq_self] at h₂
    linarith only [h₂, hp.stop dself e₁]

include splitter dself dsymm

/-- Joint convexity along simultaneous motion of any finite set of legs. -/
theorem Splits.joint (s : Finset M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {p q z : M → S}
    (hz : ∀ i, Between d (p i) (q i) (z i) t)
    (hstatic : ∀ i ∉ s, p i = z i ∧ q i = z i)
    (hf : F f) :
    f z ≤ (1 - t) * f p + t * f q := by
  induction s using Finset.induction_on generalizing p q z f with
  | empty =>
    have hp : p = z := funext fun i => (hstatic i (by simp)).1
    have hq : q = z := funext fun i => (hstatic i (by simp)).2
    rw [hp, hq]
    exact le_of_eq (by ring)
  | @insert i s _ ih =>
    let u := fun n : ℕ => (1 - t) * t * (1 / 2 : ℝ) ^ n
    let avg := fun (r : ℝ) (f : (M → S) → ℝ) =>
      (1 - t - r) * f p + (t - r) * f q + r * (f (update q i (p i)) + f (update p i (q i)))
    suffices h : ∀ n, f z ≤ avg (u n) f by
      have hu : Tendsto u atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).const_mul ((1 - t) * t)
      have hc : Continuous (fun r => avg r f) := by unfold avg; fun_prop
      simpa [avg] using ge_of_tendsto (hc.continuousAt.tendsto.comp hu) (Eventually.of_forall h)
    have ht' := sub_nonneg.mpr ht.2
    intro n
    induction n generalizing f with
    | zero =>
      have rest (a : S) :
          f (update z i a) ≤ (1 - t) * f (update p i a) + t * f (update q i a) := by
        refine ih ?_ ?_ hf
        · intro j
          by_cases h : j = i
          · simp [Between, h, dself]
          · simpa only [update_of_ne h] using hz j
        · intro j hj
          by_cases h : j = i
          · simp [h]
          · simpa only [update_of_ne h] using hstatic j (by simp [h, hj])
      have rp := rest (p i)
      have rq := rest (q i)
      rw [update_eq_self] at rp rq
      unfold avg u
      linarith only [single splitter dsymm hf ht (hz i),
        mul_le_mul_of_nonneg_left rp ht', mul_le_mul_of_nonneg_left rq ht.1]
    | succ n hn =>
      have h0 : 0 ≤ u n := mul_nonneg (mul_nonneg ht' ht.1) (by positivity)
      have hu : u n ≤ (1 - t) * t := mul_le_of_le_one_right (mul_nonneg ht' ht.1)
        (pow_le_one₀ (by norm_num) (by norm_num))
      have hl : 0 ≤ 1 - t - u n :=
        sub_nonneg.mpr (hu.trans (mul_le_of_le_one_right ht' ht.2))
      have hr : 0 ≤ t - u n := by linarith only [hu, sq_nonneg t]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨g, hg, h, hp, hq, hc⟩ := couple splitter dself hf i p q z hε
      rw [show u (n+1) = u n * (1 / 2) by simp only [u, pow_succ, mul_assoc]]
      have hi := hn hg
      unfold avg at hi ⊢
      linarith only [h, hi, mul_le_mul_of_nonneg_left hp hl, mul_le_mul_of_nonneg_left hq hr,
        mul_le_mul_of_nonneg_left hc h0]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Joint_Exterior
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exterior apparatus

Matrices of creation and contraction, with their signed commutation
identity. We also choose an exterior degree by optimizing log dimension
minus a linear functional.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

section Signs
variable (K : Type*) [CommRing K] {Q : ℕ}

/-- Sign for inserting or removing an index in the ordered exterior monomial. -/
def sign (i : Fin Q) (S : Finset (Fin Q)) : K :=
  (-1) ^ (S.filter (· < i)).card

@[simp] theorem sign_sq (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i S * sign K i S = 1 := by
  simp [sign, ← mul_pow]

@[simp] theorem sign_erase_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (S.erase i) = sign K i S := by
  simp [sign, Finset.filter_erase]

@[simp] theorem sign_insert_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (insert i S) = sign K i S := by
  simp [sign, Finset.filter_insert]

theorem sign_insert (i j : Fin Q) (S : Finset (Fin Q)) (hi : i ∉ S) :
    sign K j (insert i S) = if i < j then -sign K j S else sign K j S := by
  by_cases h : i < j <;> simp [sign, Finset.filter_insert, h, hi, pow_succ]

/-- The two orders of creation at one index and contraction at another
give opposite coefficients, including in characteristic two. -/
theorem sign_cancel {i j : Fin Q} {S : Finset (Fin Q)} (hij : i ≠ j)
    (hi : i ∉ S) (hj : j ∈ S) :
    sign K i S * sign K j (insert i S) + sign K j S * sign K i (S.erase j) = 0 := by
  have he := sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at he
  rw [sign_insert K i j S hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ite_true, if_true, ite_false, if_false] at he ⊢
    rw [he]
    ring
  · simp only [h, not_lt_of_gt h, ite_true, if_true, ite_false, if_false] at he ⊢
    rw [he]
    ring
end Signs

open scoped BigOperators

/-- Ordered exterior basis of degree `b` on `Q` generators. -/
abbrev Level (Q b : ℕ) := {S : Finset (Fin Q) // S.card = b}

theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  simp [Level, Fintype.card_finset_len]

variable (K : Type*) [CommRing K] {Q b : ℕ}

/-- Matrix of left exterior multiplication by the `i`th coordinate vector. -/
def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K :=
  fun U S => if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0

/-- Matrix of contraction with the `j`th dual coordinate vector. -/
def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K :=
  fun R S => if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0

theorem contract_create_entry (i j : Fin Q) (R S : Level Q b) :
    (contract (b := b) K j * create (b := b) K i) R S =
      if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
        sign K i S.val * sign K j (insert i S.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S.val
  · simp [create, hi]
  let U : Level Q (b + 1) := ⟨insert i S.val, by simp [hi, S.property]⟩
  rw [Finset.sum_eq_single U]
  · dsimp [U, create, contract]
    split_ifs <;> simp_all [mul_comm]
  · intro V _ hV
    have hne : V.val ≠ insert i S.val := fun h => hV (Subtype.ext h)
    simp [create, hne]
  · simp

theorem create_contract_entry (i j : Fin Q) (R S : Level Q (b + 1)) :
    (create (b := b) K i * contract (b := b) K j) R S =
      if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
        sign K j S.val * sign K i (S.val.erase j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ S.val
  · let U : Level Q b := ⟨S.val.erase j, by rw [Finset.card_erase_of_mem hj, S.property]; rfl⟩
    rw [Finset.sum_eq_single U]
    · dsimp [U, create, contract]
      split_ifs <;> simp_all [mul_comm]
    · intro V _ hV
      have hne : V.val ≠ S.val.erase j := fun h => hV (Subtype.ext h)
      simp [contract, hne]
    · simp
  · simp [contract, hj]

/-- The creation/contraction anticommutator on degree `b + 1`. Its two
summands factor through degrees `b + 2` and `b` respectively. -/
theorem anticommutator (i j : Fin Q) :
    contract K j * create K i + create K i * contract K j =
      (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  rw [Matrix.add_apply, contract_create_entry, create_contract_entry]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S.val
    · simp [hi, Finset.insert_erase hi, Matrix.one_apply,
        Subtype.ext_iff]
    · simp [hi, Finset.erase_insert hi, Matrix.one_apply,
        Subtype.ext_iff]
  · have hji := Ne.symm hij
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    all_goals simp [hij, hji, hi, hj, Finset.erase_insert_of_ne hij]
    by_cases he : R.val = insert i (S.val.erase j)
    · simpa [he] using sign_cancel K hij hi hj
    · simp [he]


lemma nonempty_Level (h : b ≤ Q) : Nonempty (Level Q b) :=
  Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos h)

open Real in
/-- Choose exterior degree `b + 1` so the two adjacent log dimensions have the
given supporting slope. This is the exact one-sided form of the asymptotic
`r:exteriorlevel` (both upper bounds needed, neither lower bound needed).
Compare `relocation_level_bounds` in
`OAI/LinearAlgebra/SpectralBooks/Levels.lean`, also with exact upper bounds;
since here we only need these one-sided bounds with an interior shift, we
give a shorter proof via finite maximization rather than explicit floors. -/
lemma exists_level (Q : ℕ) (hq : 0 < Q) {d c : ℝ}
    (h : |c| < d * log Q) :
    ∃ b, b + 2 ≤ Q ∧
      d * (log (Nat.card (Level Q (b + 2))) - log (Nat.card (Level Q (b + 1)))) ≤ c ∧
      d * (log (Nat.card (Level Q b)) - log (Nat.card (Level Q (b + 1)))) ≤ -c := by
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image (Finset.range (Q + 1))
    (fun k => d * log (Q.choose k) - c * k) (by simp)
  rw [Finset.mem_range] at hk
  have h₁ : k ≠ 0 := by
    rintro rfl
    have := hm 1 (by simp [hq])
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      mul_one, log_one, mul_zero, sub_zero] at this
    exact ((abs_lt.mp h).2).not_ge (sub_nonpos.mp this)
  have h₂ : k ≠ Q := by
    intro hkQ
    subst k
    have := hm (Q - 1) (by rw [Finset.mem_range]; omega)
    rw [Nat.choose_symm (by omega : 1 ≤ Q), Nat.choose_one_right, Nat.choose_self,
      Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, log_one] at this
    linarith only [this, (abs_lt.mp h).1]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁
  have u := hm (b+2) (by rw [Finset.mem_range]; omega)
  have l := hm b (by rw [Finset.mem_range]; omega)
  push_cast at u l
  refine ⟨b, by omega, ?_, ?_⟩
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [u]
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [l]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Joint_Cut
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two-crossing decomposition, with bounds on both slopes

The tensor identity in the paper at `r:jointplacement`, packaged in the form needed
for both separate convexity and coupling. The two terms of the decomposition
have a cut bound (`HasCut`), one with slope `c`, the other (flipped) with slope
`-c`. See also `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing` for similar
arguments with charged cuts.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open OAI.NumberTheory.Transcendence.Tensor Real

variable {A Y R K : Type} [Field K] [Fintype A]

section

/-- Relative to input tensor `T`, the output `U` has the following diagram.
Its legs `i` and `s` attach to one vertex, and leg `t` to another. Also at
this second vertex: the `j` leg of tensor `T`. The wire connecting the two
vertices has alphabet `B`; the vertices apply integral maps.

Additionally we have the size bound `d * log (#B / #R) ≤ c` (the shift). -/
def HasCut (v : AbsoluteValue K ℝ) (T : A × Y → K)
    (U : (A × Y) × (R × R) → K) (d c : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (f g : A → R → B → K),
    (∀ i s k, v (f i s k) ≤ 1) ∧ (∀ j t k, v (g j t k) ≤ 1) ∧
    d * (log (Nat.card B) - log (Nat.card R)) ≤ c ∧
    ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)

/-- Swap the legs of the additional wire. -/
def flipWire {X : Type} (U : X × (R × R) → K) : X × (R × R) → K :=
  fun z => U (z.1,z.2.swap)

end

variable (v : AbsoluteValue K ℝ)

lemma v_create {Q b : ℕ} (i : Fin Q) (u : Level Q (b+1)) (s : Level Q b) :
    v (create K i u s) ≤ 1 := by
  unfold create
  split <;> simp [sign]

lemma v_contract {Q b : ℕ} (j : Fin Q) (u : Level Q b) (s : Level Q (b+1)) :
    v (contract K j u s) ≤ 1 := by
  unfold contract
  split <;> simp [sign]

/-- The two terms sum to `T` times an extra wire. Each term has
an integral cut diagram; in one, the two legs of the extra wire are
swapped. -/
theorem cut [Nonempty A] (T : A × Y → K) {d c : ℝ}
    (h : |c| < d * log (Nat.card A)) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
      (U V : (A × Y) × (R × R) → K),
      U + flipWire V = tmul T (wire R K) ∧
      HasCut v T U d c ∧ HasCut v T V d (-c) := by
  classical
  rw [Nat.card_eq_fintype_card] at h
  let Q := Fintype.card A
  let e := Fintype.equivFin A
  obtain ⟨b, hb, h₁, h₂⟩ := exists_level Q Fintype.card_pos h
  let R := Level Q (b+1)
  let U : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (contract (b:=b+1) K (e j) * create (b:=b+1) K (e i)) t s
  let V : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (create (b:=b) K (e i) * contract (b:=b) K (e j)) s t
  refine ⟨R, inferInstance, nonempty_Level (by omega), U, V, ?_, ?_, ?_⟩
  · funext ⟨⟨i,y⟩,s,t⟩
    dsimp [flipWire, U, V]
    simp only [← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_eq_single i]
    · rw [← Matrix.add_apply, anticommutator]
      simp [Matrix.one_apply, wire, eq_comm]
    · intro j _ hj
      rw [← Matrix.add_apply, anticommutator]
      simp [Ne.symm hj]
    · simp
  · refine ⟨Level Q (b+2), inferInstance, nonempty_Level hb,
      (fun i s k => create K (e i) k s), (fun j t k => contract K (e j) t k),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₁, ?_⟩
    intro i y s t
    refine Finset.sum_congr rfl fun j _ => congrArg (T (j,y) * ·) ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · exact ⟨Level Q b, inferInstance, nonempty_Level (by omega),
      (fun i s k => create K (e i) s k), (fun j t k => contract K (e j) k t),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₂, fun _ _ _ _ => rfl⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Basic
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary price operations

Basic reasoning with prices that does not need the direct sum law.
In particular, variable reindexing and n-ary tensor products.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}

namespace FlexPrice

variable (P : FlexPrice S v)

section

variable [Finite X] [Finite Y]

@[simp]
lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl

@[simp]
lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real]

lemma val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl

lemma val_le_real (L : Layout S X) (T) : P.val L T ≤ ↑(P.real L T) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  rw [P.val_eq_real L h]

lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro ⟨x,y⟩
    by_cases hxy : x = f y <;> simp [hxy, hi]
  · intro y
    simp [h]

lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X}
    (hf : M.Local L f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf (M.pure_const 1) (by simp) (by simpa)

lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf fun _ => rfl

lemma val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he h)
    (P.val_le_of_pull he.symm fun y => by rw [h, e.apply_symm_apply])

lemma val_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  P.val_equiv e (L.local_comap e) (fun _ => rfl)

lemma real_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by rw [real, val_comap]; rfl

end

lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T :=
  P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro; split <;> simp) (by simp [h])

lemma val_contract_le [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp

/-- A general contraction principle. Pull back along a local map `f`,
multiply pointwise by an integral pure tensor `g`, sum out `Z`. -/
lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hg hi fun _ => rfl)

section
variable [Finite X]

lemma val_one (L : Layout S X) [Nonempty X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl

lemma val_const (L : Layout S X) (c : K) [Nonempty X] :
    P.val L (fun _ => c) = logBot (v c) := by
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero]

lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ P.val L T := by
  have : Nonempty X := ⟨x⟩
  rw [← P.val_const L]
  exact P.val_pull_le T (L.local_const L x)

/-- Equality in the entry bound for simple tensors, at any maximizing entry. -/
lemma val_pure {L : Layout S X} {T : X → K} (hT : L.Pure T)
    (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val L T = logBot (v (T x)) := by
  refine le_antisymm ?_ (P.entry_le_val ..)
  have : Nonempty X := ⟨x⟩
  by_cases hz : T x = 0
  · have he : T = 0 := funext fun y =>
      v.eq_zero.mp (le_antisymm (by simpa [hz] using hx y) (v.nonneg _))
    exact (P.val_eq_bot.mpr he).le.trans bot_le
  rw [← P.val_const L]
  refine P.val_le_of_pull_mul L.local_id ((L.pure_const (T x)⁻¹).mul hT) ?_ ?_
  · intro y
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_iff₀ (v.pos hz)).mpr (by simpa using hx y)
  · intro y
    exact (mul_inv_cancel_left₀ hz _).symm

lemma val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  refine (P.val_pure (Layout.pure_eq L.local_id (L.local_const L x)) x ?_).trans ?_
  · intro y; by_cases h : y = x <;> simp [h]
  · simp [logBot]

/-- Price at total collapse. -/
lemma val_atom (a : S) (T : X → K) (x : X)
    (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val (Layout.atom a X) T = logBot (v (T x)) :=
  P.val_pure (Layout.at_atom a T).pure x hx

end


lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, val_tpi]

end FlexPrice

lemma tmul_ne_zero {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩

lemma tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → K}
    (h : ∀ i, T i ≠ 0) : tpi T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.mp (h i)
  exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)⟩

lemma tpow_ne_zero {T : X → K} (hT : T ≠ 0) (n : ℕ) : tpow T n ≠ 0 :=
  tpi_ne_zero (fun _ => hT)

namespace FlexPrice

variable (P : FlexPrice S v)

lemma real_tmul [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T + P.real M U := by
  have h := P.val_tmul L M T U
  rwa [P.val_eq_real _ (tmul_ne_zero hT hU), P.val_eq_real _ hT, P.val_eq_real _ hU,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h

lemma real_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    P.real (Layout.pi L) (tpi T) = ∑ i, P.real (L i) (T i) := by
  apply WithBot.coe_eq_coe.mp
  rw [← P.val_eq_real _ (tpi_ne_zero hT), P.val_tpi, WithBot.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => P.val_eq_real _ (hT i))

end FlexPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Soft
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soft maximum API

Elementary arithmetic and finite-sum rules, for use with tensor prices.
`soft w c` is the log-sum-exp at width `w`, on the extended half-line
`WithBot ℝ`. For strictly positive width, the transform
`expBot (scaleBot w⁻¹ x)` takes soft maximum to plain sum
(`expBot_soft`).

We use natural logarithms. At width zero the soft maximum agrees with
the ordinary maximum. Most bounds include this endpoint. The width should be nonnegative; some identities are
stated generally where they do hold without this assumption.

Highlights:
* `soft_const`, `soft_le_add_log_card`, `le_soft`: basic bounds.
* `soft_fiberwise`: associativity.
* `sum_soft`, `nsmul_soft`: sums/cartesian products, like
  `Fintype.prod_sum` for ordinary products and sums.
* `continuous_soft`: continuity in the entries at fixed width.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Function

/-! ## Exponential -/

@[simp] lemma expBot_bot : expBot ⊥ = 0 := rfl

@[simp] lemma expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl

@[simp] lemma expBot_zero : expBot 0 = 1 := Real.exp_zero

lemma expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, Real.exp_add]

lemma expBot_strictMono : StrictMono expBot := by
  intro x y
  induction x <;> induction y <;> simp [Real.exp_pos]

lemma expBot_injective : Injective expBot := expBot_strictMono.injective

variable {x y : WithBot ℝ}

@[simp] lemma expBot_le_expBot : expBot x ≤ expBot y ↔ x ≤ y := expBot_strictMono.le_iff_le

@[simp] lemma expBot_lt_expBot : expBot x < expBot y ↔ x < y := expBot_strictMono.lt_iff_lt

@[simp] lemma expBot_eq_expBot : expBot x = expBot y ↔ x = y := expBot_injective.eq_iff

@[simp] lemma expBot_nonneg (x) : 0 ≤ expBot x := expBot_le_expBot.mpr (show ⊥ ≤ x from bot_le)

@[simp] lemma expBot_pos : 0 < expBot x ↔ x ≠ ⊥ := by
  rw [← expBot_bot, expBot_lt_expBot, bot_lt_iff_ne_bot]

@[simp] lemma expBot_eq_zero : expBot x = 0 ↔ x = ⊥ := by rw [← expBot_bot, expBot_eq_expBot]

/-! ## Logarithm -/

variable {a b : ℝ}

@[simp] lemma logBot_zero : logBot 0 = ⊥ := by simp [logBot]

lemma logBot_of_ne_zero (ha : a ≠ 0) : logBot a = Real.log a := ite_eq_right ha

@[simp] lemma logBot_eq_bot : logBot a = ⊥ ↔ a = 0 := by simp [logBot]

@[simp] lemma logBot_one : logBot 1 = 0 := by simp [logBot]

@[simp] lemma logBot_exp (a : ℝ) : logBot (Real.exp a) = a := by simp [logBot]

@[simp] lemma logBot_expBot (x) : logBot (expBot x) = x := by induction x <;> simp

lemma expBot_logBot (ha : 0 ≤ a) : expBot (logBot a) = a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [logBot_of_ne_zero h.ne', expBot_coe, Real.exp_log h]

/-! ## Scaling -/

@[simp] lemma scaleBot_bot (a) : scaleBot a ⊥ = ⊥ := rfl

/-- Not simp, to avoid introducing multiplication on `WithBot ℝ` via `WithBot.coe_mul`. -/
lemma scaleBot_coe (a b : ℝ) : scaleBot a b = ↑(a * b) := rfl

attribute [local simp] scaleBot_coe

@[simp] lemma scaleBot_eq_bot : scaleBot a x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [-WithBot.coe_mul]

@[simp] lemma scaleBot_one (x) : scaleBot 1 x = x := by induction x <;> simp

@[simp] lemma scaleBot_zero (a) : scaleBot a 0 = 0 := by simpa using scaleBot_coe a 0

lemma scaleBot_add (a x y) : scaleBot a (x + y) = scaleBot a x + scaleBot a y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, -WithBot.coe_mul, mul_add]

lemma scaleBot_scaleBot (a b x) : scaleBot a (scaleBot b x) = scaleBot (a * b) x := by
  induction x <;> simp [-WithBot.coe_mul, mul_assoc]

lemma scaleBot_injective (ha : a ≠ 0) : Injective (scaleBot a) :=
  WithBot.map_injective (mul_right_injective₀ ha)

lemma scaleBot_mono (ha : 0 ≤ a) : Monotone (scaleBot a) := by
  intro x y
  induction x <;> induction y <;> simp [-WithBot.coe_mul]
  exact fun h => mul_le_mul_of_nonneg_left h ha

lemma scaleBot_strictMono (ha : 0 < a) : StrictMono (scaleBot a) :=
  (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')

lemma scaleBot_le_scaleBot (ha : 0 < a) : scaleBot a x ≤ scaleBot a y ↔ x ≤ y :=
  (scaleBot_strictMono ha).le_iff_le

/-! ## Basic soft maximum identities -/

variable {I J : Type*} [Fintype I] [Fintype J] {w : ℝ}

lemma soft_zero (c : I → WithBot ℝ) : soft 0 c = Finset.univ.sup c := ite_eq_left rfl

/-- Exponential transform of a soft maximum at nonzero width. -/
lemma expBot_soft (hw : w ≠ 0) (c : I → WithBot ℝ) :
    expBot (scaleBot w⁻¹ (soft w c)) = ∑ i, expBot (scaleBot w⁻¹ (c i)) := by
  rw [soft, ite_eq_right hw, scaleBot_scaleBot, inv_mul_cancel₀ hw, scaleBot_one, expBot_logBot]
  exact Finset.sum_nonneg (fun _ _ => expBot_nonneg _)

@[simp] lemma soft_eq_bot {c : I → WithBot ℝ} : soft w c = ⊥ ↔ ∀ i, c i = ⊥ := by
  by_cases h : w = 0
  · simp [h, soft_zero, Finset.sup_eq_bot_iff]
  rw [soft, ite_eq_right h, scaleBot_eq_bot, logBot_eq_bot,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => expBot_nonneg _)]
  simp

@[simp] lemma soft_bot (w : ℝ) : soft w (fun _ : I => ⊥) = ⊥ := by simp

@[simp] lemma soft_empty [IsEmpty I] (w : ℝ) (c : I → WithBot ℝ) : soft w c = ⊥ := by simp

/-- Cost of soft maximum on identical entries. -/
lemma soft_const [Nonempty I] (w : ℝ) (x : WithBot ℝ) :
    soft w (fun _ : I => x) = x + ↑(w * Real.log (Fintype.card I)) := by
  by_cases h : w = 0
  · rw [h, soft_zero, Finset.sup_const Finset.univ_nonempty, zero_mul, WithBot.coe_zero, add_zero]
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, Finset.sum_const, Finset.card_univ, scaleBot_add, expBot_add,
      scaleBot_coe, inv_mul_cancel_left₀ h, expBot_coe, Real.exp_log (by positivity),
      nsmul_eq_mul, mul_comm]

lemma soft_mono (hw : 0 ≤ w) {c d : I → WithBot ℝ} (h : ∀ i, c i ≤ d i) :
    soft w c ≤ soft w d := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero, soft_zero]
    exact Finset.sup_mono_fun (fun i _ => h i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
      expBot_soft hp.ne']
  exact Finset.sum_le_sum (fun i _ =>
    expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw) (h i)))

lemma soft_le_add_log_card (hw : 0 ≤ w) {c : I → WithBot ℝ} (h : ∀ i, c i ≤ x) :
    soft w c ≤ x + ↑(w * Real.log (Fintype.card I)) := by
  cases isEmpty_or_nonempty I
  · simp
  rw [← soft_const]
  exact soft_mono hw h

/-! ## Iterated soft maximum -/

variable {K : I → Type*} [∀ i, Fintype (K i)]

/-! ## Continuity -/

noncomputable def expIso : WithBot ℝ ≃o NNReal where
  toFun x := ⟨expBot x, expBot_nonneg x⟩
  invFun a := logBot a
  left_inv x := logBot_expBot x
  right_inv a := NNReal.eq (expBot_logBot a.2)
  map_rel_iff' := expBot_le_expBot

@[fun_prop] lemma continuous_logBot : Continuous logBot := by
  have habs : Continuous (fun x : ℝ => (⟨|x|, abs_nonneg _⟩ : NNReal)) :=
    continuous_id.abs.subtype_mk _
  refine (expIso.symm.continuous.comp habs).congr (fun x => ?_)
  change logBot |x| = logBot x
  simp [logBot]

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Sum
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sum rules and labels

`val_sum_le_soft` is the sum bound (r:fold). The more convenient form
`exists_term` extracts a summand losing at most width × log-count.
Also `val_shared` and `val_wire`, the prices of diagonal labels,
equalities that work for thermal as well as cold prices.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {S K X Y I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Finite Y] [Fintype I] (P : Price W v)
    {L : Layout S X} {s : Finset S}

/-- Tag each summand with an explicit basis vector, distinguishable
at every site in s. -/
lemma direct_tags [DecidableEq Y] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {M : Layout S Y} (hM : M.supp ⊆ s)
    {f : I → Y} (hf : ∀ a ∈ s, ∀ i j, M.rel a (f i) (f j) → i = j)
    (T : I → X → K) :
    P.val (L.prod M) (∑ i, tmul (T i) (fun y => if y = f i then 1 else 0)) =
      soft (W s) (fun i => P.val L (T i)) := by
  rw [P.direct hs ((L.supp_prod M).trans (Set.union_subset hL hM))]
  · simp [P.val_tmul, P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rw [← hx.1, ← hy.1]
    exact h.2

/-- Folding: the sum bound in soft-max form. -/
lemma val_sum_le_soft (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    P.val L (∑ i, T i) ≤ soft (W s) (fun i => P.val L (T i)) := by
  let M := Layout.shared (Subtype.val : s → S) I
  let f (i : I) : s → I := fun _ => i
  have hM : M.supp ⊆ s :=
    (Layout.supp_pi _).trans (Set.iUnion_subset fun a =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr a.property))
  rw [← P.direct_tags hs hL hM (f := f) (fun a ha i j h => h ⟨a,ha⟩ rfl) T]
  refine (P.val_contract_le L M _).trans_eq' ?_
  congr 1
  funext x
  simp only [Finset.sum_apply, tmul_apply]
  rw [Finset.sum_comm]
  simp

/-- Price of distinguishable basis vectors summed together. -/
lemma val_label_soft [DecidableEq X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {f : I → X} (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) :
    P.val L (∑ i, fun x => if x = f i then 1 else 0) =
      soft (W s) (fun _ : I => 0) := by
  rw [P.direct hs hL]
  · simp [P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rwa [← hx, ← hy]

lemma val_wire_soft [DecidableEq S] (a b : S) (X : Type) [Fintype X] :
    P.val (Layout.wire a b X) (wire X K) =
      soft (W {a,b}) (fun _ : X => 0) := by
  have hd : wire X K = ∑ x, fun y => if y = (x,x) then 1 else 0 := by
    funext ⟨y,z⟩
    simp [wire, ite_and, eq_comm]
  rw [hd]
  apply P.val_label_soft (by simp)
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc x y h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2

lemma val_wire [DecidableEq S] (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X K) =
      ↑(W {a,b} * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_wire_soft, soft_const, zero_add, Nat.card_eq_fintype_card]

lemma val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, P.val L (T i) ≤ b) :
    P.val L (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) :=
  (P.val_sum_le_soft hs hL T).trans (soft_le_add_log_card (P.width_nonneg _ hs) h)

lemma exists_term [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, P.val L (∑ j, T j) ≤ P.val L (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => P.val L (T j)) Finset.univ_nonempty
  exact ⟨i,P.val_sum_le hs hL (fun j => hi j (Finset.mem_univ _))⟩

lemma exists_term_real (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : I → X → K} (hT : ∑ i, T i ≠ 0) :
    ∃ i, T i ≠ 0 ∧ P.real L (∑ j, T j) ≤ P.real L (T i) + W s * Real.log (Fintype.card I) := by
  have : Nonempty I := not_isEmpty_iff.mp fun _ => hT (by simp)
  obtain ⟨i, hi⟩ := P.exists_term hs hL T
  rw [P.val_eq_real _ hT] at hi
  have hn : T i ≠ 0 := fun h => by simp [h] at hi
  exact ⟨i, hn, by rwa [P.val_eq_real _ hn, ← WithBot.coe_add, WithBot.coe_le_coe] at hi⟩

lemma val_add_le (hs : s.Nonempty) (hL : L.supp ⊆ s) (T U : X → K) :
    P.val L (T + U) ≤ max (P.val L T) (P.val L U) + ↑(W s * Real.log 2) := by
  simpa [Fin.sum_univ_succ] using
    P.val_sum_le hs hL (T := ![T,U]) (b := max (P.val L T) (P.val L U))
      (by intro i; fin_cases i <;> simp)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Shared_GaussianAbsolute
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute first moment of the standard Gaussian

Port of `OAI/LinearAlgebra/SpectralBooks/GaussianAbsolute.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode and namespace.
-/

section

namespace OAI.NumberTheory.Transcendence

open MeasureTheory ProbabilityTheory Real Set

section

/-- The Gaussian normalization used for the mean width gives a segment of length two
when its endpoints are the two unit vectors on the real line. -/
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  all_goals try with_reducible_and_instances rfl
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring

end

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Flat_Geometry
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.up_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width geometry for the polygon argument

We use cap steps (adapt the Euclidean tensor references, in particular
Spectral Books). At such a step we add one point `c` to a finite set,
optionally throw away some points, and achieve a width increment
exactly that for a single triangle over a pair `a,b`.

Here: to add a new point of maximal norm we can always do this,
in a controlled number of steps. Argue by a supporting line through
the new point; move along that line from first contact with the
existing hull to the new point, tracking which off-line neighbor works.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical

namespace Cap

abbrev μ := stdGaussian Plane

lemma integ (x : Plane) : Integrable (fun g => ⟪x, g⟫) μ :=
  IsGaussian.integrable_dual μ (InnerProductSpace.toDual ℝ _ x)

lemma marginal (x : Plane) :
    μ.map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian, integral_strongDual_stdGaussian] using!
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian Plane)
      (InnerProductSpace.toDual ℝ _ x))

lemma abs_projection (x : Plane) :
    √(2 * Real.pi) * (∫ g, |⟪x, g⟫| ∂μ) = 2 * ‖x‖ := by
  have h : μ.map (fun g => ⟪x, g⟫) = (gaussianReal 0 1).map (fun t => ‖x‖ * t) := by
    rw [marginal, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [← integral_map (φ := fun g => ⟪x, g⟫) (f := fun t => |t|) (by fun_prop) (by fun_prop), h,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul, abs_norm, integral_const_mul]
  rw [mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

lemma projection_ae {x : Plane} (hx : x ≠ 0) : ∀ᵐ g ∂μ, ⟪x, g⟫ ≠ 0 := by
  have h : (‖x‖^2).toNNReal ≠ 0 := by positivity
  have := nullSingletonClass_gaussianReal (μ := 0) h
  refine (ae_map_iff (f := fun g => ⟪x, g⟫) (p := (· ≠ 0))
    (by fun_prop) (measurableSet_singleton _).compl).mp ?_
  rw [marginal, ae_iff]
  simp

variable {s : Finset Plane}

def support (s : Finset Plane) (g : Plane) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0

lemma width_eq (s : Finset Plane) :
    width s = √(2 * Real.pi) * ∫ g, support s g ∂μ := by
  by_cases h : s.Nonempty
  · simp only [width, support, dite_eq_left h]
    exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun g =>
      congrArg _ (funext (fun x => real_inner_comm ..))))
  · simp [width, support, h]

lemma support_one (x g : Plane) : support {x} g = ⟪x, g⟫ := by simp [support]

lemma ins (hs : s.Nonempty) (x g : Plane) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dite_eq_left (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dite_eq_left hs]

lemma integrable (s : Finset Plane) : Integrable (support s) μ := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
    exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert, funext (ins hs x)]
    exact (integ x).sup ih

lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]

lemma width_triangle (a b c : Plane) :
    width {a, b, c} = perim3 a b c := by
  let s : Finset Plane := {a, b, c}
  have eq (g : Plane) : support s g + support s (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [s, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have hμ : MeasurePreserving (fun g => -g) μ μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) μ :=
    (hμ.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂μ) = ∫ g, support s g ∂μ := by
    rw [← integral_map hμ.measurable.aemeasurable (f := support s)
      (by rwa [hμ.map_eq]), hμ.map_eq]
  have heq := integral_congr_ae (μ := μ) (.of_forall eq)
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) μ :=
    (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn, hm, integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq

  have hlin := congrArg (√(2 * Real.pi) * ·) heq
  change width s = _
  rw [width_eq, perim3, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith only [hlin, abs_projection (a-b), abs_projection (b-c), abs_projection (c-a)]

lemma width_pair (a b : Plane) : width {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b

/-! ### Cap construction -/

end Cap

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Movement
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

/-- Present a finite, nonempty layout splitting off the leg at `i`. -/
lemma exists_split {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (i : S) :
    ∃ (A Y : Type) (_ : Finite A) (_ : Finite Y) (_ : Nonempty A)
      (R : Layout S Y) (e : X ≃ A × Y), Nat.card (L.Leg i) = Nat.card A ∧ i ∉ R.supp ∧
      L = ((atom i A).prod R).comap e := by
  classical
  let R := pi fun j : {j // j ≠ i} => atom j.val (L.Leg j)
  let e := L.legEquiv.trans (Equiv.piSplitAt i _)
  refine ⟨_, _, inferInstance, ?_, inferInstance, R, e, rfl, ?_, ?_⟩
  · exact Finite.of_surjective (Prod.snd ∘ e) (Prod.snd_surjective.comp e.surjective)
  · rintro ⟨x,y,h⟩
    exact h fun j hij => (j.property hij.symm).elim
  · apply (local_equiv_iff _).mp
    exact Local.prod (L.at_coord i).local_atom (local_pi fun j => (L.at_coord j).local_atom)

/-- Collapse all legs. -/
lemma map_const {S I X : Type} (L : Layout S X) (a : I) :
    L.map (fun _ => a) = atom a X := by
  ext b x y
  exact ⟨fun h e => L.separate fun s => h s e.symm,
    fun h _ e => by rw [h e.symm]⟩

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor
open Layout (atom)

variable {S I K X Y : Type} [Field K] [Finite X] [Finite Y]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)

lemma via_wire (L : Layout S Y) (T : X × Y → K) (a b : S) :
    p.val ((atom b X).prod L) T ≤
      p.val ((atom a X).prod L) T + p.val (Layout.wire a b X) (wire X K) := by
  classical
  cases nonempty_fintype X
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract (atom a X)
    (fun q => ((q.2,q.1.2),(q.2,q.1.1))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩) (Layout.pure_const ..) (by simp)
    (fun _ => by simp [wire])

lemma real_on_comap (L : Layout S X) (e : Y ≃ X) (T : Y → K) :
    p.real (L.comap e) T = p.real L (T ∘ e.symm) := by
  simpa [Function.comp_def] using p.real_comap L (T ∘ e.symm) e

lemma log_card_nonneg (X : Type) : 0 ≤ Real.log (Nat.card X) := by
  by_cases h : Nat.card X = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

section general

variable [DecidableEq S]

lemma move_leg_left (L : Layout S Y) (T : X × Y → K) (a b : S) :
    |p.real ((atom a X).prod L) T - p.real ((atom b X).prod L) T| ≤
      W {a,b} * Real.log (Nat.card X) := by
  by_cases hT : T = 0
  · rw [hT, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose.1⟩
  have h (c d : S) :
      p.real ((atom d X).prod L) T - p.real ((atom c X).prod L) T ≤
      W {c,d} * Real.log (Nat.card X) := by
    rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hT,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact p.via_wire L T c d
  exact abs_sub_le_iff.mpr ⟨by rw [Finset.pair_comm]; exact h .., h ..⟩

lemma move_leg (L : Layout S X) (T : X × Y → K) (a b : S) :
    |p.real (L.prod (atom a Y)) T - p.real (L.prod (atom b Y)) T| ≤
      W {a,b} * Real.log (Nat.card Y) := by
  have h c : L.prod (atom c Y) = ((atom c Y).prod L).comap (Equiv.prodComm ..) := by
    ext; exact and_comm
  rw [h, p.real_on_comap, h, p.real_on_comap]
  exact p.move_leg_left ..

lemma move_one (L : Layout I X) (T : X → K) (f g : I → S) (i : I)
    (h : ∀ j ≠ i, f j = g j) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    rw [show T = 0 from funext fun x => isEmptyElim x, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  | inr hX =>
    obtain ⟨A,Y,_,_,_,R,e,hA,hR,hL⟩ := L.exists_split i
    rw [hA, hL]
    have hfg : R.map f = R.map g :=
      R.map_congr fun j hj => h j (ne_of_mem_of_not_mem hj hR)
    simp only [Layout.map_comap, Layout.map_prod, Layout.map_atom, p.real_on_comap, hfg]
    exact p.move_leg_left ..

lemma move_on (L : Layout I X) (T : X → K) (f g : I → S) (s : Finset I)
    (h : ∀ i ∈ L.supp, i ∉ s → f i = g i) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ s, W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [L.map_congr (fun i hi => h i hi (by simp)), sub_self, abs_zero, Finset.sum_empty]
  | @insert i s hi ih =>
    let k := Function.update f i (g i)
    have ki : k i = g i := Function.update_self ..
    have ko : ∀ j ≠ i, f j = k j := fun _ h => (Function.update_of_ne h ..).symm
    have h' : ∀ j ∈ L.supp, j ∉ s → k j = g j := by
      intro j hj hn
      obtain rfl|hne := eq_or_ne j i
      · exact ki
      rw [← ko _ hne]
      exact h _ hj (by simpa [hne])
    rw [Finset.sum_insert hi]
    refine (abs_sub_le _ (p.real (L.map k) T) _).trans (add_le_add ?_ ?_)
    · rw [← ki]; exact p.move_one L T f k i ko
    · exact (ih k h').trans_eq (Finset.sum_congr rfl fun j hj =>
        by rw [← ko _ (ne_of_mem_of_not_mem hj hi)])

/-- Movement cost over all legs. -/
lemma move (L : Layout I X) (T : X → K) (f g : I → S) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ L.finite_supp.toFinset, W {f i,g i} * Real.log (Nat.card (L.Leg i)) :=
  p.move_on L T f g _ fun _ hi hn =>
    (hn (L.finite_supp.mem_toFinset.mpr hi)).elim

end general

/-- Continuity as placement varies. -/
lemma continuous_real_map (p : PlanePrice v) (L : Layout I X) (T : X → K) :
    Continuous fun f => p.real (L.map f) T := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun f => p.move L T f g) ?_
  simp only [Flat.Cap.width_pair]
  have h : Continuous fun f : I → Plane =>
      ∑ i ∈ L.finite_supp.toFinset, dist (f i) (g i) * Real.log (Nat.card (L.Leg i)) := by
    fun_prop
  simpa using h.tendsto g

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Joint_Split
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting priced landscapes, and joint placement convexity

Main result: `Price.real_between`. We establish `Splits` (see `Joint.Coupling`)
for *billable* landscapes: normalized prices attained by tensors with
fixed sites (`S`) and moving sites (`M`).

* `splits`: amplify via tensor powers, split off leg `i`, and apply
  `split_step`. Amplification absorbs the folding cost (`W s * log 2`).
* `split_step`: boundary slopes follow by the movement bound (`pull_self`);
  otherwise apply the exterior decomposition `cut`. Since folding has
  small cost on the chosen scale, one summand retains high price at the
  target placement, so furnishes the new landscape.
* `HasCut.expensive`, `HasCut.pull`: the cut bounds precisely supply both
  branches of the pull inequality on that summand. If it uses the shift
  with the given sign, we get the option of pulling the moving leg to the
  endpoint `b`; with the opposite sign we can pull to `a`. Either outcome
  suffices for coupling.
* Thus joint convexity of price follows from `Splits.joint`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open OAI.NumberTheory.Transcendence.Tensor Real
open Layout (atom)
open scoped Classical

variable {S K A B R Y : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
  (p : Price W v)
variable [Fintype A] [Fintype B] [Finite R] [Finite Y]
  {T : A × Y → K} {U : (A × Y) × (R × R) → K}

lemma diagram (L : Layout S Y) (x z : S) {f g : A → R → B → K}
    (hf : ∀ i s k, v (f i s k) ≤ 1) (hg : ∀ j t k, v (g j t k) ≤ 1)
    (h : ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)) :
    p.val (((atom x A).prod L).prod (Layout.wire x z R)) U ≤
      p.val ((atom z A).prod L) T + p.val (Layout.wire x z B) (wire B K) := by
  rw [← p.val_tmul]
  refine p.val_le_of_pull_contract ((atom z A).prod (Layout.wire x z B))
    (fun q => ((q.2.1,q.1.1.2),q.2.2))
    (fun q => f q.1.1.1 q.1.2.1 q.2.2.1 * g q.2.1 q.1.2.2 q.2.2.2)
    (fun _ _ _ h => ⟨⟨h.2.1,h.1.1.2⟩,h.2.2⟩)
    (Layout.Pure.mul (Layout.At.pure (s := x) ?_) (Layout.At.pure (s := z) ?_)) ?_ ?_
  · intro q q' e; dsimp only
    rw [e.1.1.1 rfl, e.1.2.1 rfl, e.2.2.1 rfl]
  · intro q q' e; dsimp only
    rw [e.2.1 rfl, e.1.2.2 rfl, e.2.2.2 rfl]
  · intro q
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (hf ..)).trans (hg ..)
  · rintro ⟨⟨i,y⟩,s,t⟩
    simp [h, Fintype.sum_prod_type, wire, Finset.mul_sum]

variable {X : Type} [Finite X]

lemma val_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.val (L.prod (Layout.wire a b R)) (flipWire V) =
      p.val (L.prod (Layout.wire b a R)) V :=
  p.val_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..))
    (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩) (fun _ => rfl)

lemma real_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.real (L.prod (Layout.wire a b R)) (flipWire V) =
      p.real (L.prod (Layout.wire b a R)) V := by
  simp only [FlexPrice.real, val_flipWire]

variable [DecidableEq S]

include p in
lemma self (a : S) : W {a,a} = 0 := by simpa using p.width_singleton a

lemma move_wire (L : Layout S X) (V : X × R × R → K) (a b x z : S) :
    p.real (L.prod (Layout.wire a b R)) V ≤
      p.real (L.prod (Layout.wire x z R)) V + (W {a,x} + W {z,b}) * log (Nat.card R) := by
  have h (x z b : S) (V : X × R × R → K) :
      p.real (L.prod (Layout.wire x b R)) V - p.real (L.prod (Layout.wire x z R)) V
      ≤ W {b,z} * log (Nat.card R) := by
    have ha c : L.prod (Layout.wire x c R) =
        ((L.prod (atom x R)).prod (atom c R)).comap (Equiv.prodAssoc ..).symm := by
      ext; exact and_assoc.symm
    rw [ha, ha, p.real_on_comap, p.real_on_comap]
    exact (le_abs_self _).trans (p.move_leg ..)
  have h' := h b x a (flipWire V)
  rw [real_flipWire, real_flipWire] at h'
  rw [Finset.pair_comm z b]
  linarith only [h', h x z b V]

variable {a b : S} {c : ℝ}

lemma HasCut.pull (L : Layout S Y) (hT : T ≠ 0) (hU : U ≠ 0)
    (hc : HasCut v T U (W {a,b}) c) {x : S} {t : ℝ} (ht : t ≤ 1)
    (hx : Between (fun a b => W {a,b}) a b x t) :
    let bill := p.real (((atom x A).prod L).prod (Layout.wire a b R)) U
      - W {a,b} * log (Nat.card R)
    bill ≤ p.real ((atom x A).prod L) T ∧
      bill ≤ p.real ((atom b A).prod L) T + (1-t) * c := by
  obtain ⟨B,_,_,f,g,hf,hg,hB,h⟩ := hc
  have key (z : S) :
      p.real (((atom x A).prod L).prod (Layout.wire a b R)) U ≤
        p.real ((atom z A).prod L) T + W {x,z} * log (Nat.card B)
          + (W {a,x} + W {z,b}) * log (Nat.card R) := by
    refine (move_wire p _ U a b x z).trans (add_le_add ?_ le_rfl)
    rw [← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hU,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact diagram p _ _ _ hf hg h
  dsimp only
  dsimp [Between] at hx
  constructor
  · have := key x
    rw [self p, hx.1, hx.2] at this
    linarith only [this]
  · have := key b
    rw [hx.1, hx.2, self p] at this
    linarith only [this, mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht)]

variable {M : Type}
open Function

noncomputable def placed (L : Layout (S ⊕ M) X) (z : M → S) :=
  L.map (Sum.elim id z)

/-- A landscape realizable up to shift and scale; these are closed under splitting. -/
def Billable (f : (M → S) → ℝ) : Prop :=
  ∃ (X : Type) (_ : Finite X) (L : Layout (S ⊕ M) X) (T : X → K) (k r : ℝ),
    0 < k ∧ ∀ z, p.val (placed L z) T = ↑(k * f z + r)

variable {f : (M → S) → ℝ} {i : M} {L : Layout (S ⊕ M) Y}
  {k r ε : ℝ} {z₀ : M → S}

omit [DecidableEq S] [Finite Y] in
lemma placed_update (hi : Sum.inr i ∉ L.supp) (z : M → S) (b : S) :
    placed L (update z i b) = placed L z := by
  refine L.map_congr ?_
  rintro (x|j) hj
  · rfl
  · exact update_of_ne (fun (h : j = i) => hi (h ▸ hj)) ..

/-- If a branch of a cut is expensive at the target, realize the pull branch
as a billable landscape. -/
lemma HasCut.expensive (hk : 0 < k) (hT : T ≠ 0) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : HasCut v T U (W {a,b}) (k*c))
    (he : ↑(k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) ≤
      p.val (((atom (z₀ i) A).prod (placed L z₀)).prod (Layout.wire a b R)) U) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧ Pull (fun x y => W {x,y}) i a b c f g := by
  have hU : U ≠ 0 := fun h => (WithBot.bot_lt_coe _).not_ge
    (he.trans_eq (p.val_eq_bot.mpr h))
  let L' (z : M → S) := ((atom (z i) A).prod (placed L z)).prod (Layout.wire a b R)
  let r' := r + W {a,b} * log (Nat.card R)
  let g z := (p.real (L' z) U - r') / k
  have hg z : p.real (L' z) U = k * g z + r' :=
    (sub_eq_iff_eq_add).mp (mul_div_cancel₀ _ hk.ne').symm
  refine ⟨g, ?_, ?_, ?_⟩
  · refine ⟨_, inferInstance,
      ((atom (.inr i) A).prod L).prod (Layout.wire (.inl a) (.inl b) R),
      U, k, r', hk, fun z => ?_⟩
    simp only [placed, Layout.wire, Layout.map_prod, Layout.map_atom]
    change p.val (L' z) U = _
    rw [p.val_eq_real _ hU, hg]
  · rw [p.val_eq_real _ hU, WithBot.coe_le_coe] at he
    apply (mul_le_mul_iff_right₀ hk).mp
    have := hg z₀
    unfold L' r' at this
    linarith only [he, this]
  · intro z t ht hbt
    have h₁ := hc.pull p (placed L z) hT hU ht.2 hbt
    have h₂ := hf (update z i b)
    rw [placed_update hi, update_self] at h₂
    dsimp only at h₁
    rw [hf, h₂] at h₁
    have := hg z
    unfold L' r' at this
    constructor <;> apply (mul_le_mul_iff_right₀ hk).mp <;> linarith only [h₁.1,h₁.2,this]

lemma pull_self (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : W {a,b} * log (Nat.card A) ≤ k*c) :
    Pull (fun x y => W {x,y}) i a b c f f := by
  intro z t ht hx
  dsimp [Between] at hx
  refine ⟨le_rfl, (mul_le_mul_iff_right₀ hk).mp ?_⟩
  have h₁ := (abs_sub_le_iff.mp (p.move_leg_left (placed L z) T (z i) b)).1
  have h₂ := hf (update z i b)
  rw [placed_update hi, update_self] at h₂
  rw [hf, h₂, hx.2] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2)]

lemma split_step [Nonempty A]
    (hb : Billable p f) (hε : 0 < ε)
    (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.val ((atom (z i) A).prod (placed L z)) T = ↑(k * f z + r))
    (s : Finset S) (ha : a ∈ s) (hb' : b ∈ s)
    (hs : ((atom (z₀ i) A).prod (placed L z₀)).supp ⊆ s)
    (hl : W s * log 2 ≤ k * ε) (c : ℝ) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧
      (Pull (fun x y => W {x,y}) i a b c f g ∨ Pull (fun x y => W {x,y}) i b a (-c) f g) := by
  have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
  have hr z : p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r := by
    rw [← WithBot.coe_eq_coe, ← p.val_eq_real _ hT, hf]
  rcases le_or_gt (W {a,b} * log (Nat.card A)) (k*c) with hc | hc
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inl (pull_self p hk hi hr hc)⟩
  rcases le_or_gt (W {b,a} * log (Nat.card A)) (k*(-c)) with hc' | hc'
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inr (pull_self p hk hi hr hc')⟩
  rw [Finset.pair_comm, mul_neg, neg_lt] at hc'
  obtain ⟨R,_,_,U,V,he,hU,hV⟩ := cut v T (abs_lt.mpr ⟨hc',hc⟩)
  have hw : (Layout.wire a b R).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb')))
  have h₁ := p.val_add_le ⟨a,ha⟩ ((Layout.supp_prod ..).trans (Set.union_subset hs hw))
      U (flipWire V)
  rw [he, p.val_tmul, hf, p.val_wire, ← WithBot.coe_add, val_flipWire] at h₁
  have h₂ := WithBot.coe_le_coe.mpr (show
      (k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) + W s * log 2 ≤
      k * f z₀ + r + W {a,b} * log (Nat.card R) from by linarith only [hl])
  rw [WithBot.coe_add] at h₂
  rcases le_max_iff.mp (WithBot.le_of_add_le_add_right WithBot.coe_ne_bot (h₂.trans h₁))
    with h₃ | h₃
  · obtain ⟨g,hg,he,hp⟩ := hU.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inl hp⟩
  · rw [Finset.pair_comm a b] at h₃ hV
    rw [← mul_neg] at hV
    obtain ⟨g,hg,he,hp⟩ := hV.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inr hp⟩

theorem splits : Splits (fun a b => W {a,b}) (Billable (M := M) p) := by
  intro f hb i a b z₀ c ε hε
  obtain ⟨X,_,L,T,k,r,hk,hf⟩ := id hb
  have : Nonempty X := by
    have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
    exact ⟨(Function.ne_iff.mp hT).choose⟩
  let s := insert a (insert b (placed L z₀).finite_supp.toFinset)
  have ha : a ∈ s := by simp [s]
  have hs := p.width_nonneg s ⟨a,ha⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (W s * log 2 / (k * ε))
  have hn₀ : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hl : W s * log 2 ≤ (n * k) * ε := by
    rw [mul_assoc]
    exact ((div_lt_iff₀ (by positivity)).mp hn).le
  obtain ⟨A,Y,_,_,_,L',e,_,hi,hL⟩ := (L.pow n).exists_split (.inr i)
  have he z : (placed L z).pow n =
      ((atom (z i) A).prod (placed L' z)).comap e := by
    calc
      _ = placed (L.pow n) z := (Layout.map_pi ..).symm
      _ = _ := by rw [hL]; simp [placed]
  cases nonempty_fintype A
  apply split_step p (T := tpow T n ∘ e.symm) (r := n*r) hb hε (mul_pos hn₀ hk) hi
    _ s ha (by simp [s]) _ hl
  · intro z
    rw [← p.val_comap _ _ e, ← he, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, p.val_tpow, hf, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_add, ← mul_assoc]
  · rw [← Layout.supp_comap _ e, ← he]
    intro x hx
    have := (placed L z₀).supp_pow n hx
    simp [s, this]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor Joint

variable {S M K X : Type} [DecidableEq S] [Field K] [Finite X] {W : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (p : Price W v)

/-- Joint convexity along simultaneous motions with the same fraction of each distance. -/
theorem real_between (L : Layout M X) (T : X → K) (a b z : M → S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i ∈ L.supp, W {a i,z i} = t * W {a i,b i} ∧ W {z i,b i} = (1-t) * W {a i,b i}) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map a) T + t * p.real (L.map b) T := by
  classical
  by_cases hT : T = 0
  · simp [hT]
  have hb : Billable p (fun x => p.real (L.map x) T) := by
    refine ⟨X, inferInstance, L.map Sum.inr, T, 1, 0, one_pos, fun x => ?_⟩
    rw [one_mul, add_zero, placed, ← Layout.map_comp]
    exact p.val_eq_real _ hT
  let modify (x : M → S) (i : M) := if i ∈ L.supp then x i else z i
  have he x : L.map (modify x) = L.map x := L.map_congr (fun i hi => ite_eq_left hi)
  rw [← he a, ← he b]
  refine (splits p).joint (self p) (fun _ _ => congrArg W (Finset.pair_comm ..))
    L.finite_supp.toFinset ht ?_ ?_ hb
  · intro i
    by_cases hi : i ∈ L.supp
    · simpa [Between, modify, hi] using h i hi
    · simp [Between, modify, hi, p.width_singleton]
  · intro i hi
    simp only [Set.Finite.mem_toFinset] at hi
    simp [modify, hi]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Joint_Convex
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint convexity and translation invariance on the plane

Consequences of the general `real_between`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {K M X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
  (p : PlanePrice v)

/-- Joint placement convexity (the paper at `r:jointplacement`). -/
theorem convexOn_real (L : Layout M X) (T : X → K) :
    ConvexOn ℝ Set.univ (fun z => p.real (L.map z) T) := by
  classical
  refine ⟨convex_univ, ?_⟩
  rintro h - k - a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  refine p.real_between L T h k _ ⟨hb, by linarith⟩ ?_
  intro i _
  simp only [Flat.Cap.width_pair, dist_eq_norm, Pi.add_apply, Pi.smul_apply]
  rw [show h i - ((1 - b) • h i + b • k i) = b • (h i - k i) by module,
    show (1 - b) • h i + b • k i - k i = (1 - b) • (h i - k i) by module,
    norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg ha]
  exact ⟨rfl,rfl⟩

lemma translation_le (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T ≤ p.real L T := by
  by_cases hT : T = 0
  · simp [hT]
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose⟩
  obtain ⟨x,hx⟩ := Finite.exists_max (v ∘ T)
  -- Interpolate with total collapse to translate at the limit.
  let f (t : ℝ) (i : Plane) := (1 - t) • i + z
  have hf : Continuous f := by unfold f; fun_prop
  have h := ((p.continuous_real_map L T).comp hf).tendsto 0
  simp only [Function.comp_def, show f 0 = (· + z) by ext; simp [f]] at h
  refine le_of_tendsto (h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have h₁ := (p.convexOn_real L T).2 (Set.mem_univ id) (Set.mem_univ (fun _ => t⁻¹ • z))
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel ..)
  dsimp only at h₁
  rw [show (1 - t) • id + t • (fun _ => t⁻¹ • z) = f t by ext; simp [f, ht.1.ne'],
    Layout.map_id, Layout.map_const, smul_eq_mul, smul_eq_mul] at h₁
  have h₂ : p.real (Layout.atom (t⁻¹ • z) X) T ≤ p.real L T := by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hT, ← p.val_eq_real _ hT, p.val_atom _ T x hx]
    exact p.entry_le_val ..
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ ht.1.le]

/-- Translation invariance. -/
theorem translation (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T = p.real L T := by
  apply le_antisymm (p.translation_le L T z)
  have := p.translation_le (L.map (· + z)) T (-z)
  rwa [← Layout.map_comp, show (· + -z) ∘ (· + z) = id by ext; simp, Layout.map_id] at this

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Ordinary
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y : Type} [Finite X]
variable {t u : Fam L.K X} {b c : Body L X}

/-- A simulation gives a (possibly non-strict) price decrease for totals. -/
theorem val_le_of_sim (h : t.Sim L.int u) :
    L.price.val u.lay u.total ≤ L.price.val t.lay t.total := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite t.idx
  obtain ⟨k,hk,e⟩ := Fam.sim_iff.mp h
  apply L.price.mono_kernel (hk.hom L.int.subtype) (fun i => (k i).property)
  intro j
  simp only [Fam.total_apply,e,Finset.sum_mul]
  exact Finset.sum_comm

theorem ord_eq (h : b.Gen t) : b.ord = L.price.real t.lay t.total :=
  congrArg (WithBot.unbotD 0) <| le_antisymm
    (val_le_of_sim (h.sim b.out_gen.mem))
    (val_le_of_sim (b.out_gen.sim h.mem))

theorem sep_sim_view (h : b.Gen t) (hb : b.Sep) :
    ∃ V : View Plane X, V.Separates ∧ t.Sim L.int (Fam.view L.K V) := by
  obtain ⟨V,hb,hV⟩ := hb
  exact ⟨V,fun _ _ => hV _ _,
    ((view_gen ..).le_iff h).mp ((le_add_of_nonneg_left b.nonneg).trans hb)⟩

/-- Separation ensures totals are nonzero. -/
theorem total_ne_zero [Nonempty X] (h : b.Gen t) (hb : b.Sep) : t.total ≠ 0 := by
  let := Fintype.ofFinite X
  obtain ⟨V,hV,hs⟩ := sep_sim_view h hb
  intro he
  have hle := val_le_of_sim hs
  rw [L.price.val_eq_bot.mpr he, le_bot_iff, L.price.val_eq_bot] at hle
  have := congrFun hle (V.encode (Classical.arbitrary X))
  simp [Fam.total_apply, Fam.view, Fam.basis, hV.injective.eq_iff] at this

theorem val_ord [Nonempty X] (h : b.Gen t) (hb : b.Sep) :
    L.price.val t.lay t.total = ↑b.ord := by
  rw [ord_eq h]
  exact L.price.val_eq_real _ (total_ne_zero h hb)

theorem ord_mono [Nonempty X] (hb : b.Sep) (h : b ≤ c) : b.ord ≤ c.ord := by
  rw [← WithBot.coe_le_coe, ← val_ord b.out_gen hb]
  exact (val_le_of_sim ((b.out_gen.le_iff c.out_gen).mp h)).trans (L.price.val_le_real ..)

theorem ord_equiv [Finite Y] (b : Body L Y) (e : X ≃ Y) :
    (b.comap e).ord = b.ord := by
  have et : (b.out.comap e).total = b.out.total :=
    funext fun i => finsum_comp_equiv e (f := fun x => b.out.coeff x i)
  rw [ord_eq (b.out_gen.comap e), et]
  rfl

theorem ord_shift (b : Body L X) (a : Plane) : (b.shift a).ord = b.ord :=
  (ord_eq (b.out_gen.map (· + a))).trans (L.price.translation ..)

theorem ord_prod [Finite Y] [Nonempty X] [Nonempty Y] {c : Body L Y}
    (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).ord = b.ord + c.ord := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have et : ((b.out.comap Prod.fst).tmul (c.out.comap Prod.snd)).total =
      tmul b.out.total c.out.total := by
    funext i
    rw [Fam.total_apply, Fintype.sum_prod_type, tmul_apply, Fam.total_apply, Fam.total_apply,
      Finset.sum_mul_sum]
  rw [ord_eq ((b.out_gen.comap Prod.fst).add (c.out_gen.comap Prod.snd)), et]
  exact L.price.real_tmul _ _ (total_ne_zero b.out_gen hb) (total_ne_zero c.out_gen hc)

theorem ord_pi {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).ord = ∑ i, (b i).ord := by
  let (i : ι) := Fintype.ofFinite (X i)
  have et : (Fam.tpi fun i => (b i).out.comap (fun x : ∀ i, X i => x i)).total =
      tpi fun i => (b i).out.total := by
    funext p
    simp only [tpi,Fam.total_apply,Fintype.prod_sum]
  rw [ord_eq (gen_sum (fun i => (b i).out_gen.comap (fun x : ∀ i, X i => x i))), et]
  exact L.price.real_tpi _ (fun i => total_ne_zero (b i).out_gen (hb i))

theorem ord_taps (L : PriceModel) (X : Type) [Finite X] [Nonempty X]
    {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S (id : X → X)).ord = Flat.width S * Real.log (Nat.card X) := by
  let := Fintype.ofFinite X
  let V : View Plane X := .copies S id
  have hg : (taps L S (id : X → X)).Gen (Fam.view L.K V) := view_gen ..
  have et : (Fam.view L.K V).total =
      ∑ x : X, fun i => if i = V.encode x then (1 : L.K) else 0 := by
    funext i
    rw [Fam.total_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl
  rw [← WithBot.coe_eq_coe, ← val_ord hg (sep_taps hs), et]
  refine (L.price.val_label_soft (L := V.layout) hs ?_ ?_).trans ?_
  · rw [V.supp_layout]; exact View.supp_copies ..
  · exact fun a ha _ _ h => (V.rel_layout_encode ..).mp h ha
  · rw [soft_const,zero_add,Nat.card_eq_fintype_card]

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Power
attribute [-simp] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Power and limit conveniences for price arguments. -/

section
namespace OAI.NumberTheory.Beal.Gauss

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter Topology

section
variable {S K X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
variable (p : FlexPrice S v) (L : Layout S X) {T : X → K}

theorem real_tpow (hT : T ≠ 0) (n : ℕ) :
    p.real (L.pow n) (tpow T n) = n * p.real L T := by
  simp [tpow, Layout.pow, p.real_tpi _ (fun _ => hT)]

theorem real_smul {c : K} (hc : c ≠ 0) (hT : T ≠ 0) :
    p.real L (c • T) = Real.log (v c) + p.real L T := by
  have h := p.val_smul L c T
  rwa [p.val_eq_real _ (smul_ne_zero hc hT), p.val_eq_real _ hT,
    logBot, ite_eq_right (v.eq_zero.not.mpr hc), ← WithBot.coe_add, WithBot.coe_eq_coe] at h

end

theorem tendsto_log_linear (d : ℝ) (h : 0 ≤ d) :
    Tendsto (fun n : ℕ => Real.log (n*d + 1) / n) atTop (𝓝 0) := by
  rcases h.eq_or_lt with h | h
  · subst d; simp
  have hd : Tendsto (fun n : ℕ => n*d + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const h)
  simpa only [Function.comp_def, pow_one, mul_add, mul_one, add_neg_cancel_right,
      mul_comm _ d, inv_mul_cancel_left₀ h.ne'] using
    (Real.tendsto_pow_log_div_mul_add_atTop d⁻¹ (-d⁻¹) 1 (inv_ne_zero h.ne')).comp hd

/-- Regularization: an inequality up to sublinear (here logarithmic) error. -/
theorem le_of_power {a b d : ℝ} (hd : 0 ≤ d) (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * a ≤ n * b + c * Real.log (n*d + 1)) : a ≤ b := by
  have h' := tendsto_const_nhds (x := b) |>.add ((tendsto_log_linear d hd).const_mul c)
  rw [mul_zero, add_zero] at h'
  apply ge_of_tendsto h'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
  apply (h n hn).trans
  rw [mul_add, mul_left_comm (n:ℝ) c, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Price_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic tensor price calculus

No obstruction assumptions are required. Even the distances can be
arbitrary for many of the upper bounds (we then use just `[Dist S]`).

For network upper bounds one useful pattern is:

* enlarge the layout with pairs of wire indices as needed
  (`.prod (Layout.wire a b X)`, etc.);
* establish TP there using local factors (`Layout.At.tp`), local reindexing
  (`TP.pull`) and multiplication (`TP.mul`);
* contract, paying for the wires (`TP.trace`, `TP.send`);
* or sum out variables for free (`TP.contract`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

/-! ## Size -/

theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]

@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]

/-! ## Wires -/

/-! ## Exact supply -/

/-! ## Short sums -/

/-! ## Tensor price upper bounds -/

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Price_Sums
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding price bounds

Expand a block power of a sum and group the words by type. Within one type
the terms are restrictions of a common resource (in fact permutations), so
we can use `TP.sum_res`. This charges width times the log of the type class
size. There are just subexponentially many types, so the block criterion lets
us combine without further loss.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {I : Type} {n : ℕ}

def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩

theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Flat_Profile
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor-price profiles

We need the full family of ordinary flat prices for transfer in
EP (e and π). As an intermediate object, we use profiles that
needn't pay full price for wires. They transparently allow compactness
arguments.

Here we prove scaling and spectral-type addition laws: on any fixed
finite set `s` of sites, there is a sharp overhead per summation bit;
and if positive we get exact direct sum additivity in an appropriate
normalization. As in `Price/Sums` we expand a powered sum and group
by word type, relying on the weak sum hypothesis only once, to combine
type classes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Topology
open scoped Classical

/-- Exponential units (base two). We test only nonempty finite formats. -/
structure Profile where
  ρ {X : Type} (L : Layout Plane X) (T : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (T) : 0 ≤ ρ L T
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U} :
    L.Res T M U → ρ M U ≤ ρ L T
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (T) :
    ρ (Layout.pi L) (tpi T) = ∏ i, ρ (L i) (T i)
  weak (s : Finset Plane) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X), L.supp ⊆ s →
    ∀ {I} [Fintype I] [Nonempty I] (T : I → X → ℂ), ∃ i,
      ρ L (∑ i, T i) ≤ ρ L (T i) * 2 ^ (c * bits I)

namespace Profile

variable (v : Profile) {s : Finset Plane}

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}

lemma pow (L : Layout Plane X) (T) (n : ℕ) :
    v.ρ (L.pow n) (tpow T n) = v.ρ L T ^ n :=
  (v.prod _ _).trans (by simp)

lemma pure_le (h : M.Pure U) (hne : T ≠ 0) : v.ρ M U ≤ v.ρ L T := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun h => hne (funext h))
  simpa only [← mul_assoc, mul_inv_cancel₀ hx, one_mul] using
    v.mono (Layout.res_pull_mul T (M.local_const L x) ((M.pure_const (T x)⁻¹).mul h))

lemma one_le (L : Layout Plane X) (h : T ≠ 0) : 1 ≤ v.ρ L T := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  exact v.pure_le (((L.pow 0).pure_const 1).congr (fun x => by simp)) h

/-! ### Selector scaling -/

/-! ### Sharp sum bounds -/

/-! ### Direct sum -/

end Profile

/-! ### Dropping labels -/

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_PeriodRelations_Score_Basic
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cold score extension of a plane price

Towards Schanuel, following MH §B7 “Scored tensors and the cold wire”.
Here we extend the Tensor.Flat.Profile API for scores.

Scores on a tensor format are just a function of the index. We
particularly want scores that are sums of per-leg contributions
(`IsScore`). For flexibility some definitions don't require `IsScore`.

Main prices:

* `rate`: exponential units, like Profile's `ρ`. Pairing be much less
  than one even on nonzero tensors (negative scores).
* `fee`: evaluated on **nonzero** tensors, the natural logarithm,
  i.e. MH's H⁎.

Scores are in nats. Beware `Profile.log` in bits.
`Profile.overhead` on a finite set of sites is the temperature/width
parameter, i.e. price in bits of one shared bit. So sharp (direct) sum
rules should use exponent inverse-overhead on exponential prices;
coarse sum incurs fee increment at most overhead × log (term count).

We formulate the sector supremum using all pure masks (and score lower
bounds on the mask's support) for simplicity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-! ### Scores -/

/-- Scores at a power. -/
abbrev total (s : X → ℝ) (n : ℕ) : (Fin n → X) → ℝ := fun x => ∑ i, s (x i)

/-! ### Rates -/

/-- A price witnessed by a pure mask and lower bound on its scores. -/
def Hit (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ)
    (r : ℝ) : Prop :=
  ∃ (M : X → ℂ) (c : ℝ), L.Pure M ∧
    (∀ x, M x ≠ 0 → c ≤ s x) ∧ r = v.ρ L (T * M) * Real.exp c

/-- Organization of lower bounds on `rate`. -/
def Bid (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ)
    (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ n : ℕ, 0 < n ∧ Hit v (L.pow n) (tpow T n) (total s n) (r ^ n)

/-- Exponential-unit cold price with scores. -/
def rate (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  sSup {r | Bid v L T s r}

/-- Cold price with scores, for use on **nonzero** tensors.
In natural logarithmic units. -/
def fee (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  Real.log (rate v L T s)

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {v : Profile} {L : Layout Plane X} {T : X → ℂ} {s : X → ℝ} {r : ℝ}

lemma Hit.nonneg (h : Hit v L T s r) : 0 ≤ r := by
  obtain ⟨M, c, -, -, rfl⟩ := h
  exact mul_nonneg (v.nonneg ..) (Real.exp_pos _).le

lemma Hit.bound (h : Hit v L T s r) {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    r ≤ v.ρ L T * Real.exp b := by
  obtain ⟨M, c, hM, hc, rfl⟩ := h
  by_cases hz : T * M = 0
  · rw [hz, v.zero, zero_mul]
    exact mul_nonneg (v.nonneg ..) (Real.exp_pos _).le
  obtain ⟨x, hx⟩ : ∃ x, (T * M) x ≠ 0 :=
    not_forall.mp fun e => hz (funext e)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  exact mul_le_mul (v.mono (Layout.res_mul _ hM))
    (Real.exp_le_exp.mpr ((hc x h2).trans (hb x h1)))
    (Real.exp_pos _).le (v.nonneg ..)

lemma Bid.bound (h : Bid v L T s r) {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    r ≤ v.ρ L T * Real.exp b := by
  obtain ⟨hr,n,hn,hb'⟩ := h
  apply (pow_le_pow_iff_left₀ hr (mul_nonneg (v.nonneg ..) (Real.exp_pos _).le) hn.ne').mp
  rw [mul_pow, ← v.pow, ← Real.exp_nat_mul]
  apply hb'.bound
  intro x hx
  simpa using (Finset.sum_le_sum fun i hi => hb _ (Finset.prod_ne_zero_iff.mp hx i hi))

lemma Hit.pi {I : Type} [Fintype I] {A : I → Type}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {D : ∀ i, Layout Plane (A i)} {U : ∀ i, A i → ℂ} {t : ∀ i, A i → ℝ} {b : I → ℝ}
    (h : ∀ i, Hit v (D i) (U i) (t i) (b i)) :
    Hit v (Layout.pi D) (tpi U) (fun x => ∑ i, t i (x i)) (∏ i, b i) := by
  choose M c hM hc he using h
  refine ⟨tpi M, ∑ i, c i, Layout.pure_tpi hM, fun x hx => ?_, ?_⟩
  · exact Finset.sum_le_sum fun i hi => hc i _ (Finset.prod_ne_zero_iff.mp hx i hi)
  · have hh : tpi U * tpi M = tpi (fun i => U i * M i) := by
      ext x; simp [Finset.prod_mul_distrib]
    rw [hh, v.prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp only [he]

lemma Hit.pow (h : Hit v L T s r) (n : ℕ) :
    Hit v (L.pow n) (tpow T n) (total s n) (r ^ n) := by
  simpa using Hit.pi fun (_ : Fin n) => h

lemma Hit.bid (h : Hit v L T s r) : Bid v L T s r :=
  ⟨h.nonneg, 1, by simp, h.pow _⟩

lemma Bid.le (h : Bid v L T s r) : r ≤ rate v L T s := by
  obtain ⟨x,hx⟩ := Finite.exists_max s
  exact le_csSup ⟨_, fun _ hr => Bid.bound hr (fun y _ => hx y)⟩ h

lemma Hit.le (h : Hit v L T s r) : r ≤ rate v L T s := h.bid.le

lemma Bid.zero : Bid v L T s 0 :=
  Hit.bid ⟨0, 0, L.pure_const _, fun _ h => (h rfl).elim, by rw [mul_zero, v.zero, zero_mul]⟩

lemma rate_le (h : ∀ a, Bid v L T s a → a ≤ r) : rate v L T s ≤ r :=
  csSup_le ⟨_, Bid.zero⟩ h

variable (v L T s)

lemma rate_nonneg : 0 ≤ rate v L T s := Bid.zero.le

lemma rate_le_of_bound {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    rate v L T s ≤ v.ρ L T * Real.exp b :=
  rate_le fun _ hr => hr.bound hb

lemma mask_le_rate {M : X → ℂ} {c} (hM : L.Pure M) (hc : ∀ x, M x ≠ 0 → c ≤ s x) :
    v.ρ L (T * M) * Real.exp c ≤ rate v L T s :=
  Hit.le ⟨M, c, hM, hc, rfl⟩

lemma entry_le_rate (x) (hx : T x ≠ 0) : Real.exp (s x) ≤ rate v L T s := by
  let M : X → ℂ := fun y => if y = x then 1 else 0
  have hM : L.Pure M := Layout.pure_eq L.local_id (L.local_const L x)
  refine le_trans ?_ (mask_le_rate v L T s (c := s x) hM ?_)
  · refine le_mul_of_one_le_left (Real.exp_pos _).le (v.one_le L ?_)
    intro h
    exact hx (by simpa [M] using congrFun h x)
  · simp [M]

@[simp] lemma rate_zero : rate v L 0 s = 0 := by
  apply le_antisymm _ (rate_nonneg ..)
  exact (rate_le_of_bound v L 0 s (b := 0) (by simp)).trans (by rw [v.zero, zero_mul])

variable {T}
lemma rate_pos (h : T ≠ 0) : 0 < rate v L T s := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun e => h (funext e))
  exact (Real.exp_pos _).trans_le (entry_le_rate v L T s x hx)

@[simp] lemma rate_eq_zero : rate v L T s = 0 ↔ T = 0 :=
  ⟨fun he => by_contra fun h => (rate_pos v L s h).ne' he, fun he => he ▸ rate_zero ..⟩

open Filter Topology

end OAI.NumberTheory.Transcendence.PeriodRelations.Score
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_PeriodRelations_Score_Sectors
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sector formula and price comparison

Universal sector decomposition, compatible with all additive scores.
A word has a local type at each site, hence an overall marginal type
`sect` in an index set `Sector` (polynomial size for fixed tensor format).
Each sector gives a pure mask, usable not only at the original
layout but with the sites arbitrarily repositioned.

For additive scores, `rate` is precisely given by MH §B7's sector formula
(version with basis multiplicities), in the sense of
`rate_le_iff_sector`. The lower bound is immediate from the definition;
the upper bound is done via decomposition. This formula allows us,
for instance, to transfer convexity properties from plain prices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-- Alphabet on which we count occurrences: site and local leg index. -/
structure Keys (L : Layout S X) where
  site : L.supp
  idx : L.Leg site.1

noncomputable instance instFintypeKeysOfFinite [Finite X] (L : Layout S X) : Fintype (Keys L) := by
  haveI : Finite L.supp := L.finite_supp
  haveI : Finite (Keys L) := Finite.of_surjective
    (fun k : Σ a : L.supp, L.Leg a.1 => (⟨k.1,k.2⟩ : Keys L)) (fun k => ⟨⟨k.1,k.2⟩, rfl⟩)
  exact Fintype.ofFinite _

/-- Sector index (including possibly empty sectors). -/
abbrev Sector (L : Layout S X) (n : ℕ) := Keys L → Fin (n+1)

variable {n : ℕ}

/-- Fine sector decomposition by local types. -/
def sect (L : Layout S X) (x : Fin n → X) : Sector L n :=
  fun k => wordType (fun i => L.coord k.1.1 (x i)) k.2

variable {L : Layout S X}

lemma sect_at (k : Keys L) :
    (L.pow n).At k.1.1 (fun x => sect L x k) := by
  intro x y h
  unfold sect
  beta_reduce
  rw [show (fun i => L.coord k.1.1 (x i)) =
      (fun i => L.coord k.1.1 (y i)) from funext fun i => L.at_coord _ _ _ (h i)]

lemma sect_local :
    (L.pow n).Local (Layout.shared (fun k : Keys L => k.1.1) (Fin (n+1))) (sect L) :=
  Layout.local_pi fun k => (sect_at k).local_atom

variable [Finite X]

def mask (K : Type) [Zero K] [One K] (q : Sector L n) (x : Fin n → X) : K :=
  if sect L x = q then 1 else 0

theorem mask_pure (K : Type) [CommMonoidWithZero K] (q : Sector L n) :
    (L.pow n).Pure (mask K q) :=
  Layout.pure_eq sect_local ((L.pow n).local_const _ q)

/-- Representative of a sector (if nonempty). -/
def sample [Nonempty X] (q : Sector L n) : Fin n → X := Function.invFun (sect L) q

section
variable {K : Type} [CommSemiring K]

theorem sum_mask (U : (Fin n → X) → K) :
    ∑ q : Sector L n, U * mask K q = U := by
  ext x
  simp [mask]

/-- Sector of a power. -/
def piece (q : Sector L n) (T : X → K) := tpow T n * mask K q

theorem sum_piece (L : Layout S X) (T : X → K) (n : ℕ) :
    ∑ q : Sector L n, piece q T = tpow T n := sum_mask _

end

/-! ### Sector formula -/

variable [Nonempty X]
variable {v : Profile} {T : X → ℂ} {s : X → ℝ} {b : ℝ}

variable {A : Layout Plane X}

/-! ### Convex geometry -/

@[simp] lemma fee_zero (v : Profile) (A : Layout Plane X) (s) : fee v A 0 s = 0 := by
  rw [fee, rate_zero, Real.log_zero]

end OAI.NumberTheory.Transcendence.PeriodRelations.Score
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Diagonal
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

open OAI.NumberTheory.Transcendence Tensor PeriodRelations.Score OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {K X : Type} [Field K] [Finite X]

namespace OAI.NumberTheory.Beal.Gauss.Diagonal

variable {S : Type} {L : Layout S X} {n : ℕ}

/-- Multiplicative counterpart of `IsScore.total_eq` there, with the same proof. -/
theorem pure_same {d : X → K} (hd : L.Pure d) {x y : Fin n → X}
    (h : sect L x = sect L y) : tpow d n x = tpow d n y := by
  obtain ⟨c,f,hf,e⟩ := hd.factor L.finite_supp.toFinset (by simp)
  simp only [tpow_apply, e, Finset.prod_mul_distrib]
  congr 1
  conv_lhs => rw [Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a ha => ?_
  have hh : wordType (fun i => L.coord a (x i)) = wordType (fun i => L.coord a (y i)) :=
    funext fun k => congrFun h ⟨⟨a, by simpa using ha⟩, k⟩
  obtain ⟨σ,hσ⟩ := perm_of_wordType_eq hh
  exact Fintype.prod_equiv σ _ _ fun i => hf a _ _ ((L.coord_eq_iff ..).mp (hσ i).symm)

variable {v : AbsoluteValue K ℝ} (p : PlanePrice v) [Nonempty X]

theorem piece_bound {T d : X → K} (hT : T ≠ 0) (hd : L.Pure d) (hn : ∀ x, d x ≠ 0)
    (f : S → Plane) (q : Sector L n) (hq : piece q T ≠ 0) :
    (∑ i, Real.log (v (d (sample q i)))) + p.real ((L.pow n).map f) (piece q T) ≤
    n * p.real (L.map f) (T*d) := by
  let z := tpow d n (sample q)
  have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hn _
  have hlog : Real.log (v z) = ∑ i, Real.log (v (d (sample q i))) := by
    rw [show z = ∏ i, d (sample q i) from rfl, map_prod, Real.log_prod]
    exact fun i _ => v.eq_zero.not.mpr (hn _)
  have hTd : T*d ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
    exact Function.ne_iff.mpr ⟨x, mul_ne_zero hx (hn x)⟩
  have hL : (L.map f).pow n = (L.pow n).map f := (Layout.map_pi ..).symm
  rw [← hlog, ← real_smul _ _ hz hq, ← real_tpow _ _ hTd, hL,
    ← WithBot.coe_le_coe, ← p.val_eq_real _ (smul_ne_zero hz hq),
    ← p.val_eq_real _ (tpow_ne_zero hTd n)]
  refine p.val_le_of_pull_mul (Layout.local_id _) ((mask_pure K q).map f) ?_ ?_
  · intro x
    unfold mask
    split <;> simp
  · intro x
    change z * (tpow T n x * mask K q x) = tpow (T*d) n x * mask K q x
    rw [← mul_assoc, mul_comm z]
    by_cases hx : sect L x = q
    · have ez : z = tpow d n x := pure_same hd
        ((Function.invFun_eq ⟨x,hx⟩).trans hx.symm)
      rw [ez]
      simp [Finset.prod_mul_distrib]
    · simp [mask, hx]

omit [Nonempty X] in
theorem bound (L : Layout S X) (f g : S → Plane)
    (T d₀ d₁ : X → K) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hd₀ : L.Pure d₀) (hd₁ : L.Pure d₁)
    (n₀ : ∀ x, d₀ x ≠ 0) (n₁ : ∀ x, d₁ x ≠ 0)
    (hn : ∀ x, (1-t)*Real.log (v (d₀ x)) + t*Real.log (v (d₁ x)) = 0) :
    p.real (L.map ((1-t) • f + t • g)) T ≤
    (1-t)*p.real (L.map f) (T*d₀) + t*p.real (L.map g) (T*d₁) := by
  by_cases hT : T = 0
  · simp [hT]
  have : Nonempty X := (Function.ne_iff.mp hT).nonempty
  let M := L.map ((1-t) • f + t • g)
  let s := insert 0 M.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hM : M.supp ⊆ s := by simp [s]
  apply le_of_power (d := 1) zero_le_one (Flat.width s * Fintype.card (Keys L))
  intro n _
  have hsum : ∑ q : Sector L n, piece q T ≠ 0 := by
    rw [sum_piece]; exact tpow_ne_zero hT n
  obtain ⟨q,hq,h⟩ := p.exists_term_real hs ((M.supp_pow n).trans hM) hsum
  rw [sum_piece, real_tpow _ _ hT] at h
  refine h.trans (add_le_add ?_ ?_)
  · have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    have e : M.pow n = (L.pow n).map ((1-t) • f + t • g) := (Layout.map_pi ..).symm
    rw [e]
    apply le_trans ((p.convexOn_real (L.pow n) (piece q T)).2
      (Set.mem_univ f) (Set.mem_univ g) ht' ht.1 (sub_add_cancel ..))
    rw [smul_eq_mul, smul_eq_mul]
    have he : (1-t) * (∑ i, Real.log (v (d₀ (sample q i)))) +
        t * (∑ i, Real.log (v (d₁ (sample q i)))) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero (fun i _ => hn _)
    linear_combination
      (mul_le_mul_of_nonneg_left (piece_bound p hT hd₀ n₀ f q hq) ht') +
      (mul_le_mul_of_nonneg_left (piece_bound p hT hd₁ n₁ g q hq) ht.1) - he
  · simp [Sector, Real.log_pow, mul_assoc]

end OAI.NumberTheory.Beal.Gauss.Diagonal

namespace OAI.NumberTheory.Beal.Cone.PriceAt

/-- Joint convexity including diagonal (local multiplicative) penalties. -/
theorem diag (p : PriceAt K) (D : Layout (Plane × Plane) X)
    (T d₀ d₁ : X → K) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hd₀ : D.Pure d₀) (hd₁ : D.Pure d₁)
    (n₀ : ∀ x, d₀ x ≠ 0) (n₁ : ∀ x, d₁ x ≠ 0)
    (hn : ∀ x, (1-t)*Real.log (p.av (d₀ x)) + t*Real.log (p.av (d₁ x)) = 0) :
    p.price.real (D.map (fun a => (1-t) • a.1 + t • a.2)) T ≤
    (1-t)*p.price.real (D.map Prod.fst) (T*d₀) +
    t*p.price.real (D.map Prod.snd) (T*d₁) :=
  Gauss.Diagonal.bound p.price D Prod.fst Prod.snd T d₀ d₁ ht hd₀ hd₁ n₀ n₁ hn

end OAI.NumberTheory.Beal.Cone.PriceAt
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Slide
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X : Type} {t : ℝ} {b₀ b₁ bm : Body L X}

abbrev mix (t : ℝ) (a : Plane × Plane) := (1-t) • a.1 + t • a.2

/-- Three bodies have representatives with sites and diagonal penalties interpolating
simultaneously. -/
theorem slide_witness (hs : Slide t b₀ b₁ bm) :
    ∃ (I : Type) (_ : Finite I) (D : Layout (Plane × Plane) I)
      (u₀ u₁ um : X → I → L.K) (d₀ d₁ : I → L.K),
      b₀.Gen ⟨I, D.map Prod.fst, u₀⟩ ∧ b₁.Gen ⟨I, D.map Prod.snd, u₁⟩ ∧
      bm.Gen ⟨I, D.map (mix t), um⟩ ∧
      (∀ x i, u₀ x i = um x i * d₀ i) ∧ (∀ x i, u₁ x i = um x i * d₁ i) ∧
      D.Pure d₀ ∧ D.Pure d₁ ∧ (∀ i, d₀ i ≠ 0) ∧ (∀ i, d₁ i ≠ 0) ∧
      ∀ i, (1-t) * Real.log (L.av (d₀ i)) + t * Real.log (L.av (d₁ i)) = 0 := by
  induction hs with
  | refl b =>
    let α := b.out.coeff
    let diag (a : Plane) := (a,a)
    refine ⟨_,inferInstance,b.out.lay.map diag,α,α,α,fun _ => 1,fun _ => 1,?_,?_,?_,
      by simp,by simp,Layout.pure_const ..,Layout.pure_const ..,by simp,by simp,by simp⟩
    · rw [← Layout.map_comp, show Prod.fst ∘ diag = id from rfl, Layout.map_id]
      exact b.out_gen
    · rw [← Layout.map_comp, show Prod.snd ∘ diag = id from rfl, Layout.map_id]
      exact b.out_gen
    · have he : mix t ∘ diag = id := by funext a; simp [mix,diag, ← add_smul]
      rw [← Layout.map_comp, he, Layout.map_id]
      exact b.out_gen
  | add _ _ ih₁ ih₂ =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,n₀,n₁,h⟩ := ih₁
    obtain ⟨J,_,D',u₀',u₁',um',d₀',d₁',g₀',g₁',gm',e₀',e₁',h₀',h₁',n₀',n₁',h'⟩ := ih₂
    refine ⟨I × J,inferInstance,D.prod D',fun x => tmul (u₀ x) (u₀' x),
      fun x => tmul (u₁ x) (u₁' x), fun x => tmul (um x) (um' x),
      _,_,?_,?_,?_,?_,?_,h₀.tmul h₀',h₁.tmul h₁',
      fun i => mul_ne_zero (n₀ _) (n₀' _),fun i => mul_ne_zero (n₁ _) (n₁' _),?_⟩
    · rw [Layout.map_prod]; exact g₀.add g₀'
    · rw [Layout.map_prod]; exact g₁.add g₁'
    · rw [Layout.map_prod]; exact gm.add gm'
    · intro x i; simp only [tmul_apply,e₀,e₀']; exact mul_mul_mul_comm ..
    · intro x i; simp only [tmul_apply,e₁,e₁']; exact mul_mul_mul_comm ..
    · intro i
      simp only [tmul_apply,map_mul]
      rw [Real.log_mul (L.av.ne_zero (n₀ _)) (L.av.ne_zero (n₀' _)),
          Real.log_mul (L.av.ne_zero (n₁ _)) (L.av.ne_zero (n₁' _))]
      linear_combination h i.1 + h' i.2
  | comap _ f ih =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h⟩ := ih
    exact ⟨I,inferInstance,D,u₀ ∘ f,u₁ ∘ f,um ∘ f,d₀,d₁,g₀.comap f,g₁.comap f,gm.comap f,
      fun x => e₀ (f x), fun x => e₁ (f x), h⟩
  | shift _ a p ih =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,h⟩ := ih
    let f (x : Plane × Plane) := (x.1+a,x.2+p)
    refine ⟨I,inferInstance,D.map f,u₀,u₁,um,d₀,d₁,?_,?_,?_,e₀,e₁,h₀.map f,h₁.map f,h⟩
    · rw [← Layout.map_comp, show Prod.fst ∘ f = (· + a) ∘ Prod.fst from rfl, Layout.map_comp]
      exact g₀.map _
    · rw [← Layout.map_comp, show Prod.snd ∘ f = (· + p) ∘ Prod.snd from rfl, Layout.map_comp]
      exact g₁.map _
    · have he : mix t ∘ f = (· + mix t (a,p)) ∘ mix t := by
        funext x; simp only [Function.comp_apply,mix,f,smul_add]; exact add_add_add_comm ..
      rw [← Layout.map_comp,he,Layout.map_comp]
      exact gm.map _
  | @leg X I _ _ _ _ f c₀ c₁ cm a p n₀ n₁ nm g₀ g₁ gm h =>
    let u (c : I → L.K) (x : X) (i : I) := c i * f i x
    have e (c : I → L.K) (x : X) (i : I) : u c x i = u cm x i * (c i / cm i) := by
      dsimp only [u]
      rw [mul_right_comm,mul_div_cancel₀ _ (nm i)]
    refine ⟨I,inferInstance,.atom (a,p) _,u c₀,u c₁,u cm,_,_,?_,?_,?_,e c₀,e c₁,
      (Layout.at_atom _ _).pure,(Layout.at_atom _ _).pure,
      fun i => div_ne_zero (n₀ _) (nm _),fun i => div_ne_zero (n₁ _) (nm _),?_⟩
    · rw [Layout.map_atom]; exact g₀.atSite a
    · rw [Layout.map_atom]; exact g₁.atSite p
    · rw [Layout.map_atom]; exact gm.atSite _
    · intro i
      simp only [map_div₀]
      rw [Real.log_div (L.av.ne_zero (n₀ i)) (L.av.ne_zero (nm i)),
          Real.log_div (L.av.ne_zero (n₁ i)) (L.av.ne_zero (nm i))]
      linear_combination -h i

theorem slide_ord [Finite X] (hs : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1) :
    bm.ord ≤ (1-t) * b₀.ord + t * b₁.ord := by
  obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,n₀,n₁,h⟩ := slide_witness hs
  let := Fintype.ofFinite X
  rw [ord_eq gm,ord_eq g₀,ord_eq g₁]
  let T (u : X → I → L.K) (i : I) := ∑ᶠ x, u x i
  have et {u : X → I → L.K} {d : I → L.K}
      (e : ∀ x i, u x i = um x i * d i) : T u = T um * d := by
    funext i; simp only [T,e,Pi.mul_apply,finsum_eq_sum_of_fintype,Finset.sum_mul]
  change L.price.real _ (T um) ≤
    (1-t) * L.price.real _ (T u₀) + t * L.price.real _ (T u₁)
  rw [et e₀, et e₁]
  exact L.core.diag D _ _ _ ht h₀ h₁ n₀ n₁ h

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Frame
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X : Type} {b c : Body L X}
variable {t u : Fam L.K X}

/-- Feed through a tensor `A`: if a family available from body `c` gets converted
to body `b` upon contraction with `A`, the price of using `b` instead of `c` is
at most the price of `A`. -/
theorem frame_contract [Fintype u.idx]
    (ht : b.Gen t) (hu : c.out.Sim L.int u) (A : u.idx × t.idx → L.K)
    (e : ∀ x j, t.coeff x j = ∑ i, u.coeff x i * A (i,j))
    {d : ℝ} (hd : L.price.val (u.lay.prod t.lay) A ≤ ↑d) :
    b.FrameLE c d := by
  intro Y _ _ f s hs
  rw [← WithBot.coe_le_coe, WithBot.coe_add,
    ← val_ord (s.out_gen.add (ht.comap f)) (hs.add_right _),
    ← val_ord (s.out_gen.add (c.out_gen.comap f)) (hs.add_right _)]
  refine le_trans ?_ (add_le_add (val_le_of_sim ((Fam.sim_refl s.out).tmul (hu.comap f))) hd)
  rw [← L.price.val_tmul]
  refine L.price.val_le_of_pull_contract u.lay
    (fun p => ((p.1.1,p.2),(p.2,p.1.2))) (fun _ => 1) ?_ (Layout.pure_const ..)
    (fun _ => (map_one _).le) ?_
  · exact fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.2,h.1.2⟩
  · intro p
    let := Fintype.ofFinite Y
    simp only [mul_one,tmul_apply,Fam.total_apply, Fam.tmul,Fam.comap, e,
      Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]

/-- A separating body is powerful enough to produce anything for finite cost. -/
theorem exists_frame [Finite X] (hc : c.Sep) (b : Body L X) :
    ∃ d, b.FrameLE c d := by
  obtain ⟨V,hV,hs⟩ := sep_sim_view c.out_gen hc
  let := Fintype.ofFinite V.Space
  refine ⟨_,frame_contract b.out_gen hs ((Fam.view L.K V).tmul b.out).total ?_
    (L.price.val_le_real ..)⟩
  intro x j
  rw [← Fam.total_view_tmul_encode b.out hV x j]
  simp [Fam.view,Fam.basis]

theorem frame_shift {d : ℝ} (h : b.FrameLE c d) (a : Plane) :
    (b.shift a).FrameLE (c.shift a) d := by
  intro Y _ _ f s hs
  have k := h f _ (hs.shift (-a))
  rw [← ord_shift (_ + b.comap f) a, ← ord_shift (_ + c.comap f) a] at k
  simpa using k

theorem frame_sum {I : Type*} (s : Finset I) {b c : I → Body L X} {d : I → ℝ}
    (h : ∀ i ∈ s, (b i).FrameLE (c i) (d i)) :
    (∑ i ∈ s, b i).FrameLE (∑ i ∈ s, c i) (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simp [FrameLE]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Wire
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y I : Type}
variable {M N : Leg L X} {f g : I → X → L.K} {a p : Plane}

theorem sim_atSite [Finite I] (a : Plane) (hg : ∀ i, g i ∈ M.space) :
    (M.atSite a).out.Sim L.int (Fam.atom a g) := by
  obtain ⟨_,_,h⟩ := M.exists_gen
  exact ((M.atSite a).out_gen.sim (h.atSite a).mem).trans (h.sim a hg)

theorem diag [Fintype I] [DecidableEq I] (a p : Plane) (d : I → L.K) :
    L.price.val (Layout.wire a p I) (fun v => if v.1 = v.2 then d v.1 else 0) =
      soft (dist a p) (fun i => logBot (L.av (d i))) := by
  have e : (fun v : I × I => if v.1 = v.2 then d v.1 else 0) =
      ∑ i, d i • (fun v => if v = (i,i) then (1 : L.K) else 0) := by
    funext ⟨x,y⟩
    simp [ite_and, eq_comm]
  rw [e, L.price.direct (s := {a,p}) (by simp)]
  · simp [L.price.val_smul,L.price.val_delta,Flat.Cap.width_pair]
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc i j v w h hv hw
    have ev : v = (i,i) := Classical.byContradiction fun h => hv (by simp [h])
    have ew : w = (j,j) := Classical.byContradiction fun h => hw (by simp [h])
    subst v w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2

/-- Simulate leg M at p if its generators are multiples of
observables of leg N. Pay just wire cost. -/
theorem send [Fintype I] (hf : M.Gen f) (d : I → L.K)
    (hg : ∀ i, g i ∈ N.space) (e : ∀ i x, f i x = g i x * d i)
    {r : ℝ} (hr : soft (dist a p) (fun i => logBot (L.av (d i))) ≤ ↑r) :
    (M.atSite p).FrameLE (N.atSite a) r := by
  refine frame_contract (hf.atSite p) (sim_atSite a hg) _ ?_
    ((diag a p d).trans_le hr)
  simp [Fam.atom,e]

theorem frame_tap [Finite X] [Finite Y] [Nonempty Y]
    (v : X → Y) (a p : Plane) :
    (tap L p v).FrameLE (tap L a v) (dist a p * Real.log (Nat.card Y)) := by
  let := Fintype.ofFinite Y
  rw [← Leg.tap_atSite, ← Leg.tap_atSite]
  refine send Leg.gen_tap (fun _ => 1) Leg.gen_tap.mem (by simp) ?_
  simp [soft_const,Nat.card_eq_fintype_card]

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Mix
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Topology
variable {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] {b : Body L X}
variable {a : Plane}
section
variable [Finite Y] [AddCommGroup Y] {c : Body L Y}

abbrev mixed (b : Body L X) (c : Body L Y) (f : X → Y) (p : Plane) :
    Body L (X × Y) :=
  b.comap Prod.fst + c.comap Prod.snd + tap L p (fun x => x.2 - f x.1)

/-- When the second body is shifted so its assignment tap ends at `p`, we
can unravel the mixed price as an independent product. -/
theorem anchor (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y)
    {p z : Plane} (e : a + z = p) :
    (mixed b (c.shift z) f p).ord = (b + tap L p f).ord + c.ord := by
  have h := hc.shift z
  rw [shift_tap,e] at h
  have k := (h.comap Prod.snd).left (b.comap Prod.fst)
  rw [comap_tap,Function.id_comp] at k
  rw [mixed,k.swap_tap (g' := f ∘ Prod.fst), add_right_comm, ← comap_tap, ← comap_add,
    ord_prod (hb.add_right _) (h.sep (sep_tap _)), ord_shift]
  intro x y he; simp [he]

/-- With two anchors beyond the shifted coincidence along a line
(one exactly at the interpolation), convexity forces a lower bound. -/
theorem two_anchors (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y)
    {p : Plane} {r : ℝ} (hr : 1 < r) (hc' : Holds c (tap L (p - r • (p-a)) id)) :
    (b + tap L p f).ord + c.ord ≤ (mixed b c f p).ord := by
  let t := r⁻¹
  let z := r • (p-a)
  have hr0 : 0 < r := one_pos.trans hr
  have ht : t < 1 := inv_lt_one_of_one_lt₀ hr
  have hs : Slide t (mixed b c f p) (mixed b (c.shift z) f p)
      (mixed b (c.shift (p-a)) f p) := by
    have k := (Slide.refl c (t := t)).shift 0 z
    rw [shift_zero,smul_zero,zero_add, inv_smul_smul₀ hr0.ne'] at k
    exact ((Slide.refl _).add (k.comap Prod.snd)).add (.refl _)
  have h := slide_ord hs ⟨(inv_pos.mpr hr0).le,ht.le⟩
  rw [anchor hb hc f (by abel), anchor hb hc' f (sub_add_cancel p z)] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  linear_combination h

/-- Supply a nearby second anchor at arbitrarily low cost. -/
theorem one_anchor (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y)
    (p : Plane) :
    (b + tap L p f).ord + c.ord ≤ (mixed b c f p).ord := by
  have kc := hc.sep (sep_tap _)
  let q (r : ℝ) := p - r • (p-a)
  have ht : Tendsto q (𝓝[>] 1) (𝓝 a) := by
    have h : Continuous q := by unfold q; fun_prop
    simpa [q] using h.continuousWithinAt (x := 1) (s := Set.Ioi 1) |>.tendsto
  have ht' := ((tendsto_const_nhds (x := a)).dist ht).mul_const (Real.log (Nat.card Y))
    |>.const_add (mixed b c f p).ord
  rw [dist_self,zero_mul,add_zero] at ht'
  refine ge_of_tendsto ht' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  let d := tap L (q r) (id : Y → Y)
  refine (add_le_add le_rfl (ord_mono kc (c.le_add d))).trans ?_
  refine (two_anchors hb (hc.right d) f hr (holds_tap.left _)).trans ?_
  have hs : (mixed b c f p).Sep := (hb.prod kc).add_right _
  have e (v : Body L Y) :
      mixed b c f p + v.comap Prod.snd = mixed b (c+v) f p := by
    unfold mixed
    rw [comap_add, add_right_comm (_ + _), add_assoc (b.comap Prod.fst)]
  have k := frame_tap id a (q r) Prod.snd _ hs
  rwa [e,e,hc.eq] at k

/-- Extra tap cost on first body is bounded by the cost of shearing a
second body and tapping the second coordinate. -/
theorem mixing (hb : b.Sep) (hc : Holds c (tap L a id)) (f : X → Y) (p : Plane) :
    (b + tap L p f).ord + c.ord ≤
      (b.comap Prod.fst + c.comap (fun x : X × Y => f x.1 + x.2) + tap L p Prod.snd).ord := by
  let e : X × Y ≃ X × Y :=
    { toFun := fun x => (x.1, f x.1 + x.2)
      invFun := fun x => (x.1, x.2 - f x.1)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  have h := one_anchor hb hc f p
  rw [← ord_equiv (mixed ..) e] at h
  simpa [mixed,e,Function.comp_def] using h

theorem ord_tap_group {f : X → Y} {S : Finset Plane} (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b (taps L S f)) (p : Plane) :
    (b + tap L p f).ord ≤
      b.ord + (Flat.width (insert p S) - Flat.width S) * Real.log (Nat.card Y) := by
  obtain ⟨a,ha⟩ := hs
  have h' := mixing hb (holds_taps.at_mem ha) f p
  have k := h.comap (Prod.fst : X × Y → X)
  rw [comap_taps] at k
  have hi := Finset.insert_nonempty p S
  have e : taps L S (@Prod.snd X Y) + tap L p Prod.snd =
      (taps L (insert p S) id).comap Prod.snd := by
    rw [comap_taps,Function.id_comp,taps_insert,add_comm]
  rw [ord_taps L Y ⟨a,ha⟩, comap_taps, Function.id_comp,
    k.swap (g' := Prod.snd) ?_,add_assoc,e,
    ord_prod hb (sep_taps hi),ord_taps L Y hi] at h'
  · linear_combination h'
  · intro x y he
    simp [show f x.1 = f y.1 from he]
end

variable {f : X → Y} {S : Finset Plane}

/-- Width increment bound. With a nonempty set S of sites already tapping f,
adding copies on T costs at most the width increase times log alphabet size. -/
theorem ord_taps_le [Finite Y] (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b (taps L S f)) (T : Finset Plane) :
    (b + taps L T f).ord ≤
      b.ord + (Flat.width (S ∪ T) - Flat.width S) * Real.log (Nat.card Y) := by
  have : Nonempty Y := ⟨f (Classical.arbitrary X)⟩
  let := Fintype.ofFinite Y
  have : NeZero (Fintype.card Y) := ⟨Fintype.card_pos.ne'⟩
  let := (Fintype.equivFin Y).addCommGroup
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T _ ih =>
    rw [taps_insert,add_comm (tap ..),← add_assoc,Finset.union_insert]
    have k := ord_tap_group (hb.add_right (taps L T f)) (hs.mono (Finset.subset_union_left
      (s₂ := T))) ((h.right _).union (holds_taps.left _)) p
    linear_combination k + ih

theorem ord_taps_image (hb : b.Sep)
    (hs : S.Nonempty) (h : Holds b (taps L S f)) (T : Finset Plane) :
    (b + taps L T f).ord ≤
      b.ord + (Flat.width (S ∪ T) - Flat.width S) * Real.log (Nat.card (Set.range f)) := by
  have e (T) : taps L T f = taps L T (Set.rangeFactorization f) :=
    taps_congr (fun _ _ => by rw [Subtype.ext_iff]; rfl)
  rw [e] at h ⊢
  exact ord_taps_le hb hs h T

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Geometry
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Env.atom_rel _root_.OAI.NumberTheory.Beal.Cone.Env.local_atom _root_.OAI.NumberTheory.Beal.Cone.Env.pi_rel _root_.OAI.NumberTheory.Beal.Cone.Env.prod_rel _root_.OAI.NumberTheory.Beal.Cone.Env.rel_refl _root_.OAI.NumberTheory.Beal.Cone.Env.typed_atom _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Rows.env_atom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Slope integration and sectorial widths

Companion to `OAI.NumberTheory.Beal.Cone.Sector`. Link Gaussian width and slope integration;
deduce an elementary formula for the slope mass of an interval via a test
two-point width (integral of an absolute value) and its derivative.
-/

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone

open MeasureTheory ProbabilityTheory
open Filter Topology
open OAI.NumberTheory.Transcendence.Tensor.Flat
open scoped RealInnerProductSpace Classical

variable {S T : Finset Plane} {a : Plane}

@[fun_prop] theorem continuous_temp (a : Plane) : Continuous (fun s => temp s a) := by
  unfold temp; fun_prop

@[fun_prop] theorem continuous_topTemp (S : Finset Plane) : Continuous (topTemp S) := by
  by_cases h : S.Nonempty
  · unfold topTemp; simp only [dite_eq_left h]
    exact Continuous.finset_sup'_apply (f := fun a s => temp s a) h fun _ _ => continuous_temp _
  · unfold topTemp; simp only [dite_eq_right h]; exact continuous_const

@[simp] theorem topTemp_empty (s) : topTemp ∅ s = 0 := by simp [topTemp]

@[simp] theorem topTemp_singleton (a s) : topTemp {a} s = temp s a := by simp [topTemp]

theorem topTemp_insert (h : S.Nonempty) (a s) :
    topTemp (insert a S) s = max (temp s a) (topTemp S s) := by
  rw [topTemp, topTemp, dite_eq_left (Finset.insert_nonempty ..), dite_eq_left h, Finset.sup'_insert h]

@[simp] theorem topTemp_pair (a b s) : topTemp {a,b} s = max (temp s a) (temp s b) :=
  by rw [topTemp_insert (Finset.singleton_nonempty _), topTemp_singleton]

theorem le_topTemp (ha : a ∈ S) (s) : temp s a ≤ topTemp S s := by
  rw [topTemp, dite_eq_left ⟨_, ha⟩]
  exact Finset.le_sup' _ ha

theorem topTemp_le (h : S.Nonempty) {s c} (hc : ∀ a ∈ S, temp s a ≤ c) :
    topTemp S s ≤ c := by
  rw [topTemp, dite_eq_left h]
  exact Finset.sup'_le _ _ hc

theorem topTemp_mono (h : S.Nonempty) (ht : S ⊆ T) (s) : topTemp S s ≤ topTemp T s :=
  topTemp_le h fun _ ha => le_topTemp (ht ha) s

def half (S : Finset Plane) : Plane → ℝ :=
  ({g : Plane | 0 < g 1} : Set Plane).indicator (Cap.support S)

lemma wt_top (S : Finset Plane) (g : Plane) :
    (ENNReal.ofReal (√(2 * Real.pi) * g 1)).toReal * topTemp S (g 0 / g 1) =
      √(2 * Real.pi) * half S g := by
  simp only [half, Set.indicator, Set.mem_ofPred_eq]
  split
  · rename_i hg
    rw [ENNReal.toReal_ofReal (by positivity), mul_assoc, Cap.support, topTemp]
    congr 1
    split
    · rw [Finset.mul₀_sup' hg.le]
      congr 1
      ext a
      rw [temp, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
      field_simp
    · simp
  · rename_i hg
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hg))]
    simp

lemma half_integrable (S) : Integrable (half S) Cap.μ :=
  (Cap.integrable S).indicator (measurableSet_lt measurable_const (by fun_prop))

theorem integrable_topTemp (S : Finset Plane) : Integrable (topTemp S) slopeVol := by
  rw [slopeVol, integrable_map_measure (by fun_prop) (by fun_prop),
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [Function.comp_apply, smul_eq_mul, wt_top]
  exact (half_integrable S).const_mul _

lemma integral_half (S) :
    (∫ s, topTemp S s ∂slopeVol) = √(2 * Real.pi) * ∫ g, half S g ∂Cap.μ := by
  rw [slopeVol, integral_map (by fun_prop) (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [smul_eq_mul, wt_top, integral_const_mul]

lemma half_add (S) : ∀ᵐ g ∂Cap.μ,
    half S g + half (S.image (-·)) (-g) = Cap.support S g := by
  have hu : up 1 ≠ 0 := by
    intro h
    have := congrArg (fun x : Plane => x 1) h
    simp [up] at this
  filter_upwards [Cap.projection_ae hu] with g hg
  have h : Cap.support (S.image (-·)) (-g) = Cap.support S g := by
    simp [Cap.support, Finset.sup'_image]
  simp [up, PiLp.inner_apply] at hg
  rcases lt_or_gt_of_ne hg with hg|hg
  · simp [half, Set.indicator, hg, hg.not_gt, h]
  · simp [half, Set.indicator, hg, hg.not_gt]

theorem width_eq_integral_add (S) :
    OAI.NumberTheory.Transcendence.Tensor.Flat.width S =
      (∫ s, topTemp S s ∂slopeVol) + ∫ s, topTemp (S.image (-·)) s ∂slopeVol := by
  rw [Cap.width_eq, integral_half, integral_half, ← mul_add]
  have m : MeasurePreserving (fun g => -g) Cap.μ Cap.μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  let T := S.image (-·)
  have e : (∫ g, half T (-g) ∂Cap.μ) = ∫ g, half T g ∂Cap.μ := by
    rw [← integral_map (f := half T) m.measurable.aemeasurable
      (by rw [m.map_eq]; exact (half_integrable T).aestronglyMeasurable), m.map_eq]
  have i : Integrable (fun g => half T (-g)) Cap.μ :=
    (m.integrable_comp (half_integrable T).aestronglyMeasurable).mpr (half_integrable T)
  rw [← e, ← integral_add (half_integrable S) i]
  exact congrArg _ (integral_congr_ae (half_add S)).symm

lemma integrable_temp (a : Plane) : Integrable (fun s => temp s a) slopeVol :=
  (integrable_topTemp {a}).congr (.of_forall (topTemp_singleton a))

lemma integral_abs_temp (a : Plane) : ∫ s, |temp s a| ∂slopeVol = ‖a‖ := by
  rw [← dist_zero_right, ← Cap.width_pair, width_eq_integral_add,
    ← integral_add (integrable_topTemp _) (integrable_topTemp _)]
  refine integral_congr_ae (.of_forall (fun s => ?_))
  simp

instance instIsProbabilityMeasureRealSlopeVol : IsProbabilityMeasure slopeVol := by
  have h := integral_abs_temp (up 1)
  simp only [temp_up] at h
  simp [up, Measure.real] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

lemma integrable_slope_sub (u : ℝ) : Integrable (fun s => u-s) slopeVol := by
  simpa [temp, sub_eq_add_neg, add_comm] using integrable_temp !₂[-1,u]

lemma integral_abs_sub (u : ℝ) :
    ∫ s, |u-s| ∂slopeVol = √(1+u^2) := by
  have e := integral_abs_temp !₂[-1,u]
  rw [EuclideanSpace.norm_eq] at e
  simpa [temp, sub_eq_add_neg, add_comm, Fin.sum_univ_two] using e

lemma normDeriv (u : ℝ) : HasDerivAt (fun x => √(1+x^2)) (u / √(1+u^2)) u := by
    convert (((hasDerivAt_id' u).fun_pow 2).const_add 1).sqrt (by positivity) using 1
    all_goals try with_reducible_and_instances rfl
    norm_num
    field_simp

lemma cdf_aux (u : ℝ) {B : Set ℝ} (m : MeasurableSet B) (lo : Set.Iio u ⊆ B)
    (hi : B ⊆ Set.Iic u) :
    slopeVol.real B = (1 + u / √(1+u^2)) / 2 := by
  let k := 2 * slopeVol.real B - 1
  have bound (x : ℝ) :
      √(1+u^2) + k*(x-u) ≤ √(1+x^2) := by
    let f := B.indicator (fun _ => 2*(x-u))
    have i : Integrable f slopeVol := (integrable_const _).indicator m
    have e : k*(x-u) = ∫ s, f s - (x-u) ∂slopeVol := by
      rw [integral_sub i (integrable_const _), integral_indicator m]
      simp [k] <;> ring

    have j : Integrable (fun s => f s - (x-u)) slopeVol := i.sub (integrable_const _)
    rw [e, ← integral_abs_sub, ← integral_abs_sub,
      ← integral_add (integrable_slope_sub u).abs j]
    refine integral_mono ((integrable_slope_sub u).abs.add j) (integrable_slope_sub x).abs ?_
    intro s
    change |u-s| + (f s - (x-u)) ≤ |x-s|
    unfold f
    by_cases hs : s ∈ B
    · rw [abs_of_nonneg (sub_nonneg.mpr (hi hs)), Set.indicator_of_mem hs]
      linarith [le_abs_self (x-s)]
    · have us : u ≤ s := le_of_not_gt (fun h => hs (lo h))
      rw [abs_of_nonpos (sub_nonpos.mpr us), Set.indicator_of_notMem hs]
      linarith [neg_le_abs (x-s)]
  have h : IsLocalMin (fun x => √(1+x^2) - k*x) u := by
    exact .of_forall (fun x => by dsimp <;> linarith [bound x])
  have := h.hasDerivAt_eq_zero ((normDeriv u).sub ((hasDerivAt_id' u).const_mul k))
  unfold k at this
  linarith

theorem slopeVol_Iic (u : ℝ) :
    slopeVol.real (Set.Iic u) = (1 + u / √(1+u^2)) / 2 :=
  cdf_aux u measurableSet_Iic Set.Iio_subset_Iic_self (le_refl _)

theorem slopeVol_Iio (u : ℝ) :
    slopeVol.real (Set.Iio u) = (1 + u / √(1+u^2)) / 2 :=
  cdf_aux u measurableSet_Iio (le_refl _) Set.Iio_subset_Iic_self

theorem slopeVol_Icc {l h : ℝ} (le : l ≤ h) :
    slopeVol.real (Set.Icc l h) = (h / √(1+h^2) - l / √(1+l^2)) / 2 := by
  rw [← Set.Iic_sdiff_Iio, measureReal_sdiff, slopeVol_Iic, slopeVol_Iio]
  · ring
  · exact Set.Iio_subset_Iic_iff.mpr le
  · exact measurableSet_Iio

instance instNullSingletonClassRealSlopeVol : NullSingletonClass slopeVol where
  measure_singleton x := by
    simpa [measureReal_eq_zero_iff] using slopeVol_Icc (le_refl x)

/-! ### Working directly with sector widths -/

namespace Sector

variable {I J : Sector}

lemma isCompact (I : Sector) : IsCompact (I : Set ℝ) := isCompact_Icc
lemma measurableSet (I : Sector) : MeasurableSet (I : Set ℝ) := measurableSet_Icc

variable {f g : ℝ → ℝ}

lemma width_congr (h : ∀ s ∈ I, f s = g s) : I.width f = I.width g :=
  setIntegral_congr_fun I.measurableSet h

variable (I)

@[simp] lemma width_const (c : ℝ) : I.width (fun _ => c) = I.mass * c := by
  simp [width, mass]

lemma width_sub (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) :
    I.width (fun s => f s - g s) = I.width f - I.width g :=
  integral_sub (hf.continuousOn.integrableOn_compact I.isCompact)
    (hg.continuousOn.integrableOn_compact I.isCompact)

lemma width_neg : I.width (fun s => -f s) = -I.width f := integral_neg _

lemma width_const_mul (c : ℝ) : I.width (fun s => c * f s) = c * I.width f :=
  integral_const_mul ..

lemma width_eq_interval :
    I.width f = ∫ s in I.lo..I.hi, f s ∂slopeVol := by
  rw [intervalIntegral.integral_of_le I.lt.le]
  exact integral_Icc_eq_integral_Ioc

lemma width_split (h : I.hi = J.lo) (hf : Continuous f := by fun_prop) :
    (I ⊔ J).width f = I.width f + J.width f := by
  rw [width_eq_interval, width_eq_interval, width_eq_interval, lo_sup, hi_sup,
    min_eq_left (h ▸ I.lt.le), max_eq_right (h ▸ J.lt.le), h,
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

@[simp] lemma dot_zero : I.dot 0 = 0 := by simp [dot]

lemma dot_neg (a : Plane) : I.dot (-a) = -I.dot a := by simp [dot, width_neg]

lemma dot_smul (c : ℝ) (a : Plane) : I.dot (c • a) = c * I.dot a := by
  simp [dot, width_const_mul]

@[simp] lemma dot_up (c : ℝ) : I.dot (up c) = I.mass * c := by simp [dot]

@[simp] lemma w_empty : I.w ∅ = 0 := by
  unfold w
  rw [funext topTemp_empty, width_const, mul_zero]

@[simp] lemma w_singleton (a : Plane) : I.w {a} = I.dot a :=
  I.width_congr fun s _ => topTemp_singleton a s

lemma w_pair (a b : Plane) :
    I.w {a,b} = I.width (fun s => max (temp s a) (temp s b)) :=
  I.width_congr fun s _ => topTemp_pair a b s

lemma w_pair_sub (a b : Plane) :
    I.w {a,b} - I.dot b = I.w {a-b, 0} := by
  rw [w_pair, dot, ← width_sub, w_pair]
  simp [← max_sub_sub_right]

end Sector
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Rear
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open MeasureTheory Filter Topology
variable {I J : Sector} {S T : Finset Plane} {r : ℝ}

/-- Rear sites at scale r. -/
@[expose] def tail (I : Sector) (r : ℝ) := I.rear.image (r • ·)

theorem mem_tail (I : Sector) (r : ℝ) : up (-r) ∈ tail I r :=
  Finset.mem_image.mpr ⟨_,Finset.mem_insert_self ..,by rw [← up_mul]; simp⟩

theorem rear_ne (I : Sector) : I.rear.Nonempty :=
  Finset.insert_nonempty ..

theorem tail_ne (I : Sector) (r : ℝ) : (tail I r).Nonempty := ⟨_,mem_tail I r⟩

theorem top_union (hs : S.Nonempty) (ht : T.Nonempty) (s) :
    topTemp (S ∪ T) s = max (topTemp S s) (topTemp T s) := by
  simp only [topTemp,dite_eq_left hs,dite_eq_left ht,dite_eq_left (hs.mono (Finset.subset_union_left
    (s₂ := T))),Finset.sup'_union hs ht]

theorem top_smul (hr : 0 ≤ r) (hs : S.Nonempty) (s) :
    topTemp (S.image (r • ·)) s = r * topTemp S s := by
  rw [topTemp,topTemp,dite_eq_left hs,dite_eq_left (hs.image _),Finset.sup'_image,
    Finset.mul₀_sup' hr]
  simp

theorem neg_tail (I : Sector) (r : ℝ) :
    (tail I r).image (-·) = (I.rear.image (-·)).image (r • ·) := by
  simp only [tail, Finset.image_image, Function.comp_def, smul_neg]

theorem width_smul (hr : 0 ≤ r) (hs : S.Nonempty) :
    Flat.width (S.image (r • ·)) = r * Flat.width S := by
  have e : (S.image (r • ·)).image (-·) = (S.image (-·)).image (r • ·) := by
    simp only [Finset.image_image, Function.comp_def, smul_neg]
  rw [width_eq_integral_add,width_eq_integral_add,e,
    funext (top_smul hr hs),funext (top_smul hr (hs.image (-·))),
    integral_const_mul,integral_const_mul,mul_add]

theorem width_zero_tail (hr : 0 ≤ r) :
    Flat.width (insert 0 (tail I r)) = r * Flat.width (insert 0 I.rear) := by
  simpa [tail] using width_smul hr (Finset.insert_nonempty 0 I.rear)

/-! ### Rear support values -/

def x (u : ℝ) := (1 + max u 0)⁻¹

theorem xpos (u : ℝ) : 0 < x u := by unfold x; positivity

theorem xanti : Antitone x :=
  fun _ _ h => inv_anti₀ (by positivity) (add_le_add le_rfl (max_le_max h le_rfl))

def high (s u : ℝ) := (s-u) * x u
def low (s u : ℝ) := -(s+1) * x u + 1

theorem hi_eq (s u : ℝ) :
    high s u = (s+1 + max 0 (-u)) * x u + (-1) := by
  have he : max 0 (-u) = max u 0 - u := by rw [← max_sub_sub_right]; simp
  rw [he]
  have k : (1 + max u 0) * x u = 1 := mul_inv_cancel₀ (by positivity)
  unfold high; linear_combination -k

theorem x_bound (u : ℝ) : x u - 1 ≤ -u * x u := by
  have k := hi_eq 0 u
  unfold high at k
  linear_combination -k + mul_nonneg (le_max_left 0 (-u)) (xpos u).le

/-- Antitonicity up to cutoff. -/
theorem clipped {f : ℝ → ℝ} (hf : Antitone f) {u v : ℝ} (h : u ≤ v) (c : ℝ) :
    f v * x v + c ≤ max c (f u * x u + c) := by
  rcases le_total (f v) 0 with hn|hp
  · exact le_max_of_le_left (add_le_of_nonpos_left
      (mul_nonpos_of_nonpos_of_nonneg hn (xpos v).le))
  · exact le_max_of_le_right (add_le_add
      (mul_le_mul (hf h) (xanti h) (xpos v).le (hp.trans (hf h))) le_rfl)

theorem high_le {u v : ℝ} (h : u ≤ v) (s : ℝ) :
    high s v ≤ max (-1) (high s u) := by
  rw [hi_eq,hi_eq]
  exact clipped (f := fun u => s+1 + max 0 (-u))
    (fun _ _ e => add_le_add le_rfl (max_le_max le_rfl (neg_le_neg e))) h _

theorem low_le {u v : ℝ} (h : u ≤ v) (s : ℝ) :
    low s v ≤ max 1 (low s u) :=
  clipped (f := fun _ => -(s+1)) (fun _ _ _ => le_rfl) h _

theorem top_up (I : Sector) (s : ℝ) :
    topTemp I.rear s = max (-1) (max (high s I.hi) (high (-s) (-I.lo))) := by
  have e (d u : ℝ) : topTemp (Sector.rearSide d u) s = high (d*s) u := by
    rw [Sector.rearSide,topTemp_pair]
    simp [temp, show (1 + max u 0)⁻¹ = x u from rfl]
    rw [max_eq_right (by linarith [x_bound u])]
    unfold high; ring
  have hn (d u : ℝ) : (Sector.rearSide d u).Nonempty := Finset.insert_nonempty ..
  rw [Sector.rear,topTemp_insert ((hn ..).mono Finset.subset_union_left),
    top_union (hn ..) (hn ..),e,e,temp_up,one_mul,neg_one_mul]

theorem top_down (I : Sector) (s : ℝ) :
    topTemp (I.rear.image (-·)) s = max 1 (max (low s I.hi) (low (-s) (-I.lo))) := by
  have e (d u : ℝ) : topTemp ((Sector.rearSide d u).image (-·)) s = low (d*s) u := by
    rw [Sector.rearSide,Finset.image_insert,Finset.image_singleton,topTemp_pair,temp_neg,temp_neg]
    simp [temp, show (1 + max u 0)⁻¹ = x u from rfl]
    rw [max_eq_left (by linarith [x_bound u])]
    unfold low; ring
  have hn (d u : ℝ) : ((Sector.rearSide d u).image (-·)).Nonempty :=
    Finset.Nonempty.image (Finset.insert_nonempty ..) _
  rw [Sector.rear, Finset.image_insert, Finset.image_union,
    topTemp_insert ((hn ..).mono Finset.subset_union_left),
    top_union (hn ..) (hn ..),e,e,temp_neg,temp_up,neg_neg,one_mul,neg_one_mul]

theorem packed {c u u' v v' : ℝ} (h : u ≤ max c u') (k : v ≤ max c v') :
    max c (max u v) ≤ max c (max u' v') :=
  max_le (le_max_left ..) (max_le
    (h.trans (max_le_max le_rfl (le_max_left ..)))
    (k.trans (max_le_max le_rfl (le_max_right ..))))

/-- Nested sectors: the larger sector's rear sites add no width to
the smaller sector's rear sites. -/
theorem width_tail_union (hr : 0 ≤ r) (h : I ≤ J) :
    Flat.width (tail I r ∪ tail J r) = Flat.width (tail I r) := by
  obtain ⟨l,u⟩ := Sector.le_iff.mp h
  have v := neg_le_neg l
  have e : topTemp (tail I r ∪ tail J r) = topTemp (tail I r) := by
    funext s
    rw [top_union (tail_ne ..) (tail_ne ..)]
    apply max_eq_left
    rw [tail,tail,top_smul hr (rear_ne J),top_smul hr (rear_ne I),top_up,top_up]
    exact mul_le_mul_of_nonneg_left (packed (high_le u _) (high_le v _)) hr
  have e' : topTemp ((tail I r ∪ tail J r).image (-·)) =
      topTemp ((tail I r).image (-·)) := by
    funext s
    rw [Finset.image_union, top_union ((tail_ne ..).image _) ((tail_ne ..).image _)]
    apply max_eq_left
    rw [neg_tail,neg_tail,top_smul hr ((rear_ne J).image _),top_smul hr ((rear_ne I).image _),
      top_down,top_down]
    exact mul_le_mul_of_nonneg_left (packed (low_le u _) (low_le v _)) hr
  rw [width_eq_integral_add,width_eq_integral_add,e,e']

/-! ### Width increment -/

theorem sign_up (I : Sector) : ∀ᵐ s ∂slopeVol,
    (s ∈ I → topTemp I.rear s < 0) ∧ (s ∉ I → 0 < topTemp I.rear s) := by
  have k (u : ℝ) : ∀ᵐ s ∂slopeVol, s ≠ u := by simp [ae_iff]
  filter_upwards [k I.lo,k I.hi] with s l u
  rw [top_up]
  unfold high
  constructor
  · rintro ⟨hl,hu⟩
    exact max_lt (by norm_num) (max_lt
      (mul_neg_of_neg_of_pos (sub_neg.mpr (hu.lt_of_ne u)) (xpos _))
      (mul_neg_of_neg_of_pos (sub_neg.mpr (neg_lt_neg (hl.lt_of_ne l.symm))) (xpos _)))
  · intro h
    refine lt_max_of_lt_right ?_
    by_cases hl : I.lo ≤ s
    · exact lt_max_of_lt_left (mul_pos (sub_pos.mpr (lt_of_not_ge (fun e => h ⟨hl,e⟩))) (xpos _))
    · exact lt_max_of_lt_right (mul_pos (sub_pos.mpr (neg_lt_neg (lt_of_not_ge hl))) (xpos _))

theorem top_limit {B : Finset Plane} (hs : S.Nonempty) (ht : T.Nonempty)
    (hb : B.Nonempty) {W : Set ℝ} (hw : MeasurableSet W)
    (h : ∀ᵐ s ∂slopeVol, (s ∈ W → topTemp B s < 0) ∧ (s ∉ W → 0 < topTemp B s)) :
    Tendsto (fun r : ℝ =>
        (∫ s, topTemp (S ∪ B.image (r • ·)) s ∂slopeVol) -
        (∫ s, topTemp (T ∪ B.image (r • ·)) s ∂slopeVol))
      atTop (𝓝 ((∫ s in W, topTemp S s ∂slopeVol) - ∫ s in W, topTemp T s ∂slopeVol)) := by
  rw [← integral_sub (integrable_topTemp S).restrict (integrable_topTemp T).restrict,
    ← integral_indicator hw]
  simp_rw [← integral_sub (integrable_topTemp _) (integrable_topTemp _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => |topTemp S s - topTemp T s|)
    (.of_forall fun r => ((integrable_topTemp _).sub (integrable_topTemp _)).aestronglyMeasurable)
    ?_ ((integrable_topTemp S).sub (integrable_topTemp T)).abs ?_
  · refine .of_forall fun r => .of_forall fun s => ?_
    rw [Real.norm_eq_abs,top_union hs (hb.image _), top_union ht (hb.image _)]
    exact abs_max_sub_max_le_abs ..
  · filter_upwards [h] with s k
    simp only [top_union hs (hb.image _), top_union ht (hb.image _)]
    refine tendsto_const_nhds.congr' ?_
    have hr : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
    by_cases hmem : s ∈ W
    · rw [Set.indicator_of_mem hmem]
      have hr := hr.atTop_mul_const_of_neg (k.1 hmem)
      filter_upwards [eventually_ge_atTop 0, hr.eventually_le_atBot (topTemp S s),
        hr.eventually_le_atBot (topTemp T s)] with r hr h₁ h₂
      rw [top_smul hr hb,max_eq_left h₁,max_eq_left h₂]
    · rw [Set.indicator_of_notMem hmem]
      have hr := hr.atTop_mul_const (k.2 hmem)
      filter_upwards [eventually_ge_atTop 0, hr.eventually_ge_atTop (topTemp S s),
        hr.eventually_ge_atTop (topTemp T s)] with r hr h₁ h₂
      rw [top_smul hr hb,max_eq_right h₁,max_eq_right h₂,sub_self]

theorem width_tail_sub (I : Sector) (hs : S.Nonempty) (ht : T.Nonempty) :
    Tendsto (fun r => Flat.width (S ∪ tail I r) - Flat.width (T ∪ tail I r))
      atTop (𝓝 (I.w S - I.w T)) := by
  have k : ∀ᵐ s ∂slopeVol, (s ∈ (∅ : Set ℝ) → topTemp (I.rear.image (-·)) s < 0) ∧
      (s ∉ (∅ : Set ℝ) → 0 < topTemp (I.rear.image (-·)) s) := by
    refine .of_forall fun s => ⟨fun h => h.elim,fun _ => ?_⟩
    rw [top_down]
    exact lt_max_of_lt_left one_pos
  have h := (top_limit hs ht (rear_ne I) I.measurableSet (sign_up I)).add
    (top_limit (hs.image (-·)) (ht.image (-·)) ((rear_ne I).image _) MeasurableSet.empty k)
  rw [setIntegral_empty,setIntegral_empty,sub_zero,add_zero] at h
  refine h.congr (fun r => ?_)
  rw [width_eq_integral_add,width_eq_integral_add,Finset.image_union,Finset.image_union,
    neg_tail,add_sub_add_comm]
  rfl

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Back
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y Z : Type}

theorem Holds.trans {b c d : Body L X} (h : Holds b c) (k : Holds c d) : Holds b d :=
  h.mono ((le_add_of_nonneg_left c.nonneg).trans k)

/-- Add several increments successively. The hypothesis allows an extra summand
during each increase (e.g., already includes earlier increments). -/
theorem price_add_sum {M : Type*} [AddCommMonoid M] (price : M → ℝ)
    (b : M) {ι : Type*} [Fintype ι] {v : ι → M} {d : ι → ℝ}
    (h : ∀ i c, price (b+c + v i) ≤ price (b+c) + d i) :
    price (b + ∑ i, v i) ≤ price b + ∑ i, d i := by
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (v i),← add_assoc,
      add_comm (d i),← add_assoc]
    exact (h i _).trans (add_le_add ih le_rfl)

theorem price_free_sum {M : Type*} [AddCommMonoid M] (price : M → ℝ)
    (b : M) {ι : Type*} [Fintype ι] {v : ι → M}
    (h : ∀ i c, price (b+c + v i) ≤ price (b+c)) :
    price (b + ∑ i, v i) ≤ price b := by
  simpa using price_add_sum price b (v := v) (d := fun _ => 0)
    (fun i c => by simpa using h i c)

theorem taps_le_sum [Finite X] {ι : Type} [Fintype ι] {Z : ι → Type} {f : X → Y}
    (g : ∀ i, X → Z i) (h : ∀ x y, (∀ i, g i x = g i y) → f x = f y) (S : Finset Plane) :
    taps L S f ≤ ∑ i, taps L S (g i) := by
  simp only [taps, ← view_join]
  exact view_mono L (fun _ _ _ k ha => h _ _ (fun i => k i ha))

abbrev coord (R : Rows X) (i : R.ι) (x : X) := R.equiv x i

variable [Finite X]

theorem back_sum (L : PriceModel) (R : Rows X) (r : ℝ) :
    view L (R.backs r) = ∑ i, taps L (tail (R.tag i) r) (coord R i) := by
  rw [Rows.backs,← map_view,view_join,sum_map]
  exact Finset.sum_congr rfl (fun _ _ => map_taps ..)

theorem holds_back (L : PriceModel) (R : Rows X) (r : ℝ) (i : R.ι) :
    Holds (view L (R.backs r)) (taps L (tail (R.tag i) r) (coord R i)) := by
  rw [back_sum]
  exact Holds.in_sum (v := fun i => taps L (tail (R.tag i) r) (coord R i)) (i := i)
    holds_taps (Finset.mem_univ i)

variable [Nonempty X]

/-- Exact price of full taps with backs. -/
theorem ord_backed_taps (L : PriceModel) (R : Rows X) (S : Finset Plane) (r : ℝ) :
    ((taps L S id).backed R r).ord =
      ∑ i, Flat.width (S ∪ tail (R.tag i) r) * Real.log (Nat.card (R.α i)) := by
  let T i := S ∪ tail (R.tag i) r
  let c i := taps L (T i) (id : R.α i → _)
  have ht i : (T i).Nonempty := (tail_ne ..).mono Finset.subset_union_right
  have he : (taps L S id).backed R r =
      (∑ i, (c i).comap (fun x : ∀ i, R.α i => x i)).comap R.equiv := by
    rw [backed,taps_split (coord R) (f := id) (fun x y =>
      R.equiv.injective.eq_iff.symm.trans funext_iff),
      back_sum, ← Finset.sum_add_distrib, comap_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← taps_union,comap_comap]
    simp only [c,comap_taps]; rfl
  rw [he,ord_equiv,ord_pi (b := c) (fun i => sep_taps (ht i))]
  exact Finset.sum_congr rfl (fun i _ => ord_taps _ _ (ht i))

theorem ord_std (L : PriceModel) (R : Rows X) {r : ℝ} (hr : 0 ≤ r) :
    ((tap L 0 id).backed R r).ord = r * R.base := by
  rw [← taps_singleton,ord_backed_taps,Rows.base,Finset.mul_sum]
  simp only [Finset.singleton_union,width_zero_tail hr,mul_assoc]

section
variable {b : Body L X} [Finite Y] {R : Rows Y} {r : ℝ}

/-- A typed rear tap is free with backs, retaining this freedom
under arbitrary assignment change and additions. -/
theorem free_rear {f : X → Y} (hr : 0 ≤ r) (hb : b.Sep)
    (h : Holds b ((view L (R.backs r)).comap f))
    {I : Sector} {g : Y → Z} (hg : R.env.Typed I g) :
    (b + taps L (tail I r) (g ∘ f)).ord ≤ b.ord := by
  let v (i : {i // R.tag i ≤ I}) := coord R i ∘ f
  refine (ord_mono (hb.add_right _) (add_le_add le_rfl
    (taps_le_sum v (fun _ _ k => hg (fun i hi => k ⟨i,hi⟩)) _))).trans ?_
  refine price_free_sum ord b (fun i c => ?_)
  have k := (h.trans ((holds_back L R r i).comap f)).right c
  rw [comap_taps] at k
  simpa [width_tail_union hr i.2,v] using
    ord_taps_image (hb.add_right c) (tail_ne ..) k (tail I r)
end

variable [Finite Y] [Nonempty Y] {R : Rows X} {R' : Rows Y}
variable {e : X ≃ Y} {r : ℝ}

omit [Nonempty Y] in
theorem le_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    (b.backed R' r).ord ≤ ((b.comap e).backed R r).ord := by
  let c := (b.comap e).backed R r
  let d := (view L (R'.backs r)).comap e
  have hle : (b.backed R' r).comap e ≤ c + d := by
    rw [backed,comap_add]; exact add_le_add (le_add ..) le_rfl
  rw [← ord_equiv (b.backed R' r) e]
  refine (ord_mono ((sep_backed ..).comap e.injective) hle).trans ?_
  simp only [d,back_sum,comap_sum,comap_taps]
  refine price_free_sum ord c (fun i s => ?_)
  have hc : c.Sep := sep_backed ..
  have h : Holds (c+s) ((view L (R.backs r)).comap id) := by
    rw [comap_id]
    exact (holds_view.left _).right s
  have hg : R.env.Typed (R'.tag i) (coord R' i ∘ e) :=
    fun _ _ k => he.local k i le_rfl
  simpa only [Function.comp_id] using free_rear hr (hc.add_right s) h hg

theorem ord_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    ((b.comap e).backed R r).ord = (b.backed R' r).ord := by
  refine le_antisymm ?_ (le_iso he b hr)
  simpa using le_iso he.symm (b.comap e) hr

/-- The stage at scale r. -/
@[expose] def stage (b : Body L X) (R : Rows X) (r : ℝ) :=
  (b.backed R r).ord - r * R.base

theorem stage_iso (he : R.env.IsIso R'.env e) (b : Body L Y) (hr : 0 ≤ r) :
    stage (b.comap e) R r = stage b R' r := by
  have ee : (tap L 0 id).comap e = tap L 0 id := by
    rw [comap_tap,Function.id_comp,← taps_singleton,← taps_singleton]
    exact taps_congr (fun _ _ => e.injective.eq_iff)
  rw [stage,stage, ord_iso he b hr, ← ord_std L R hr, ← ee,
    ord_iso he _ hr, ord_std _ _ hr]

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Convexity
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open Body OAI.NumberTheory.ExtendedRiemannHypothesis Filter
open scoped Classical Topology

/-- Convex function bounded above far right. -/
theorem antitone_of_convex_bdd {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hb : atTop.IsBoundedUnder (· ≤ ·) f) : Antitone f := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  obtain ⟨M,hM⟩ := hb
  change ∀ᶠ z in atTop, f z ≤ M at hM
  have hinf : Tendsto (fun z : ℝ => z-y) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hq : (f y - f x)/(y-x) ≤ 0 := by
    apply ge_of_tendsto ((tendsto_const_nhds (x := M - f y)).div_atTop hinf)
    filter_upwards [hM, eventually_gt_atTop y] with z hz hyz
    exact (hf.slope_mono_adjacent trivial trivial h hyz).trans <|
      div_le_div_of_nonneg_right (sub_le_sub_right hz _) (sub_nonneg.mpr hyz.le)
  rwa [div_le_iff₀ (sub_pos.mpr h), zero_mul, sub_nonpos] at hq

variable {X Y : Type} [Finite X]

theorem Body.taps_eq_sum (L : PriceModel) (s : Finset Plane) (f : X → Y) :
    taps L s f = ∑ a ∈ s, tap L a f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.sum_insert h, ← Finset.singleton_union, taps_union, taps_singleton, ih]

theorem Rows.view_backs (L : PriceModel) (R : Rows X) (r : ℝ) :
    view L (R.backs r) =
      ∑ i, ∑ a ∈ (R.tag i).rear, tap L (r • a) (fun x => R.equiv x i) := by
  unfold backs
  rw [← map_view, view_join, sum_map]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Body.taps, Body.taps_eq_sum, sum_map]
  simp only [map_tap]

variable {L : PriceModel}

theorem Body.slide_backed (b : Body L X) (R : Rows X) (t x y : ℝ) :
    Slide t (b.backed R x) (b.backed R y) (b.backed R ((1-t)*x + t*y)) := by
  simp only [backed, Rows.view_backs]
  refine .add (.refl _) (slide_sum _ (fun i _ => slide_sum _ (fun a _ => ?_)))
  rw [add_smul, mul_smul, mul_smul]
  exact slide_tap ..

theorem Body.stage_convex_of_slide (b : Body L X) (R : Rows X)
    (h : ∀ {t} {b₀ b₁ bm : Body L X}, Slide t b₀ b₁ bm → t ∈ Set.Icc 0 1 →
      b₀.Sep → b₁.Sep → bm.Sep → bm.ord ≤ (1-t) * b₀.ord + t * b₁.ord) :
    ConvexOn ℝ Set.univ (fun r => (b.backed R r).ord - r * R.base) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht he
  have hst : s = 1-t := by linarith only [he]
  subst s
  dsimp only [smul_eq_mul]
  refine (sub_le_sub_right (h (b.slide_backed R t x y) ⟨ht,by linarith only [hs]⟩
    (sep_backed ..) (sep_backed ..) (sep_backed ..)) _).trans ?_
  exact le_of_eq (by ring)

end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Limit
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Topology
variable {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X]
variable {b c : Body L X}

/-- The corrected stage is convex and bounded above on the positive ray,
so it is antitone. -/
theorem stage_anti (R : Rows X) (b : Body L X) : Antitone (stage b R) := by
  have hc : ConvexOn ℝ Set.univ (stage b R) :=
    b.stage_convex_of_slide R (fun h ht _ _ _ => slide_ord h ht)
  obtain ⟨d,hd⟩ := exists_frame (sep_tap 0) b
  refine antitone_of_convex_bdd hc ⟨d, ?_⟩
  change ∀ᶠ r in atTop, stage b R r ≤ d
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [stage, ← ord_std L R hr, sub_le_iff_le_add']
  exact hd.stage R r

/-- Rear formula with actual limit in every presentation. -/
theorem tendsto_cost (R : Rows X) (hb : b.Sep) :
    Tendsto (stage b R) atTop (𝓝 (b.cost R.env)) := by
  obtain ⟨d,hd⟩ := exists_frame hb (tap L 0 id)
  have ha := stage_anti R b
  have hbd : BddBelow (Set.range (stage b R)) := by
    refine ⟨-d, ?_⟩
    rintro _ ⟨r,rfl⟩
    refine le_trans ?_ (ha (le_max_left r 0))
    rw [stage, ← ord_std L R (le_max_right r 0), neg_le_sub_iff_le_add]
    exact hd.stage R _
  have h := tendsto_atTop_ciInf ha hbd
  have he : R.env.IsIso R.env.rows.env (.refl X) := by
    rw [Env.rows_env]; exact fun _ _ _ => Iff.rfl
  have k : stage b R =ᶠ[atTop] stage b R.env.rows := by
    filter_upwards [eventually_ge_atTop 0] with r hr
    simpa using stage_iso he b hr
  have eq : b.cost R.env = ⨅ r, stage b R r := (h.congr' k).limUnder_eq
  rwa [eq]

theorem cost_le_stage (R : Rows X) (hb : b.Sep) (r : ℝ) :
    b.cost R.env ≤ stage b R r :=
  le_of_tendsto (tendsto_cost R hb) ((eventually_ge_atTop r).mono (fun _ h => stage_anti R b h))

theorem cost_iso [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {e : X ≃ Y} {b : Body L Y} (he : A.IsIso B e) (hb : b.Sep) :
    (b.comap e).cost A = b.cost B := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨R',rfl⟩ := B.rows_exists
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_cost R (hb.comap e.injective))
    (tendsto_cost R' hb) ?_
  exact (eventually_ge_atTop 0).mono (fun _ => stage_iso he b)

theorem tendsto_delta (R : Rows X) (hb : b.Sep) (hc : c.Sep) :
    Tendsto (fun r => (b.backed R r).ord - (c.backed R r).ord)
      atTop (𝓝 (b.cost R.env - c.cost R.env)) := by
  simpa only [stage, sub_sub_sub_cancel_right] using (tendsto_cost R hb).sub (tendsto_cost R hc)

theorem cost_mono (A : Env X) (hb : b.Sep) (hc : c.Sep) (h : b ≤ c) :
    b.cost A ≤ c.cost A := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  exact le_of_tendsto_of_tendsto' (tendsto_cost R hb) (tendsto_cost R hc) fun r =>
    sub_le_sub_right (ord_mono (sep_backed ..) (add_le_add h le_rfl)) _

theorem cost_slide {t : ℝ} {b₀ b₁ bm : Body L X}
    (A : Env X) (h : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1)
    (h₀ : b₀.Sep) (h₁ : b₁.Sep) (hm : bm.Sep) :
    bm.cost A ≤ (1-t) * b₀.cost A + t * b₁.cost A := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  refine le_of_tendsto_of_tendsto' (tendsto_cost R hm)
    (((tendsto_cost R h₀).const_mul _).add ((tendsto_cost R h₁).const_mul _)) (fun r => ?_)
  simp only [stage, backed]
  linear_combination slide_ord (h.add (.refl (view L (R.backs r)))) ht

theorem cost_taps (L : PriceModel) (R : Rows X) {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S id).cost R.env = ∑ i, (R.tag i).w S * Real.log (Nat.card (R.α i)) := by
  apply tendsto_nhds_unique (tendsto_cost R (sep_taps hs))
  have h := tendsto_finsetSum Finset.univ (fun i _ =>
    (width_tail_sub (R.tag i) hs (Finset.singleton_nonempty 0)).mul_const
      (Real.log (Nat.card (R.α i))))
  simp only [Sector.w_singleton,Sector.dot_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [stage,ord_backed_taps, ← ord_std L R hr, ← taps_singleton,ord_backed_taps]
  simp only [sub_mul,Finset.sum_sub_distrib]

theorem cost_atom (L : PriceModel) (X : Type) [Finite X] [Nonempty X] (I : Sector)
    {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S id).cost (.atom I X) = I.w S * Real.log (Nat.card X) := by
  rw [← Rows.env_atom,cost_taps L _ hs]
  simp [Rows.atom]
  convert one_mul _ using 2
  all_goals try with_reducible_and_instances rfl
  exact_mod_cast Fintype.card_unique (α := Unit)

theorem cost_tap (L : PriceModel) (R : Rows X) (a : Plane) :
    (tap L a id).cost R.env = R.drift a := by
  simpa [Rows.drift] using cost_taps L R (Finset.singleton_nonempty a)

theorem cost_tap_zero (L : PriceModel) (A : Env X) :
    (tap L 0 id).cost A = 0 := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  simp [cost_tap, Rows.drift]

theorem drift (L : PriceModel) (R : Rows X) (a : Plane) :
    R.env.drift a = R.drift a := by
  rw [Env.drift, ← cost_tap L, Env.rows_env, cost_tap]

/-! ### Translation -/

theorem cost_shift_le (R : Rows X) (hb : b.Sep) (a : Plane) :
    (b.shift a).cost R.env ≤ b.cost R.env + R.drift a := by
  let F (x : ℝ) := (b.shift (x • a)).cost R.env
  have hc : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ s t hs ht e
    have : s = 1-t := by linarith
    subst s
    simp only [smul_eq_mul,F,add_smul,mul_smul]
    exact cost_slide _ ((Slide.refl b).shift _ _) ⟨ht,by linarith⟩
      (hb.shift _) (hb.shift _) (hb.shift _)
  have hc' : ConvexOn ℝ Set.univ (fun x => F x - x * R.drift a) := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy s t hs ht e
    refine (sub_le_sub_right (hc.2 hx hy hs ht e) _).trans_eq ?_
    simp only [smul_eq_mul] <;> ring
  obtain ⟨d,hd⟩ := exists_frame (sep_tap 0) b
  have hbound (x : ℝ) : F x - x * R.drift a ≤ d := by
    have h := frame_shift hd (x • a)
    rw [shift_tap,zero_add] at h
    have e : (tap L (x • a) id).cost R.env = x * R.drift a := by
      simp only [cost_tap,Rows.drift,Sector.dot_smul,mul_assoc,Finset.mul_sum]
    rw [← e]
    exact le_of_tendsto (tendsto_delta R (hb.shift _) (sep_tap _))
      (.of_forall fun r => sub_le_iff_le_add'.mpr (h.stage R r))
  have ha := antitone_of_convex_bdd hc' ⟨d,show ∀ᶠ x in atTop, F x - x * R.drift a ≤ d from
    .of_forall hbound⟩ zero_le_one
  simpa [F, sub_le_iff_le_add] using ha

theorem cost_shift (A : Env X) (hb : b.Sep) (a : Plane) :
    (b.shift a).cost A = b.cost A + A.drift a := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  rw [drift L]
  refine le_antisymm (cost_shift_le R hb a) ?_
  have h := cost_shift_le R (hb.shift a) (-a)
  have hn : R.drift (-a) = -R.drift a := by simp [Rows.drift,Sector.dot_neg]
  simpa [hn, ← sub_eq_add_neg, le_sub_iff_add_le] using h

/-! ### Products -/

theorem cost_prod [Finite Y] [Nonempty Y] {c : Body L Y}
    (A : Env X) (B : Env Y) (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).cost (A.prod B) = b.cost A + c.cost B := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨S,rfl⟩ := B.rows_exists
  rw [← Rows.env_prod]
  refine tendsto_nhds_unique (tendsto_cost _ (hb.prod hc))
    (((tendsto_cost R hb).add (tendsto_cost S hc)).congr ?_)
  intro r
  have he : (b.comap Prod.fst + c.comap Prod.snd).backed (R.prod S) r =
      (b.backed R r).comap Prod.fst + (c.backed S r).comap Prod.snd := by
    rw [backed,backed,backed,comap_add,comap_add,add_add_add_comm (b.comap Prod.fst),
      back_sum,back_sum,back_sum]
    simp only [comap_sum,comap_taps]
    apply congrArg
    exact Fintype.sum_sum_type (α₁ := R.ι) (α₂ := S.ι) _
  have hbase : (R.prod S).base = R.base + S.base := by
    exact Fintype.sum_sum_type (α₁ := R.ι) (α₂ := S.ι) _
  rw [stage,stage,stage,he,ord_prod (sep_backed ..) (sep_backed ..),
    hbase,mul_add,add_sub_add_comm]

theorem backed_pi {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, Finite (X i)]
    (R : ∀ i, Rows (X i)) (b : ∀ i, Body L (X i)) (r : ℝ) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).backed (Rows.pi R) r =
      ∑ i, ((b i).backed (R i) r).comap (fun x => x i) := by
  simp only [backed,comap_add,Finset.sum_add_distrib,back_sum,comap_sum,comap_taps]
  apply congrArg
  exact Fintype.sum_sigma (α := fun i => (R i).ι) _

theorem cost_pi {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (A : ∀ i, Env (X i)) (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).cost (.pi A)
      = ∑ i, (b i).cost (A i) := by
  let R i := (A i).rows
  rw [show A = fun i => (R i).env from funext fun i => (A i).rows_env.symm, ← Rows.env_pi]
  refine tendsto_nhds_unique (tendsto_cost _ (sep_pi hb))
    ((tendsto_finsetSum Finset.univ (fun i _ => tendsto_cost (R i) (hb i))).congr ?_)
  intro r
  have hbase : (Rows.pi R).base = ∑ i, (R i).base := by
    exact Fintype.sum_sigma (α := fun i => (R i).ι) _
  simp only [stage,backed_pi,ord_pi (fun i => (b i).sep_backed (R i) r),Finset.sum_sub_distrib,
    hbase,Finset.mul_sum]

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Projection
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y Z : Type} {b c : Body L X}

/-- Body on words. -/
@[expose] def power (b : Body L X) (n : ℕ) : Body L (Fin n → X) :=
  ∑ i, b.comap (fun x => x i)

theorem batch_power (b : Body L X) {n : ℕ} (s : Finset (Fin n → X)) :
    b.batch s = (power b n).comap Subtype.val := by
  simp only [power,batch,comap_sum,comap_comap,Function.comp_def]

theorem frame_power {d : ℝ} (h : b.FrameLE c d) (n : ℕ) :
    (power b n).FrameLE (power c n) (n*d) := by
  simpa [power] using frame_sum Finset.univ
    (fun (i : Fin n) _ => h.comap (fun x : Fin n → X => x i))

abbrev word (f : X → Y) (n : ℕ) (x : Fin n → X) := f ∘ x

abbrev words (R : Rows X) (n : ℕ) := Rows.pi (fun _ : Fin n => R)

variable [Finite X]

theorem power_taps (L : PriceModel) (S : Finset Plane) (f : X → Y) (n : ℕ) :
    power (taps L S f) n = taps L S (word f n) := by
  simp only [power,comap_taps]
  exact (taps_split _ (fun _ _ => funext_iff)).symm

theorem power_tap (L : PriceModel) (X : Type) [Finite X] (p : Plane) (n : ℕ) :
    power (tap L p (id : X → X)) n = tap L p id := by
  rw [← taps_singleton, power_taps,taps_singleton]
  rfl

theorem power_backed (b : Body L X) (R : Rows X) (r : ℝ) (n : ℕ) :
    power (b.backed R r) n = (power b n).backed (words R n) r :=
  (backed_pi ..).symm

theorem holds_common (L : PriceModel) (R : Rows X) (r : ℝ) :
    Holds (view L (R.backs r)) (tap L (up (-r)) id) :=
  holds_view.mono (view_mono _ (R.backs_has r).copy_le)

theorem full_gen (a : Plane) :
    (tap L a (id : X → X)).Gen (Fam.basis (.atom a X) id) :=
  view_gen_basis _ _ _ _ (by ext; simp)

variable [Nonempty X]

theorem ord_power (hb : b.Sep) (n : ℕ) : (power b n).ord = n * b.ord := by
  rw [power, ord_pi (fun _ => hb)]; simp

theorem partition {t : Fam L.K X} (hb : b.Sep) (ht : b.Gen t)
    {U : Finset Plane} (hu : U.Nonempty) (hl : t.lay.supp ⊆ U)
    {J : Type} [Fintype J] (c : X → J) :
    ∃ (j : J) (s : Finset X), s.Nonempty ∧ (∀ x ∈ s, c x = j) ∧
      b.ord ≤ (b.comap (Subtype.val : s → X)).ord + Flat.width U * Real.log (Fintype.card J) := by
  let := Fintype.ofFinite X
  let s (j : J) := Finset.univ.filter (fun x => c x = j)
  let T (j : J) : t.idx → L.K := (t.comap (Subtype.val : s j → X)).total
  have es : ∑ j, T j = t.total := by
    funext i
    rw [Finset.sum_apply,Fam.total_apply,← Finset.sum_fiberwise _ c]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact (Fam.total_apply ..).trans ((s j).sum_attach (fun x => t.coeff x i))
  obtain ⟨j,hn,h⟩ := L.price.exists_term_real hu hl (T := T)
    (by rw [es]; exact total_ne_zero ht hb)
  refine ⟨j,s j,?_,fun x hx => (Finset.mem_filter.mp hx).2,?_⟩
  · by_contra k
    have : IsEmpty (s j) := ⟨fun x => k ⟨x,x.2⟩⟩
    exact hn (funext fun i => (Fam.total_apply ..).trans (Fintype.sum_empty ..))
  · rw [ord_eq ht,ord_eq (ht.comap _)]
    rw [es] at h; exact h

/-- With boundedly many colors on words of each length, some nonempty
monochromatic projection retains essentially full price. -/
theorem monochromatic {J : Type} [Fintype J] (hb : b.Sep)
    (c : ∀ n, (Fin n → X) → J) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (s : Finset (Fin n → X)) (j : J), 0 < n ∧ s.Nonempty ∧ (∀ w ∈ s, c n w = j) ∧
      n * (b.ord - ε) ≤ (b.batch s).ord := by
  let U := insert 0 b.out.lay.finite_supp.toFinset
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (Flat.width U * Real.log (Fintype.card J) / ε))
  obtain ⟨hn,hcost⟩ := max_lt_iff.mp hn
  have hgen := gen_sum (fun (i : Fin n) => b.out_gen.comap (fun x : Fin n → X => x i))
  obtain ⟨j,s,hs,hj,h⟩ := partition (b := power b n) (sep_pi (fun _ => hb)) hgen
    (U := U) (Finset.insert_nonempty ..) ((b.out.lay.supp_pow n).trans (by simp [U])) (c n)
  rw [ord_power hb,← batch_power] at h
  refine ⟨n,s,j,Nat.cast_pos.mp hn,hs,hj,?_⟩
  linear_combination h + ((div_lt_iff₀ hε).mp hcost).le

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Deficit
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

theorem log_rows (R : Rows X) :
    Real.log (Nat.card X) = ∑ i, Real.log (Nat.card (R.α i)) := by
  rw [Nat.card_congr R.equiv, Nat.card_pi,Nat.cast_prod]
  exact Real.log_prod fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne'

/-- For full taps, restricting assignments drops a known amount of price.
This guaranteed drop persists when adding backs, since for each row the
tap upper bound (on the cost of adding the back copies) is sharp with
the unrestricted assignments. -/
theorem deficit_full (L : PriceModel) (R : Rows X)
    {S : Finset Plane} (hs : S.Nonempty) (r : ℝ)
    {e : Y → X} (he : Function.Injective e) :
    Flat.width S * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      ((taps L S id).backed R r).ord - (((taps L S id).backed R r).comap e).ord := by
  let f i := coord R i ∘ e
  let T i := tail (R.tag i) r
  have h (i : R.ι) (c : Body L Y) :
      (taps L S id + c + taps L (T i) (f i)).ord ≤ (taps L S id + c).ord +
        (Flat.width (S ∪ T i) - Flat.width S) * Real.log (Nat.card (R.α i)) :=
    ord_taps_le ((sep_taps hs).add_right _) hs
      ((holds_taps.right c).mono (taps_mono L Finset.Subset.rfl
        (fun _ _ => congrArg (f i)))) _
  have k := price_add_sum ord _ h
  rw [ord_taps L Y hs] at k
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,← log_rows R] at k
  have eq : ((taps L S id).backed R r).comap e =
      taps L S id + ∑ i, taps L (T i) (f i) := by
    have e' : taps L S e = taps L S id := taps_congr (fun _ _ => he.eq_iff)
    simp only [backed,comap_add,back_sum,comap_sum,comap_taps,Function.id_comp,e',T,f]
  rw [eq,ord_backed_taps]
  linear_combination k

theorem deficit_std (L : PriceModel) (R : Rows X) {r : ℝ} (hr : 0 ≤ r)
    {e : Y → X} (he : Function.Injective e) :
    r * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      ((tap L 0 id).backed R r).ord - (((tap L 0 id).backed R r).comap e).ord := by
  have eq : (taps L {0,up (-r)} id).backed R r = (tap L 0 id).backed R r := by
    rw [taps_insert,taps_singleton,backed,add_right_comm]
    exact ((holds_common L R r).left _).eq
  have w : Flat.width {0,up (-r)} = r := by
    rw [Flat.Cap.width_pair]
    simp [up, abs_of_nonneg hr]
  have h := deficit_full L R (Finset.insert_nonempty 0 {up (-r)}) r he
  rwa [w,eq] at h

/-- Conversion to and from the standard body. -/
theorem deficit_frame (R : Rows X) {b : Body L X} {u v : ℝ}
    (h : b.FrameLE (tap L 0 id) u) (k : (tap L 0 id).FrameLE b v)
    {r : ℝ} (hr : 0 ≤ r) {e : Y → X} (he : Function.Injective e) :
    r * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      (b.backed R r).ord - ((b.backed R r).comap e).ord + (u+v) := by
  have p : ((b.backed R r).comap e).ord ≤ (((tap L 0 id).backed R r).comap e).ord + u := by
    rw [backed,backed,comap_add,comap_add,add_comm (b.comap e),add_comm ((tap ..).comap e)]
    exact h _ _ ((sep_view (R.backs_separates r)).comap he)
  linear_combination deficit_std L R hr he + p + k.stage R r

/-- Log-size loss on power batches translates to price loss with coefficient r,
up to an O(n) error uniform in r. -/
theorem deficit {b : Body L X} (R : Rows X) (hb : b.Sep) :
    ∃ K : ℝ, ∀ {r : ℝ}, 0 ≤ r → ∀ {n : ℕ} {s : Finset (Fin n → X)}, s.Nonempty →
      r * (n * Real.log (Nat.card X) - Real.log (Nat.card s)) ≤
      n * (b.backed R r).ord - ((b.backed R r).batch s).ord + n * K := by
  obtain ⟨u,h⟩ := exists_frame (sep_tap 0) b
  obtain ⟨v,k⟩ := exists_frame hb (tap L 0 id)
  refine ⟨u+v,?_⟩
  intro r hr n s hs
  have := hs.to_subtype
  have hn := frame_power h n
  have kn := frame_power k n
  rw [power_tap] at hn kn
  have p := deficit_frame (words R n) hn kn hr
    (Subtype.val_injective (p := (· ∈ s)))
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow,
    ← power_backed,ord_power (sep_backed ..)] at p
  rw [batch_power,mul_add _ u]
  exact p

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Concentration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter
variable {n : ℕ} {X : Type} [Fintype X]

/-- If a collection `Z` of words has cost at most `B` per word,
its log size is bounded in terms of `B` and the single-letter Kraft sum. -/
theorem kraft {Z : Type} [Finite Z] [Nonempty Z]
    {e : Z → Fin n → X} (he : Function.Injective e)
    (c : X → ℝ) {d B : ℝ} (hc : ∑ x, Real.exp (-c x) ≤ Real.exp d)
    (h : ∀ z, ∑ i, c (e z i) ≤ B) :
    Real.log (Nat.card Z) ≤ B + n * d := by
  let := Fintype.ofFinite Z
  let W (w : Fin n → X) := ∏ i, Real.exp (-c (w i))
  have hw : ∑ w, W w ≤ Real.exp d ^ n := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hc n)
    exact le_of_eq (by simpa [W] using
      (Fintype.prod_sum (fun (_ : Fin n) x => Real.exp (-c x))).symm)
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos),Real.exp_add,Real.exp_nat_mul,
    ← div_le_iff₀' (Real.exp_pos B), div_eq_mul_inv,← Real.exp_neg]
  calc
    _ = ∑ _z : Z, Real.exp (-B) := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ z, W (e z) := by
      refine Finset.sum_le_sum (fun z _ => ?_)
      unfold W
      rw [← Real.exp_sum,Finset.sum_neg_distrib]
      exact Real.exp_le_exp.mpr (neg_le_neg (h z))
    _ = ∑ w ∈ Finset.univ.image e, W w := (Finset.sum_image he.injOn).symm
    _ ≤ ∑ w, W w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))
    _ ≤ _ := hw

/-! ### A large color class must have good payoff control -/

def ind (x y : X) : ℝ := if y = x then 1 else 0

def Bad (ε : ℝ) (w : Fin n → X) (x : X) : Prop :=
  n * ((1+ε) / Nat.card X) < ∑ i, ind x (w i)

/-- Color words by one violation, if any. -/
def color (ε : ℝ) (n : ℕ) (w : Fin n → X) : Option X :=
  if h : ∃ x, Bad ε w x then some h.choose else none

variable {ε : ℝ} {w : Fin n → X}

theorem color_bad {x : X} (h : color ε n w = some x) : Bad ε w x := by
  unfold color at h
  split at h
  · rename_i k
    rw [← Option.some.inj h]; exact k.choose_spec
  · contradiction

theorem color_good (h : color ε n w = none)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ i, f (w i) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X) := by
  have hb (x : X) : ¬ Bad ε w x := by
    intro k
    rw [color, dite_eq_left (show ∃ x, Bad ε w x from ⟨_,k⟩)] at h
    contradiction
  calc
    _ = ∑ i, ∑ x, ind x (w i) * f x := by simp [ind]
    _ ≤ ∑ x, n * ((1+ε)/Nat.card X) * f x := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt (hb x)) (hf x)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem small_bad (X : Type) [Fintype X] [Nonempty X] (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (s : Finset (Fin n → X)), s.Nonempty → ∀ x : X,
      (∀ w ∈ s, color ε n w = some x) →
      n * δ ≤ n * Real.log (Nat.card X) - Real.log (Nat.card s) := by
  let N : ℝ := Nat.card X
  have hN : 0 < N := Nat.cast_pos.mpr Nat.card_pos
  let t := Real.log (1+ε)
  have ht : 0 < t := Real.log_pos (by linarith)
  have et : Real.exp t = 1+ε := Real.exp_log (by positivity)
  refine ⟨(t*(1+ε) - ε)/N,div_pos ?_ hN, ?_⟩
  · have h := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne'))
      (Real.exp_pos t)
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,et] at h
    linear_combination h
  intro n s hs x hx
  have := hs.to_subtype
  let c (y : X) := -t * ind x y
  have hc : ∑ y, Real.exp (-c y) ≤ Real.exp (Real.log N + ε/N) := by
    have e (y : X) : Real.exp (-c y) = 1 + (if y = x then ε else 0) := by
      by_cases he : y = x <;> simp [c,ind,he,et]
    have e' : ∑ y, Real.exp (-c y) = N + ε := by
      simp [e,N,Nat.card_eq_fintype_card,Finset.sum_add_distrib]
    rw [e',Real.exp_add,Real.exp_log hN]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε/N)) hN.le
    rwa [mul_add,mul_div_cancel₀ _ hN.ne',mul_one, add_comm] at h
  have hc' (w : s) : ∑ i, c (w.val i) ≤ -t * (n * ((1+ε)/N)) := by
    simp only [c, ← Finset.mul_sum]
    exact mul_le_mul_of_nonpos_left (le_of_lt (color_bad (hx w w.2))) (neg_nonpos.mpr ht.le)
  change (n:ℝ) * _ ≤ n * Real.log N - _
  linear_combination kraft Subtype.val_injective c hc hc'

/-! ### Concentration -/

variable [Nonempty X] {L : PriceModel}

theorem concentration {b : Body L X} (R : Rows X) (hb : b.Sep) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∃ (n : ℕ) (s : Finset (Fin n → X)),
      0 < n ∧ s.Nonempty ∧
      n * ((b.backed R r).ord - ε) ≤ ((b.backed R r).batch s).ord ∧
      ∀ w ∈ s, ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
        ∑ i, f (w i) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X) := by
  obtain ⟨K,hK⟩ := deficit R hb
  obtain ⟨δ,hδ,hbad⟩ := small_bad X hε
  filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop ((K+ε)/δ)] with r hr hlarge
  obtain ⟨n,s,clr,hn,hs,hc,hnear⟩ := monochromatic (b.sep_backed R r) (color ε) hε
  refine ⟨n,s,hn,hs,hnear,?_⟩
  cases clr with
  | none => exact fun w hw => color_good (hc w hw)
  | some x =>
    exfalso
    have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ hδ).mp hlarge)
      (show (0:ℝ) < n from Nat.cast_pos.mpr hn)
    apply lt_irrefl (0:ℝ)
    linear_combination h + mul_le_mul_of_nonneg_left (hbad s hs x hc) hr + hK hr hs + hnear

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Entropy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Topology
variable {L : PriceModel} {X Y Z : Type}
variable {I : Sector} {S : Finset Plane} {f : X → Y}
variable {r : ℝ} {R : Rows X} {b : Body L X} {n : ℕ}

def diff (I : Sector) (S T : Finset Plane) (r : ℝ) :=
  Flat.width (S ∪ T ∪ tail I r) - Flat.width (S ∪ tail I r)

theorem diff_limit (I : Sector) (hs : S.Nonempty) (T : Finset Plane) :
    Tendsto (diff I S T) atTop (𝓝 (I.w (S ∪ T) - I.w S)) :=
  width_tail_sub I (hs.mono Finset.subset_union_left) hs

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Shear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X : Type} [Finite X] [AddCommGroup X]

/-- The shear lets one compare increments when adding a tap at `p`,
without and with backs. -/
theorem incr (b : Body L X) (R : Rows X) (p : Plane) (ε : ℝ)
    (hz : Holds b (tap L 0 id))
    (hshear : (b.comap Prod.fst + b.comap (fun x : X × X => x.1 + x.2)).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε) :
    (b + tap L p id).cost R.env - b.cost R.env ≤
      (b + tap L p id).ord - b.ord + ε := by
  have hb := hz.sep (sep_tap _)
  refine le_of_tendsto (tendsto_delta R (hb.add_right _) hb) (.of_forall fun r => ?_)
  let d := view L (R.backs r)
  have hd : d.Sep := sep_view (R.backs_separates r)
  have m := mixing (b.sep_backed R r) hz id p
  have h := hshear id _ (hd.prod (sep_tap (L := L) (X := X) p))
  rw [comap_id,comap_id] at h
  have e (y : Body L (X × X)) :
      d.comap Prod.fst + (tap L p id).comap Prod.snd + (b.comap Prod.fst + y) =
      (b.backed R r).comap Prod.fst + y + (tap L p id).comap Prod.snd := by
    rw [show b.backed R r = b+d from rfl,comap_add]; ac_rfl
  rw [e,e, add_assoc _ (b.comap Prod.snd), ← comap_add,
    ord_prod (b.sep_backed R r) (hb.add_right _), comap_tap,Function.id_comp] at h
  have k := m.trans h
  rw [backed, add_right_comm, ← backed]
  linear_combination k

theorem cost_ge_ord (b : Body L X) (I : Sector) (p : Plane) (ε : ℝ)
    (hzero : b + tap L 0 id ≤ b)
    (hle : b ≤ tap L 0 id + tap L p id)
    (hshear : (b.comap Prod.fst + b.comap (fun x : X × X => x.1 + x.2)).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε) :
    b.ord ≤ b.cost (.atom I X) +
      (dist 0 p - I.w {0, p}) * Real.log (Nat.card X) + ε := by
  have he : b + tap L p id = taps L {0,p} id := by
    rw [taps_insert,taps_singleton]
    refine le_antisymm ?_ (add_le_add ((le_add_of_nonneg_left b.nonneg).trans hzero) le_rfl)
    refine (add_le_add hle le_rfl).trans ?_
    rw [add_assoc,tap_add_self]
  have hs : ({0,p} : Finset Plane).Nonempty := Finset.insert_nonempty ..
  have h := incr b (Rows.atom I X) p ε hzero hshear
  rw [he,Rows.env_atom,cost_atom L X I hs, ord_taps L X hs,Flat.Cap.width_pair] at h
  linear_combination h

end OAI.NumberTheory.Beal.Cone.Proof
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Sector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cone.Sector

/-- Sectors with disjoint interiors. -/
def Apart (I J : Sector) : Prop :=
  I.hi ≤ J.lo ∨ J.hi ≤ I.lo

/-- Split I into J followed by K. -/
def Split (I J K : Sector) : Prop :=
  I.lo = J.lo ∧ J.hi = K.lo ∧ K.hi = I.hi

/-- Partition of I in a finite set of sectors. -/
structure Partition (I : Sector) (p : Finset Sector) : Prop where
  le : ∀ ⦃J⦄, J ∈ p → J ≤ I
  apart : ∀ ⦃J⦄, J ∈ p → ∀ ⦃K⦄, K ∈ p → J ≠ K → J.Apart K
  cover : ∀ r ∈ I, ∃ J ∈ p, r ∈ J

variable {I J K : Sector}

theorem Apart.symm (h : I.Apart J) : J.Apart I := or_comm.mp h

theorem Split.left_le (h : I.Split J K) : J ≤ I :=
  le_iff.mpr ⟨h.1.le, h.2.1.le.trans (K.lt.le.trans h.2.2.le)⟩

theorem Split.right_le (h : I.Split J K) : K ≤ I :=
  le_iff.mpr ⟨h.1.le.trans (J.lt.le.trans h.2.1.le), h.2.2.le⟩

end OAI.NumberTheory.Beal.Cone.Sector
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Partition
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.Env.atom_rel _root_.OAI.NumberTheory.Beal.Cone.Env.local_atom _root_.OAI.NumberTheory.Beal.Cone.Env.pi_rel _root_.OAI.NumberTheory.Beal.Cone.Env.prod_rel _root_.OAI.NumberTheory.Beal.Cone.Env.rel_refl _root_.OAI.NumberTheory.Beal.Cone.Env.typed_atom _root_.OAI.NumberTheory.Beal.Cone.Rows.env_atom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting sectors

Further properties of sectors and their partitions. In particular:

* `subsector_induction`: the relation of being a subsector generated by
  taking children in a binary split;
* `Partition.induction`: partition induction by splitting off the leftmost
  piece;
* `Partition.width`, `Partition.mass`: sector widths and masses add over
  partitions.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cone.Sector

variable {I J K I' J' : Sector} {p q : Finset Sector}

theorem Apart.mono (h : I.Apart J) (hi : I' ≤ I) (hj : J' ≤ J) :
    I'.Apart J' := by
  rw [le_iff] at hi hj
  exact h.imp (fun l => hi.2.trans (l.trans hj.1)) (fun l => hj.2.trans (l.trans hi.1))

theorem not_apart_self (I : Sector) : ¬I.Apart I := by
  simp [Apart, I.lt]

theorem Apart.not_le (h : I.Apart J) : ¬ I ≤ J :=
  fun hij => not_apart_self I (h.mono le_rfl hij)

theorem Split.mem (h : I.Split J K) (r : ℝ) :
    r ∈ I ↔ r ∈ J ∨ r ∈ K := by
  refine ⟨fun hr => ?_, fun e => e.elim (fun a => h.left_le a) (fun a => h.right_le a)⟩
  rcases le_total r J.hi with h' | h'
  · exact .inl ⟨h.1.ge.trans hr.1, h'⟩
  · exact .inr ⟨h.2.1.ge.trans h', hr.2.trans h.2.2.ge⟩

theorem Split.eq_sup (h : I.Split J K) : I = J ⊔ K := by
  refine le_antisymm ?_ (sup_le h.left_le h.right_le)
  intro r hr
  exact ((h.mem r).mp hr).elim (fun a => (le_sup_left (a := J) (b := K)) a)
    (fun a => (le_sup_right (a := J) (b := K)) a)

theorem split_of_left (hl : I.lo = J.lo) (hh : J.hi < I.hi) :
    ∃ K, I.Split J K :=
  ⟨⟨_,_,hh⟩, hl, rfl, rfl⟩

theorem split_of_right (hl : I.lo < K.lo) (hh : K.hi = I.hi) :
    ∃ J, I.Split J K :=
  ⟨⟨_,_,hl⟩, rfl, rfl, hh⟩

/-- Like Split without regard to order. -/
@[expose] def Bisect (I J K : Sector) : Prop :=
  I.Split J K ∨ I.Split K J

theorem Bisect.symm (h : I.Bisect J K) : I.Bisect K J := or_comm.mp h

theorem Bisect.left_le (h : I.Bisect J K) : J ≤ I :=
  h.elim Split.left_le Split.right_le

theorem Bisect.right_le (h : I.Bisect J K) : K ≤ I :=
  h.symm.left_le

/-- Induction on sectors containing `J`.

In the step adding a sector `K` along a split, we may assume moreover
that any subsector exterior to `J` remains in a single child.
-/
theorem subsector_induction {motive : ∀ I : Sector, J ≤ I → Prop} (h : J ≤ I)
    (self : motive J le_rfl)
    (split : ∀ {I I' K : Sector} (s : I.Bisect I' K) (h : J ≤ I'),
      (∀ U ≤ I, J.Apart U → U ≤ I' ∨ U ≤ K) →
      motive I' h → motive I (h.trans s.left_le)) :
    motive I h := by
  have left : ∀ {I : Sector} (h : J ≤ I), J.hi = I.hi → motive I h := by
    intro I h hh
    rcases (le_iff.mp h).1.eq_or_lt with hl | hl
    · obtain rfl : I = J := Sector.ext hl hh.symm
      exact self
    obtain ⟨K,s⟩ := split_of_right hl hh
    refine split (.inr s) le_rfl ?_ self
    intro U hu ha
    right
    refine le_iff.mpr ⟨s.1.ge.trans (le_iff.mp hu).1, ?_⟩
    rw [s.2.1]
    exact ha.resolve_left (not_le.mpr
      (U.lt.trans_le ((le_iff.mp hu).2.trans hh.ge)))
  rcases (le_iff.mp h).2.eq_or_lt with hh | hh
  · exact left h hh
  let I' : Sector := ⟨I.lo, J.hi, lt_of_le_of_lt (le_iff.mp h).1 J.lt⟩
  have h' : J ≤ I' := le_iff.mpr ⟨(le_iff.mp h).1,le_rfl⟩
  obtain ⟨K,s⟩ := split_of_left (I := I) (J := I') rfl hh
  refine split (.inl s) h' ?_ (left h' rfl)
  intro U hu ha
  rcases ha with a | a
  · exact .inr <| le_iff.mpr ⟨s.2.1.ge.trans a, (le_iff.mp hu).2.trans s.2.2.ge⟩
  · exact .inl <| le_iff.mpr ⟨(le_iff.mp hu).1, a.trans J.lt.le⟩

theorem Split.width (h : I.Split J K) (f : ℝ → ℝ)
    (hf : Continuous f := by fun_prop) :
    I.width f = J.width f + K.width f := by
  rw [h.eq_sup]
  exact width_split J h.2.1 hf

theorem Split.dot (h : I.Split J K) (a : Plane) :
    I.dot a = J.dot a + K.dot a :=
  h.width _ (continuous_temp a)

end OAI.NumberTheory.Beal.Cone.Sector
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Series
attribute [-instance] _root_.OAI.NumberTheory.Beal.Cone.Body.instAdd _root_.OAI.NumberTheory.Beal.Cone.Body.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instIsOrderedAddMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Body.instZero _root_.OAI.NumberTheory.Beal.Cone.Leg.instAdd _root_.OAI.NumberTheory.Beal.Cone.Leg.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Leg.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Leg.instZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι}

/-- An ultralimit laboratory for the reading calculus. -/
structure Series (u : Ultrafilter ι) where
  lab : ι → PriceModel

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Validity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Validity of devices

We allow *approximate* shears in raw probes, and assume the body can
always be made locally from taps.
-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι}

/-- Device hypotheses on a single laboratory with an explicit shear error. -/
structure Good {K : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    (b : Body K X) (ε : ℝ) : Prop where
  sep : b.Sep
  taps : ∃ s, b ≤ Body.taps K s id
  neg : (b.comap (fun x => -x)).FrameLE b ε
  shear :
    (b.comap Prod.fst + b.comap (fun p : X × X => p.1 + p.2)).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε

/-- Valid device sequence: arbitrary positive tolerances attained eventually. -/
@[expose] def Valid (L : Series u) {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (b : ∀ i, Body (L.lab i) (X i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, Good (b i) ε

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SeriesProducts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ}

abbrev Series.pack (L : ι → Series v) : Series (tensor u v) :=
  ⟨fun z => (L z.1).lab z.2⟩

variable {L : ι → Series v}
variable {X : ι → κ → Type}

theorem valid_pack {u : Ultrafilter ι}
    [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    {b : ∀ i j, Body ((L i).lab j) (X i j)}
    (h : ∀ᶠ i in u, Valid (L i) (b i)) :
    Valid (Series.pack u L) (fun z => b z.1 z.2) := by
  intro ε hε
  exact (h.mono fun _ hi => hi ε hε : ∀ᶠ i in u, ∀ᶠ j in v, Good (b i j) ε)

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_RawProbes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]

/-- A context with assignment sequence `C`. -/
@[ext] structure Ctx (L : Series u) (C : ι → Type)
    [∀ i, Finite (C i)] [∀ i, Nonempty (C i)] where
  A : ∀ i, Env (C i)
  b : ∀ i, Body (L.lab i) (C i)
  sep : ∀ᶠ i in u, (b i).Sep

namespace Ctx

def price (Γ : Ctx L C) : Asymptotic u :=
  Asymptotic.mk u fun i => (Γ.b i).cost (Γ.A i)

@[simps]
def prod (Γ : Ctx L C) (Δ : Ctx L D) : Ctx L (fun i => C i × D i) where
  A i := (Γ.A i).prod (Δ.A i)
  b i := (Γ.b i).comap Prod.fst + (Δ.b i).comap Prod.snd
  sep := by
    filter_upwards [Γ.sep, Δ.sep] with i hg hd using hg.prod hd

@[simps]
def more (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) : Ctx L C where
  A := Γ.A
  b i := Γ.b i + b i
  sep := Γ.sep.mono fun _ h => h.add_right _

@[simps]
def shift (Γ : Ctx L C) (s : ι → Plane) : Ctx L C where
  A := Γ.A
  b i := (Γ.b i).shift (s i)
  sep := Γ.sep.mono fun _ h => h.shift _

def Typed (Γ : Ctx L C) (I : Sector) (x : ∀ i, C i → X i) : Prop :=
  ∀ᶠ i in u, (Γ.A i).Typed I (x i)

def Local (Γ : Ctx L C) (A : ∀ i, Env (X i)) (x : ∀ i, C i → X i) : Prop :=
  ∀ᶠ i in u, (Γ.A i).Local (A i) (x i)

structure Ext (Γ : Ctx L C) (Δ : Ctx L D) (f : ∀ i, D i → C i) : Prop where
  local' : Δ.Local Γ.A f
  more : ∀ᶠ i in u, ∃ b', Δ.b i = (Γ.b i).comap (f i) + b'

structure Iso (Γ : Ctx L C) (Δ : Ctx L D) (e : ∀ i, D i ≃ C i) : Prop where
  env : ∀ᶠ i in u, (Δ.A i).IsIso (Γ.A i) (e i)
  body : ∀ᶠ i in u, Δ.b i = (Γ.b i).comap (e i)

/-- Free: adding a body in any extension doesn't change price. -/
def Free (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Δ : Ctx L D⦄ ⦃f : ∀ i, D i → C i⦄, Γ.Ext Δ f →
    (Δ.more (fun i => (b i).comap (f i))).price = Δ.price

def At (Γ : Ctx L C) (s : ι → Plane) (x : ∀ i, C i → X i) : Prop :=
  Γ.Free (fun i => Body.tap (L.lab i) (s i) (x i))

def Assigns (Γ : Ctx L C) (A : ∀ i, Env (X i)) (x : ∀ i, C i → X i) : Prop :=
  Γ.Local A x ∧ Γ.At 0 x

end Ctx

structure AdditiveEnv {X : Type} [AddCommGroup X] (A : Env X) : Prop where
  add : ∀ ⦃I x x' y y'⦄, A.rel I x x' → A.rel I y y' → A.rel I (x + y) (x' + y')
  neg : ∀ ⦃I x x'⦄, A.rel I x x' → A.rel I (-x) (-x')

/-- Raw probe, sector-independent. The port space `X` and auxiliary
seed space `Y` are both sequences of finite abelian groups. One body on
(port × seed), satisfying the validity axioms; no parsing into
generator probes needed. -/
structure Raw (L : Series u) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] where
  Y : ι → Type
  [fin : ∀ i, Finite (Y i)]
  [grp : ∀ i, AddCommGroup (Y i)]
  B : ∀ i, Env (Y i)
  addB : ∀ i, AdditiveEnv (B i)
  b : ∀ i, Body (L.lab i) (X i × Y i)
  valid : Valid L b

attribute [instance] Raw.fin Raw.grp

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]

theorem valid_sep {b : ∀ i, Body (L.lab i) (X i)}
    (h : Valid L b) : ∀ᶠ i in u, (b i).Sep :=
  (h _ one_pos).mono fun _ g => g.sep

theorem Raw.sep (P : Raw L X) : ∀ᶠ i in u, (P.b i).Sep :=
  valid_sep P.valid

/-- Seed context: attach on port zero. -/
@[simps]
def Raw.seed (P : Raw L X) : Ctx L P.Y where
  A := P.B
  b i := (P.b i).comap fun y => (0, y)
  sep := P.sep.mono fun _ h => h.comap (fun _ _ e => congrArg Prod.snd e)

namespace Ctx

/-- Attach a probe on a value (with no sector typing requirement). -/
@[simps]
def att (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    Ctx L (fun i => C i × P.Y i) where
  A i := (Γ.A i).prod (P.B i)
  b i := (Γ.b i).comap Prod.fst + (P.b i).comap (fun p => (x i p.1, p.2))
  sep := by
    filter_upwards [Γ.sep, P.sep] with i hg hp
    have h : ((P.b i).comap (fun p => (x i p.1, p.2))).Encodes Prod.snd :=
      (hp.encodes_comap _).mono fun _ _ e => (Prod.mk.inj e).2
    exact ((hg.encodes_comap _).add_right _).pair (h.add_left _)

/-- Increment on attaching. -/
def inc (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Asymptotic u :=
  (Γ.att P x).price - Γ.price - P.seed.price

/-- Supply: universal vanishing of the increment. -/
def Supplies (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Δ : Ctx L D⦄ ⦃f : ∀ i, D i → C i⦄, Γ.Ext Δ f →
    Δ.inc P (fun i d => x i (f i d)) = 0

/-- Occurrence: a strengthening of supply with an actual seed witness in
the context. -/
def Occurs (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Prop :=
  ∃ y : ∀ i, C i → P.Y i, Γ.Local P.B y ∧
    Γ.Free (fun i => (P.b i).comap fun c => (x i c, y i c))

end Ctx

namespace Raw

variable {κ : Type} {v : Ultrafilter κ}

/-- Pack. -/
abbrev pack (u : Ultrafilter ι) {L : ι → Series v} {X : ι → κ → Type}
    [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    (P : ∀ i, Raw (L i) (X i)) :
    Raw (Series.pack u L) (fun z => X z.1 z.2) where
  Y z := (P z.1).Y z.2
  B z := (P z.1).B z.2
  addB z := (P z.1).addB z.2
  b z := (P z.1).b z.2
  valid := valid_pack (Eventually.of_forall fun i => (P i).valid)

end Raw

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Frames
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : ι → Type}
variable {b c d b' c' : ∀ i, Body (L.lab i) (X i)}

/-- Frame upper bound with vanishing error. -/
def FLE (L : Series u) (b c : ∀ i, Body (L.lab i) (X i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, (b i).FrameLE (c i) ε

theorem fle_eq (h : ∀ᶠ i in u, b i = c i) : FLE L b c := by
  intro ε hε
  filter_upwards [h] with i hi
  rw [hi]
  exact fun _ _ _ _ _ _ => le_add_of_nonneg_right hε.le

theorem FLE.trans (h : FLE L b c) (k : FLE L c d) : FLE L b d := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with i hi ki
  simpa only [add_halves] using hi.trans ki

theorem FLE.add (h : FLE L b c) (k : FLE L b' c') :
    FLE L (fun i => b i + b' i) (fun i => c i + c' i) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with i hi ki
  simpa only [add_halves] using hi.add ki

theorem FLE.comap (h : FLE L b c) (f : ∀ i, Y i → X i) :
    FLE L (fun i => (b i).comap (f i)) (fun i => (c i).comap (f i)) :=
  fun ε hε => (h ε hε).mono fun _ hi => hi.comap _

theorem FLE.add_right (h : FLE L b c) (d : ∀ i, Body (L.lab i) (X i)) :
    FLE L (fun i => b i + d i) (fun i => c i + d i) :=
  h.add (fle_eq (Eventually.of_forall fun _ => rfl))

theorem FLE.add_left (h : FLE L b c) (d : ∀ i, Body (L.lab i) (X i)) :
    FLE L (fun i => d i + b i) (fun i => d i + c i) :=
  (fle_eq (Eventually.of_forall fun _ => rfl)).add h

theorem FLE.shift [Costs] (h : FLE L b c) (s : ι → Plane) :
    FLE L (fun i => (b i).shift (s i)) (fun i => (c i).shift (s i)) :=
  fun ε hε => (h ε hε).mono fun _ hi => hi.shift _

theorem Ctx.price_le_of_fle [Costs]
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {Γ Δ : Ctx L X}
    (he : Γ.A = Δ.A) (h : FLE L Γ.b Δ.b) :
    Γ.price ≤ Δ.price := by
  apply Asymptotic.mk_le.mpr
  intro ε hε
  filter_upwards [h ε hε, Γ.sep, Δ.sep] with i hi hg hd
  rw [he]
  exact hi.cost _ hg hd

/-! ### Weak validity -/

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]

/-- Validity sans separation. -/
structure Weak (L : Series u) (b : ∀ i, Body (L.lab i) (X i)) : Prop where
  taps : ∀ᶠ i in u, ∃ s, b i ≤ Body.taps (L.lab i) s id
  neg : FLE L (fun i => (b i).comap (fun x => -x)) b
  shear :
    FLE L (fun i => (b i).comap Prod.fst + (b i).comap (fun p => p.1 + p.2))
      (fun i => (b i).comap Prod.fst + (b i).comap Prod.snd)

theorem weak (h : Valid L b) : Weak L b where
  taps := (h 1 one_pos).mono fun _ hi => hi.taps
  neg ε hε := (h ε hε).mono fun _ hi => hi.neg
  shear ε hε := (h ε hε).mono fun _ hi => hi.shear

theorem Weak.valid (h : Weak L b) (hs : ∀ᶠ i in u, (b i).Sep) : Valid L b := by
  intro ε hε
  filter_upwards [hs, h.taps, h.neg ε hε, h.shear ε hε] with i hs ht hn he
  exact ⟨hs,ht,hn,he⟩

theorem Weak.neg_fst (h : Weak L b) (x : ∀ i, Y i → X i) :
    FLE L (fun i => (b i).comap (fun c => -x i c)) (fun i => (b i).comap (x i)) := by
  simpa only [Body.comap_comap, Function.comp_def] using h.neg.comap x

theorem Weak.neg_snd (h : Weak L b) (x : ∀ i, Y i → X i) :
    FLE L (fun i => (b i).comap (x i)) (fun i => (b i).comap (fun c => -x i c)) := by
  simpa only [neg_neg] using h.neg_fst (fun i c => -x i c)

theorem Weak.shear_fst (h : Weak L b) (x y : ∀ i, Y i → X i) :
    FLE L (fun i => (b i).comap (x i) + (b i).comap (fun c => x i c + y i c))
      (fun i => (b i).comap (x i) + (b i).comap (y i)) := by
  simpa only [Body.comap_add, Body.comap_comap, Function.comp_def] using
    h.shear.comap (fun i c => (x i c, y i c))

theorem Weak.shear_snd (h : Weak L b) (x y : ∀ i, Y i → X i) :
    FLE L (fun i => (b i).comap (x i) + (b i).comap (y i))
      (fun i => (b i).comap (x i) + (b i).comap (fun c => x i c + y i c)) := by
  have k := h.shear_fst (fun i c => -x i c) (fun i c => x i c + y i c)
  simp only [neg_add_cancel_left] at k
  exact ((h.neg_snd x).add_right _).trans (k.trans ((h.neg_fst x).add_right _))

theorem taps_const {K : PriceModel} {X Y : Type} [Finite X]
    (s : Finset Plane) (y : Y) :
    Body.taps K s (fun _ : X => y) = 0 := by
  unfold Body.taps
  rw [← Body.view_bot]
  exact congrArg _ (OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext fun _ _ _ => by simp)

theorem Weak.const (h : Weak L b) [∀ i, Finite (Y i)] (x : ∀ i, X i) :
    ∀ᶠ i in u, (b i).comap (fun _ : Y i => x i) = 0 := by
  filter_upwards [h.taps] with i hi
  obtain ⟨s,hs⟩ := hi
  refine le_antisymm ((Body.comap_mono hs _).trans ?_) (Body.nonneg _)
  rw [Body.comap_taps, Function.id_comp, taps_const]

theorem Weak.idem (h : Weak L b) : FLE L (fun i => b i + b i) b := by
  have k := h.shear_fst (fun _ => id) (fun _ _ => 0)
  simp only [add_zero, Body.comap_id] at k
  refine k.trans (fle_eq ?_)
  filter_upwards [h.const (Y := X) (fun _ => 0)] with i hi
  rw [hi, add_zero]

/-! ### Construction -/

theorem Weak.comap (h : Weak L b) [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, Y i → X i} (hf : ∀ i x y, f i (x+y) = f i x + f i y) :
    Weak L (fun i => (b i).comap (f i)) where
  taps := by
    filter_upwards [h.taps] with i hi
    obtain ⟨s,hs⟩ := hi
    refine ⟨s, (Body.comap_mono hs _).trans ?_⟩
    rw [Body.comap_taps]
    exact Body.taps_mono _ (by rfl) (fun x y (e : x = y) => by rw [e])
  neg := by
    have neg (i) (y) : f i (-y) = - f i y := by
      have hz : f i 0 = 0 := by simpa using (hf i 0 0).symm
      exact eq_neg_of_add_eq_zero_left (by rw [← hf, neg_add_cancel, hz])
    simp only [Body.comap_comap, Function.comp_def, neg]
    exact h.neg_fst f
  shear := by
    simp only [Body.comap_comap, Function.comp_def, hf]
    exact h.shear_fst _ _

theorem Weak.add (h : Weak L b) (k : Weak L c) :
    Weak L (fun i => b i + c i) where
  taps := by
    classical
    filter_upwards [h.taps, k.taps] with i hi ki
    obtain ⟨s,hs⟩ := hi
    obtain ⟨t,ht⟩ := ki
    refine ⟨s ∪ t, ?_⟩
    rw [Body.taps_union]
    exact add_le_add hs ht
  neg := by
    simp only [Body.comap_add]
    exact h.neg.add k.neg
  shear := by
    simp only [Body.comap_add]
    convert h.shear.add k.shear using 1 <;> first | (with_reducible_and_instances rfl) | (funext i <;> exact add_add_add_comm ..)

theorem Weak.shift [Costs] (h : Weak L b) (s : ι → Plane) :
    Weak L (fun i => (b i).shift (s i)) where
  taps := by
    filter_upwards [h.taps] with i hi
    obtain ⟨t,ht⟩ := hi
    have k := Body.shift_mono ht (s i)
    rw [Body.shift_taps] at k
    exact ⟨_,k⟩
  neg := by simpa only [Body.comap_shift] using h.neg.shift s
  shear := by simpa only [Body.comap_shift,Body.add_shift] using h.shear.shift s

theorem weak_tap (s : ι → Plane) :
    Weak L (fun i => Body.tap (L.lab i) (s i) (id : X i → X i)) where
  taps := Eventually.of_forall fun i => ⟨{s i}, by simp⟩
  neg := by
    apply fle_eq
    apply Eventually.of_forall
    intro i
    rw [Body.comap_tap, Function.id_comp]
    apply le_antisymm <;> apply Body.tap_mono
    · exact fun _ _ h => congrArg Neg.neg h
    · exact fun _ _ h => neg_injective h
  shear := by
    apply fle_eq
    apply Eventually.of_forall
    intro i
    simp only [Body.comap_tap, Function.id_comp, ← Body.tap_pair]
    apply le_antisymm <;> apply Body.tap_mono
    · exact fun x y (h : x = y) => by rw [h]
    · intro x y h
      obtain ⟨h,k⟩ := Prod.mk.inj h
      rw [h] at k
      exact Prod.ext h (add_left_cancel k)

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Constructors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]

section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {A : Env X} {B : Env Y}

theorem AdditiveEnv.prod (ha : AdditiveEnv A) (hb : AdditiveEnv B) :
    AdditiveEnv (A.prod B) where
  add _ _ _ _ _ hx hy := ⟨ha.add hx.1 hy.1, hb.add hx.2 hy.2⟩
  neg _ _ _ hx := ⟨ha.neg hx.1, hb.neg hx.2⟩

theorem additiveEnv_atom (I : Sector) : AdditiveEnv (Env.atom I X) where
  add _ _ _ _ _ hx hy h := congrArg₂ _ (hx h) (hy h)
  neg _ _ _ hx h := congrArg _ (hx h)

end

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {b : ∀ i, Body (L.lab i) (X i)} {b' : ∀ i, Body (L.lab i) (Y i)}

theorem valid_comap (hb : Valid L b) {f : ∀ i, Z i → X i}
    (add : ∀ i x y, f i (x+y) = f i x + f i y) (inj : ∀ i, Function.Injective (f i)) :
    Valid L (fun i => (b i).comap (f i)) :=
  ((weak hb).comap add).valid <| (valid_sep hb).mono fun _ hs => hs.comap (inj _)

theorem valid_pair (hb : Valid L b) (hb' : Valid L b')
    {f : ∀ i, Z i → X i} {g : ∀ i, Z i → Y i}
    (addf : ∀ i x y, f i (x+y) = f i x + f i y)
    (addg : ∀ i x y, g i (x+y) = g i x + g i y)
    (inj : ∀ i x y, f i x = f i y → g i x = g i y → x = y) :
    Valid L (fun i => (b i).comap (f i) + (b' i).comap (g i)) := by
  apply (((weak hb).comap addf).add ((weak hb').comap addg)).valid
  filter_upwards [valid_sep hb, valid_sep hb'] with i hs hs'
  exact (((hs.encodes_comap _).add_right _).pair ((hs'.encodes_comap _).add_left _)).mono
    (fun x y e => inj i x y (Prod.mk.inj e).1 (Prod.mk.inj e).2)

theorem valid_tap (s : ι → Plane) :
    Valid L (fun i => Body.tap (L.lab i) (s i) (id : X i → X i)) :=
  (weak_tap s).valid <| Eventually.of_forall fun _ => Body.sep_tap _

theorem valid_shift [Costs] (hb : Valid L b) (s : ι → Plane) :
    Valid L (fun i => (b i).shift (s i)) :=
  ((weak hb).shift s).valid <| (valid_sep hb).mono fun _ hs => hs.shift _

namespace Raw

abbrev ofBody (hb : Valid L b) : Raw L X where
  Y _ := Unit
  B _ := Env.atom default Unit
  addB _ := additiveEnv_atom _
  b i := (b i).comap Prod.fst
  valid := valid_comap hb (fun _ _ _ => rfl)
    (fun _ _ _ e => Prod.ext e (Subsingleton.elim ..))

abbrev tap (s : ι → Plane) : Raw L X :=
  ofBody (valid_tap s)

abbrev shift [Costs] (P : Raw L X) (s : ι → Plane) : Raw L X :=
  { P with b := fun i => (P.b i).shift (s i), valid := valid_shift P.valid s }

abbrev prod (P : Raw L X) (Q : Raw L Y) :
    Raw L (fun i => X i × Y i) where
  Y i := P.Y i × Q.Y i
  B i := (P.B i).prod (Q.B i)
  addB i := (P.addB i).prod (Q.addB i)
  b i := (P.b i).comap (fun p => (p.1.1,p.2.1)) + (Q.b i).comap (fun p => (p.1.2,p.2.2))
  valid := by
    apply valid_pair P.valid Q.valid
    · intros; rfl
    · intros; rfl
    · intro i x y h k
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      obtain ⟨k₁,k₂⟩ := Prod.mk.inj k
      exact Prod.ext (Prod.ext h₁ k₁) (Prod.ext h₂ k₂)

end Raw
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Context
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}

namespace Ctx

/-! ### Extension and isomorphism -/

theorem ext_refl (Γ : Ctx L C) : Γ.Ext Γ (fun _ => id) :=
  ⟨Eventually.of_forall fun _ => Env.local_id,
    Eventually.of_forall fun _ => ⟨0, by simp⟩⟩

theorem Ext.trans (h : Γ.Ext Δ f) {g : ∀ i, E i → D i} (k : Δ.Ext Θ g) :
    Γ.Ext Θ (fun i c => f i (g i c)) where
  local' := by
    filter_upwards [h.local', k.local'] with i hi ki using hi.comp ki
  more := by
    filter_upwards [h.more, k.more] with i hi ki
    obtain ⟨b,hb⟩ := hi
    obtain ⟨c,hc⟩ := ki
    exact ⟨b.comap (g i) + c, by rw [hc, hb, Body.comap_add, Body.comap_comap, add_assoc]; rfl⟩

theorem Iso.symm (h : Γ.Iso Δ e) : Δ.Iso Γ (fun i => (e i).symm) where
  env := h.env.mono fun _ hi => hi.symm
  body := by
    filter_upwards [h.body] with i hi
    simp [hi]

theorem Iso.ext (h : Γ.Iso Δ e) : Γ.Ext Δ (fun i => e i) :=
  ⟨h.env.mono fun _ hi => hi.local,
    h.body.mono fun _ hi => ⟨0, by rw [add_zero]; exact hi⟩⟩

theorem prod_ext_left (Γ : Ctx L C) (Δ : Ctx L D) :
    Γ.Ext (Γ.prod Δ) (fun _ => Prod.fst) :=
  ⟨Eventually.of_forall fun _ => Env.local_fst, Eventually.of_forall fun _ => ⟨_, rfl⟩⟩

theorem prod_ext_right (Γ : Ctx L C) (Δ : Ctx L D) :
    Δ.Ext (Γ.prod Δ) (fun _ => Prod.snd) :=
  ⟨Eventually.of_forall fun _ => Env.local_snd,
    Eventually.of_forall fun _ => ⟨_, (add_comm _ _)⟩⟩

theorem more_ext (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) :
    Γ.Ext (Γ.more b) (fun _ => id) :=
  ⟨Eventually.of_forall fun _ => Env.local_id,
    Eventually.of_forall fun i => ⟨b i, by simp⟩⟩

/-! ### Shifting -/

@[simp] theorem shift_zero (Γ : Ctx L C) : Γ.shift 0 = Γ :=
  Ctx.ext rfl (funext fun _ => by simp)

theorem shift_shift (Γ : Ctx L C) (s t : ι → Plane) :
    (Γ.shift s).shift t = Γ.shift (s+t) :=
  Ctx.ext rfl (funext fun _ => by simp)

theorem Ext.shift (h : Γ.Ext Δ f) (s : ι → Plane) :
    (Γ.shift s).Ext (Δ.shift s) f where
  local' := h.local'
  more := by
    filter_upwards [h.more] with i hi
    obtain ⟨b,hb⟩ := hi
    exact ⟨b.shift (s i), by simp [hb]⟩

/-! ### Typing -/

theorem Typed.ext (h : Γ.Typed I x) (k : Γ.Ext Δ f) :
    Δ.Typed I (fun i d => x i (f i d)) := by
  filter_upwards [h, k.local'] with i hi ki using hi.comp ki

theorem Local.ext (h : Γ.Local A x) (k : Γ.Ext Δ f) :
    Δ.Local A (fun i d => x i (f i d)) := by
  filter_upwards [h, k.local'] with i hi ki using hi.comp ki

theorem local_const (Γ : Ctx L C) (A : ∀ i, Env (X i)) (x : ∀ i, X i) :
    Γ.Local A (fun i _ => x i) :=
  Eventually.of_forall fun _ _ _ _ _ => Env.rel_refl

/-! ### Price -/

variable [Costs]

/-- Version for eventual bijections presented as maps. -/
theorem price_iso_of_eventually
    (h : ∀ᶠ i in u, ∃ e : D i ≃ C i, (Δ.A i).IsIso (Γ.A i) e ∧
      Δ.b i = (Γ.b i).comap e) :
    Δ.price = Γ.price := by
  apply Asymptotic.mk_congr
  filter_upwards [h, Γ.sep] with i hi hs
  obtain ⟨e,hA,hb⟩ := hi
  rw [hb]
  exact Costs.cost_iso hA hs

theorem Iso.price (h : Γ.Iso Δ e) : Δ.price = Γ.price := by
  apply price_iso_of_eventually
  filter_upwards [h.env, h.body] with i hi hb using ⟨_,hi,hb⟩

theorem price_prod (Γ : Ctx L C) (Δ : Ctx L D) :
    (Γ.prod Δ).price = Γ.price + Δ.price := by
  unfold price
  rw [← Asymptotic.mk_add]
  apply Asymptotic.mk_congr
  filter_upwards [Γ.sep, Δ.sep] with i hg hd using Costs.cost_prod _ _ hg hd

theorem price_shift (Γ : Ctx L C) (s : ι → Plane) :
    (Γ.shift s).price = Γ.price + Asymptotic.mk u (fun i => (Γ.A i).drift (s i)) := by
  unfold price
  rw [← Asymptotic.mk_add]
  exact Asymptotic.mk_congr (Γ.sep.mono fun _ h => Costs.cost_shift _ h _)

end Ctx

/-! ### Drift -/

section

variable [Costs]
  (K : PriceModel)
  {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

include K

theorem drift_prod (A : Env X) (B : Env Y) (a : Plane) :
    (A.prod B).drift a = A.drift a + B.drift a := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨S,rfl⟩ := B.rows_exists
  rw [← Rows.env_prod, Costs.drift K, Costs.drift K, Costs.drift K]
  exact Fintype.sum_sum_type (fun x : R.ι ⊕ S.ι => (Sum.elim R.tag S.tag x).dot a *
    Real.log (Nat.card (Sum.elim R.α S.α x)))

theorem drift_atom (I : Sector) (a : Plane) :
    (Env.atom I X).drift a = I.dot a * Real.log (Nat.card X) := by
  rw [← Rows.env_atom, Costs.drift K]
  simp [Rows.drift, Rows.atom]
  convert one_mul _ using 2
  all_goals try with_reducible_and_instances rfl
  exact_mod_cast Fintype.card_unique (α := Unit)

end
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_FreeProbes
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}

theorem env_i_exists (A : ∀ i, Env (X i)) :
    ∃ I : ι → Sector, ∀ i, (A i).Typed (I i) id :=
  Classical.axiomOfChoice fun i => (A i).typed_exists

namespace Ctx

variable {b c : ∀ i, Body (L.lab i) (C i)}

theorem price_congr {Δ : Ctx L C} (e : Γ.A = Δ.A) (h : ∀ᶠ i in u, Γ.b i = Δ.b i) :
    Γ.price = Δ.price :=
  Asymptotic.mk_congr <| h.mono fun _ hi => by simp only [e,hi]

theorem more_more (Γ : Ctx L C) (b c : ∀ i, Body (L.lab i) (C i)) :
    (Γ.more b).more c = Γ.more (fun i => b i + c i) :=
  Ctx.ext rfl (funext fun _ => add_assoc ..)

theorem shift_more (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) (s : ι → Plane) :
    (Γ.more b).shift s = (Γ.shift s).more (fun i => (b i).shift (s i)) :=
  Ctx.ext rfl (funext fun _ => Body.add_shift ..)

theorem Free.ext (h : Γ.Free b) (k : Γ.Ext Δ f) :
    Δ.Free (fun i => (b i).comap (f i)) := by
  intro E _ _ Θ g k'
  simpa only [Body.comap_comap, Function.comp_def] using h (k.trans k')

theorem Free.price (h : Γ.Free b) :
    (Γ.more b).price = Γ.price := by
  simpa only [Body.comap_id] using h (ext_refl Γ)

theorem Free.congr (h : Γ.Free b) (k : ∀ᶠ i in u, b i = c i) : Γ.Free c := by
  intro D _ _ Δ f e
  refine Eq.trans ?_ (h e)
  exact price_congr rfl (k.mono fun _ hi => by simp only [more_b,hi])

theorem free_zero (Γ : Ctx L C) : Γ.Free (fun _ => 0) := by
  intro D _ _ Δ f e
  exact price_congr rfl (Eventually.of_forall fun _ => by simp)

theorem Free.add (h : Γ.Free b) (k : Γ.Free c) :
    Γ.Free (fun i => b i + c i) := by
  intro D _ _ Δ f e
  have eq := k (e.trans (Δ.more_ext (fun i => (b i).comap (f i))))
  simpa only [Body.comap_add, more_more,id_eq] using eq.trans (h e)

theorem At.ext (h : Γ.At s x) (k : Γ.Ext Δ f) :
    Δ.At s (fun i d => x i (f i d)) := by
  unfold At at *
  simpa only [Body.comap_tap, Function.comp_def] using h.ext k

theorem Assigns.ext (h : Γ.Assigns A x) (k : Γ.Ext Δ f) :
    Δ.Assigns A (fun i d => x i (f i d)) :=
  ⟨h.1.ext k, h.2.ext k⟩

theorem at_const (Γ : Ctx L C) (s : ι → Plane) (x : ∀ i, X i) :
    Γ.At s (fun i _ => x i) := by
  simpa only [At,Body.tap_const] using free_zero Γ

variable [Costs]

theorem price_mono {Δ : Ctx L C} (e : Γ.A = Δ.A) (h : ∀ᶠ i in u, Γ.b i ≤ Δ.b i) :
    Γ.price ≤ Δ.price := by
  apply Asymptotic.mk_mono
  filter_upwards [h, Γ.sep, Δ.sep] with i hi hg hd
  rw [e]
  exact Costs.cost_mono _ hg hd hi

theorem price_le_more (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) :
    Γ.price ≤ (Γ.more b).price :=
  price_mono rfl (Eventually.of_forall fun _ => Body.le_add ..)

theorem price_more_mono (Γ : Ctx L C) (h : ∀ᶠ i in u, b i ≤ c i) :
    (Γ.more b).price ≤ (Γ.more c).price :=
  price_mono rfl (h.mono fun _ hi => add_le_add le_rfl hi)

theorem Free.mono (h : Γ.Free b) (k : ∀ᶠ i in u, c i ≤ b i) : Γ.Free c := by
  intro D _ _ Δ f e
  refine le_antisymm (le_trans ?_ (h e).le) (price_le_more _ _)
  exact price_more_mono _ (k.mono fun _ hi => Body.comap_mono hi _)

theorem free_add : Γ.Free (fun i => b i + c i) ↔ Γ.Free b ∧ Γ.Free c := by
  refine ⟨fun h => ⟨h.mono ?_, h.mono ?_⟩, fun h => h.1.add h.2⟩
  · exact Eventually.of_forall fun _ => Body.le_add ..
  · exact Eventually.of_forall fun _ => le_add_of_nonneg_left (Body.nonneg _)

theorem free_shift_imp (h : (Γ.shift s).Free (fun i => (b i).shift (s i))) :
    Γ.Free b := by
  intro D _ _ Δ f e
  have eq := h (e.shift s)
  simp only [Body.comap_shift, ← shift_more, price_shift, more_A] at eq
  exact add_right_cancel eq

theorem free_shift :
    (Γ.shift s).Free (fun i => (b i).shift (s i)) ↔ Γ.Free b := by
  refine ⟨free_shift_imp, fun h => free_shift_imp (s := -s) ?_⟩
  simpa [shift_shift]

theorem at_shift :
    (Γ.shift t).At s x ↔ Γ.At (s-t) x := by
  unfold At
  rw [← free_shift (Γ := Γ) (s := t)]
  simp

theorem At.of_factors (hx : Γ.At s x)
    (h : ∀ᶠ i in u, ∀ a b, x i a = x i b → y i a = y i b) :
    Γ.At s y :=
  Free.mono hx <| h.mono fun _ hi => Body.tap_mono _ _ hi

theorem At.map (hx : Γ.At s x) (f : ∀ i, X i → Y i) :
    Γ.At s (fun i c => f i (x i c)) :=
  hx.of_factors (Eventually.of_forall fun _ _ _ h => congrArg _ h)

theorem At.pair (hx : Γ.At s x) (hy : Γ.At s y) :
    Γ.At s (fun i c => (x i c, y i c)) := by
  simpa only [At, Body.tap_pair, free_add] using And.intro hx hy

theorem free_taps_of_at (hx : Γ.At s x) {I : ι → Sector}
    (hi : ∀ᶠ i in u, (Γ.A i).Typed (I i) (x i)) {T : ι → Finset Plane}
    (h : ∀ᶠ i in u, ∀ r ∈ I i, ∀ a ∈ T i, temp r a ≤ temp r (s i)) :
    Γ.Free (fun i => Body.taps (L.lab i) (T i) (x i)) := by
  intro D _ _ Δ f e
  let y i := x i ∘ f i
  let b i := Body.tap (L.lab i) (s i) (y i)
  let c i := Body.taps (L.lab i) (T i) (y i)
  simp only [Body.comap_taps]
  change (Δ.more c).price = Δ.price
  refine le_antisymm ?_ (price_le_more _ _)
  calc
    (Δ.more c).price ≤ ((Δ.more b).more c).price :=
      price_mono rfl (Eventually.of_forall fun _ => add_le_add (Body.le_add ..) le_rfl)
    _ = (Δ.more b).price := by
      apply Asymptotic.mk_congr
      filter_upwards [(Δ.more b).sep, hi, h, e.local'] with i hd hi h he
      apply Costs.cost_taps_eq hd (hi.comp he) (Finset.singleton_nonempty (s i))
      · change Δ.b i + b i + Body.taps _ _ (y i) ≤ _
        simp [b, add_assoc]
      · simpa using h
    _ = Δ.price := Free.price (hx.ext e)

theorem At.cool_typed (hx : Γ.At s x) {I : ι → Sector}
    (hi : ∀ᶠ i in u, (Γ.A i).Typed (I i) (x i))
    (h : ∀ᶠ i in u, ∀ r ∈ I i, temp r (t i) ≤ temp r (s i)) :
    Γ.At t x := by
  have k := free_taps_of_at hx hi (T := fun i => {t i}) <| h.mono fun i hi => by
    simpa using hi
  simpa only [At, Body.taps_singleton] using k

theorem At.cool_on (hx : Γ.At s x) (hi : Γ.Typed I x)
    (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (t i) ≤ temp r (s i)) :
    Γ.At t x :=
  hx.cool_typed (I := fun _ => I) hi h

theorem At.cool (hx : Γ.At s x)
    (h : ∀ᶠ i in u, ∀ r, temp r (t i) ≤ temp r (s i)) :
    Γ.At t x := by
  obtain ⟨I,hi⟩ := env_i_exists Γ.A
  exact hx.cool_typed (Eventually.of_forall fun i => (hi i).post (x i))
    (h.mono fun _ hi r _ => hi r)

theorem at_body (h : ∀ᶠ i in u, Γ.b i + Body.tap (L.lab i) (s i) (x i) ≤ Γ.b i) :
    Γ.At s x := by
  intro D _ _ Δ f e
  refine le_antisymm (price_mono rfl ?_) (price_le_more _ _)
  filter_upwards [h, e.more] with i hi hm
  obtain ⟨b,hb⟩ := hm
  rw [more_b,hb,add_right_comm,← Body.comap_add]
  exact add_le_add (Body.comap_mono hi _) le_rfl

theorem exists_at (Γ : Ctx L C) :
    ∃ t : ι → ℝ, Γ.At (fun i => up (t i)) (fun _ => id) := by
  classical
  obtain ⟨I,hI⟩ := env_i_exists Γ.A
  let t i := if hs : (Γ.b i).Sep then (Costs.free_low hs (I i)).choose else 0
  refine ⟨t, ?_⟩
  intro D _ _ Δ f e
  apply Asymptotic.mk_congr
  filter_upwards [Γ.sep, Δ.sep, e.more, e.local'] with i hg hd hm he
  obtain ⟨c,hc⟩ := hm
  rw [add_comm] at hc
  rw [hc] at hd
  rw [more_A,more_b,hc,Body.comap_tap,Function.id_comp,
      ← Body.taps_singleton]
  apply (Costs.free_low hg (I i)).choose_spec ((hI i).comp he) _ hd
  simp [t,hg]

end Ctx
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Attachment
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}

/-- Swap the last two factors. -/
def swap3 (A B C : Type) : (A × B) × C ≃ (A × C) × B where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun y := ((y.1.1,y.2),y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Raw L X} {Q : Raw L Y}

theorem Raw.shift_zero [Costs] (P : Raw L X) : P.shift 0 = P := by
  cases P
  simp [shift]

theorem Raw.shift_shift [Costs] (P : Raw L X) (s t : ι → Plane) :
    (P.shift s).shift t = P.shift (s+t) := by
  simp [shift]

theorem Raw.seed_shift [Costs] (P : Raw L X) (s : ι → Plane) :
    (P.shift s).seed = P.seed.shift s :=
  Ctx.ext rfl (funext fun _ => Body.comap_shift ..)

namespace Ctx

theorem att_ext (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    Γ.Ext (Γ.att P x) (fun _ => Prod.fst) :=
  ⟨Eventually.of_forall fun _ => Env.local_fst,
    Eventually.of_forall fun _ => ⟨_,rfl⟩⟩

theorem Ext.att (h : Γ.Ext Δ f) (P : Raw L X) (x : ∀ i, C i → X i) :
    (Γ.att P x).Ext (Δ.att P (fun i d => x i (f i d)))
      (fun i p => (f i p.1,p.2)) where
  local' := h.local'.mono fun _ hi _ _ _ e => ⟨hi e.1, e.2⟩
  more := by
    filter_upwards [h.more] with i hi
    obtain ⟨b,hb⟩ := hi
    refine ⟨b.comap Prod.fst, ?_⟩
    simp only [att_b,hb,Body.comap_add,Body.comap_comap]
    exact add_right_comm ..

theorem Iso.att (h : Γ.Iso Δ e) (P : Raw L X) (x : ∀ i, C i → X i) :
    (Γ.att P x).Iso (Δ.att P (fun i d => x i (e i d)))
      (fun i => (e i).prodCongr (Equiv.refl _)) where
  env := h.env.mono fun _ hi _ _ _ => and_congr (hi ..) Iff.rfl
  body := h.body.mono fun _ hi => by
    simp only [att_b,hi,Body.comap_add,Body.comap_comap]
    rfl

theorem att_swap (Γ : Ctx L C)
    (P : Raw L X) (Q : Raw L Y) (x : ∀ i, C i → X i) (y : ∀ i, C i → Y i) :
    ((Γ.att P x).att Q (fun i p => y i p.1)).Iso
      ((Γ.att Q y).att P (fun i p => x i p.1))
      (fun _ => swap3 ..) where
  env := Eventually.of_forall fun _ _ _ _ => and_right_comm
  body := Eventually.of_forall fun _ => by
    simp only [att_b,Body.comap_add,Body.comap_comap]
    exact add_right_comm ..

theorem inc_congr (Γ : Ctx L C) (P : Raw L X)
    (k : ∀ᶠ i in u, x i = x' i) :
    Γ.inc P x = Γ.inc P x' := by
  unfold inc
  have : (Γ.att P x).price = (Γ.att P x').price :=
    price_congr rfl (k.mono fun _ hi => by simp only [att_b,hi])
  rw [this]

theorem Supplies.inc (h : Γ.Supplies P x) : Γ.inc P x = 0 :=
  h (ext_refl Γ)

theorem Supplies.ext (h : Γ.Supplies P x) (k : Γ.Ext Δ f) :
    Δ.Supplies P (fun i d => x i (f i d)) :=
  fun _ _ _ _ _ e => h (k.trans e)

theorem Supplies.congr (h : Γ.Supplies P x) (k : ∀ᶠ i in u, x i = x' i) :
    Γ.Supplies P x' := by
  intro D _ _ Δ f he
  exact (inc_congr _ _ (k.mono fun _ hi => by simp only [hi])).trans (h he)

theorem Occurs.ext (h : Γ.Occurs P x) (k : Γ.Ext Δ f) :
    Δ.Occurs P (fun i d => x i (f i d)) := by
  obtain ⟨y,hy,hf⟩ := h
  refine ⟨_,hy.ext k,?_⟩
  simpa only [Body.comap_comap, Function.comp_def] using hf.ext k

theorem Iso.supplies (h : Γ.Iso Δ e) :
    Δ.Supplies P (fun i d => x i (e i d)) ↔ Γ.Supplies P x := by
  refine ⟨fun k => ?_, fun k => k.ext h.ext⟩
  simpa using k.ext h.symm.ext

theorem prod_att_left (Γ : Ctx L C) (Δ : Ctx L D) (P : Raw L X)
    (x : ∀ i, C i → X i) :
    ((Γ.att P x).prod Δ).Iso ((Γ.prod Δ).att P (fun i p => x i p.1))
      (fun _ => swap3 ..) where
  env := Eventually.of_forall fun _ _ _ _ => and_right_comm
  body := Eventually.of_forall fun _ => by
    simp only [att_b,prod_b,Body.comap_add,Body.comap_comap]
    exact add_right_comm ..

theorem prod_att_right (Γ : Ctx L C) (Δ : Ctx L D) (P : Raw L X)
    (x : ∀ i, D i → X i) :
    (Γ.prod (Δ.att P x)).Iso ((Γ.prod Δ).att P (fun i p => x i p.2))
      (fun _ => Equiv.prodAssoc ..) where
  env := Eventually.of_forall fun _ _ _ _ => and_assoc
  body := Eventually.of_forall fun _ => by
    simp only [att_b,prod_b,Body.comap_add,Body.comap_comap]
    exact add_assoc ..

theorem att_zero (Γ : Ctx L C) (P : Raw L X) :
    Γ.att P 0 = Γ.prod P.seed := by
  refine Ctx.ext rfl ?_
  funext i
  simp only [att_b,prod_b,Raw.seed_b,Body.comap_comap]
  rfl

variable [Costs]

theorem shift_att (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) (s : ι → Plane) :
    (Γ.att P x).shift s = (Γ.shift s).att (P.shift s) x := by
  refine Ctx.ext rfl ?_
  funext i
  simp [Raw.shift]

theorem inc_shift (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) (s : ι → Plane) :
    (Γ.shift s).inc (P.shift s) x = Γ.inc P x := by
  have h :
      (fun i => ((Γ.att P x).A i).drift (s i)) =
      fun i => (Γ.A i).drift (s i) + (P.seed.A i).drift (s i) :=
    funext fun i => drift_prod (L.lab i) _ _ _
  unfold inc
  rw [← shift_att, Raw.seed_shift, price_shift, price_shift, price_shift,
    h, Asymptotic.mk_add]
  abel

theorem supplies_shift :
    (Γ.shift s).Supplies (P.shift s) x ↔ Γ.Supplies P x := by
  constructor
  · intro h D _ _ Δ f he
    rw [← inc_shift _ _ _ s]
    exact h (he.shift s)
  · intro h D _ _ Δ f he
    have he' : Γ.Ext (Δ.shift (-s)) f := by simpa [shift_shift] using he.shift (-s)
    rw [← inc_shift _ _ _ (-s), Raw.shift_shift, add_neg_cancel, Raw.shift_zero]
    exact h he'

theorem occurs_shift :
    (Γ.shift s).Occurs (P.shift s) x ↔ Γ.Occurs P x := by
  unfold Occurs
  refine exists_congr fun y => and_congr Iff.rfl ?_
  rw [← free_shift (Γ := Γ) (s := s)]
  simp [Raw.shift]

theorem Iso.inc (h : Γ.Iso Δ e) (P : Raw L X) (x : ∀ i, C i → X i) :
    Δ.inc P (fun i d => x i (e i d)) = Γ.inc P x := by
  unfold Ctx.inc
  rw [(h.att P x).price,h.price]

theorem inc_prod_left (Γ : Ctx L C) (Δ : Ctx L D) (P : Raw L X)
    (x : ∀ i, C i → X i) :
    (Γ.prod Δ).inc P (fun i p => x i p.1) = Γ.inc P x := by
  unfold inc
  rw [(Γ.prod_att_left Δ P x).price, price_prod, price_prod]
  abel

theorem inc_prod_right (Γ : Ctx L C) (Δ : Ctx L D) (P : Raw L X)
    (x : ∀ i, D i → X i) :
    (Γ.prod Δ).inc P (fun i p => x i p.2) = Δ.inc P x := by
  unfold inc
  rw [(Γ.prod_att_right Δ P x).price, price_prod, price_prod]
  abel

theorem inc_zero (Γ : Ctx L C) (P : Raw L X) : Γ.inc P 0 = 0 := by
  rw [inc, att_zero, price_prod]
  abel

theorem inc_swap (Γ : Ctx L C)
    (P : Raw L X) (Q : Raw L Y) (x : ∀ i, C i → X i) (y : ∀ i, C i → Y i) :
    Γ.inc P x + (Γ.att P x).inc Q (fun i p => y i p.1) =
      Γ.inc Q y + (Γ.att Q y).inc P (fun i p => x i p.1) := by
  unfold inc
  rw [(Γ.att_swap P Q x y).price]
  abel

theorem Supplies.inc_att (h : Γ.Supplies P x) (Q : Raw L Y) (y : ∀ i, C i → Y i) :
    (Γ.att P x).inc Q (fun i p => y i p.1) = Γ.inc Q y := by
  have e := Γ.inc_swap P Q x y
  rwa [h.inc,zero_add,(h.ext (Γ.att_ext Q y)).inc,add_zero] at e

theorem Supplies.att (h : Γ.Supplies P x) :
    (Γ.att P x).Supplies Q (fun i p => y i p.1) ↔ Γ.Supplies Q y := by
  refine ⟨?_,fun k => k.ext (Γ.att_ext P x)⟩
  intro k D _ _ Δ f he
  have hh := k (he.att P x)
  exact ((h.ext he).inc_att Q (fun i d => y i (f i d))).symm.trans hh

end Ctx
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Occurrence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Raw L X}
def shearEquiv {U V : Type} [AddCommGroup V] (f : U → V) : U × V ≃ U × V where
  toFun p := (p.1, f p.1 + p.2)
  invFun p := (p.1, -f p.1 + p.2)
  left_inv _ := Prod.ext rfl (neg_add_cancel_left ..)
  right_inv _ := Prod.ext rfl (add_neg_cancel_left ..)

theorem isIso_shearEquiv {U V : Type} [AddCommGroup V]
    {A : Env U} {B : Env V} {f : U → V} (hB : AdditiveEnv B)
    (hf : A.Local B f) :
    (A.prod B).IsIso (A.prod B) (shearEquiv f) :=
  Env.isIso_iff.mpr ⟨
    fun _ _ _ e => ⟨e.1, hB.add (hf e.1) e.2⟩,
    fun _ _ _ e => ⟨e.1, hB.add (hB.neg (hf e.1)) e.2⟩⟩

variable [Costs]

namespace Ctx

/-- A valid body is free once present. -/
theorem free_valid {b : ∀ i, Body (L.lab i) (X i)}
    (hv : Valid L b)
    (h : ∀ᶠ i in u, ∃ d, Γ.b i = d + (b i).comap (x i)) :
    Γ.Free (fun i => (b i).comap (x i)) := by
  intro D _ _ Δ f e
  refine le_antisymm (price_le_of_fle rfl ?_) (price_le_more _ _)
  have hid := ((weak hv).idem.comap x).comap f
  intro ε hε
  filter_upwards [h, e.more, hid ε hε] with i hi he hid
  obtain ⟨c,hc⟩ := hi
  obtain ⟨d,hd⟩ := he
  rw [more_b, hd, hc, Body.comap_add, add_right_comm _ _ d]
  rw [add_assoc]
  simp only [Body.comap_add] at hid
  exact hid.add_left _

theorem occurs_att (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    (Γ.att P x).Occurs P (fun i p => x i p.1) := by
  refine ⟨(fun _ => Prod.snd), Eventually.of_forall fun _ => Env.local_snd, ?_⟩
  exact free_valid P.valid (Eventually.of_forall fun _ => ⟨_, rfl⟩)

theorem price_eq_on
    {b c : ∀ i, Body (L.lab i) (D i)}
    (h : FLE L b c) (k : FLE L c b)
    (e : ∀ i, D i ≃ C i)
    (he : ∀ᶠ i in u, (Δ.A i).IsIso (Γ.A i) (e i))
    (hb : ∀ i, (Γ.b i).comap (e i) = b i)
    (hc : ∀ i, Δ.b i = c i) :
    Γ.price = Δ.price := by
  obtain rfl : Δ.b = c := funext hc
  let Θ : Ctx L D := {
    A := Δ.A, b := b
    sep := Γ.sep.mono fun i hi => by
      rw [← hb]
      exact hi.comap (e i).injective }
  have iso : Γ.Iso Θ e :=
    ⟨he, Eventually.of_forall fun i => (hb i).symm⟩
  rw [← iso.price]
  exact le_antisymm (price_le_of_fle rfl h) (price_le_of_fle rfl k)

theorem Occurs.inc_add (h : Γ.Occurs P x) (x' : ∀ i, C i → X i) :
    Γ.inc P (x+x') = Γ.inc P x' := by
  suffices (Γ.att P (x+x')).price = (Γ.att P x').price by
    rw [inc,inc,this]
  obtain ⟨y, hy, hf⟩ := h
  -- Keep the occurring body on each side.
  rw [← (hf.ext (Γ.att_ext P (x+x'))).price, ← (hf.ext (Γ.att_ext P x')).price]
  let base i := (Γ.b i).comap (Prod.fst : C i × P.Y i → C i)
  let a i (p : C i × P.Y i) := (x i p.1, y i p.1)
  let b i (p : C i × P.Y i) := (x' i p.1, p.2)
  -- Reindex the seed: shear by the occurring seed.
  refine price_eq_on (((weak P.valid).shear_fst a b).add_left base)
    (((weak P.valid).shear_snd a b).add_left base)
    (fun i => shearEquiv (y i)) (hy.mono fun i hi => isIso_shearEquiv (P.addB i) hi)
    ?_ ?_
  · intro i
    simp only [more_b, att_b, Body.comap_add, Body.comap_comap]
    rw [add_assoc, add_comm _ ((P.b i).comap _)]
    rfl
  · intro i
    simp only [more_b, att_b, Body.comap_comap]
    rw [add_assoc, add_comm _ ((P.b i).comap _)]
    rfl

theorem Occurs.supplies (h : Γ.Occurs P x) : Γ.Supplies P x := by
  intro D _ _ Δ f e
  simpa only [add_zero,inc_zero] using (h.ext e).inc_add 0

theorem supplies_att (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    (Γ.att P x).Supplies P (fun i p => x i p.1) :=
  (Γ.occurs_att P x).supplies

theorem Supplies.inc_add (h : Γ.Supplies P x) (x' : ∀ i, C i → X i) :
    Γ.inc P (x+x') = Γ.inc P x' := by
  rw [← h.inc_att P (x+x'), ← h.inc_att P x']
  exact (Γ.occurs_att P x).inc_add (fun i p => x' i p.1)

theorem supplies_const (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, X i) :
    Γ.Supplies P (fun i _ => x i) := by
  refine Occurs.supplies ⟨_,Γ.local_const P.B (fun _ => 0),?_⟩
  exact (free_zero Γ).congr (((weak P.valid).const (fun i => (x i,0))).mono fun _ hi => hi.symm)

theorem Supplies.add (h : Γ.Supplies P x) (h' : Γ.Supplies P x') :
    Γ.Supplies P (x+x') := by
  intro D _ _ Δ f e
  exact ((h.ext e).inc_add (fun i d => x' i (f i d))).trans (h'.ext e).inc

theorem Supplies.neg (h : Γ.Supplies P x) : Γ.Supplies P (-x) := by
  intro D _ _ Δ f e
  have eq := (h.ext e).inc_add (-(fun i d => x i (f i d)))
  rw [add_neg_cancel,inc_zero] at eq
  exact eq.symm

end Ctx
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Decoupling
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}

/-- Adversarial choice along a sequence of tails. -/
theorem ray_uniform (s : ι → ℝ) (p : ι → ℝ → Prop)
    (h : ∀ t : ι → ℝ, s ≤ t → ∀ᶠ i in u, p i (t i)) :
    ∀ᶠ i in u, ∀ t, s i ≤ t → p i t := by
  have : ∀ i, ∃ t, s i ≤ t ∧ (p i t → ∀ t, s i ≤ t → p i t) := by
    intro i
    by_cases k : ∀ t, s i ≤ t → p i t
    · exact ⟨s i, le_rfl, fun _ => k⟩
    · push Not at k
      obtain ⟨t,hst,ht⟩ := k
      exact ⟨t,hst,fun h => (ht h).elim⟩
  choose t hst ht using this
  exact (h t hst).mono ht

theorem ray_growth (g : ℝ → ℝ)
    (h : ∀ t, 0 ≤ t → 2 * g t ≤ g (t+t)) (hz : g 0 ≤ 0)
    {c : ℝ} (k : ∀ᶠ t in atTop, g t ≤ c)
    {t : ℝ} (ht : 0 ≤ t) : g t ≤ 0 := by
  rcases ht.eq_or_lt with rfl|ht
  · exact hz
  by_contra! hg
  have hp : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n,hn,hn'⟩ := (((hp.atTop_mul_const ht).eventually k).and
    ((hp.atTop_mul_const hg).eventually (eventually_gt_atTop c))).exists
  refine hn'.not_ge (le_trans ?_ hn)
  change 2^n * g t ≤ g (2^n * t)
  clear hn hn'
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc, two_mul (2^n * t)]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (h _ (by positivity))

/-- Doubling argument on rays. Uniformize the inequality and bound
for the pointwise representative (allowing ε slack), so as to use
Archimedeanity. -/
theorem ray_bound {F : (ι → ℝ) → Asymptotic u}
    (rep : ∃ f : ι → ℝ → ℝ, ∀ t, F t = Asymptotic.mk u fun i => f i (t i))
    (mid : ∀ t, 0 ≤ t → F t + F t ≤ F 0 + F (t+t))
    (bd : ∃ c, ∀ᶠ t in atTop, F t ≤ c)
    {t} (ht : 0 ≤ t) : F t ≤ F 0 := by
  obtain ⟨f,hf⟩ := rep
  obtain ⟨c,hc⟩ := bd
  obtain ⟨c,rfl⟩ := Asymptotic.mk_surjective _ c
  obtain ⟨s,hs⟩ := eventually_atTop.1 hc
  simp only [hf, ← Asymptotic.mk_add, Asymptotic.mk_le] at mid hs ⊢
  intro ε hε
  filter_upwards [
    ray_uniform 0 (fun i t => f i t + f i t ≤ f i 0 + f i (t+t) + ε)
      (fun t ht => mid t ht ε hε),
    ray_uniform s (fun i t => f i t ≤ c i + ε)
      (fun t ht => hs t ht ε hε)] with i h k
  change f i (t i) ≤ f i 0 + ε
  rw [← sub_nonpos]
  refine ray_growth (fun t => f i t - (f i 0 + ε))
    ?_ (by linarith) (c := c i - f i 0) ?_ (ht i)
  · intro t ht; linarith [h t ht]
  · filter_upwards [eventually_ge_atTop (s i)] with t ht; linarith [k t ht]

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [Costs]

theorem Ctx.price_mid (Γ₀ Γ₁ Γm : Ctx L C)
    (e₀ : Γ₀.A = Γm.A) (e₁ : Γ₁.A = Γm.A)
    (h : ∀ᶠ i in u, Body.Slide (1/2) (Γ₀.b i) (Γ₁.b i) (Γm.b i)) :
    Γm.price + Γm.price ≤ Γ₀.price + Γ₁.price := by
  simp only [price,e₀,e₁,← Asymptotic.mk_add]
  apply Asymptotic.mk_mono
  filter_upwards [Γ₀.sep, Γ₁.sep, Γm.sep, h] with i h₀ h₁ hm hi
  have k := Costs.cost_slide (Γm.A i) hi ⟨by norm_num, by norm_num⟩ h₀ h₁ hm
  linarith

omit [Costs] in
theorem slide_mid_shift {K : PriceModel} {X : Type} (b : Body K X) (s : Plane) :
    Body.Slide (1/2) b (b.shift (s+s)) (b.shift s) := by
  simpa [← two_smul ℝ, smul_smul] using (Body.Slide.refl (t := 1/2) b).shift 0 (s+s)

theorem Ctx.price_shift_double (Γ : Ctx L C) (s : ι → Plane) :
    (Γ.shift s).price + (Γ.shift s).price =
      Γ.price + (Γ.shift (s+s)).price := by
  rw [← shift_shift, price_shift (Γ.shift s), price_shift]
  simp only [shift_A]
  abel

/-! ### Saturation high up -/

omit [Costs] in
theorem exists_bound_temp (I : Sector) (S : Finset Plane) :
    ∃ t, ∀ r ∈ I, ∀ a ∈ S, temp r a ≤ t := by
  obtain ⟨t,ht⟩ := (isCompact_Icc (a := I.lo) (b := I.hi)).bddAbove_image
    (continuous_topTemp S).continuousOn
  exact ⟨t, fun r hr _ ha => (le_topTemp ha r).trans (ht ⟨r,hr,rfl⟩)⟩

theorem Raw.exists_high_var (P : Raw L X) (I : ι → Sector) :
    ∃ t : ι → ℝ, ∀ ⦃C : ι → Type⦄ [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
      ⦃Γ : Ctx L C⦄ ⦃x : ∀ i, C i → X i⦄, (∀ᶠ i in u, (Γ.A i).Typed (I i) (x i)) →
      Γ.At (fun i => up (t i)) x → Γ.Supplies P x := by
  obtain ⟨S,hS⟩ := Eventually.choice (weak P.valid).taps
  choose t ht using fun i => exists_bound_temp (I i) (S i)
  refine ⟨t, fun _ _ _ Γ x hx ha => Ctx.Occurs.supplies ⟨_, Γ.local_const P.B (fun _ => 0), ?_⟩⟩
  refine (Ctx.free_taps_of_at ha hx (T := S)
    (Eventually.of_forall fun i => by simpa using ht i)).mono ?_
  filter_upwards [hS] with i hi
  refine (Body.comap_mono hi _).trans ?_
  rw [Body.comap_taps]
  exact Body.taps_mono _ (by rfl) (fun _ _ e => Prod.ext e rfl)

theorem Raw.exists_high (P : Raw L X) (I : Sector) :
    ∃ t : ι → ℝ, ∀ ⦃C : ι → Type⦄ [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
      ⦃Γ : Ctx L C⦄ ⦃x : ∀ i, C i → X i⦄, Γ.Typed I x →
      Γ.At (fun i => up (t i)) x → Γ.Supplies P x :=
  P.exists_high_var (fun _ => I)

namespace Ctx

theorem at_shift_up (Γ : Ctx L C) (s : ι → ℝ) :
    ∀ᶠ t : ι → ℝ in atTop,
      (Γ.shift (fun i => up (t i))).At (fun i => up (s i)) (fun _ => id) := by
  obtain ⟨r,hr⟩ := Γ.exists_at
  filter_upwards [eventually_ge_atTop (s-r)] with t ht
  exact at_shift.mpr (hr.cool (Eventually.of_forall fun i _ => by
    simpa using sub_le_comm.mp (ht i)))

theorem supplies_shift_up (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    ∀ᶠ t : ι → ℝ in atTop, (Γ.shift (fun i => up (t i))).Supplies P x := by
  obtain ⟨I,hI⟩ := env_i_exists Γ.A
  obtain ⟨s,hs⟩ := P.exists_high_var I
  filter_upwards [Γ.at_shift_up s] with t ht
  exact hs (Eventually.of_forall fun i => (hI i).post (x i)) (ht.map x)

/-! ### Decoupling

Translate upward the second of two independent contexts. We claim that
the increment on any value, involving both assignments, cannot increase.
-/

/-- Add a tap to bound the asymptote. -/
theorem inc_prod_bdd (Γ : Ctx L C) (Δ : Ctx L D)
    (P : Raw L X) (z : ∀ i, C i × D i → X i) :
    ∃ c, ∀ᶠ t : ι → ℝ in atTop,
      (Γ.prod (Δ.shift (fun i => up (t i)))).inc P z ≤ c := by
  obtain ⟨I,hI⟩ := env_i_exists (Γ.prod Δ).A
  obtain ⟨s,hs⟩ := P.exists_high_var I
  let Γ' := Γ.more (fun i => Body.tap (L.lab i) (up (s i)) id)
  have h' : Γ'.At (fun i => up (s i)) (fun _ => id) :=
    at_body (Eventually.of_forall fun _ => by simp [Γ', add_assoc])
  refine ⟨Γ'.price - Γ.price, ?_⟩
  filter_upwards [Δ.at_shift_up s] with t ht
  let Δ' := Δ.shift (fun i => up (t i))
  have he : (Γ'.prod Δ').Supplies P z :=
    hs (Eventually.of_forall fun i => (hI i).post (z i))
      (((h'.ext (Γ'.prod_ext_left Δ')).pair
        (ht.ext (Γ'.prod_ext_right Δ'))).map z)
  have hm : ((Γ.prod Δ').att P z).price ≤ ((Γ'.prod Δ').att P z).price :=
    price_mono rfl (Eventually.of_forall fun _ =>
      add_le_add (Body.comap_mono (add_le_add (Body.comap_mono (Body.le_add ..) _) le_rfl) _) le_rfl)
  change (Γ.prod Δ').inc P z ≤ _
  rw [inc]
  refine (sub_le_sub (sub_le_sub hm le_rfl) le_rfl).trans ?_
  rw [← zero_add (Γ'.price - _), ← he.inc, inc, price_prod, price_prod]
  exact le_of_eq (by abel)

theorem inc_prod_mid (Γ : Ctx L C) (Δ : Ctx L D)
    (P : Raw L X) (z : ∀ i, C i × D i → X i) (s : ι → Plane) :
    (Γ.prod (Δ.shift s)).inc P z + (Γ.prod (Δ.shift s)).inc P z ≤
      (Γ.prod Δ).inc P z + (Γ.prod (Δ.shift (s+s))).inc P z := by
  simp only [inc, price_prod, sub_add_sub_comm]
  apply sub_le_sub _ le_rfl
  apply sub_le_sub
  · refine price_mid _ _ _ (by funext; simp) (by funext; simp) ?_
    exact Eventually.of_forall fun i =>
      (((Body.Slide.refl _).add ((slide_mid_shift _ (s i)).comap _)).comap _).add
        (Body.Slide.refl _)
  · exact le_of_eq (by
      rw [add_add_add_comm, ← price_shift_double]
      exact add_add_add_comm ..)

theorem inc_prod_shift_le (Γ : Ctx L C) (Δ : Ctx L D)
    (P : Raw L X) (z : ∀ i, C i × D i → X i)
    {t : ι → ℝ} (ht : 0 ≤ t) :
    (Γ.prod (Δ.shift (fun i => up (t i)))).inc P z ≤ (Γ.prod Δ).inc P z := by
  let G (s : ι → ℝ) := Γ.prod (Δ.shift (fun i => up (s i)))
  have hz : G 0 = Γ.prod Δ := by simp [G, ← Pi.zero_def]
  rw [← hz]
  refine ray_bound (F := fun s => (G s).inc P z) ?_ ?_ (inc_prod_bdd Γ Δ P z) ht
  · let cost {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
        (Θ : Ctx L E) (i) := (Θ.b i).cost (Θ.A i)
    refine ⟨fun i r => cost ((G (fun _ => r)).att P z) i -
      cost (G (fun _ => r)) i - cost P.seed i, ?_⟩
    intro s
    rw [inc]
    unfold price
    rw [← Asymptotic.mk_sub, ← Asymptotic.mk_sub]
    rfl
  · intro s _
    rw [hz]
    simp only [G, Pi.add_apply, up_add]
    exact inc_prod_mid Γ Δ P z (fun i => up (s i))

theorem inc_nonneg (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    0 ≤ Γ.inc P x := by
  obtain ⟨t,ht,k⟩ := ((eventually_ge_atTop 0).and (Γ.supplies_shift_up P x)).exists
  have h := Γ.inc_prod_shift_le Γ P (fun i p => x i p.2) ht
  rwa [inc_prod_right _ _ _ x, inc_prod_right _ _ _ x, k.inc] at h

theorem inc_le_inc_add (Γ : Ctx L C) (Δ : Ctx L D)
    (P : Raw L X) (x : ∀ i, C i → X i) (y : ∀ i, D i → X i) :
    Γ.inc P x ≤ (Γ.prod Δ).inc P (fun i p => x i p.1 + y i p.2) := by
  obtain ⟨t,ht,k⟩ := ((eventually_ge_atTop 0).and (Δ.supplies_shift_up P y)).exists
  refine le_trans ?_ (Γ.inc_prod_shift_le Δ P _ ht)
  rw [← inc_prod_left Γ (Δ.shift (fun i => up (t i))) P x]
  have e := (k.ext (Γ.prod_ext_right _)).inc_add (fun i p => x i p.1)
  rw [add_comm] at e
  exact le_of_eq e.symm

end Ctx
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_RawProducts
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Ctx

@[simps]
def pi {κ : Type} [Fintype κ] {C : κ → ι → Type}
    [∀ j i, Finite (C j i)] [∀ j i, Nonempty (C j i)]
    (Γ : ∀ j, Ctx L (C j)) : Ctx L (fun i => ∀ j, C j i) where
  A i := Env.pi (fun j => (Γ j).A i)
  b i := ∑ j, ((Γ j).b i).comap (fun z => z j)
  sep := by
    have h : ∀ᶠ i in u, ∀ j, ((Γ j).b i).Sep :=
      eventually_all.mpr fun j => (Γ j).sep
    exact h.mono fun _ h => Body.sep_pi h

end Ctx

variable [Costs]

section

variable {b : ∀ i, Body (L.lab i) (X i)}

theorem Raw.seed_price_ofBody (h : Valid L b) : (Raw.ofBody h).seed.price = 0 := by
  rw [Ctx.price, ← map_zero (Asymptotic.mk u)]
  apply Asymptotic.mk_congr
  filter_upwards [(weak h).const (Y := fun _ => Unit) 0] with i hi
  have hz : (Raw.ofBody h).seed.b i = 0 := by
    simp only [seed_b, ofBody, Body.comap_comap]
    exact hi
  rw [hz, ← Body.tap_const (a := 0) (y := ())]
  exact Costs.cost_tap_zero _ _

theorem Ctx.inc_ofBody (Γ : Ctx L C) (h : Valid L b) (x : ∀ i, C i → X i) :
    Γ.inc (Raw.ofBody h) x =
      (Γ.more (fun i => (b i).comap (x i))).price - Γ.price := by
  have he : (Γ.more (fun i => (b i).comap (x i))).Iso (Γ.att (Raw.ofBody h) x)
      (fun _ => Equiv.prodPUnit _) :=
    ⟨Eventually.of_forall fun _ _ _ _ => ⟨And.left, fun h => ⟨h, Env.rel_refl⟩⟩,
     Eventually.of_forall fun _ => by
       simp only [att_b, more_b, Raw.ofBody, Body.comap_add, Body.comap_comap]
       rfl⟩
  rw [inc, he.price, Raw.seed_price_ofBody, sub_zero]

theorem Ctx.supplies_ofBody (h : Valid L b) :
    Γ.Supplies (Raw.ofBody h) x ↔ Γ.Free (fun i => (b i).comap (x i)) := by
  simp only [Supplies, inc_ofBody, Free, sub_eq_zero, Body.comap_comap,
    Function.comp_def]

end

theorem Ctx.inc_tap (Γ : Ctx L C) (s : ι → Plane) (x : ∀ i, C i → X i) :
    Γ.inc (Raw.tap s) x =
      (Γ.more (fun i => Body.tap (L.lab i) (s i) (x i))).price - Γ.price := by
  simp [Raw.tap, inc_ofBody]

theorem Ctx.supplies_tap :
    Γ.Supplies (Raw.tap s) x ↔ Γ.At s x := by
  simp [Raw.tap, supplies_ofBody, At]

theorem Raw.seed_price_prod (P : Raw L X) (Q : Raw L Y) :
    (P.prod Q).seed.price = P.seed.price + Q.seed.price := by
  have he : (P.prod Q).seed = P.seed.prod Q.seed := by
    refine Ctx.ext rfl ?_
    funext i
    simp only [seed_b, prod, Ctx.prod_b, Body.comap_add, Body.comap_comap]
    rfl
  rw [he, Ctx.price_prod]

theorem Ctx.inc_prod (Γ : Ctx L C) (P : Raw L X) (Q : Raw L Y)
    (x : ∀ i, C i → X i) (y : ∀ i, C i → Y i) :
    Γ.inc (P.prod Q) (fun i c => (x i c,y i c)) =
      Γ.inc P x + (Γ.att P x).inc Q (fun i p => y i p.1) := by
  have he : (Γ.att (P.prod Q) (fun i c => (x i c, y i c))).Iso
      ((Γ.att P x).att Q (fun i p => y i p.1))
      (fun _ => Equiv.prodAssoc ..) :=
    ⟨Eventually.of_forall fun _ _ _ _ => and_assoc,
     Eventually.of_forall fun _ => by
       simp only [att_b, Raw.prod, Body.comap_add, Body.comap_comap]
       exact add_assoc ..⟩
  unfold inc
  rw [he.price, Raw.seed_price_prod]
  abel

theorem Ctx.supplies_prod {P : Raw L X} {Q : Raw L Y} :
    Γ.Supplies (P.prod Q) (fun i c => (x i c,y i c)) ↔
      Γ.Supplies P x ∧ Γ.Supplies Q y := by
  constructor
  · intro h
    constructor
    · intro D _ _ Δ f e
      have he := h e
      rw [inc_prod _ _ _ (fun i d => x i (f i d)) (fun i d => y i (f i d))] at he
      exact ((add_eq_zero_iff_of_nonneg (inc_nonneg _ _ _) (inc_nonneg _ _ _)).mp he).1
    · intro D _ _ Δ f e
      have he := h e
      rw [inc_prod _ _ _ (fun i d => x i (f i d)) (fun i d => y i (f i d)),
          inc_swap _ _ _ _ (fun i d => y i (f i d))] at he
      exact ((add_eq_zero_iff_of_nonneg (inc_nonneg _ _ _) (inc_nonneg _ _ _)).mp he).1
  · intro h D _ _ Δ f e
    rw [inc_prod _ _ _ (fun i d => x i (f i d)) (fun i d => y i (f i d)),
        (h.1.ext e).inc, (h.1.ext e).inc_att _ (fun i d => y i (f i d)), (h.2.ext e).inc, add_zero]

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationSamples
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation
open scoped Classical

variable {ι : Type} {Tag : Type 1}

inductive Address (Args : Tag → ι → Type)
  | root
  | fresh (r : ℕ) (tag : Tag) (n : ℕ) (f : ∀ i, (Fin n → ℕ) → Args tag i)
      (children : Fin n → Address Args)

abbrev Sample (Args : Tag → ι → Type) := Address Args → ℕ

variable {Args : Tag → ι → Type}

def Address.nonce : Address Args → ℕ
  | .root => 0
  | .fresh r _ _ _ _ => r

def Address.request : Address Args → Option (Σ tag, ∀ i, Sample Args → Args tag i)
  | .root => none
  | .fresh _ tag _ f children => some ⟨tag, fun i ω => f i (ω ∘ children)⟩

/-- Projection of the sample space onto one chart. -/
structure Projection (Args : Tag → ι → Type) (C : ι → Type) where
  map : ∀ i, Sample Args → C i
  surj : ∀ i, Function.Surjective (map i)
  supp : Finset (Address Args)
  dep : ∀ i ⦃ω ω'⦄, Set.EqOn ω ω' supp → map i ω = map i ω'

variable {C : ι → Type} (p : Projection Args C)

/-- Coordinates request `(tag,x)` at some fresh address. -/
theorem Projection.exists_address (tag : Tag) (x : ∀ i, C i → Args tag i) :
    ∃ a ∉ p.supp, a.request = some ⟨tag, fun i ω => x i (p.map i ω)⟩ := by
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset (p.supp.image Address.nonce)
  let n := Fintype.card p.supp
  let e : Fin n ≃ p.supp := (Fintype.equivFin p.supp).symm
  let c := Subtype.val ∘ e
  have hc := Subtype.val_injective.comp e.injective
  refine ⟨Address.fresh r tag n (fun i y => x i (p.map i (Function.extend c y 0))) c,
    fun h => hr (Finset.mem_image_of_mem _ h), ?_⟩
  rw [Address.request]
  congr 2
  funext i ω
  apply congrArg (x i)
  apply p.dep
  intro a ha
  obtain ⟨k,rfl⟩ : ∃ k, c k = a := ⟨e.symm ⟨a,ha⟩, by simp [c]⟩
  exact hc.extend_apply _ _ _

variable (Y : ι → Type) [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

/-- Use an address as a variable (via a surjection from ℕ). -/
def letter (a : Address Args) (i : ι) (ω : Sample Args) : Y i :=
  (exists_surjective_nat (Y i)).choose (ω a)

/-- The root projection. -/
def Projection.root : Projection Args Y where
  map := letter Y .root
  surj i y := by
    obtain ⟨r,hr⟩ := (exists_surjective_nat (Y i)).choose_spec y
    exact ⟨fun _ => r, hr⟩
  supp := {.root}
  dep i _ _ e := congrArg (exists_surjective_nat (Y i)).choose (e <| Finset.mem_singleton_self _)

/-- Add a fresh variable to the chart projection. -/
def Projection.fresh (a : Address Args) (ha : a ∉ p.supp) :
    Projection Args (fun i => C i × Y i) where
  map i ω := (p.map i ω, letter Y a i ω)
  surj i z := by
    obtain ⟨ω,hω⟩ := p.surj i z.1
    obtain ⟨r,hr⟩ := (exists_surjective_nat (Y i)).choose_spec z.2
    refine ⟨Function.update ω a r, Prod.ext ((p.dep i ?_).trans hω) ?_⟩
    · exact fun _ hk => Function.update_of_ne (by rintro rfl; contradiction) _ _
    · simpa only [letter, Function.update_self] using hr
  supp := insert a p.supp
  dep i _ _ e := Prod.ext (p.dep i (fun _ h => e (Finset.mem_insert_of_mem h)))
    (congrArg (exists_surjective_nat (Y i)).choose (e <| Finset.mem_insert_self ..))

end OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}

namespace Saturation

/-- Tag of a witness request: a raw probe. -/
structure Tag (L : Series u) where
  X : ι → Type
  [fin : ∀ i, Finite (X i)]
  [grp : ∀ i, AddCommGroup (X i)]
  probe : Raw L X

attribute [instance] Tag.fin Tag.grp

abbrev Args (L : Series u) : Tag L → ι → Type := Tag.X

end Saturation

abbrev Samples (L : Series u) := Saturation.Sample (Saturation.Args L)

namespace Saturation

/-- Chart: context plus projection of the samples. -/
structure Chart (L : Series u) where
  C : ι → Type
  [fin : ∀ i, Finite (C i)]
  [ne : ∀ i, Nonempty (C i)]
  ctx : Ctx L C
  proj : Projection (Args L) C

attribute [instance] Chart.fin Chart.ne

def Chart.root (Γ : Ctx L C) : Chart L where
  C := C
  ctx := Γ
  proj := Projection.root C

structure Edge (c : Chart L) where
  tag : Tag L
  x : ∀ i, c.C i → tag.X i
  supplies : c.ctx.Supplies tag.probe x
  addr : Address (Args L)
  fresh : addr ∉ c.proj.supp
  request : addr.request = some ⟨tag, fun i ω => x i (c.proj.map i ω)⟩

variable {c d e : Chart L}

theorem Edge.addr_injective : Function.Injective (Edge.addr (c := c)) := by
  rintro ⟨t,x,_,a,_,hx⟩ ⟨t',x',_,a',_,hx'⟩ h
  obtain rfl : a = a' := h
  obtain rfl : t = t' := congrArg Sigma.fst (Option.some.inj (hx.symm.trans hx'))
  have hmap := eq_of_heq (Sigma.mk.inj (Option.some.inj (hx.symm.trans hx'))).2
  obtain rfl : x = x' := by
    funext i b
    obtain ⟨ω,rfl⟩ := c.proj.surj i b
    exact congrFun (congrFun hmap i) ω
  rfl

def Edge.target (f : Edge c) : Chart L where
  C i := c.C i × f.tag.probe.Y i
  ctx := c.ctx.att f.tag.probe f.x
  proj := c.proj.fresh f.tag.probe.Y f.addr f.fresh

structure Iso (c d : Chart L) where
  e : ∀ i, d.C i ≃ c.C i
  ctx : c.ctx.Iso d.ctx e
  map : ∀ i ω, e i (d.proj.map i ω) = c.proj.map i ω
  supp : c.proj.supp = d.proj.supp

inductive Step (c : Chart L) : Chart L → Prop where
  | iso {d : Chart L} : Iso c d → Step c d
  | edge (f : Edge c) : Step c f.target

instance instPreorderChart : Preorder (Chart L) where
  le := Relation.ReflTransGen Step
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

theorem Step.le (h : Step c d) : c ≤ d :=
  Relation.ReflTransGen.single h

/-- Attach a supplied probe using a fresh address in the sample space. -/
theorem exists_att [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : Raw L X) (x : ∀ i, c.C i → X i)
    (h : c.ctx.Supplies P x) :
    ∃ p : Projection (Args L) (fun i => c.C i × P.Y i),
      c ≤ (⟨_, c.ctx.att P x, p⟩ : Chart L) ∧
      ∀ i ω, (p.map i ω).1 = c.proj.map i ω := by
  let t : Tag L := ⟨_, P⟩
  obtain ⟨a,ha,hr⟩ := c.proj.exists_address t x
  exact ⟨_, (Step.edge ⟨t,x,h,a,ha,hr⟩).le, fun _ _ => rfl⟩

end Saturation
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationWorld
attribute [-simp] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
open Saturation

namespace Saturation.Chart

def sectionMap (c : Chart L) (i : ι) (t : c.C i) : Samples L :=
  (c.proj.surj i t).choose

@[simp] theorem map_sectionMap (c : Chart L) (i : ι) (t : c.C i) :
    c.proj.map i (c.sectionMap i t) = t :=
  (c.proj.surj i t).choose_spec

/-- Evaluate a world value in chart coordinates. -/
def eval (c : Chart L) (x : ∀ i, Samples L → X i) (i : ι) (t : c.C i) : X i :=
  x i (c.sectionMap i t)

/-- Evaluation specializes back to the original value (eventually). -/
def Recovers (c : Chart L) (x : ∀ i, Samples L → X i) : Prop :=
  ∀ᶠ i in u, ∀ ω, c.eval x i (c.proj.map i ω) = x i ω

/-- Lift a chart value to the sample space. -/
def lift (c : Chart L) (x : ∀ i, c.C i → X i) (i : ι) (ω : Samples L) : X i :=
  x i (c.proj.map i ω)

end Saturation.Chart

/-- A chart determines a saturated world. -/
structure World (L : Series u) where
  root : Chart L
  offset : ι → Plane

namespace World

def ofCtx (Γ : Ctx L C) : World L :=
  ⟨Chart.root Γ, 0⟩

def shiftSeq (W : World L) (s : ι → Plane) : World L :=
  ⟨W.root, W.offset + s⟩

def shift (W : World L) (a : Plane) : World L :=
  W.shiftSeq (fun _ => a)

abbrev Ω (_W : World L) := Samples L

abbrev Val (W : World L) (X : ι → Type) := ∀ i, W.Ω → X i

def generic (Γ : Ctx L C) : (ofCtx Γ).Val C :=
  (ofCtx Γ).root.proj.map

/-- Filter of sufficiently large charts. -/
def charts (W : World L) : Filter (Chart L) :=
  map (Subtype.val : Set.Ici W.root → _) atTop

def ctx (W : World L) (c : Chart L) : Ctx L c.C :=
  c.ctx.shift W.offset

def Adm (W : World L) (x : W.Val X) : Prop :=
  ∀ᶠ c in W.charts, c.Recovers x

def Typed (W : World L) (I : Sector) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Typed I (c.eval x)

def Local (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Local A (c.eval x)

def AtSeq (W : World L) (s : ι → Plane) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).At s (c.eval x)

def At (W : World L) (a : Plane) (x : W.Val X) : Prop :=
  W.AtSeq (fun _ => a) x

def Assigns (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Assigns A (c.eval x)

def Supplies [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (W : World L) (P : Raw L X) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Supplies P (c.eval x)

/-- A body is free on a given value (occurrence). -/
def Free (W : World L) (b : ∀ i, Body (L.lab i) (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Free (fun i => (b i).comap (c.eval x i))

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationDiamond
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace Saturation

variable {c d e : Chart L}

def Iso.symm (h : Iso c d) : Iso d c where
  e i := (h.e i).symm
  ctx := h.ctx.symm
  map i ω := (h.e i).symm_apply_eq.mpr (h.map i ω).symm
  supp := h.supp.symm

/-- Edge following an isomorphism. -/
def Edge.transport (f : Edge c) (h : Iso c d) : Edge d where
  tag := f.tag
  x i t := f.x i (h.e i t)
  supplies := f.supplies.ext h.ctx.ext
  addr := f.addr
  fresh := h.supp ▸ f.fresh
  request := by simpa only [h.map] using f.request

def Edge.iso_transport (f : Edge c) (h : Iso c d) :
    Iso f.target (f.transport h).target where
  e i := (h.e i).prodCongr (Equiv.refl _)
  ctx := h.ctx.att _ _
  map i ω := Prod.ext (h.map i ω) rfl
  supp := congrArg (insert f.addr) h.supp

/-- Edge following a distinct edge. -/
def Edge.after (f g : Edge c) (h : f.addr ≠ g.addr) : Edge g.target where
  tag := f.tag
  x i p := f.x i p.1
  supplies := f.supplies.ext (c.ctx.att_ext ..)
  addr := f.addr
  fresh := fun m => f.fresh ((Finset.mem_insert.mp m).resolve_left h)
  request := f.request

def Edge.swap (f g : Edge c) (h : f.addr ≠ g.addr) :
    Iso (g.after f (Ne.symm h)).target (f.after g h).target where
  e _ := swap3 ..
  ctx := c.ctx.att_swap ..
  map _ _ := rfl
  supp := Finset.insert_comm ..

/-- Amalgamation: the free-attachment preorder is confluent. -/
theorem diamond (hd : c ≤ d) (he : c ≤ e) : ∃ k, d ≤ k ∧ e ≤ k := by
  refine Relation.church_rosser (r := Step) ?_ hd he
  rintro c d e hd (h | g)
  · exact ⟨d, .refl, .tail (.single (.iso h.symm)) hd⟩
  rcases hd with h | f
  · exact ⟨_, .single (.edge (g.transport h)), .single (.iso (g.iso_transport h))⟩
  by_cases h : f.addr = g.addr
  · obtain rfl := Edge.addr_injective h
    exact ⟨_, .refl, .refl⟩
  · exact ⟨_, .single (.edge (g.after f (Ne.symm h))),
        .tail (.single (.edge (f.after g h))) (.iso (g.swap f (Ne.symm h)))⟩

instance instIsDirectedOrderElemChartIci (c : Chart L) : IsDirectedOrder (Set.Ici c) := by
  constructor
  rintro ⟨_,hd⟩ ⟨_,he⟩
  obtain ⟨k,hdk,hek⟩ := diamond hd he
  exact ⟨⟨k,le_trans hd hdk⟩, hdk, hek⟩

end Saturation

namespace World

instance instNeBotChartCharts (W : World L) : W.charts.NeBot := by unfold charts; infer_instance

theorem eventually_ge {c : Chart L} (hc : W.root ≤ c) : ∀ᶠ d in W.charts, c ≤ d :=
  eventually_ge_atTop (⟨c,hc⟩ : Set.Ici W.root)

theorem eventually_root_le (W : World L) : ∀ᶠ c in W.charts, W.root ≤ c :=
  eventually_ge le_rfl

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationTyping
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation.instIsDirectedOrderElemChartIci _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.instNeBotChartCharts
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace World

theorem adm_const (W : World L) (f : ∀ i, X i) :
    W.Adm (fun i _ => f i) :=
  .of_forall fun _ => .of_forall fun _ _ => rfl

theorem Adm.of_factors (hx : W.Adm x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.Adm y :=
  hx.mono fun _ hc => (hc.and h).mono fun _ h ω => h.2 _ _ (h.1 ω)

theorem Adm.congr (hx : W.Adm x) (h : ∀ᶠ i in u, x i = x' i) : W.Adm x' :=
  hx.of_factors (h.mono fun i hi => by rw [hi]; simp)

theorem Adm.map (hx : W.Adm x) (f : ∀ i, X i → Y i) :
    W.Adm (fun i w => f i (x i w)) :=
  hx.of_factors (.of_forall fun i _ _ => congrArg (f i))

theorem Adm.pair (hx : W.Adm x) (hy : W.Adm y) :
    W.Adm (fun i w => (x i w, y i w)) :=
  (hx.and hy).mono fun _ hc => (hc.1.and hc.2).mono fun _ h ω => Prod.ext (h.1 ω) (h.2 ω)

theorem local_const (W : World L) (A : ∀ i, Env (X i)) (f : ∀ i, X i) :
    W.Local A (fun i _ => f i) :=
  ⟨adm_const .., .of_forall fun _ => .of_forall fun _ _ _ _ _ => Env.rel_refl⟩

theorem Local.map (hx : W.Local A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) :
    W.Local B (fun i w => f i (x i w)) :=
  ⟨hx.1.map _, hx.2.mono fun _ hc => (hc.and hf).mono fun _ hi => hi.2.comp hi.1⟩

theorem local_prod {z : W.Val (fun i => X i × Y i)} :
    W.Local (fun i => (A i).prod (B i)) z ↔
      W.Local A (fun i w => (z i w).1) ∧ W.Local B (fun i w => (z i w).2) := by
  constructor
  · exact fun h => ⟨h.map (.of_forall fun _ => Env.local_fst),
                     h.map (.of_forall fun _ => Env.local_snd)⟩
  · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    exact ⟨hx.pair hy, (hx'.and hy').mono fun _ hc =>
      (hc.1.and hc.2).mono fun _ h _ _ _ r => ⟨h.1 r,h.2 r⟩⟩

theorem local_atom :
    W.Local (fun i => Env.atom I (X i)) x ↔ W.Typed I x := by
  simp [Local, Typed, Ctx.Local, Ctx.Typed]

theorem Local.typed (hx : W.Local A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    W.Typed I (fun i w => f i (x i w)) :=
  local_atom.mp (hx.map (hf.mono fun _ => Env.local_atom.mpr))

theorem Typed.mono (hx : W.Typed I x) (h : I ≤ J) : W.Typed J x :=
  ⟨hx.1, hx.2.mono fun _ hc => hc.mono fun _ hi => hi.mono h⟩

theorem typed_const (W : World L) (I : Sector) (f : ∀ i, X i) :
    W.Typed I (fun i _ => f i) :=
  local_atom.mp (local_const ..)

theorem Typed.map (hx : W.Typed I x) (f : ∀ i, X i → Y i) :
    W.Typed I (fun i w => f i (x i w)) :=
  (local_atom.mpr hx).typed (.of_forall fun _ => Env.typed_atom)

theorem Typed.pair (hx : W.Typed I x) (hy : W.Typed I y) :
    W.Typed I (fun i w => (x i w, y i w)) :=
  ⟨hx.1.pair hy.1, (hx.2.and hy.2).mono fun _ hc =>
    (hc.1.and hc.2).mono fun _ h _ _ r => Prod.ext (h.1 r) (h.2 r)⟩

theorem Typed.map₂ (hx : W.Typed I x) (hy : W.Typed I y)
    (f : ∀ i, X i → Y i → Z i) :
    W.Typed I (fun i w => f i (x i w) (y i w)) :=
  (hx.pair hy).map fun i z => f i z.1 z.2

@[simp] theorem typed_zero [∀ i, Zero (X i)] : W.Typed I (0 : W.Val X) :=
  W.typed_const _ (fun _ => 0)

theorem Typed.neg [∀ i, Neg (X i)] (hx : W.Typed I x) : W.Typed I (-x) :=
  hx.map fun _ a => -a

theorem Typed.add [∀ i, Add (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x + x') :=
  hx.map₂ hx' fun _ a b => a + b

theorem Typed.sub [∀ i, Sub (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x - x') :=
  hx.map₂ hx' fun _ a b => a - b

@[simp] theorem shiftSeq_zero (W : World L) : W.shiftSeq 0 = W := by simp [shiftSeq]
@[simp] theorem shift_zero (W : World L) : W.shift 0 = W := W.shiftSeq_zero

theorem shiftSeq_shiftSeq (W : World L) (s t : ι → Plane) :
    (W.shiftSeq s).shiftSeq t = W.shiftSeq (s+t) := by simp [shiftSeq, add_assoc]

@[simp] theorem shiftSeq_typed : (W.shiftSeq s).Typed I x ↔ W.Typed I x := Iff.rfl
@[simp] theorem shift_typed : (W.shift a).Typed I x ↔ W.Typed I x := Iff.rfl

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace World

variable {c d : Chart L}

/-- For comparable charts, a supply-reflecting context map. -/
structure Transition (c d : Chart L) where
  f : ∀ i, d.C i → c.C i
  map : ∀ i ω, f i (d.proj.map i ω) = c.proj.map i ω
  ext : c.ctx.Ext d.ctx f
  supplies {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : Raw L X) (x : ∀ i, c.C i → X i) :
    d.ctx.Supplies P (fun i t => x i (f i t)) ↔ c.ctx.Supplies P x

theorem transition [Costs] (h : c ≤ d) : Nonempty (Transition c d) := by
  change Relation.ReflTransGen Step c d at h
  induction h with
  | refl => exact ⟨fun _ => id, fun _ _ => rfl, Ctx.ext_refl _, fun _ _ => Iff.rfl⟩
  | @tail d e _ h ih =>
    obtain ⟨g⟩ := ih
    have : Nonempty (Transition d e) := by
      rcases h with h | f
      · exact ⟨_, h.map, h.ctx.ext, fun _ _ => h.ctx.supplies⟩
      · exact ⟨fun _ => Prod.fst, fun _ _ => rfl, Ctx.att_ext .., fun _ _ => f.supplies.att⟩
    obtain ⟨k⟩ := this
    refine ⟨fun i t => g.f i (k.f i t), fun i ω => ?_, g.ext.trans k.ext, ?_⟩
    · rw [k.map, g.map]
    · intro _ _ _ P x
      exact (k.supplies P (fun i t => x i (g.f i t))).trans (g.supplies P x)

theorem Transition.eval_lift (g : Transition c d) (x : ∀ i, c.C i → X i) :
    d.eval (c.lift x) = fun i t => x i (g.f i t) := by
  funext i t
  unfold Chart.eval Chart.lift
  rw [← g.map, Chart.map_sectionMap]

theorem Transition.ext_ctx (g : Transition c d) (W : World L) :
    (W.ctx c).Ext (W.ctx d) g.f :=
  g.ext.shift _

variable [Costs]

theorem lift_adm (hc : W.root ≤ c) (x : ∀ i, c.C i → X i) :
    W.Adm (c.lift x) := by
  refine (eventually_ge hc).mono fun d hd => ?_
  obtain ⟨g⟩ := transition hd
  unfold Chart.Recovers
  rw [g.eval_lift]
  exact .of_forall fun i ω => congrArg _ (g.map i ω)

variable {x : ∀ i, c.C i → X i}

theorem lift_typed (hc : W.root ≤ c) (h : (W.ctx c).Typed I x) :
    W.Typed I (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)

theorem lift_local (hc : W.root ≤ c) (h : (W.ctx c).Local A x) :
    W.Local A (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)

theorem lift_assigns (hc : W.root ≤ c) (h : (W.ctx c).Assigns A x) :
    W.Assigns A (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)

theorem lift_free {b : ∀ i, Body (L.lab i) (X i)}
    (hc : W.root ≤ c) (h : (W.ctx c).Free (fun i => (b i).comap (x i))) :
    W.Free b (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  simpa [Function.comp_def] using h.ext (g.ext_ctx W)

section
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] {P : Raw L X}

theorem ctx_supplies :
    (W.ctx c).Supplies P x ↔ c.ctx.Supplies (P.shift (-W.offset)) x := by
  rw [← Ctx.supplies_shift (s := -W.offset), ctx, Ctx.shift_shift, add_neg_cancel,
    Ctx.shift_zero]

theorem lift_supplies (hc : W.root ≤ c) :
    W.Supplies P (c.lift x) ↔ (W.ctx c).Supplies P x := by
  unfold Supplies
  rw [and_iff_right (lift_adm hc x)]
  refine Iff.trans ?_ (eventually_const (f := W.charts))
  apply eventually_congr
  refine (eventually_ge hc).mono fun d hd => ?_
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift, ctx_supplies, ctx_supplies, g.supplies]

end

omit [Costs] in
theorem ctx_ofCtx (Γ : Ctx L C) :
    (ofCtx Γ).ctx (ofCtx Γ).root = Γ :=
  Γ.shift_zero

variable {Γ : Ctx L C} {x : ∀ i, C i → X i}

theorem generic_typed (h : Γ.Typed I x) :
    (ofCtx Γ).Typed I (fun i ω => x i (generic Γ i ω)) :=
  lift_typed (W := ofCtx Γ) (x := x) le_rfl (by rw [ctx_ofCtx]; exact h)

theorem generic_assigns (h : Γ.Assigns A x) :
    (ofCtx Γ).Assigns A (fun i ω => x i (generic Γ i ω)) :=
  lift_assigns (W := ofCtx Γ) (x := x) le_rfl (by rw [ctx_ofCtx]; exact h)

theorem generic_supplies [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] {P : Raw L X} :
    (ofCtx Γ).Supplies P (fun i ω => x i (generic Γ i ω)) ↔ Γ.Supplies P x := by
  exact (lift_supplies (W := ofCtx Γ) (x := x) le_rfl).trans (by rw [ctx_ofCtx])

theorem supplies_iff_ctx
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
    {P : Raw L Y} {Q : Raw L Z}
    {f : ∀ i, X i → Y i} {g : ∀ i, X i → Z i} :
    (∀ (W : World L) (x : W.Val X), W.Assigns A x →
      W.Supplies P (fun i w => f i (x i w)) → W.Supplies Q (fun i w => g i (x i w))) ↔
    (∀ (C : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
      (Γ : Ctx L C) (x : ∀ i, C i → X i), Γ.Assigns A x →
      Γ.Supplies P (fun i c => f i (x i c)) → Γ.Supplies Q (fun i c => g i (x i c))) := by
  constructor
  · intro h C _ _ Γ x hx hp
    exact generic_supplies.mp (h _ _ (generic_assigns hx)
      (generic_supplies (x := fun i c => f i (x i c)) |>.mpr hp))
  · intro h W x hx hp
    refine ⟨hx.1.map _, (hx.2.and hp.2).mono fun c hc => ?_⟩
    exact h _ _ _ hc.1 hc.2

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationAssignments
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace World

theorem shiftSeq_ctx (W : World L) (s : ι → Plane) (c : Chart L) :
    (W.shiftSeq s).ctx c = (W.ctx c).shift s :=
  (Ctx.shift_shift ..).symm

theorem assigns_iff : W.Assigns A x ↔ W.Local A x ∧ W.At 0 x := by
  unfold Assigns Local At AtSeq Ctx.Assigns
  rw [eventually_and]
  rw [and_and_and_comm, and_self]; rfl

theorem atSeq_const (W : World L) (s : ι → Plane) (f : ∀ i, X i) :
    W.AtSeq s (fun i _ => f i) :=
  ⟨adm_const .., .of_forall fun _ => Ctx.at_const ..⟩

theorem at_const (W : World L) (a : Plane) (f : ∀ i, X i) :
    W.At a (fun i _ => f i) :=
  atSeq_const ..

theorem Assigns.zero (hx : W.Assigns A x) : W.At 0 x :=
  (assigns_iff.mp hx).2

@[simp] theorem atSeq_zero [∀ i, Zero (X i)] : W.AtSeq s (0 : W.Val X) :=
  W.atSeq_const _ (fun _ => 0)

@[simp] theorem at_zero [∀ i, Zero (X i)] : W.At a (0 : W.Val X) :=
  W.at_const _ (fun _ => 0)

variable [Costs]

theorem AtSeq.cool_on (hx : W.AtSeq s x) (hi : W.Typed I x)
    (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (t i) ≤ temp r (s i)) :
    W.AtSeq t x :=
  ⟨hx.1, (hx.2.and hi.2).mono fun _ hc => hc.1.cool_on hc.2 h⟩

theorem AtSeq.of_factors (hx : W.AtSeq s x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.AtSeq s y :=
  ⟨hx.1.of_factors h, hx.2.mono fun _ hc =>
    hc.of_factors (h.mono fun _ hi _ _ => hi _ _)⟩

theorem AtSeq.map (hx : W.AtSeq s x) (f : ∀ i, X i → Y i) :
    W.AtSeq s (fun i w => f i (x i w)) :=
  hx.of_factors (.of_forall fun i _ _ => congrArg (f i))

theorem At.map (hx : W.At a x) (f : ∀ i, X i → Y i) :
    W.At a (fun i w => f i (x i w)) :=
  AtSeq.map hx f

theorem shiftSeq_atSeq : (W.shiftSeq t).AtSeq s x ↔ W.AtSeq (s-t) x := by
  unfold AtSeq
  simp_rw [shiftSeq_ctx, Ctx.at_shift]
  rfl

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_SaturationSupplies
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation

namespace World

section
variable {b b' : ∀ i, Body (L.lab i) (X i)}

theorem Free.congr (h : W.Free b x) (he : ∀ᶠ i in u, x i = x' i) : W.Free b x' :=
  ⟨h.1.congr he, h.2.mono fun _ hc => hc.congr (he.mono fun i hi => by
    unfold Chart.eval; rw [hi])⟩

theorem free_comap {f : ∀ i, Y i → X i} :
    W.Free (fun i => (b i).comap (f i)) y ↔
      W.Adm y ∧ W.Free b (fun i w => f i (y i w)) := by
  unfold Free
  simp only [Body.comap_comap, Function.comp_def]
  exact ⟨fun h => ⟨h.1, h.1.map f, h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩

end

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Raw L X} {Q : Raw L Y}

theorem Supplies.congr (h : W.Supplies P x) (he : ∀ᶠ i in u, x i = x' i) :
    W.Supplies P x' :=
  ⟨h.1.congr he, h.2.mono fun _ hc => hc.congr (he.mono fun i hi => by
    unfold Chart.eval; rw [hi])⟩

variable [Costs]

theorem supplies_const (W : World L) (P : Raw L X) (x : ∀ i, X i) :
    W.Supplies P (fun i _ => x i) :=
  ⟨adm_const .., .of_forall fun _ => Ctx.supplies_const ..⟩

theorem Supplies.neg (h : W.Supplies P x) : W.Supplies P (-x) :=
  ⟨h.1.map (fun _ => (-·)), h.2.mono fun _ hc => hc.neg⟩

theorem Supplies.add (h : W.Supplies P x) (h' : W.Supplies P x') :
    W.Supplies P (x+x') :=
  ⟨(h.1.pair h'.1).map (fun _ z => z.1 + z.2),
    (h.2.and h'.2).mono fun _ hc => hc.1.add hc.2⟩

theorem supplies_shift :
    (W.shiftSeq s).Supplies (P.shift s) x ↔ W.Supplies P x := by
  unfold Supplies
  simp_rw [shiftSeq_ctx, Ctx.supplies_shift]
  rfl

theorem supplies_tap : W.Supplies (Raw.tap s) x ↔ W.AtSeq s x := by
  simp [Supplies, AtSeq, Ctx.supplies_tap]

theorem supplies_prod :
    W.Supplies (P.prod Q) (fun i w => (x i w, y i w)) ↔
      W.Supplies P x ∧ W.Supplies Q y := by
  unfold Supplies
  rw [and_and_and_comm, ← eventually_and]
  exact and_congr
    ⟨fun h => ⟨h.map (fun _ => Prod.fst), h.map (fun _ => Prod.snd)⟩, fun h => h.1.pair h.2⟩
    (eventually_congr (.of_forall fun _ => Ctx.supplies_prod))

theorem Supplies.eval (h : W.Supplies P x) {c : Chart L} (hc : W.root ≤ c)
    (r : c.Recovers x) : (W.ctx c).Supplies P (c.eval x) :=
  (lift_supplies hc).mp (h.congr (r.mono fun _ hi => (funext hi).symm))

/-- Saturation: supply is equivalent to occurrence, with an actual seed value as witness. -/
theorem supplies_iff :
    W.Supplies P x ↔ ∃ y : W.Val P.Y, W.Local P.B y ∧
      W.Free P.b (fun i w => (x i w, y i w)) := by
  constructor
  · intro h
    obtain ⟨c,hc,r⟩ := (W.eventually_root_le.and h.1).exists
    -- Attach in the original coordinate frame.
    let P' := P.shift (-W.offset)
    obtain ⟨p,hp,hmap⟩ := exists_att (c := c) P' _ (ctx_supplies.mp (h.eval hc r))
    let d : Chart L := ⟨_, c.ctx.att P' (c.eval x), p⟩
    have hd : W.root ≤ d := hc.trans hp
    let x' : ∀ i, d.C i → X i := fun i t => c.eval x i t.1
    have e : ∀ᶠ i in u, d.lift x' i = x i :=
      r.mono fun _ hi => funext fun ω => (congrArg _ (hmap _ ω)).trans (hi ω)
    have hocc : (W.ctx d).Occurs P x' := by
      rw [← Ctx.occurs_shift (s := -W.offset), ctx, Ctx.shift_shift, add_neg_cancel,
        Ctx.shift_zero]
      exact c.ctx.occurs_att ..
    obtain ⟨y,hy,hf⟩ := hocc
    exact ⟨d.lift y, lift_local hd hy,
      (lift_free hd hf).congr (e.mono fun _ hi =>
        funext fun ω => Prod.ext (congrFun hi ω) rfl)⟩
  · rintro ⟨y,hy,hf⟩
    exact ⟨hf.1.map (fun _ => Prod.fst), (hy.2.and hf.2).mono fun _ hc =>
      Ctx.Occurs.supplies ⟨_,hc.1,hc.2⟩⟩

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeBasic
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

structure Probe (L : Series u) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] where
  ofPred ::
  pred : ∀ W : World L, W.Val X → Prop
  repr : ∃ p : Raw L X, pred = fun W x => W.Typed I x ∧ W.Supplies p x

def World.Has (W : World L) (P : Probe L I X) (x : W.Val X) : Prop :=
  P.pred W x

variable {P Q : Probe L I X}

namespace Probe

/-- Project raw probe to probe on sector I. -/
def mk (I : Sector) (P : Raw L X) : Probe L I X :=
  ⟨_,P,rfl⟩

theorem ext (h : ∀ (W : World L) (x : W.Val X), W.Has P x ↔ W.Has Q x) : P = Q := by
  have he : P.pred = Q.pred := by funext W x; exact propext (h W x)
  cases P; cases Q; cases he; rfl

instance instPartialOrder : PartialOrder (Probe L I X) where
  le P Q := ∀ (W : World L) (x : W.Val X), W.Has Q x → W.Has P x
  le_refl _ _ _ h := h
  le_trans _ _ _ h k W x := (h W x) ∘ (k W x)
  le_antisymm _ _ h k := ext fun W x => ⟨k W x, h W x⟩

def rep (P : Probe L I X) : Raw L X := P.repr.choose

@[simp] theorem mk_rep (P : Probe L I X) : mk I P.rep = P := by
  refine ext fun W x => ?_
  unfold World.Has
  exact iff_of_eq (congrFun (congrFun P.repr.choose_spec W) x).symm

theorem mk_surjective : Function.Surjective (mk I : Raw L X → _) :=
  fun P => ⟨_,mk_rep P⟩

end Probe

theorem Probe.le_iff :
    P ≤ Q ↔ ∀ (W : World L) (x : W.Val X), W.Has Q x → W.Has P x :=
  Iff.rfl

namespace World

theorem Has.mono (hx : W.Has Q x) (h : P ≤ Q) : W.Has P x :=
  Probe.le_iff.mp h W x hx

theorem has_mk {P : Raw L X} :
    W.Has (Probe.mk I P) x ↔ W.Typed I x ∧ W.Supplies P x := Iff.rfl

theorem has_iff : W.Has P x ↔ W.Typed I x ∧ W.Supplies P.rep x := by
  rw [← has_mk, Probe.mk_rep]

theorem Has.typed (hx : W.Has P x) : W.Typed I x :=
  (has_iff.mp hx).1

variable [Costs]

theorem has_const (W : World L) (P : Probe L I X) (f : ∀ i, X i) :
    W.Has P (fun i _ => f i) :=
  has_iff.mpr ⟨typed_const .., supplies_const ..⟩

@[simp] theorem has_zero : W.Has P 0 :=
  W.has_const _ (fun _ => 0)

theorem Has.add (hx : W.Has P x) (hx' : W.Has P x') :
    W.Has P (x + x') := by
  rw [has_iff] at hx hx' ⊢
  exact ⟨hx.1.add hx'.1, hx.2.add hx'.2⟩

theorem Has.neg (hx : W.Has P x) : W.Has P (-x) := by
  rw [has_iff] at hx ⊢
  exact ⟨hx.1.neg, hx.2.neg⟩

end World

theorem Probe.mk_le_mk [Costs] {P Q : Raw L X} :
    Probe.mk I P ≤ Probe.mk I Q ↔
      ∀ (C : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
        (Γ : Ctx L C) (x : ∀ i, C i → X i),
        Γ.Typed I x → Γ.Supplies Q x → Γ.Supplies P x := by
  simp only [Probe.le_iff, World.has_mk]
  constructor
  · intro h C _ _ Γ x hx hq
    exact World.generic_supplies.mp
      (h _ _ ⟨World.generic_typed hx, World.generic_supplies.mpr hq⟩).2
  · rintro h W x ⟨hx,hq⟩
    exact ⟨hx,hx.1,(hx.2.and hq.2).mono fun _ hc => h _ _ _ hc.1 hc.2⟩

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeElementary
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable {P : Probe L I X}

namespace Probe

def tapSeq (s : ι → Plane) : Probe L I X :=
  mk I (Raw.tap s)

def tap (a : Plane) : Probe L I X :=
  tapSeq (fun _ => a)

def res (P : Probe L I X) (J : Sector) : Probe L J X :=
  mk J P.rep

def ofBody (L : Series u) (I : Sector) {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (b : ∀ i, Body (L.lab i) (X i)) : Probe L I X :=
  if h : Valid L b then mk I (Raw.ofBody h) else tap 0

def shiftSeq [Costs] (P : Probe L I X) (s : ι → Plane) : Probe L I X :=
  mk I (P.rep.shift s)

def shift [Costs] (P : Probe L I X) (a : Plane) : Probe L I X :=
  P.shiftSeq (fun _ => a)

theorem mk_tap (s : ι → Plane) : mk I (Raw.tap s) = (tapSeq s : Probe L I X) := rfl

theorem mk_ofBody {b : ∀ i, Body (L.lab i) (X i)} (h : Valid L b) :
    mk I (Raw.ofBody h) = ofBody L I b := by rw [ofBody, dite_eq_left h]

end Probe

namespace World

theorem has_res (h : J ≤ I) :
    W.Has (P.res J) x ↔ W.Typed J x ∧ W.Has P x := by
  rw [Probe.res, has_mk, has_iff (P := P)]
  exact ⟨fun hx => ⟨hx.1,hx.1.mono h,hx.2⟩, fun hx => ⟨hx.1,hx.2.2⟩⟩

end World

theorem Probe.mk_res (P : Raw L X) (h : J ≤ I) :
    mk J P = (mk I P).res J := by
  refine ext fun W x => ?_
  rw [World.has_res h, World.has_mk, World.has_mk]
  exact ⟨fun hx => ⟨hx.1,hx.1.mono h,hx.2⟩, fun hx => ⟨hx.1,hx.2.2⟩⟩

theorem World.shiftSeq_surjective (s : ι → Plane) :
    Function.Surjective (fun W : World L => W.shiftSeq s) :=
  fun W => ⟨W.shiftSeq (-s), by simp [shiftSeq_shiftSeq]⟩

variable [Costs]

namespace World

theorem has_tapSeq :
    W.Has (Probe.tapSeq s : Probe L I X) x ↔ W.Typed I x ∧ W.AtSeq s x := by
  rw [Probe.tapSeq, has_mk, supplies_tap]

theorem has_shiftSeq :
    (W.shiftSeq s).Has (P.shiftSeq s) x ↔ W.Has P x := by
  rw [Probe.shiftSeq, has_mk, shiftSeq_typed, supplies_shift]
  exact has_iff.symm

end World

namespace Probe

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

theorem mk_shift (P : Raw L X) (s : ι → Plane) :
    mk I (P.shift s) = (mk I P).shiftSeq s := by
  refine ext fun W x => ?_
  obtain ⟨W,rfl⟩ := shiftSeq_surjective s W
  rw [has_shiftSeq, has_mk, has_mk, shiftSeq_typed, supplies_shift]

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeLinear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Raw

/-- Ask for P on x and Q on fx. -/
abbrev ask (P : Raw L X) (Q : Raw L Y) (f : ∀ i, X i →+ Y i) : Raw L X :=
  { P.prod Q with
    b := fun i => ((P.prod Q).b i).comap fun a => ((a.1,f i a.1),a.2)
    valid := valid_comap (P.prod Q).valid
      (fun i _ _ => Prod.ext (Prod.ext rfl (map_add (f i) _ _)) rfl)
      (fun _ _ _ e => Prod.ext (congrArg (fun a => a.1.1) e) (Prod.mk.inj e).2) }

/-- On y, ask that for some I-typed x, there is supply of P on x and Q on y+fx.
After negating the witness, the last test becomes y-fx instead. -/
abbrev tr (P : Raw L X) (I : Sector) (Q : Raw L Y) (f : ∀ i, X i →+ Y i) :
    Raw L Y where
  Y i := X i × (P.prod Q).Y i
  B i := (Env.atom I (X i)).prod ((P.prod Q).B i)
  addB i := (additiveEnv_atom I).prod ((P.prod Q).addB i)
  b i := ((P.prod Q).b i).comap fun a => ((a.2.1,a.1 + f i a.2.1),a.2.2)
  valid := by
    apply valid_comap (P.prod Q).valid
    · intro i a b
      refine Prod.ext (Prod.ext rfl ?_) rfl
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      exact add_add_add_comm ..
    · rintro i ⟨y,x,z⟩ ⟨y',x',z'⟩ e
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨rfl,h⟩,rfl⟩ := e
      rw [add_right_cancel h]

end Raw

namespace Probe

def ask (P : Probe L I X) (Q : Probe L J Y) (f : ∀ i, X i →+ Y i) : Probe L I X :=
  mk I (P.rep.ask Q.rep f)

def tr (P : Probe L I X) (Q : Probe L J Y) (f : ∀ i, X i →+ Y i) : Probe L J Y :=
  mk J (P.rep.tr I Q.rep f)

end Probe

def World.send (W : World L) (f : ∀ i, X i →+ Y i) : W.Val X →+ W.Val Y where
  toFun x i w := f i (x i w)
  map_zero' := funext fun i => funext fun _ => map_zero (f i)
  map_add' _ _ := funext fun i => funext fun _ => map_add (f i) _ _

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] in
theorem World.Typed.send (hx : W.Typed I x) (f : ∀ i, X i →+ Y i) :
    W.Typed I (W.send f x) :=
  hx.map _

variable [Costs]

namespace World

section
variable {P : Raw L X} {Q : Raw L Y} {f : ∀ i, X i →+ Y i}

theorem has_mk_ask (h : I ≤ J) :
    W.Has (Probe.mk I (P.ask Q f)) x ↔
      W.Has (Probe.mk I P) x ∧ W.Has (Probe.mk J Q) (W.send f x) := by
  simp only [has_mk]
  constructor
  · rintro ⟨hx,hs⟩
    obtain ⟨z,hz,hf⟩ := supplies_iff.mp hs
    obtain ⟨hp,hq⟩ := supplies_prod.mp (supplies_iff.mpr ⟨z,hz,(free_comap.mp hf).2⟩)
    exact ⟨⟨hx,hp⟩,(hx.mono h).send f,hq⟩
  · rintro ⟨⟨hx,hp⟩,_,hq⟩
    obtain ⟨z,hz,hf⟩ := supplies_iff.mp (supplies_prod.mpr ⟨hp,hq⟩)
    exact ⟨hx,supplies_iff.mpr ⟨z,hz,free_comap.mpr ⟨hx.1.pair hz.1, hf⟩⟩⟩

theorem has_mk_tr (h : I ≤ J) :
    W.Has (Probe.mk J (P.tr I Q f)) y ↔
      ∃ x, W.Has (Probe.mk I P) x ∧ W.Has (Probe.mk J Q) (y + W.send f x) := by
  simp only [has_mk]
  constructor
  · rintro ⟨hy,hs⟩
    obtain ⟨xz,hxz,hf⟩ := supplies_iff.mp hs
    obtain ⟨hx,hz⟩ := local_prod.mp hxz
    have ht := local_atom.mp hx
    obtain ⟨hp,hq⟩ := supplies_prod.mp (supplies_iff.mpr ⟨_,hz,(free_comap.mp hf).2⟩)
    exact ⟨_, ⟨ht,hp⟩, hy.add ((ht.mono h).send _), hq⟩
  · rintro ⟨x, ⟨hx,hp⟩, hy, hq⟩
    have ht := hy.sub ((hx.mono h).send f)
    rw [add_sub_cancel_right] at ht
    obtain ⟨z,hz,hf⟩ := supplies_iff.mp (supplies_prod.mpr ⟨hp,hq⟩)
    exact ⟨ht,supplies_iff.mpr ⟨_, local_prod.mpr ⟨local_atom.mpr hx,hz⟩,
      free_comap.mpr ⟨ht.1.pair (hx.1.pair hz.1),hf⟩⟩⟩

end

variable {P : Probe L I X} {Q : Probe L J Y}

theorem has_ask {f : ∀ i, X i →+ Y i} (h : I ≤ J) :
    W.Has (P.ask Q f) x ↔ W.Has P x ∧ W.Has Q (W.send f x) := by
  rw [Probe.ask, has_mk_ask h, Probe.mk_rep, Probe.mk_rep]

theorem has_tr_add {f : ∀ i, X i →+ Y i} (h : I ≤ J) :
    W.Has (P.tr Q f) y ↔ ∃ x, W.Has P x ∧ W.Has Q (y + W.send f x) := by
  rw [Probe.tr, has_mk_tr h, Probe.mk_rep, Probe.mk_rep]

theorem has_tr {f : ∀ i, X i →+ Y i} (h : I ≤ J) :
    W.Has (P.tr Q f) y ↔ ∃ x, W.Has P x ∧ W.Has Q (y - W.send f x) := by
  rw [has_tr_add h]
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨-x, hx.neg, by rw [map_neg, sub_neg_eq_add]; exact hy⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨-x, hx.neg, by rw [map_neg, ← sub_eq_add_neg]; exact hy⟩

end World

namespace Probe

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

theorem mk_ask (P : Raw L X) (Q : Raw L Y) (f : ∀ i, X i →+ Y i) (h : I ≤ J) :
    mk I (P.ask Q f) = (mk I P).ask (mk J Q) f :=
  ext fun _ _ => (has_mk_ask h).trans (has_ask h).symm

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeLattice
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

def Probe.patch (P : Probe L I X) (Q : Probe L J X) : Probe L J X :=
  P.tr Q (fun _ => .id _)

variable [Costs] {P Q : Probe L I X}

namespace World

theorem has_ask_id {Q : Probe L J X} (h : I ≤ J) :
    W.Has (P.ask Q (fun _ => .id _)) x ↔ W.Has P x ∧ W.Has Q x :=
  has_ask h

theorem has_patch {Q : Probe L J X} (h : I ≤ J) :
    W.Has (P.patch Q) x ↔ ∃ y, W.Has P y ∧ W.Has Q (x-y) :=
  has_tr h

end World

namespace Probe
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

instance instLattice : Lattice (Probe L I X) where
  sup P Q := P.ask Q (fun _ => .id _)
  inf P Q := P.patch Q
  le_sup_left _ _ _ _ h := ((has_ask_id le_rfl).mp h).1
  le_sup_right _ _ _ _ h := ((has_ask_id le_rfl).mp h).2
  sup_le _ _ _ h k _ _ hx := (has_ask_id le_rfl).mpr ⟨hx.mono h,hx.mono k⟩
  inf_le_left _ _ _ x h := (has_patch le_rfl).mpr ⟨x,h,by simp⟩
  inf_le_right _ _ _ _ h := (has_patch le_rfl).mpr ⟨0,has_zero,by simpa using h⟩
  le_inf _ _ _ h k _ _ hx := by
    obtain ⟨y,hy,hz⟩ := (has_patch le_rfl).mp hx
    simpa using (hz.mono k).add (hy.mono h)

end Probe

namespace World

@[simp] theorem has_sup : W.Has (P ⊔ Q) x ↔ W.Has P x ∧ W.Has Q x :=
  has_ask_id le_rfl

theorem has_inf :
    W.Has (P ⊓ Q) x ↔ ∃ y, W.Has P y ∧ W.Has Q (x-y) :=
  has_patch le_rfl

end World

namespace Probe

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

variable {R : Probe L I X}

theorem ask_id (P Q : Probe L I X) : P.ask Q (fun _ => .id _) = P ⊔ Q := rfl

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbePort
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Raw

/-- The context on a free sector-I port and seed, carrying the probe itself. -/
@[simps]
def port (P : Raw L X) (I : Sector) : Ctx L (fun i => X i × P.Y i) where
  A i := (Env.atom I (X i)).prod (P.B i)
  b := P.b
  sep := P.sep

def len (P : Raw L X) (I : Sector) : Asymptotic u :=
  (P.port I).price - P.seed.price

theorem typed_port (P : Raw L X) (I : Sector) :
    (P.port I).Typed I (fun _ => Prod.fst) :=
  .of_forall fun _ => Env.local_atom.mp Env.local_fst

theorem supplies_port [Costs] (P : Raw L X) (I : Sector) :
    (P.port I).Supplies P (fun _ => Prod.fst) :=
  Ctx.Occurs.supplies ⟨fun _ => Prod.snd, .of_forall fun _ => Env.local_snd,
    Ctx.free_valid P.valid (.of_forall fun _ => ⟨0, by rw [zero_add]; exact (Body.comap_id _).symm⟩)⟩

end Raw

namespace Ctx

/-- Exchange seeds and change variable in the port. -/
def portSwap {A G U V : Type} [AddCommGroup G] (x : A → G) :
    (A × (G × V)) × U ≃ (A × (G × U)) × V where
  toFun z := ((z.1.1, x z.1.1 + z.1.2.1, z.2), z.1.2.2)
  invFun z := ((z.1.1, -x z.1.1 + z.1.2.1, z.2), z.1.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem port_swap (P Q : Raw L X)
    {Γ : Ctx L C} {x : ∀ i, C i → X i} (hx : Γ.Typed I x) :
    ((Γ.prod (P.port I)).att Q (fun i z => -x i z.1 + z.2.1)).Iso
      ((Γ.prod (Q.port I)).att P (fun i z => x i z.1 + z.2.1))
      (fun i => portSwap (x i)) where
  env := by
    refine hx.mono fun i hi => Env.isIso_iff.mpr ⟨?_,?_⟩
    · rintro J _ _ ⟨⟨hc,hy,hv⟩,hu⟩
      exact ⟨⟨hc,(additiveEnv_atom I).add (Env.local_atom.mpr hi hc) hy,hu⟩,hv⟩
    · rintro J _ _ ⟨⟨hc,hy,hu⟩,hv⟩
      have ha := additiveEnv_atom (X := X i) I
      exact ⟨⟨hc,ha.add (ha.neg (Env.local_atom.mpr hi hc)) hy,hv⟩,hu⟩
  body := .of_forall fun i => by
    simp only [prod_b, att_b, Raw.port_b, Body.comap_add, Body.comap_comap,
      Function.comp_def, portSwap, Equiv.coe_fn_mk, neg_add_cancel_left]
    exact add_right_comm ..

variable [Costs]
variable {Γ : Ctx L C} {x : ∀ i, C i → X i}

theorem port_mixed (P : Raw L X) {Q : Raw L X}
    (hx : Γ.Typed I x) (hq : Γ.Supplies Q x) :
    (Γ.prod (Q.port I)).inc P (fun i z => x i z.1 + z.2.1) + Q.len I =
      (P.port I).inc Q (fun _ => Prod.fst) + P.len I := by
  have h : (Γ.prod (P.port I)).inc Q (fun i z => -x i z.1 + z.2.1) =
      (P.port I).inc Q (fun _ => Prod.fst) :=
    ((hq.neg.ext (Γ.prod_ext_left (P.port I))).inc_add (fun _ z => z.2.1)).trans
      (inc_prod_right Γ (P.port I) Q (fun _ => Prod.fst))
  rw [← h, inc, inc, (port_swap P Q hx).price, price_prod, price_prod]
  unfold Raw.len
  abel

theorem port_reciprocity (P Q : Raw L X) (I : Sector) :
    (Q.port I).inc P (fun _ => Prod.fst) + Q.len I =
      (P.port I).inc Q (fun _ => Prod.fst) + P.len I := by
  have hx : P.seed.Typed I (fun i _ => (0 : X i)) :=
    .of_forall fun _ _ _ _ => rfl
  rw [← port_mixed P hx (supplies_const ..)]
  simp only [zero_add]
  rw [← inc_prod_right P.seed (Q.port I) P (fun _ => Prod.fst)]

/-- The universal increment bound. -/
theorem inc_le_port (P : Raw L X) {Q : Raw L X}
    (hx : Γ.Typed I x) (hq : Γ.Supplies Q x) :
    Γ.inc P x ≤ (Q.port I).inc P (fun _ => Prod.fst) :=
  (Γ.inc_le_inc_add (Q.port I) P x (fun _ => Prod.fst)).trans
    (le_of_eq (add_right_cancel
      ((port_mixed P hx hq).trans (port_reciprocity P Q I).symm)))

end Ctx

namespace Probe

/-- Length, the port cost above seed cost. -/
@[no_expose] def len (P : Probe L I X) : Asymptotic u := P.rep.len I

theorem len_def (P : Probe L I X) : P.len = P.rep.len I := by unfold len; rfl

variable [Costs]

theorem port_inc_eq_zero {P Q : Raw L X} :
    (Q.port I).inc P (fun _ => Prod.fst) = 0 ↔ mk I P ≤ mk I Q := by
  rw [mk_le_mk]
  constructor
  · intro h _ _ _ Γ x hx hq _ _ _ Δ f he
    exact le_antisymm ((Ctx.inc_le_port P (hx.ext he) (hq.ext he)).trans h.le)
      (Δ.inc_nonneg _ _)
  · intro h
    exact (h _ _ _ (Q.typed_port I) (Q.supplies_port I)).inc

theorem len_mono_mk {P Q : Raw L X} (h : mk I P ≤ mk I Q) :
    P.len I ≤ Q.len I := by
  have he := Ctx.port_reciprocity Q P I
  rw [port_inc_eq_zero.mpr h, zero_add] at he
  exact (le_add_of_nonneg_left ((P.port I).inc_nonneg _ _)).trans he.le

theorem len_mk (I : Sector) (P : Raw L X) : (mk I P).len = P.len I :=
  le_antisymm (len_mono_mk (mk_rep _).le) (len_mono_mk (mk_rep _).ge)

variable {P Q : Probe L I X}

theorem len_strictMono : StrictMono (len : Probe L I X → Asymptotic u) := by
  intro P Q h
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨Q,rfl⟩ := mk_surjective Q
  have e := Ctx.port_reciprocity Q P I
  rw [port_inc_eq_zero.mpr h.le, zero_add] at e
  have hpos : 0 < (P.port I).inc Q (fun _ => Prod.fst) :=
    lt_of_le_of_ne ((P.port I).inc_nonneg _ _) (Ne.symm (mt port_inc_eq_zero.mp h.not_ge))
  rw [len_mk, len_mk, ← e]
  exact lt_add_of_pos_left _ hpos

theorem len_mono : Monotone (len : Probe L I X → Asymptotic u) :=
  len_strictMono.monotone

theorem eq_of_len (h : P ≤ Q) (hl : P.len = Q.len) : P = Q :=
  h.eq_or_lt.resolve_right (fun k => (len_strictMono k).ne hl)

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeValuation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Raw

theorem prod_body (P : Raw L X) (Q : Raw L Y) (i : ι) :
    (P.prod Q).b i = (P.b i).comap (fun p => (p.1.1,p.2.1)) +
      (Q.b i).comap (fun p => (p.1.2,p.2.2)) := rfl

variable (P : Raw L X) (Q : Raw L Y) (f : ∀ i, X i →+ Y i)

theorem ask_body (i : ι) :
    (P.ask Q f).b i = ((P.prod Q).b i).comap (fun z => ((z.1, f i z.1), z.2)) := rfl

theorem tr_body (I : Sector) (i : ι) :
    (P.tr I Q f).b i = ((P.prod Q).b i).comap
      (fun z => ((z.2.1,z.1 + f i z.2.1), z.2.2)) := rfl

theorem seed_ask : (P.ask Q f).seed = (P.prod Q).seed := by
  refine Ctx.ext rfl (funext fun i => ?_)
  rw [seed_b, seed_b, ask_body, Body.comap_comap]
  simp only [Function.comp_def, map_zero]
  rfl

theorem seed_tr (I : Sector) : (P.tr I Q f).seed = (P.ask Q f).port I := by
  refine Ctx.ext rfl (funext fun i => ?_)
  rw [seed_b, port_b, tr_body, ask_body, Body.comap_comap]
  simp only [Function.comp_def, zero_add]

theorem port_ask (I : Sector) :
    ((P.ask Q f).port I).Iso ((P.port I).att Q (fun i z => f i z.1))
      (fun _ => Equiv.prodAssoc ..) where
  env := .of_forall fun _ _ _ _ => and_assoc
  body := .of_forall fun i => by
    rw [Ctx.att_b, port_b, port_b, ask_body, prod_body]
    simp only [Body.comap_add, Body.comap_comap]
    rfl

def trEquiv (i : ι) :
    Y i × X i × (P.Y i × Q.Y i) ≃ (X i × P.Y i) × (Y i × Q.Y i) where
  toFun z := ((z.2.1,z.2.2.1),(z.1 + f i z.2.1,z.2.2.2))
  invFun z := (z.2.1 - f i z.1.1,z.1.1,z.1.2,z.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem port_tr (h : I ≤ J) :
    ((P.port I).prod (Q.port J)).Iso ((P.tr I Q f).port J) (trEquiv P Q f) where
  env := .of_forall fun i => Env.isIso_iff.mpr ⟨by
    rintro _ _ _ ⟨hy,hx,hp,hq⟩
    exact ⟨⟨hx,hp⟩, fun k => congrArg₂ (·+·) (hy k)
      (congrArg (f i) (hx (h.trans k))), hq⟩, by
    rintro _ _ _ ⟨⟨hx,hp⟩,hy,hq⟩
    exact ⟨fun k => congrArg₂ (·-·) (hy k) (congrArg (f i) (hx (h.trans k))),hx,hp,hq⟩⟩
  body := .of_forall fun i => by
    rw [Ctx.prod_b, port_b, port_b, port_b, tr_body, prod_body]
    simp only [Body.comap_add, Body.comap_comap]
    rfl

variable [Costs]

theorem len_ask (I : Sector) :
    (P.ask Q f).len I = P.len I + (P.port I).inc Q (fun i z => f i z.1) := by
  rw [len, len, Ctx.inc, ← (port_ask P Q f I).price, seed_ask, seed_price_prod]
  abel

theorem len_ask_add_tr (h : I ≤ J) :
    (P.ask Q f).len I + (P.tr I Q f).len J = P.len I + Q.len J := by
  unfold len
  rw [seed_tr, (port_tr P Q f h).price, Ctx.price_prod, seed_ask, seed_price_prod]
  abel

end Raw

def Probe.cap (P : Probe L I X) (a : Plane) : Asymptotic u :=
  P.len - (Probe.tap a : Probe L I X).len

variable [Costs]

namespace Probe

def defect (P Q : Probe L I X) : Asymptotic u :=
  (P ⊔ Q).len - Q.len

theorem len_ask_add_tr (P : Probe L I X) (Q : Probe L J Y)
    (f : ∀ i, X i →+ Y i) (h : I ≤ J) :
    (P.ask Q f).len + (P.tr Q f).len = P.len + Q.len := by
  rw [ask, tr, len_mk, len_mk]
  rw [len_def P, len_def Q]
  exact P.rep.len_ask_add_tr Q.rep f h

theorem len_sup_add_len_inf (P Q : Probe L I X) :
    (P ⊔ Q).len + (P ⊓ Q).len = P.len + Q.len :=
  len_ask_add_tr P Q (fun _ => .id _) le_rfl

theorem defect_mk (I : Sector) (P Q : Raw L X) :
    (mk I P).defect (mk I Q) = (Q.port I).inc P (fun _ => Prod.fst) := by
  rw [defect, sup_comm, ← ask_id, ← mk_ask _ _ _ le_rfl, len_mk, len_mk,
    Raw.len_ask, add_sub_cancel_left]
  rfl

end Probe

theorem Ctx.inc_le_defect {P Q : Raw L X} {Γ : Ctx L C} {x : ∀ i, C i → X i}
    (hx : Γ.Typed I x) (hq : Γ.Supplies Q x) :
    Γ.inc P x ≤ (Probe.mk I P).defect (Probe.mk I Q) := by
  rw [Probe.defect_mk]
  exact inc_le_port P hx hq

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeDefect
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

@[simp] theorem defect_eq_zero : P.defect Q = 0 ↔ P ≤ Q := by
  rw [defect, sub_eq_zero, ← sup_eq_right]
  exact ⟨fun h => (eq_of_len le_sup_right h.symm).symm, congrArg len⟩

@[simp] theorem defect_self (P : Probe L I X) : P.defect P = 0 := by simp

theorem defect_of_ge (h : Q ≤ P) : P.defect Q = P.len - Q.len := by
  rw [defect, sup_eq_left.mpr h]

theorem defect_eq_sub_inf (P Q : Probe L I X) :
    P.defect Q = P.len - (P ⊓ Q).len := by
  rw [defect, sub_eq_sub_iff_add_eq_add, len_sup_add_len_inf]

theorem len_sub_le_defect (P Q : Probe L I X) : P.len - Q.len ≤ P.defect Q :=
  sub_le_sub_right (len_mono le_sup_left) _

theorem defect_mono {P' Q' : Probe L I X} (hp : P ≤ P') (hq : Q' ≤ Q) :
    P.defect Q ≤ P'.defect Q' := by
  calc
    _ ≤ P'.defect Q := sub_le_sub_right (len_mono (sup_le_sup_right hp _)) _
    _ ≤ P'.defect Q' := by
      rw [defect_eq_sub_inf, defect_eq_sub_inf]
      exact sub_le_sub_left (len_mono (inf_le_inf_left _ hq)) _

theorem defect_sup_right (P Q R : Probe L I X) :
    (P ⊔ R).defect (Q ⊔ R) ≤ P.defect Q := by
  convert defect_mono (P := P) le_rfl (show Q ≤ Q ⊔ R from le_sup_left) using 1
  all_goals try with_reducible_and_instances rfl
  rw [defect, defect, sup_assoc, sup_eq_right.mpr le_sup_right]

theorem defect_triangle (P Q R : Probe L I X) :
    P.defect R ≤ P.defect Q + Q.defect R := by
  apply le_of_sub_nonpos
  rw [sub_add_eq_sub_sub_swap, sub_nonpos, defect, defect,
    sub_sub_sub_cancel_right]
  exact (len_sub_le_defect _ _).trans (defect_sup_right _ _ _)

end Probe

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeTap
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Raw

variable {b : ∀ i, Body (L.lab i) (X i)}

/-- Seedless port context. -/
def naked (I : Sector) (h : Valid L b) : Ctx L X where
  A i := Env.atom I (X i)
  b := b
  sep := valid_sep h

theorem naked_iso (I : Sector) (h : Valid L b) :
    (naked I h).Iso ((ofBody h).port I) (fun _ => Equiv.prodPUnit _) where
  env := .of_forall fun _ _ _ _ =>
    ⟨fun k => k.1, fun k => ⟨k, Env.rel_refl⟩⟩
  body := .of_forall fun _ => rfl

end Raw

variable [Costs]

namespace Probe
section
variable {b : ∀ i, Body (L.lab i) (X i)}

theorem defect_mk_ofBody (I : Sector) (P : Raw L X) (h : Valid L b) :
    (mk I P).defect (ofBody L I b) = (Raw.naked I h).inc P (fun _ => id) := by
  rw [← mk_ofBody h, defect_mk]
  exact (Raw.naked_iso I h).inc P (fun _ => id)

theorem len_ofBody (I : Sector) (h : Valid L b) :
    (ofBody L I b).len = Asymptotic.mk u (fun i => (b i).cost (Env.atom I (X i))) := by
  rw [← mk_ofBody h, len_mk, Raw.len, (Raw.naked_iso I h).price,
    Raw.seed_price_ofBody, sub_zero]
  rfl

end

abbrev tapPort (L : Series u) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] (s : ι → Plane) : Ctx L X :=
  Raw.naked I (valid_tap s)

omit [Costs] in
theorem ofBody_tap (s : ι → Plane) :
    ofBody L I (fun i => Body.tap _ (s i) (id : X i → X i)) = tapSeq s :=
  (mk_ofBody (valid_tap s)).symm

theorem defect_mk_tap (I : Sector) (P : Raw L X) (s : ι → Plane) :
    (mk I P).defect (tapSeq s) = (tapPort L I X s).inc P (fun _ => id) := by
  rw [← ofBody_tap]
  exact defect_mk_ofBody _ _ _

section

variable {a b : ι → Plane}

theorem len_tapSeq (a : ι → Plane) :
    (tapSeq a : Probe L I X).len =
      Asymptotic.mk u (fun i => I.dot (a i) * Real.log (Nat.card (X i))) := by
  rw [← ofBody_tap, len_ofBody _ (valid_tap a)]
  refine congrArg (Asymptotic.mk u) (funext fun i => ?_)
  rw [Costs.drift_tap, drift_atom (L.lab i)]

theorem defect_tapSeq (a b : ι → Plane) :
    (tapSeq a : Probe L I X).defect (tapSeq b) =
      Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) * Real.log (Nat.card (X i))) := by
  rw [← mk_tap a, defect_mk_tap, Ctx.inc_tap, Ctx.price, Ctx.price, ← Asymptotic.mk_sub]
  refine congrArg (Asymptotic.mk u) (funext fun i => ?_)
  simp only [Ctx.more_A, Ctx.more_b, tapPort, Raw.naked]
  have hp := Body.taps_union (L.lab i) {a i} {b i} (id : X i → X i)
  rw [Body.taps_singleton, Body.taps_singleton, Finset.singleton_union] at hp
  rw [add_comm, ← hp, Costs.cost_atom _ _ _ (Finset.insert_nonempty ..),
    Costs.drift_tap, drift_atom (L.lab i), ← sub_mul, Sector.w_pair_sub,
    Sector.w_pair]
  simp

theorem tapSeq_mono (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (a i) ≤ temp r (b i)) :
    (tapSeq a : Probe L I X) ≤ tapSeq b := by
  rw [le_iff]
  intro W x
  rw [World.has_tapSeq, World.has_tapSeq]
  exact fun k => ⟨k.1, k.2.cool_on k.1 h⟩

end

theorem len_tap (a : Plane) :
    (tap a : Probe L I X).len =
      Asymptotic.mk u (fun i => I.dot a * Real.log (Nat.card (X i))) :=
  len_tapSeq _

@[simp] theorem len_tap_zero : (tap 0 : Probe L I X).len = 0 := by
  simp [len_tap]
  exact map_zero (Asymptotic.mk u)

@[simp] theorem cap_zero (P : Probe L I X) : P.cap 0 = P.len := by simp [cap]

theorem exists_tapSeq_le (P : Probe L I X) :
    ∃ t : ι → ℝ, tapSeq (fun i => up (t i)) ≤ P := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨t,ht⟩ := (P.port I).exists_at
  exact ⟨t, (port_inc_eq_zero (P := Raw.tap _)).mp (Ctx.supplies_tap.mpr
    (ht.map (fun _ => Prod.fst))).inc⟩

theorem exists_le_tapSeq (P : Probe L I X) :
    ∃ t : ι → ℝ, P ≤ tapSeq (fun i => up (t i)) := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨t,ht⟩ := P.exists_high I
  exact ⟨t, (mk_le_mk (Q := Raw.tap _)).mpr
    (fun _ _ _ _ _ hx hs => ht hx (Ctx.supplies_tap.mp hs))⟩

end Probe

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeShift
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

/-- Compare against a shifted probe in the shifted world. -/
theorem eq_shiftSeq (h : ∀ (W : World L) (x : W.Val X),
    (W.shiftSeq s).Has P x ↔ W.Has Q x) :
    P = Q.shiftSeq s := by
  refine ext fun W x => ?_
  obtain ⟨W,rfl⟩ := World.shiftSeq_surjective s W
  rw [has_shiftSeq,h]

section
variable {a b : ι → Plane}

@[simp] theorem shiftSeq_zero (P : Probe L I X) : P.shiftSeq 0 = P := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  rw [← mk_shift, Raw.shift_zero]

theorem shiftSeq_shiftSeq (P : Probe L I X) (a b : ι → Plane) :
    (P.shiftSeq a).shiftSeq b = P.shiftSeq (a+b) := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  rw [← mk_shift, ← mk_shift, Raw.shift_shift, mk_shift]

theorem shiftSeq_tapSeq (a b : ι → Plane) :
    (tapSeq a : Probe L I X).shiftSeq b = tapSeq (a+b) := by
  refine (eq_shiftSeq ?_).symm
  intro W x
  rw [has_tapSeq, has_tapSeq, World.shiftSeq_typed, World.shiftSeq_atSeq, add_sub_cancel_right]

@[simp] theorem defect_shiftSeq (P Q : Probe L I X) (a : ι → Plane) :
    (P.shiftSeq a).defect (Q.shiftSeq a) = P.defect Q := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨Q,rfl⟩ := mk_surjective Q
  rw [← mk_shift, ← mk_shift, defect_mk, defect_mk]
  exact (Q.port I).inc_shift ..

@[simp] theorem shiftSeq_le_shiftSeq_iff : P.shiftSeq a ≤ Q.shiftSeq a ↔ P ≤ Q := by
  rw [← defect_eq_zero, defect_shiftSeq, defect_eq_zero]

end

@[simp] theorem shift_zero (P : Probe L I X) : P.shift 0 = P :=
  shiftSeq_zero P

@[simp] theorem defect_shift (P Q : Probe L I X) (a : Plane) :
    (P.shift a).defect (Q.shift a) = P.defect Q :=
  defect_shiftSeq _ _ _

@[simp] theorem shift_le_shift_iff : P.shift a ≤ Q.shift a ↔ P ≤ Q :=
  shiftSeq_le_shiftSeq_iff

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeDisplacement
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Raw

/-- Data at one index. -/
structure Entry (K : PriceModel) (X : Type) where
  Y : Type
  [fin : Finite Y]
  [grp : AddCommGroup Y]
  B : Env Y
  b : Body K (X × Y)

attribute [instance] Entry.fin Entry.grp

def entry (P : Raw L X) (i : ι) : Entry (L.lab i) (X i) :=
  ⟨_, P.B i, P.b i⟩

def Entry.defect {K : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    (I : Sector) (P Q : Entry K X) : ℝ :=
  let A := (Env.atom I X).prod Q.B
  (Q.b.comap Prod.fst + P.b.comap (fun z : (X × Q.Y) × P.Y => (z.1.1,z.2))).cost (A.prod P.B) -
    Q.b.cost A - (P.b.comap (fun y => (0,y))).cost P.B

/-- Pointwise representative of defect. -/
def defectAt (I : Sector) (P Q : Raw L X) (i : ι) : ℝ :=
  (P.entry i).defect I (Q.entry i)

end Raw
variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

theorem defect_eq_mk (I : Sector) (P Q : Raw L X) :
    (mk I P).defect (mk I Q) = Asymptotic.mk u (Raw.defectAt I P Q) := by
  rw [defect_mk, Ctx.inc, Ctx.price, Ctx.price, Ctx.price,
    ← Asymptotic.mk_sub, ← Asymptotic.mk_sub]
  rfl

theorem defect_shift_double (P : Probe L I X) (v : ι → Plane) :
    (P.shiftSeq v).defect P + (P.shiftSeq v).defect P ≤
      (P.shiftSeq (v+v)).defect P := by
  nth_rw 1 [← zero_add ((P.shiftSeq (v+v)).defect P), ← defect_self P]
  obtain ⟨P,rfl⟩ := mk_surjective P
  simp only [← mk_shift, defect_mk, Ctx.inc, Raw.seed_shift, sub_add_sub_comm]
  refine sub_le_sub (sub_le_sub ?_ le_rfl) (Ctx.price_shift_double _ _).ge
  refine Ctx.price_mid _ _ _ rfl rfl (.of_forall fun i => ?_)
  exact (Body.Slide.refl _).add ((slide_mid_shift _ _).comap _)

theorem displacement_le (P Q : Probe L I X) (s : ι → Plane) :
    (P.shiftSeq s).defect P ≤ (Q.shiftSeq s).defect Q := by
  let v (t : ι → ℝ) := fun i => t i • s i
  let F t := (P.shiftSeq (v t)).defect P - (Q.shiftSeq (v t)).defect Q
  have h₀ : F 0 = 0 := by simp [F, v, ← Pi.zero_def]
  suffices F 1 ≤ F 0 by simpa [h₀, F, v, ← Pi.zero_def, sub_nonpos] using this
  refine ray_bound ?_ ?_ ?_ zero_le_one
  · unfold F
    obtain ⟨P,rfl⟩ := mk_surjective P
    obtain ⟨Q,rfl⟩ := mk_surjective Q
    refine ⟨fun i r => Raw.defectAt I (P.shift (v (fun _ => r))) P i -
                       Raw.defectAt I (Q.shift (v (fun _ => r))) Q i, fun t => ?_⟩
    rw [← mk_shift, ← mk_shift, defect_eq_mk, defect_eq_mk, ← Asymptotic.mk_sub]
    apply congrArg (Asymptotic.mk u)
    funext i
    dsimp only [Raw.defectAt, Raw.entry, Raw.shift]
  · intro t _
    rw [h₀, zero_add]
    have hv : v (t+t) = v t + v t := funext fun _ => add_smul ..
    unfold F
    rw [sub_add_sub_comm,hv]
    refine sub_le_sub (defect_shift_double _ _)
      ((defect_triangle _ (Q.shiftSeq (v t)) _).trans ?_)
    rw [← shiftSeq_shiftSeq, defect_shiftSeq]
  · refine ⟨P.defect Q + Q.defect P, .of_forall fun t => ?_⟩
    unfold F
    rw [sub_le_iff_le_add, add_right_comm, add_assoc]
    refine (defect_triangle _ (Q.shiftSeq (v t)) _).trans
      (add_le_add (defect_shiftSeq ..).le (defect_triangle _ _ _))

theorem defect_shiftSeq_eq (P : Probe L I X) (a b : ι → Plane) :
    (P.shiftSeq a).defect (P.shiftSeq b) =
      (tapSeq a : Probe L I X).defect (tapSeq b) := by
  let Q := P.shiftSeq b
  have h : (Q.shiftSeq (a-b)).defect Q =
      ((tapSeq b).shiftSeq (a-b) : Probe L I X).defect (tapSeq b) :=
    le_antisymm (displacement_le _ _ _) (displacement_le _ _ _)
  unfold Q at h
  rwa [shiftSeq_shiftSeq, shiftSeq_tapSeq, add_sub_cancel] at h

section
variable {a b : ι → Plane}

theorem shiftSeq_mono (P : Probe L I X) (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (a i) ≤ temp r (b i)) :
    P.shiftSeq a ≤ P.shiftSeq b := by
  rw [← defect_eq_zero, defect_shiftSeq_eq, defect_eq_zero]
  exact tapSeq_mono h

end

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeRestriction
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Probe
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World
variable {P Q : Probe L I X}
@[simp] theorem res_self (P : Probe L I X) : P.res I = P :=
  mk_rep P

theorem res_res (P : Probe L I X) (h : J ≤ I) (k : K ≤ J) :
    (P.res J).res K = P.res K := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  rw [← mk_res _ h, ← mk_res _ k, ← mk_res _ (k.trans h)]

theorem res_mono (h : J ≤ I) (hle : P ≤ Q) : P.res J ≤ Q.res J := by
  rw [le_iff]
  intro W x
  rw [has_res h, has_res h]
  exact fun hx => ⟨hx.1,hx.2.mono hle⟩

theorem res_tapSeq (s : ι → Plane) (h : J ≤ I) :
    (tapSeq s : Probe L I X).res J = tapSeq s :=
  (mk_res (Raw.tap s) h).symm

variable [Costs]

theorem defect_res_le (P Q : Probe L I X) (h : J ≤ I) :
    (P.res J).defect (Q.res J) ≤ P.defect Q := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨Q,rfl⟩ := mk_surjective Q
  rw [← mk_res _ h, ← mk_res _ h, defect_mk]
  exact Ctx.inc_le_defect ((Q.typed_port J).mono (fun _ ht => ht.mono h)) (Q.supplies_port J)

theorem res_sup (P Q : Probe L I X) (h : J ≤ I) :
    (P ⊔ Q).res J = P.res J ⊔ Q.res J := by
  refine ext fun W x => ?_
  rw [has_res h, has_sup, has_sup, has_res h, has_res h]
  tauto

theorem res_shiftSeq (P : Probe L I X) (s : ι → Plane) (h : J ≤ I) :
    (P.shiftSeq s).res J = (P.res J).shiftSeq s := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  rw [← mk_shift, ← mk_res _ h, ← mk_res _ h, mk_shift]

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeAngular
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Probe
open MeasureTheory Topology

theorem separator_point (h : I.Split J K) (p q M ε : ℝ) (hε : 0 < ε) :
    ∃ a, (∀ r ∈ J, temp r a ≤ 0) ∧
      K.width (fun r => max (q - (p + temp r a)) 0) * M ≤ ε := by
  let a (n : ℕ) : Plane := (n : ℝ) • !₂[1,-K.lo]
  have ht n r : temp r (a n) = n * (r-K.lo) := by
    unfold a
    rw [temp_smul]
    simp [temp, sub_eq_add_neg]
  let f n r := max (q - (p + temp r (a n))) 0
  have hd : Tendsto (fun n => K.width (f n)) atTop (𝓝 0) := by
    unfold Sector.width
    rw [← integral_zero (G := ℝ) (μ := slopeVol.restrict K)]
    refine tendsto_integral_of_dominated_convergence (fun _ => max (q-p) 0)
      (fun n => (show Continuous (f n) by unfold f; fun_prop).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem K.measurableSet] with r hr
      unfold f
      rw [Real.norm_of_nonneg (le_max_right ..), ht]
      have hb : 0 ≤ (n:ℝ) * (r-K.lo) :=
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hr.1)
      exact max_le_max (by linarith) le_rfl
    · have he : ∀ᵐ r ∂slopeVol, r ≠ K.lo := by simp [ae_iff]
      filter_upwards [ae_restrict_mem K.measurableSet, ae_restrict_of_ae he] with r hr ne
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const
        (sub_pos.mpr (lt_of_le_of_ne hr.1 ne.symm))).eventually (eventually_ge_atTop (q-p))]
        with n hn
      unfold f
      rw [ht, max_eq_right (by linarith)]
  obtain ⟨n,hn⟩ := ((hd.mul_const M).eventually
    (ge_mem_nhds (by simpa using hε))).exists
  refine ⟨a n, fun r hr => ?_,hn⟩
  rw [ht]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (sub_nonpos.mpr (hr.2.trans h.2.1.le))

variable [Costs]
variable {P Q : Probe L I X}

/-- A translation making a probe lower (on J) while nearly dominating
any other prescribed probe (on K). Choose it pointwise so that even
bounds of unbounded temperature and group size work. -/
theorem separator (P Q : Probe L I X) (h : I.Split J K) (ε : ℝ) (hε : 0 < ε) :
    ∃ s, ((P.res J).shiftSeq s ≤ P.res J) ∧
      (Q.res K).defect ((P.res K).shiftSeq s) ≤ Asymptotic.const u ε := by
  obtain ⟨p,hp⟩ := (P.res K).exists_tapSeq_le
  obtain ⟨q,hq⟩ := (Q.res K).exists_le_tapSeq
  choose s hs hd using fun i =>
    separator_point h (p i) (q i) (Real.log (Nat.card (X i))) ε hε
  refine ⟨s, ?_, (defect_mono hq (shiftSeq_le_shiftSeq_iff.mpr hp)).trans ?_⟩
  · apply le_trans _ (shiftSeq_zero _).le
    exact shiftSeq_mono _ (.of_forall fun i r hr => by simpa using hs i r hr)
  · rw [shiftSeq_tapSeq, defect_tapSeq, ← Asymptotic.mk_const]
    exact Asymptotic.monotone_mk fun i => by simpa using hd i

/-- Two stages of reading pay the original cost. Here P ≤ Q. -/
theorem defect_two_stage (hle : P ≤ Q) (s : ι → Plane) :
    Q.defect P = Q.defect (P.shiftSeq s ⊔ P) +
      (Q.shiftSeq s).defect (Q ⊔ P.shiftSeq s) := by
  have h : (Q.shiftSeq s).defect Q = (P.shiftSeq s).defect P :=
    le_antisymm (displacement_le _ _ _) (displacement_le _ _ _)
  rw [defect_of_ge hle]
  unfold defect at *
  rw [sup_left_comm Q, sup_eq_left.mpr hle, sup_left_comm (Q.shiftSeq s),
    sup_eq_left.mpr (shiftSeq_le_shiftSeq_iff.mpr hle),
    sup_comm (P.shiftSeq s) Q, sup_comm Q (Q.shiftSeq s)]
  linear_combination (norm := abel) -h

/-- Use the separator to charge the J-cost and K-cost to successive stages. -/
theorem add_defect_le (hle : P ≤ Q) (h : I.Split J K) :
    (Q.res J).defect (P.res J) + (Q.res K).defect (P.res K) ≤ Q.defect P := by
  refine Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  obtain ⟨s,hj,hk⟩ := separator P Q h ε hε
  rw [defect_two_stage hle s, add_assoc]
  refine add_le_add ?_ ?_
  · simpa only [res_sup _ _ h.left_le, res_shiftSeq _ _ h.left_le, sup_eq_right.mpr hj]
      using defect_res_le Q (P.shiftSeq s ⊔ P) h.left_le
  · refine le_trans ?_ (add_le_add (defect_res_le _ _ h.right_le) hk)
    rw [← defect_shiftSeq (Q.res K) (P.res K) s, res_sup _ _ h.right_le,
      res_shiftSeq _ _ h.right_le, res_shiftSeq _ _ h.right_le]
    apply le_trans (defect_triangle _ (Q.res K ⊔ (P.res K).shiftSeq s) _)
    rw [defect_of_ge le_sup_right]
    exact le_rfl

theorem len_split (P : Probe L I X) (h : I.Split J K) :
    P.len = (P.res J).len + (P.res K).len := by
  -- The putative discrepancy is monotone, and vanishes on all taps.
  let d (Q : Probe L I X) := Q.len - ((Q.res J).len + (Q.res K).len)
  have hm : Monotone d := by
    intro P Q hle
    unfold d
    have hadd := add_defect_le hle h
    rw [defect_of_ge hle, defect_of_ge (res_mono h.left_le hle),
      defect_of_ge (res_mono h.right_le hle)] at hadd
    linear_combination (norm := (abel_nf; exact le_rfl)) hadd
  have hz s : d (tapSeq s) = 0 := by
    unfold d
    rw [sub_eq_zero, res_tapSeq _ h.left_le, res_tapSeq _ h.right_le]
    simp only [len_tapSeq, ← Asymptotic.mk_add, h.dot, add_mul]
  obtain ⟨s,hs⟩ := P.exists_tapSeq_le
  obtain ⟨t,ht⟩ := P.exists_le_tapSeq
  exact sub_eq_zero.mp <| le_antisymm ((hm ht).trans (hz _).le) ((hz _).ge.trans (hm hs))

theorem len_bisect (P : Probe L I X) (h : I.Bisect J K) :
    P.len = (P.res J).len + (P.res K).len :=
  h.elim (len_split _) fun s => (len_split P s).trans (add_comm ..)

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeSplice
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

theorem patch_le (P : Probe L J X) (Q : Probe L I X) (h : J ≤ I) : P.patch Q ≤ Q :=
  fun _ _ hx => (has_patch h).mpr ⟨0,has_zero, by simpa using hx⟩

theorem res_patch (P : Probe L J X) (Q : Probe L I X) (h : J ≤ I) :
    (P.patch Q).res J = P ⊓ Q.res J := by
  refine ext fun W x => ?_
  rw [has_res h, has_patch h, has_inf]
  simp only [has_res h]
  constructor
  · rintro ⟨ht,y,hp,hq⟩
    exact ⟨y,hp,ht.sub hp.typed,hq⟩
  · rintro ⟨y,hp,ht,hq⟩
    exact ⟨by simpa using ht.add hp.typed, y,hp,hq⟩

theorem len_patch (P : Probe L J X) (Q : Probe L I X) (h : J ≤ I) :
    (P.patch Q).len = Q.len - (Q.res J).len + ((P.patch Q).res J).len := by
  have ha : P.ask Q (fun _ => .id _) = P ⊔ Q.res J := by
    refine ext fun W x => ?_
    rw [has_ask_id h, has_sup, has_res h]
    exact ⟨fun hx => ⟨hx.1,hx.1.typed,hx.2⟩, fun hx => ⟨hx.1,hx.2.2⟩⟩
  rw [res_patch _ _ h]
  have add : (P ⊔ Q.res J).len + (P.patch Q).len = P.len + Q.len := by
    rw [← ha]
    exact len_ask_add_tr _ _ _ h
  linear_combination (norm := abel) add - len_sup_add_len_inf P (Q.res J)

theorem res_patch_bisect (P : Probe L J X) (Q : Probe L I X) (h : I.Bisect J K) :
    (P.patch Q).res K = Q.res K := by
  apply eq_of_len (res_mono h.right_le (patch_le _ _ h.left_le))
  have e := len_patch P Q h.left_le
  rw [len_bisect _ h, len_bisect Q h, add_sub_cancel_left, add_comm] at e
  exact add_right_cancel e

omit [Costs] in
theorem res_surjective (h : J ≤ I) :
    Function.Surjective (fun P : Probe L I X => P.res J) :=
  fun P => ⟨mk I P.rep, (mk_res _ h).symm.trans (mk_rep P)⟩

theorem splice (P : Probe L J X) (Q : Probe L K X) (h : I.Bisect J K) :
    ∃ R : Probe L I X, R.res J = P ∧ R.res K = Q := by
  obtain ⟨P,rfl⟩ := res_surjective h.left_le P
  obtain ⟨Q,rfl⟩ := res_surjective h.right_le Q
  refine ⟨(P.res J).patch ((Q.res K).patch (P ⊔ Q)), ?_, ?_⟩
  · rw [res_patch _ _ h.left_le, res_patch_bisect _ _ h.symm]
    exact inf_eq_left.mpr (res_mono h.left_le le_sup_left)
  · rw [res_patch_bisect _ _ h, res_patch _ _ h.right_le]
    exact inf_eq_left.mpr (res_mono h.right_le le_sup_right)

/-- Surgery on an arbitrary subsector. -/
theorem surgery (P : Probe L J X) (Q : Probe L I X) (h : J ≤ I) :
    ∃ R : Probe L I X, R.res J = P ∧ ∀ K ≤ I, J.Apart K → R.res K = Q.res K := by
  induction h using Sector.subsector_induction with
  | self => exact ⟨P,res_self _,fun _ k ha => (ha.symm.not_le k).elim⟩
  | @split I I' K s h he ih =>
    obtain ⟨R,rj,rk⟩ := ih (Q.res I')
    obtain ⟨S,si,sk⟩ := splice R (Q.res K) s
    refine ⟨S, by rw [← res_res _ s.left_le h, si, rj], fun U hu ha => ?_⟩
    rcases he U hu ha with hu' | hu'
    · rw [← res_res _ s.left_le hu', si, rk _ hu' ha, res_res _ s.left_le hu']
    · rw [← res_res _ s.right_le hu', sk, res_res _ s.right_le hu']

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeFocus
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

@[no_expose]
def focus (P : Probe L J X) (I : Sector) (a : Plane) : Probe L I X :=
  if h : J ≤ I then (surgery P (tap a) h).choose else tap a

theorem res_focus (P : Probe L J X) (a : Plane) (h : J ≤ I) :
    (P.focus I a).res J = P := by
  rw [focus, dite_eq_left h]
  exact (surgery P _ h).choose_spec.1

@[simp] theorem focus_self (P : Probe L I X) (a : Plane) :
    P.focus I a = P :=
  (res_self _).symm.trans (res_focus _ _ le_rfl)

/-! ## Masks -/

def mask (J : Sector) (a b : Plane) : Probe L I X :=
  (tap b : Probe L J X).focus I a

@[simp] theorem mask_self (a b : Plane) : (mask I a b : Probe L I X) = tap b :=
  focus_self _ _

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadLogic
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
attribute [-simp] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

/-- A raw demand. -/
structure ProbeRequest (L : Series u) (X : ι → Type) where
  Y : ι → Type
  [fin : ∀ i, Finite (Y i)]
  [grp : ∀ i, AddCommGroup (Y i)]
  P : Raw L Y
  f : ∀ i, X i → Y i

attribute [instance] ProbeRequest.fin ProbeRequest.grp

namespace ProbeRequest

def semantics (A : ∀ i, Env (X i)) (p : ProbeRequest L X)
    (W : World L) (x : W.Val X) : Prop :=
  W.Assigns A x ∧ W.Supplies p.P (fun i w => p.f i (x i w))

abbrev join (p q : ProbeRequest L X) : ProbeRequest L X :=
  ⟨_, p.P.prod q.P, fun i x => (p.f i x, q.f i x)⟩

abbrev empty (L : Series u) (X : ι → Type) : ProbeRequest L X :=
  ⟨(fun _ => Unit), Raw.tap 0, fun _ _ => ()⟩

end ProbeRequest

@[no_expose] def Read (L : Series u) {X : ι → Type} (A : ∀ i, Env (X i))
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] : Type 1 :=
  ↥(Set.range (ProbeRequest.semantics (L := L) A))

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S : Read L A} {p q : ProbeRequest L X} {x x' : W.Val X}

@[no_expose] def World.Sees (W : World L) (R : Read L A) (x : W.Val X) : Prop :=
  R.1 W x

namespace Read

@[no_expose] def mk (A : ∀ i, Env (X i)) (p : ProbeRequest L X) : Read L A :=
  ⟨_,p,rfl⟩

@[no_expose] def rep (R : Read L A) : ProbeRequest L X :=
  R.2.choose

@[simp] theorem mk_rep (R : Read L A) : mk A R.rep = R :=
  Subtype.ext R.2.choose_spec

@[elab_as_elim, cases_eliminator] theorem ind {M : Read L A → Prop}
    (R : Read L A) (mk : ∀ p, M (mk A p)) : M R := by
  rw [← mk_rep R]
  apply mk

end Read

@[simp] theorem World.sees_mk :
    W.Sees (Read.mk A p) x ↔ W.Assigns A x ∧ W.Supplies p.P (fun i w => p.f i (x i w)) :=
  Iff.rfl

theorem World.Sees.assigns (hx : W.Sees R x) : W.Assigns A x := by
  cases R
  exact (sees_mk.mp hx).1

theorem Read.ext (h : ∀ (W : World L) (x : W.Val X), W.Assigns A x →
    (W.Sees R x ↔ W.Sees S x)) : R = S := by
  apply Subtype.ext
  funext W x
  change W.Sees R x = W.Sees S x
  exact propext ⟨fun hx => (h W x hx.assigns).mp hx,
    fun hx => (h W x hx.assigns).mpr hx⟩

variable [Costs]

theorem World.sees_join :
    W.Sees (Read.mk A (p.join q)) x ↔
      W.Sees (Read.mk A p) x ∧ W.Sees (Read.mk A q) x := by
  simp only [sees_mk, ProbeRequest.join]
  rw [supplies_prod (x := fun i w => p.f i (x i w)) (y := fun i w => q.f i (x i w))]
  exact (and_and_and_comm.trans (and_congr_left' (iff_of_eq (and_self _)))).symm

theorem World.sees_join_rep :
    W.Sees (Read.mk A (R.rep.join S.rep)) x ↔ W.Sees R x ∧ W.Sees S x := by
  rw [sees_join, Read.mk_rep, Read.mk_rep]

theorem World.sees_empty :
    W.Sees (Read.mk A (ProbeRequest.empty L X)) x ↔ W.Assigns A x := by
  rw [sees_mk, and_iff_left (supplies_const _ _ (fun _ => ()))]

namespace Read

@[no_expose] instance instSemilatticeSup : SemilatticeSup (Read L A) where
  le R S := ∀ (W : World L) (x : W.Val X), W.Sees S x → W.Sees R x
  le_refl _ _ _ := id
  le_trans _ _ _ h k W x hx := h W x (k W x hx)
  le_antisymm _ _ h k := ext fun W x _ => ⟨k W x, h W x⟩
  sup R S := mk A (R.rep.join S.rep)
  le_sup_left _ _ _ _ hx := (World.sees_join_rep.mp hx).1
  le_sup_right _ _ _ _ hx := (World.sees_join_rep.mp hx).2
  sup_le _ _ _ h k W x hx := World.sees_join_rep.mpr ⟨h W x hx, k W x hx⟩

end Read

@[no_expose] instance instOrderBotRead : OrderBot (Read L A) where
  bot := Read.mk A (ProbeRequest.empty L X)
  bot_le _ _ _ hx := World.sees_empty.mpr hx.assigns

theorem Read.le_iff :
    R ≤ S ↔ ∀ (W : World L) (x : W.Val X), W.Sees S x → W.Sees R x :=
  Iff.rfl

namespace World

@[simp] theorem sees_bot : W.Sees (⊥ : Read L A) x ↔ W.Assigns A x :=
  sees_empty

@[simp] theorem sees_sup : W.Sees (R ⊔ S) x ↔ W.Sees R x ∧ W.Sees S x :=
  sees_join_rep

end World

theorem Read.mk_empty : mk A (ProbeRequest.empty L X) = ⊥ := by rfl

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadEvaluation
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

/-- Request a ticket. -/
abbrev Ctx.request (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :=
  Γ.att p.P (fun i z => p.f i (x i z))

abbrev Ctx.charge (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :=
  Γ.inc p.P (fun i z => p.f i (x i z))

abbrev Ctx.Fills (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :=
  Γ.Supplies p.P (fun i z => p.f i (x i z))

variable {p q : ProbeRequest L X}

theorem Ctx.request_ext (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    Γ.Ext (Γ.request p x) (fun _ => Prod.fst) :=
  att_ext ..

theorem Ctx.fills_request [Costs] (Γ : Ctx L D) (p : ProbeRequest L X) (x : ∀ i, D i → X i) :
    (Γ.request p x).Fills p (fun i z => x i z.1) :=
  supplies_att ..

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

/-- Evaluation. Canonical only on assignments. -/
def Ctx.eval (Γ : Ctx L D) (R : Read L A) (x : ∀ i, D i → X i) : Asymptotic u :=
  Γ.charge R.rep x

variable [Costs]

theorem Read.mk_le_iff :
    mk A p ≤ mk A q ↔
      ∀ (D : ι → Type) [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
        (Γ : Ctx L D) (x : ∀ i, D i → X i), Γ.Assigns A x →
        Γ.Fills q x → Γ.Fills p x := by
  unfold Ctx.Fills
  rw [le_iff, ← World.supplies_iff_ctx (f := q.f) (g := p.f)]
  simp only [World.sees_mk]
  exact ⟨fun h W x hx k => (h W x ⟨hx,k⟩).2,
    fun h W x k => ⟨k.1,h W x k.1 k.2⟩⟩

omit [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] in
theorem Ctx.charge_le_add (hx : Γ.Assigns A x)
    (h : ∀ (D : ι → Type) [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
      (Γ : Ctx L D) (x : ∀ i, D i → X i), Γ.Assigns A x →
      Γ.Fills q x → Γ.charge p x ≤ d) :
    Γ.charge p x ≤ Γ.charge q x + d := by
  have k := h _ _ _ (hx.ext (Γ.request_ext q x)) (Γ.fills_request q x)
  refine le_trans ?_ (add_le_add le_rfl k)
  unfold charge request
  rw [inc_swap _ _ _ _ (fun i z => p.f i (x i z))]
  exact le_add_of_nonneg_right (inc_nonneg _ _ _)

namespace Ctx

theorem charge_mono (hx : Γ.Assigns A x) (h : Read.mk A p ≤ Read.mk A q) :
    Γ.charge p x ≤ Γ.charge q x := by
  rw [← add_zero (Γ.charge q x)]
  exact charge_le_add hx fun _ _ _ _ _ hy k =>
    (Read.mk_le_iff.mp h _ _ _ hy k).inc.le

theorem eval_mk (hx : Γ.Assigns A x) (p : ProbeRequest L X) :
    Γ.eval (Read.mk A p) x = Γ.charge p x :=
  le_antisymm (charge_mono hx (Read.mk_rep _).le) (charge_mono hx (Read.mk_rep _).ge)

theorem eval_bot (hx : Γ.Assigns A x) :
    Γ.eval (⊥ : Read L A) x = 0 := by
  rw [← Read.mk_empty, eval_mk hx]
  exact (supplies_const _ _ (fun _ => ())).inc

end Ctx

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadBounds
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
attribute [-simp] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

namespace Ctx

/-- The base context: the letter tapped at zero. -/
@[simps] def base (L : Series u) (A : ∀ i, Env (X i)) : Ctx L X where
  A := A
  b i := Body.tap (L.lab i) 0 id
  sep := Eventually.of_forall fun _ => Body.sep_tap _

variable [Costs]

theorem assigns_base (L : Series u) (A : ∀ i, Env (X i)) :
    (base L A).Assigns A (fun _ => id) :=
  ⟨Eventually.of_forall fun _ => Env.local_id,
    at_body (Eventually.of_forall fun _ => by simp)⟩

end Ctx

namespace Read

def cost (R : Read L A) : Asymptotic u :=
  (Ctx.base L A).eval R (fun _ => id)

variable [Costs]

@[simp] theorem cost_bot : (⊥ : Read L A).cost = 0 :=
  Ctx.eval_bot (Ctx.assigns_base ..)

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadComap
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

abbrev ProbeRequest.comap (p : ProbeRequest L X) (f : ∀ i, Y i → X i) : ProbeRequest L Y :=
  ⟨_, p.P, fun i y => p.f i (f i y)⟩

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

@[no_expose] def Read.comap (R : Read L A) (f : ∀ i, Y i → X i) : Read L B :=
  mk B (R.rep.comap f)

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadRealization
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

section Body

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {b : ∀ i, Body (L.lab i) (Y i)}

abbrev ProbeRequest.ofBody (h : Valid L b) (f : ∀ i, X i → Y i) : ProbeRequest L X :=
  ⟨_, Raw.ofBody h, f⟩

end Body

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadModel
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

structure Rig (L : Series u) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (B : ∀ i, Env (Y i)) where
  b : ∀ i, Body (L.lab i) (X i × Y i)
  fee : Asymptotic u
  enc : ∀ᶠ i in u, (b i).Encodes Prod.snd

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
variable {R S : Read L A} {x : ∀ i, D i → X i}

@[simps]
def Ctx.run (Γ : Ctx L D) (r : Rig L X B) (x : ∀ i, D i → X i) :
    Ctx L (fun i => D i × Y i) where
  A i := (Γ.A i).prod (B i)
  b i := (Γ.b i).comap Prod.fst + (r.b i).comap (fun p => (x i p.1,p.2))
  sep := by
    filter_upwards [Γ.sep, r.enc] with i hs he
    exact ((hs.encodes_comap _).add_right _).pair
      ((he.comap (fun p : D i × Y i => (x i p.1,p.2))).add_left _)

def Read.Models (R : Read L A) (r : Rig L X B) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Γ : Ctx L D⦄ ⦃x : ∀ i, D i → X i⦄, Γ.Assigns A x →
    Γ.eval R x = (Γ.run r x).price - Γ.price - r.fee

namespace Rig

@[simps]
def basic (b : ∀ i, Body (L.lab i) (X i)) :
    Rig L X (fun _ => Env.atom default Unit) where
  b i := (b i).comap Prod.fst
  fee := 0
  enc := .of_forall fun _ => ⟨⊥, by simp, fun _ _ _ => rfl⟩

@[simps]
def ticket (p : ProbeRequest L X) : Rig L X p.P.B where
  b i := (p.P.b i).comap (fun z => (p.f i z.1,z.2))
  fee := p.P.seed.price
  enc := p.P.sep.mono fun _ hs => (hs.encodes_comap _).mono (fun _ _ e => (Prod.mk.inj e).2)

@[simps]
def comap (r : Rig L X B) (f : ∀ i, Z i → X i) : Rig L Z B where
  b i := (r.b i).comap (fun p => (f i p.1,p.2))
  fee := r.fee
  enc := r.enc.mono fun i he => he.comap (fun p : Z i × Y i => (f i p.1,p.2))

@[simps]
def join (r : Rig L X B) (s : Rig L X C) : Rig L X (fun i => (B i).prod (C i)) where
  b i := (r.b i).comap (fun p => (p.1,p.2.1)) + (s.b i).comap (fun p => (p.1,p.2.2))
  fee := r.fee + s.fee
  enc := by
    filter_upwards [r.enc,s.enc] with i hr hs
    exact ((hr.comap (fun p : X i × Y i × Z i => (p.1,p.2.1))).add_right _).pair
      ((hs.comap (fun p : X i × Y i × Z i => (p.1,p.2.2))).add_left _)

end Rig

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadTap
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
attribute [-simp] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

section

variable {X Y : Type}

open scoped Classical in
/-- Encode the values of f in a finite abelian group even for infinite target. -/
def tapCode (f : X → Y) (x : X) : X → ZMod 2 :=
  fun z => if f x = f z then 1 else 0

theorem tapCode_eq {f : X → Y} {x x' : X} :
    tapCode f x = tapCode f x' ↔ f x = f x' := by
  constructor
  · intro h
    simpa [tapCode] using congrFun h x'
  · intro h
    funext z
    unfold tapCode
    rw [h]

end

variable [∀ i, Finite (X i)]

abbrev ProbeRequest.tap (s : ι → Plane) (f : ∀ i, X i → Y i) : ProbeRequest L X :=
  ofBody (valid_tap s) (fun i => tapCode (f i))

variable [∀ i, Nonempty (X i)]

def Read.tapSeq (s : ι → Plane) (f : ∀ i, X i → Y i) : Read L A :=
  mk A (ProbeRequest.tap s f)

def Read.tap (a : Plane) (f : ∀ i, X i → Y i) : Read L A :=
  tapSeq (fun _ => a) f

variable [Costs]

namespace World

variable {x : W.Val X}

theorem sees_tapSeq {f : ∀ i, X i → Y i} :
    W.Sees (Read.tapSeq s f : Read L A) x ↔
      W.Assigns A x ∧ W.AtSeq s (fun i w => f i (x i w)) := by
  rw [Read.tapSeq, sees_mk]
  refine and_congr_right fun _ => ?_
  change W.Supplies (Raw.tap s) (fun i w => tapCode (f i) (x i w)) ↔ _
  rw [supplies_tap]
  exact ⟨fun h => h.of_factors (.of_forall fun _ _ _ => tapCode_eq.mp),
    fun h => h.of_factors (.of_forall fun _ _ _ => tapCode_eq.mpr)⟩

theorem sees_tap {f : ∀ i, X i → Y i} :
    W.Sees (Read.tap a f : Read L A) x ↔
      W.Assigns A x ∧ W.At a (fun i w => f i (x i w)) :=
  sees_tapSeq

end World

namespace Read

@[simp] theorem tap_zero (f : ∀ i, X i → Y i) : (tap 0 f : Read L A) = ⊥ := by
  refine ext fun W x hx => ?_
  simp [World.sees_tap, hx, hx.zero.map f]

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadInterpolation
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

structure Blend (t : ℝ) (R₀ R₁ Rm : Read L A) where
  Y : ι → Type
  [fin : ∀ i, Finite (Y i)]
  [ne : ∀ i, Nonempty (Y i)]
  B : ∀ i, Env (Y i)
  r₀ : Rig L X B
  r₁ : Rig L X B
  rm : Rig L X B
  h₀ : R₀.Models r₀
  h₁ : R₁.Models r₁
  hm : Rm.Models rm
  slide : ∀ᶠ i in u, Body.Slide t (r₀.b i) (r₁.b i) (rm.b i)
  fee : rm.fee = (1 - t) • r₀.fee + t • r₁.fee

attribute [instance] Blend.fin Blend.ne

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadSplit
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ} {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}

abbrev ProbeRequest.pack (p : ∀ i, ProbeRequest (L i) (X i)) :
    ProbeRequest (Series.pack u L) (fun z => X z.1 z.2) :=
  ⟨_, Raw.pack u (fun i => (p i).P), fun z => (p z.1).f z.2⟩

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadPack
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ} {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}

namespace Read

variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
variable (R S : ∀ i, Read (L i) (A i))

@[no_expose] def pack (R : ∀ i, Read (L i) (A i)) :
    Read (Series.pack u L) (fun z => A z.1 z.2) :=
  mk _ (ProbeRequest.pack u (fun i => (R i).rep))

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

section

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

@[no_expose] def Probe.read (P : Probe L I Y) (f : ∀ i, X i → Y i) : Read L A :=
  Read.mk A ⟨_,P.rep,f⟩

end

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Definitions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι}

def Probe (L : Series u) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] : Type 1 :=
  Internal.Probe L I X

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Query
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel

open Cone ProbeCalculus Profile

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)

/-- Leg of weighted power queries, for a state in arena coordinates. -/
@[expose] def powerLeg (S : Shape) {X : Type} [Finite X] (u : B)
    (x : S.D → X → B) : Leg L.lab X :=
  letI := Fintype.ofFinite S.D
  ∑ d, Leg.power L.lab (fun z => u ^ S.w d * x d z)

/-- Chosen power leg for the query device. -/
@[expose] def queryLeg (S : Shape) (s : ℝ) (i : ι B) :
    Leg L.lab (S.X (L.R i)) :=
  L.powerLeg S (L.lab.scl s) (fun d x => L.lift i (S.coord x d))

end OAI.NumberTheory.Beal.LocalModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cut
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
namespace OAI.NumberTheory.Beal
open Cone

/-- A reading has input type `I`, and is asked for across `J`. -/
@[ext] structure Cut where
  I : Sector
  J : Sector
  le : J ≤ I

@[simps] def Cut.full (I : Sector) : Cut := ⟨I,I,le_rfl⟩

end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_LogHaar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open MeasureTheory Set Filter Real
open scoped ENNReal

/-- Logarithmic measure on positive reals, as a measure on `ℝ`. -/
def logHaar : Measure ℝ := volume.map exp

variable {a b : ℝ}

lemma exp_measurableEmbedding : MeasurableEmbedding exp :=
  continuous_exp.measurableEmbedding exp_injective

lemma logHaar_apply (s : Set ℝ) : logHaar s = volume (exp ⁻¹' s) :=
  exp_measurableEmbedding.map_apply _ _

lemma logHaar_withDensity :
    logHaar = (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal r⁻¹) := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs,
    lintegral_deriv_eq_volume_image_of_monotoneOn (hs.inter measurableSet_Ioi)
      (f := log) (f' := fun r => r⁻¹)]
  · rw [logHaar_apply]; congr 1
    ext x
    constructor
    · intro hx; exact ⟨exp x, ⟨hx, exp_pos _⟩, log_exp x⟩
    · rintro ⟨y, ⟨hy,hy'⟩, rfl⟩; rwa [mem_preimage, exp_log hy']
  · intro x hx; exact (hasDerivAt_log (ne_of_gt hx.2)).hasDerivWithinAt
  · intro x hx y _ h; exact Real.log_le_log hx.2 h

lemma logHaar_ac : logHaar ≪ volume := by
  rw [logHaar_withDensity]
  exact (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

instance instNullSingletonClassRealLogHaar : NullSingletonClass logHaar where
  measure_singleton _ := logHaar_ac (measure_singleton _)

lemma logHaar_Ioc (ha : 0 < a) (hb : 0 < b) :
    logHaar (Ioc a b) = ENNReal.ofReal (log b - log a) := by
  rw [logHaar_apply, show exp ⁻¹' Ioc a b = Ioc (log a) (log b) from by
    ext x; rw [mem_preimage, mem_Ioc, mem_Ioc, log_lt_iff_lt_exp ha, le_log_iff_exp_le hb],
    volume_Ioc]

lemma logHaar_Icc (ha : 0 < a) (hb : 0 < b) :
    logHaar (Icc a b) = ENNReal.ofReal (log b - log a) := by
  rw [measure_congr Ioc_ae_eq_Icc.symm, logHaar_Ioc ha hb]

lemma logHaar_Ico (ha : 0 < a) (hb : 0 < b) :
    logHaar (Ico a b) = ENNReal.ofReal (log b - log a) := by
  rw [measure_congr Ico_ae_eq_Icc, logHaar_Icc ha hb]

lemma logHaar_real_Ico (ha : 0 < a) (hab : a ≤ b) :
    logHaar.real (Ico a b) = log b - log a := by
  rw [Measure.real, logHaar_Ico ha (ha.trans_le hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))]

lemma logHaar_integrableOn_Ioi_inv (ha : 0 < a) :
    IntegrableOn (fun r => r⁻¹) (Ioi a) logHaar := by
  rw [IntegrableOn, logHaar, exp_measurableEmbedding.restrict_map,
    exp_measurableEmbedding.integrable_map_iff,
    show exp ⁻¹' Ioi a = Ioi (log a) from by
      ext x; rw [mem_preimage, mem_Ioi, mem_Ioi, log_lt_iff_lt_exp ha]]
  simpa only [IntegrableOn, Function.comp_def, ← exp_neg] using integrableOn_exp_neg_Ioi (log a)

lemma logHaar_integral_Ioi_inv (ha : 0 < a) :
    ∫ r in Ioi a, r⁻¹ ∂logHaar = a⁻¹ := by
  rw [logHaar, exp_measurableEmbedding.setIntegral_map,
    show exp ⁻¹' Ioi a = Ioi (log a) from by
      ext x; rw [mem_preimage, mem_Ioi, mem_Ioi, log_lt_iff_lt_exp ha]]
  simpa only [exp_neg, exp_log ha] using integral_exp_neg_Ioi (log a)

lemma logHaar_integrableOn_Ici_inv (ha : 0 < a) :
    IntegrableOn (fun r => r⁻¹) (Ici a) logHaar := by
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact logHaar_integrableOn_Ioi_inv ha

lemma logHaar_integral_Icc_inv (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Icc a b, r⁻¹ ∂logHaar = a⁻¹ - b⁻¹ := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← Ioi_sdiff_Ioi,
    setIntegral_sdiff measurableSet_Ioi (logHaar_integrableOn_Ioi_inv ha) (Ioi_subset_Ioi hab),
    logHaar_integral_Ioi_inv ha, logHaar_integral_Ioi_inv (ha.trans_le hab)]

end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowPrice_Test
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_up _root_.OAI.NumberTheory.Beal.Cone.Sector.width_const _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Beal.WindowPrice
open Cone

/-- Multiplexed variant of ψ, taking the ratio (lo / hi) as argument. -/
def psi (z : ℝ) : ℝ :=
  (1 - Real.eulerMascheroniConstant - Real.log (1-z) - z * Real.log z / (1-z)) / 2

section
variable (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X)

@[ext] structure Tap where
  cut : Cut
  x : X → 𝓞 K
  typed : A.Typed cut.I x
  /-- Ask for the output mod `m`; `m=0` denotes an exact tap. -/
  m : ℕ

@[ext] structure Win where
  cut : Cut
  x : X → 𝓞 K
  typed : A.Typed cut.I x
  /-- Denominator. Ask for the window on integral signal `x`, with
  `κ * ν(d) / r` added to its top at frequency `r`. -/
  d : 𝓞 K
  ne : d ≠ 0
  /-- Requested archimedean discount, in units of `κ / band.hi`.
  Not used at runtime. -/
  tau : ℝ
  nonneg : 0 ≤ tau

inductive Cmd where
  | tap (t : Tap K A)
  | win (w : Win K A) (D : Band)

/-- Instructions for a joint measurement. Later we restrict to finite nonempty `X`. -/
abbrev Test := Multiset (Cmd K A × ℝ)
end

variable {K : Type} [Field K] [NumberField K] {X Y : Type} {A : Env X} {E : Env Y}

@[simps!] def Win.marker (I : Sector) (x : X → 𝓞 K) (tx : A.Typed I x) : Win K A :=
  ⟨.full I, x, tx, 1, one_ne_zero, 0, le_rfl⟩

@[simps] def Tap.pull {f : Y → X} (hf : E.Local A f) (t : Tap K A) : Tap K E :=
  {t with x := t.x ∘ f, typed := t.typed.comp hf}

@[simps] def Win.pull {f : Y → X} (hf : E.Local A f) (w : Win K A) : Win K E :=
  {w with x := w.x ∘ f, typed := w.typed.comp hf}

@[simp] def Cmd.pull {f : Y → X} (hf : E.Local A f) : Cmd K A → Cmd K E
  | .tap t => .tap (t.pull hf)
  | .win w D => .win (w.pull hf) D

/-- Fee's intrinsic size term for a window. -/
def Win.rms [Finite X] (w : Win K A) : ℝ :=
  letI := Fintype.ofFinite X
  Real.log ((if w.cut.J = w.cut.I then (1 : ℝ) else 3) + Real.exp (2*w.tau) *
    (𝔼 σ : K →+* ℂ, 𝔼 x, ‖σ ((w.x x : K) / w.d)‖ ^ 2)) / 2

@[simp] def Cmd.fee [Finite X] : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => w.cut.I.mass * D.width * (psi (D.lo / D.hi) + w.rms)

@[simp] def Cmd.discount : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => w.tau / D.hi

namespace Test

def run (c : Cmd K A) (h : ℝ) : Test K A := {(c, h)}

abbrev tap (t : Tap K A) : ℝ → Test K A := run (.tap t)

abbrev win (w : Win K A) (D : Band) : ℝ → Test K A := run (.win w D)

def pull {f : Y → X} (hf : E.Local A f) : Test K A →+ Test K E :=
  Multiset.mapAddMonoidHom fun ch => (ch.1.pull hf, ch.2)

def scale (g : ℝ) : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => (ch.1, g * ch.2)

def discount (κ : ℝ) : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => (ch.1, ch.2 - κ * ch.1.discount)

/-- Sum of window fees, before multiplication by `κ`. -/
def fee [Finite X] : Test K A →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => ch.1.fee)

def All (p : Win K A → Prop) (t : Test K A) : Prop :=
  ∀ w D h, (.win w D, h) ∈ t → p w

omit [NumberField K] in
@[simp] theorem pull_run {f : Y → X} (hf : E.Local A f) (c : Cmd K A) (h : ℝ) :
    (run c h).pull hf = run (c.pull hf) h := by simp [run, pull]

@[simp] theorem fee_run [Finite X] (c : Cmd K A) (h : ℝ) :
    (run c h).fee = c.fee := by simp [run, fee]

variable (t t' : Test K A)

section
omit [NumberField K]

@[elab_as_elim] theorem induct {p : Test K A → Prop} (t : Test K A)
    (zero : p 0) (run : ∀ c h, p (run c h)) (add : ∀ a b, p a → p b → p (a+b)) : p t := by
  induction t using Multiset.induction_on with
  | empty => exact zero
  | cons ch t ih =>
    rw [← Multiset.singleton_add]
    exact add _ _ (run ch.1 ch.2) ih

@[elab_as_elim] theorem induct2 {p : Test K A → Prop} (t : Test K A)
    (zero : p 0) (tap : ∀ x h, p (tap x h)) (win : ∀ x D h, p (win x D h))
    (add : ∀ a b, p a → p b → p (a+b)) : p t := by
  refine induct t zero ?_ add
  rintro (x|w) h
  · exact tap _ _
  · exact win _ _ _

@[simp] theorem scale_run (g : ℝ) (c : Cmd K A) (h : ℝ) :
    (run c h).scale g = run c (g*h) := by simp [run, scale]

@[simp] theorem discount_run (κ : ℝ) (c : Cmd K A) (h : ℝ) :
    (run c h).discount κ = run c (h - κ*c.discount) := by simp [run, discount]

@[simp] theorem scale_one : t.scale 1 = t := by
  induction t using induct <;> simp_all

variable (p : Win K A → Prop)

@[simp] theorem all_zero : All p 0 := by simp [All]
@[simp] theorem all_tap (c : Tap K A) (h : ℝ) : (tap c h).All p := by
  simp [All, tap, run]
@[simp] theorem all_win (w : Win K A) (D : Band) (h : ℝ) :
    (win w D h).All p ↔ p w := by
  simp [All, win, run]
  exact ⟨fun e => e _ _ _ rfl rfl rfl, by rintro a _ _ _ rfl _ _; exact a⟩
end

end Test

end OAI.NumberTheory.Beal.WindowPrice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Packet
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open NumberField
open scoped Matrix BigOperators

namespace OAI.NumberTheory.Beal
open WindowPrice Cone

namespace Angle

/-- Share-expanded half-frequency marker band for the leaf windows producing
jets on band `D`. -/
def leaf (g : Angle) (D : Band) : Band where
  lo := (1 - g.η) / 2 * D.lo
  hi := (1 + g.η) / 2 * D.hi
  pos := mul_pos (by linarith [g.small]) D.pos
  lt := by
    have := g.pos
    exact mul_lt_mul'' (by linarith) D.lt (by linarith [g.small]) D.pos.le

variable (g : Angle)

/-- Standard ambient to middle cut. -/
@[simps] def cut : Cut := ⟨g.all, g.mid, g.mid_le⟩

@[simp] theorem leaf_lo (D : Band) : (g.leaf D).lo = (1 - g.η) / 2 * D.lo := rfl

@[simp] theorem leaf_hi (D : Band) : (g.leaf D).hi = (1 + g.η) / 2 * D.hi := rfl

end Angle

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Radial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Radial profile at floor `a`. -/
structure Radial (a : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  le ⦃r : ℝ⦄ : 0 < r → a ≤ f r
  bdd : ∃ M, ∀ r : ℝ, 0 < r → f r ≤ M
  near : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r = a

/-- Radial profile equal to its floor off a compact range. -/
structure Window (a : ℝ) (f : ℝ → ℝ) : Prop extends Radial a f where
  far : ∀ᶠ r in atTop, f r = a

/-- A measurable frequency set in a compact range. -/
structure IsBand (s : Set ℝ) : Prop where
  measurable : MeasurableSet s
  lower : ∃ a : ℝ, 0 < a ∧ s ⊆ Ici a
  upper : ∃ b : ℝ, s ⊆ Iic b

variable {a b t : ℝ} {f g : ℝ → ℝ} {s : Set ℝ}

lemma Radial.of_le (hf : Radial a f) (hg : Measurable g)
    (hl : ∀ r, 0 < r → a ≤ g r) (hu : ∀ r, 0 < r → g r ≤ f r) :
    Radial a g := by
  refine ⟨hg, hl, ?_, ?_⟩

  · obtain ⟨M, h⟩ := hf.bdd
    exact ⟨_, fun r hr => (hu r hr).trans (h r hr)⟩
  · filter_upwards [hf.near, self_mem_nhdsWithin] with r he hr
    exact ((hu r hr).trans_eq he).antisymm (hl r hr)

lemma Window.of_le (hf : Window a f) (hg : Measurable g)
    (hl : ∀ r, 0 < r → a ≤ g r) (hu : ∀ r, 0 < r → g r ≤ f r) :
    Window a g := by
  refine ⟨hf.toRadial.of_le hg hl hu, ?_⟩
  filter_upwards [hf.far, eventually_gt_atTop 0] with r he hr
  exact ((hu r hr).trans_eq he).antisymm (hl r hr)

open Classical in
/-- Height `t` on `s`, clipped below at `a`; height `a` elsewhere. -/
def rise (a t : ℝ) (s : Set ℝ) (r : ℝ) : ℝ :=
  if r ∈ s then max a t else a

lemma radial_rise (a t : ℝ) (hs : MeasurableSet s)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∉ s) : Radial a (rise a t s) := by
  classical
  refine ⟨Measurable.ite hs measurable_const measurable_const, ?_, ⟨max a t, ?_⟩, ?_⟩
  · intro r _; unfold rise; split <;> simp
  · intro r _; unfold rise; split <;> simp
  · filter_upwards [h] with r hr using ite_eq_right hr

lemma rise_of_mem (a t : ℝ) {r : ℝ} (h : r ∈ s) : rise a t s r = max a t :=
  ite_eq_left h

lemma rise_of_notMem (a t : ℝ) {r : ℝ} (h : r ∉ s) : rise a t s r = a :=
  ite_eq_right h

lemma integral_rise {μ : Measure ℝ} (hs : MeasurableSet s) :
    ∫ r, rise a t s r - a ∂μ = μ.real s * (max a t - a) := by
  have e : (fun r => rise a t s r - a) = s.indicator (fun _ => max a t - a) := by
    classical
    ext r; by_cases h : r ∈ s
    · rw [rise_of_mem _ _ h, indicator_of_mem h]
    · rw [rise_of_notMem _ _ h, indicator_of_notMem h, sub_self]
  rw [e, integral_indicator hs, setIntegral_const, smul_eq_mul]

lemma IsBand.compactRange (h : IsBand s) :
    ∃ l u, 0 < l ∧ l < u ∧ s ⊆ Icc l u := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  obtain ⟨u, hu⟩ := h.upper
  obtain ⟨v, hv⟩ := exists_gt (max l u)
  obtain ⟨hv₁, hv₂⟩ := max_lt_iff.mp hv
  exact ⟨l, v, hl, hv₁, fun _ hr => ⟨hl' hr, (hu hr).trans hv₂.le⟩⟩

lemma IsBand.mass_lt_top (h : IsBand s) : logHaar s < ∞ := by
  obtain ⟨l, u, hl, hlu, hsub⟩ := h.compactRange
  apply lt_of_le_of_lt (measure_mono hsub)
  rw [logHaar_Icc hl (hl.trans hlu)]
  exact ENNReal.ofReal_lt_top

lemma IsBand.subset {s' : Set ℝ} (h : IsBand s) (hs : s' ⊆ s)
    (hm : MeasurableSet s') : IsBand s' := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  obtain ⟨u, hu⟩ := h.upper
  exact ⟨hm, ⟨l, hl, hs.trans hl'⟩, ⟨u, hs.trans hu⟩⟩

lemma isBand_Icc (ha : 0 < a) (b : ℝ) : IsBand (Icc a b) :=
  ⟨measurableSet_Icc, ⟨a, ha, fun _ h => h.1⟩, ⟨b, fun _ h => h.2⟩⟩

lemma isBand_Ico (ha : 0 < a) (b : ℝ) : IsBand (Ico a b) :=
  (isBand_Icc ha b).subset Ico_subset_Icc_self measurableSet_Ico

lemma IsBand.near (h : IsBand s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∉ s := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with r hr
  exact fun hr' => not_lt.mpr (hl' hr') hr

lemma IsBand.far (h : IsBand s) : ∀ᶠ r in atTop, r ∉ s := by
  obtain ⟨u, hu⟩ := h.upper
  filter_upwards [eventually_gt_atTop u] with r hr
  exact fun hr' => not_lt.mpr (hu hr') hr

lemma IsBand.window_rise (h : IsBand s) (a t : ℝ) : Window a (rise a t s) :=
  ⟨radial_rise a t h.measurable h.near, h.far.mono fun _ hr => rise_of_notMem _ _ hr⟩

lemma IsBand.window (h : IsBand s) (hm : Measurable f)
    (hout : ∀ r, 0 < r → r ∉ s → f r = a)
    (hlo : ∀ r ∈ s, a ≤ f r) (M : ℝ) (hhi : ∀ r ∈ s, f r ≤ M) :
    Window a f := by
  apply (h.window_rise a M).of_le hm
  · intro r hr; by_cases hs : r ∈ s
    · exact hlo r hs
    · rw [hout r hr hs]
  · intro r hr; by_cases hs : r ∈ s
    · rw [rise_of_mem _ _ hs]; exact (hhi r hs).trans (le_max_right ..)
    · rw [hout r hr hs, rise_of_notMem _ _ hs]

end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Band
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Band
open Profile MeasureTheory

variable (I : Band)

lemma isBand : IsBand I := isBand_Ico I.pos _

lemma measurableSet : MeasurableSet (I : Set ℝ) := I.isBand.measurable

lemma logHaar_lt_top : logHaar I < ⊤ := I.isBand.mass_lt_top

lemma logHaar_real : logHaar.real I = I.len :=
  (logHaar_real_Ico I.pos I.lt.le).trans I.len_eq.symm

lemma integrable_inv :
    IntegrableOn (fun r => r⁻¹) I logHaar :=
  (logHaar_integrableOn_Ici_inv I.pos).mono_set Set.Ico_subset_Ici_self

lemma integral_inv :
    ∫ r in I, r⁻¹ ∂logHaar = I.width := by
  rw [coe_eq, Measure.restrict_congr_set Ico_ae_eq_Icc, logHaar_integral_Icc_inv I.pos I.lt.le,
    width, one_div, one_div]

/-- Rectangular profile. -/
def up (a t : ℝ) : ℝ → ℝ := rise a t I

open Classical in
/-- Profile with top height `t + c/r` on the band. -/
def lid (a t c : ℝ) (r : ℝ) : ℝ :=
  if r ∈ I then max a (t + c / r) else a

variable (a t c : ℝ) {r : ℝ}

lemma up_of_mem (h : r ∈ I) : I.up a t r = max a t :=
  rise_of_mem a t h

lemma up_of_notMem (h : r ∉ I) : I.up a t r = a :=
  rise_of_notMem a t h

lemma window_up : Window a (I.up a t) :=
  I.isBand.window_rise ..

lemma integral_up :
    ∫ r, I.up a t r - a ∂logHaar = I.len * (max a t - a) := by
  rw [up, integral_rise I.measurableSet, logHaar_real]

lemma lid_of_mem (h : r ∈ I) : I.lid a t c r = max a (t + c / r) :=
  ite_eq_left h

lemma lid_of_notMem (h : r ∉ I) : I.lid a t c r = a :=
  ite_eq_right h

lemma lid_le (r : ℝ) :
    I.lid a t c r ≤ max a (t + |c| / I.lo) := by
  by_cases h : r ∈ I
  · rw [I.lid_of_mem _ _ _ h]
    exact max_le_max_left _ (by gcongr; exact I.pos; exact le_abs_self c; exact h.1)
  · rw [I.lid_of_notMem _ _ _ h]
    exact le_max_left ..

lemma window_lid : Window a (I.lid a t c) := by
  classical
  refine I.isBand.window ?_ (fun _ _ h => I.lid_of_notMem _ _ _ h) ?_ _
    (fun r _ => I.lid_le _ _ _ _)
  · exact Measurable.ite I.measurableSet
      (measurable_const.max (measurable_const.add (measurable_const.div measurable_id')))
      measurable_const
  · intro r hr
    rw [I.lid_of_mem _ _ _ hr]
    exact le_max_left ..

lemma integral_lid (ht : ∀ r ∈ I, a ≤ t + c / r) :
    ∫ r, I.lid a t c r - a ∂logHaar = I.len * (t - a) + c * I.width := by
  have e : (fun r => I.lid a t c r - a) =
      (I : Set ℝ).indicator (fun r => t - a + c * r⁻¹) := by
    funext r
    by_cases h : r ∈ I
    · rw [lid_of_mem _ _ _ _ h, max_eq_right (ht r h),
        Set.indicator_of_mem (show r ∈ (I : Set ℝ) from h), div_eq_mul_inv, add_sub_right_comm]
    · rw [lid_of_notMem _ _ _ _ h, sub_self,
        Set.indicator_of_notMem (show r ∉ (I : Set ℝ) from h)]
  rw [e, integral_indicator I.measurableSet, integral_add, setIntegral_const,
    smul_eq_mul, logHaar_real, integral_const_mul, integral_inv]
  · exact integrableOn_const I.logHaar_lt_top.ne
  · exact I.integrable_inv.const_mul _

end OAI.NumberTheory.Beal.Band
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Covers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open Set

/-- Every positive frequency is in the set up to a power of `q`. -/
def Covers (q : ℝ) (s : Set ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ k : ℤ, q ^ k * r ∈ s

variable {q a : ℝ} {s s' : Set ℝ}

lemma Covers.mono (h : Covers q s) (hs : s ⊆ s') : Covers q s' := fun r hr =>
  (h r hr).imp fun _ h => hs h

lemma covers_Ico (hq : 1 < q) (ha : 0 < a) : Covers q (Ico a (q * a)) := by
  intro r hr
  obtain ⟨k, h₁, h₂⟩ := exists_mem_Ico_zpow (div_pos hr ha) hq
  have hq0 := zero_lt_one.trans hq
  refine ⟨-k, ?_⟩
  rw [zpow_neg, ← div_eq_inv_mul]
  rw [le_div_iff₀ ha] at h₁
  rw [div_lt_iff₀ ha, zpow_add_one₀ hq0.ne', mul_assoc] at h₂
  exact ⟨(le_div_iff₀' (zpow_pos hq0 _)).mpr h₁, (div_lt_iff₀' (zpow_pos hq0 _)).mpr h₂⟩

lemma _root_.OAI.NumberTheory.Beal.Band.covers (I : Band) (hq : 1 < q) (h : q * I.lo ≤ I.hi) :
    Covers q I :=
  (covers_Ico hq I.pos).mono (Ico_subset_Ico_right h)

end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.WeakComposition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open Finset Real
open scoped BigOperators

namespace OAI.Combinatorics

/-- Weak compositions of `d` into `n` parts. -/
abbrev WeakComposition (n d : ℕ) := {f : Fin n → ℕ // ∑ i, f i = d}

namespace WeakComposition

variable {n d : ℕ}

/-- Enumerate tuples with Mathlib's antidiagonal, keeping the sum equation available
as the subtype property. -/
instance instFintype : Fintype (WeakComposition n d) :=
  Fintype.subtype (Finset.Nat.antidiagonalTuple n d) fun _ => Finset.Nat.mem_antidiagonalTuple

lemma sum_single (j : Fin n) (v : ℕ) :
    ∑ i, (Pi.single j v : Fin n → ℕ) i = v := by
  simp [Pi.single_apply]

instance instNonemptyOfNeZeroNat [NeZero n] : Nonempty (WeakComposition n d) :=
  ⟨⟨Pi.single 0 d, sum_single ..⟩⟩

def more (j : Fin n) (k : WeakComposition n d) : WeakComposition n (d+1) :=
  ⟨k.1 + Pi.single j 1, by simp only [Pi.add_apply, sum_add_distrib, k.2, sum_single]⟩

end WeakComposition
end OAI.Combinatorics
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Shared_MvPolynomial_Coefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient extraction in multi-index order -/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

@[simp] theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 := by
  simp [coeff]


@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a

end MvPolynomial
end

section
-- module Solutions.OAIQ852BL.Transcendence_Shared_MvPolynomial_Support
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tracking monomials under polynomial substitution

`MvPolynomial.mem_support_bind₁_rel`: Any output monomial lifts to an input monomial to which
it is related, for any relation respecting addition and relating each variable to each
monomial in its image. `mem_support_bind₁_le` and `mem_support_bind₁_eq` specialize to weights.
-/

section

namespace MvPolynomial

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]

lemma eq_of_mem_support_monomial {d e : σ →₀ ℕ} {a : R}
    (h : e ∈ (monomial d a).support) : e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)

lemma eq_zero_of_mem_support_C {a : R} {e : σ →₀ ℕ}
    (h : e ∈ (C a).support) : e = 0 :=
  eq_of_mem_support_monomial h

lemma mem_support_sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∑ i ∈ s, p i).support) : ∃ i ∈ s, e ∈ (p i).support := by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)

lemma mem_support_mul {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p * q).support) :
    ∃ d ∈ p.support, ∃ d' ∈ q.support, d + d' = e := by
  classical
  exact Finset.mem_add.mp (support_mul p q h)

/-- Add one variable at a time. -/
@[elab_as_elim]
theorem _root_.Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h

lemma mem_support_eval₂Hom_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {φ : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S}
    (hφ : ∀ a, ∀ e ∈ (φ a).support, r 0 e)
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (eval₂Hom φ x p).support) :
    ∃ d ∈ p.support, r d e := by
  rw [p.as_sum, map_sum] at h
  obtain ⟨d, hd, h⟩ := mem_support_sum h
  refine ⟨d, hd, ?_⟩
  revert h
  clear hd h
  generalize MvPolynomial.coeff d p = a
  induction d using Finsupp.induction_single_one generalizing e with
  | zero =>
    change e ∈ (eval₂Hom φ x (C a)).support → _
    rw [eval₂Hom_C]
    exact hφ _ _
  | step d i ih =>
    rw [monomial_add_single, pow_one, map_mul, eval₂Hom_X']
    intro h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := mem_support_mul h
    exact hadd (ih h₁) (hx i _ h₂)

/-- Lift an output monomial to a related input monomial. -/
lemma mem_support_bind₁_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, r d e :=
  mem_support_eval₂Hom_rel (φ := C) r hadd
    (fun _ _ he => by rw [eq_zero_of_mem_support_C he]; exact h0) hx h

end MvPolynomial
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_GrammarSocket
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soup calculus for the tensor-network diagonal

We work with multisets ("soups") of local records with sockets. A soup
balances if the multiset of sockets is invariant under swap; this is
an additive constraint. A soup can be replayed by arranging its records
on a port graph respecting matches. In our applications, local certificates
imply injective sockets in every such arrangement.

This file gives:

* a presentation calculus via `Multiset.tab`, for working with multisets
  as families up to unique or nonunique reindexing;
* the equivalence of balancing and realizability;
* local environments as sockets.
-/

section

noncomputable section

namespace Multiset

variable {I J X Y : Type*}

/-- Tabulate a family as a multiset. Uses `Finite` rather than `Fintype`. -/
def tab [Finite I] (f : I → X) : Multiset X :=
  let _ := Fintype.ofFinite I
  Finset.univ.val.map f

theorem tab_def [Fintype I] (f : I → X) : tab f = Finset.univ.val.map f := by
  rw [tab]
  congr!

theorem tab_eq_sum [Fintype I] (f : I → X) : tab f = ∑ i, ({f i} : Multiset X) := by
  rw [tab_def, Finset.sum_eq_multiset_sum]
  symm
  convert sum_map_singleton (Finset.univ.val.map f) using 1
  all_goals try with_reducible_and_instances rfl
  rw [map_map]; rfl

@[to_additive]
theorem prod_tab [Fintype I] [CommMonoid X] (f : I → X) : (tab f).prod = ∏ i, f i := by
  rw [tab_def]; rfl

variable [Finite I] [Finite J]

@[simp]
theorem map_tab (f : I → X) (g : X → Y) : (tab f).map g = tab (fun i => g (f i)) :=
  map_map ..

@[simp]
theorem mem_tab {f : I → X} {x : X} : x ∈ tab f ↔ ∃ i, f i = x := by
  simp [tab]

@[simp]
theorem card_tab (f : I → X) : card (tab f) = Nat.card I := by
  let := Fintype.ofFinite I
  simp [tab_def, Nat.card_eq_fintype_card]

theorem nodup_tab {f : I → X} : Nodup (tab f) ↔ Function.Injective f := by
  let := Fintype.ofFinite I
  simp [tab_def, nodup_map_iff_inj_on Finset.univ.nodup, Function.Injective]

theorem count_tab [DecidableEq X] (f : I → X) (x : X) :
    count x (tab f) = Nat.card {i // f i = x} := by
  let := Fintype.ofFinite I
  simp [tab_def, count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm (a := x)]
  rfl

theorem tab_reindex (e : I ≃ J) (g : J → X) : tab (fun i => g (e i)) = tab g := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, tab_eq_sum]
  exact e.sum_comp (fun j => {g j})

theorem tab_eq_iff {f : I → X} {g : J → X} :
    tab f = tab g ↔ ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  constructor
  · intro h
    classical
    have hall (x : X) : Nat.card {i // f i = x} = Nat.card {j // g j = x} := by
      rw [← count_tab, ← count_tab, h]
    let E (x : X) := Classical.choice (Finite.card_eq.mp (hall x))
    exact ⟨Equiv.ofFiberEquiv E, fun i => (Equiv.ofFiberEquiv_map E i).symm⟩
  · rintro ⟨e, h⟩
    rw [funext h, tab_reindex]

universe u

theorem exists_tab {Z : Type u} (m : Multiset Z) :
    ∃ (I : Type u) (_ : Fintype I) (f : I → Z), tab f = m := by
  classical
  refine ⟨m, inferInstance, (fun a => ↑a), ?_⟩
  rw [tab_def]
  exact m.map_univ_coe

/-- Re-align a lifted multiset to a chosen presentation. -/
theorem exists_tab_of_map_eq {p : Y → X} {m : Multiset Y} {f : I → X}
    (h : m.map p = tab f) :
    ∃ g : I → Y, tab g = m ∧ ∀ i, p (g i) = f i := by
  obtain ⟨J, _, g, rfl⟩ := exists_tab m
  rw [map_tab] at h
  obtain ⟨e,he⟩ := tab_eq_iff.mp h.symm
  exact ⟨(g <| e ·), tab_reindex .., fun i => (he i).symm⟩

theorem tab_ext {f : I → X} (hf : Function.Injective f) {p : Y → X}
    {g k : I → Y} (hg : ∀ i, p (g i) = f i) (hk : ∀ i, p (k i) = f i)
    (h : tab g = tab k) : g = k := by
  obtain ⟨e,he⟩ := tab_eq_iff.mp h
  funext i
  have : e i = i := hf <| by rw [← hk, ← he, hg]
  rw [he, this]

theorem tab_sigma {K : I → Type*} [∀ i, Finite (K i)] (f : Sigma K → X) :
    tab f = (tab fun i => tab fun j => f ⟨i,j⟩).sum := by
  let := Fintype.ofFinite I
  let (i : I) := Fintype.ofFinite (K i)
  rw [tab_eq_sum, sum_tab, Fintype.sum_sigma]
  simp_rw [tab_eq_sum]

theorem tab_prod (f : I × J → X) :
    tab f = (tab fun i => tab fun j => f (i,j)).sum := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, sum_tab, Fintype.sum_prod_type]
  simp_rw [tab_eq_sum]

theorem filter_tab (p : X → Prop) [DecidablePred p] (f : I → X) :
    (tab f).filter p = tab (fun i : {i // p (f i)} => f i) := by
  let := Fintype.ofFinite I
  rw [tab_def, tab_def, filter_map]
  exact (Finset.univ_val_map_subtype_restrict f (p ∘ f)).symm

/-- A balanced tabulation can be paired involutively. -/
theorem tab_involutive {s : X → X} (hs : Function.Involutive s) {f : I → X}
    (h : tab f = tab (s ∘ f)) :
    ∃ g : I → I, Function.Involutive g ∧ ∀ i, f (g i) = s (f i) := by
  classical
  have hc (x : X) : Nat.card {i // f i = x} = Nat.card {i // f i = s x} := by
    rw [← count_tab f (s x), h, count_tab]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => hs.injective.eq_iff.symm))
  -- rank copies of each key
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun x => Finite.equivFin {i // f i = x})
  have fst (i : I) : (e i).1 = f i := rfl
  let flip (p : (x : X) × Fin (Nat.card {i // f i = x})) :
      (x : X) × Fin (Nat.card {i // f i = x}) := ⟨s p.1, Fin.cast (hc _) p.2⟩
  have flip2 : Function.Involutive flip := by
    intro p
    apply Sigma.ext (hs p.1)
    exact (Fin.heq_ext_iff (congrArg (fun x => Nat.card {i // f i = x}) (hs p.1))).mpr rfl
  refine ⟨(e.symm <| flip <| e ·), ?_, fun i => ?_⟩
  · simp [Function.Involutive, flip2 _]
  · rw [← fst, Equiv.apply_symm_apply]
    rfl

end Multiset
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Diagonal_Soup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two description formats for scalar expressions in the diagonal

* `Host`: contraction with a uniform tensor at each processor of
  a hypercube, thick cable on each edge, with a weighted sum over "pins".
* `Soup`: weighted enumeration of multisets of rows subject to
  additive global constraints, called "charges". (For instance,
  balancing message sends/receives.)

Both compute a scalar given the same external `Input`. This file
defines the formats and their semantics; complexity constraints on
formats are given separately.
-/

section
noncomputable section

namespace Multiset

/-! Convenience lemmas: at most `(Nat.card α+1)^n` multisets of
cardinality ≤ n. -/

variable {α : Type*}

def encoderOfCardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    {m // P m} ↪ (Fin n → Option α) where
  toFun m i := m.val.toList[i.val]?
  inj' := by
    rintro ⟨m,hm⟩ ⟨m',hm'⟩ he
    apply Subtype.ext
    change m = m'
    suffices hl : m.toList = m'.toList by
      rw [← m.coe_toList, ← m'.coe_toList, hl]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun he ⟨i, hi⟩
    · have := h m hm
      have := h m' hm'
      rw [List.getElem?_eq_none (by rw [length_toList]; omega),
          List.getElem?_eq_none (by rw [length_toList]; omega)]

end Multiset
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Tensor_Tropical_Crossing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A non-tree modular price and conclusion of block obstruction

If all modular prices satisfy the tree four-point condition, basket comparison
gives a modular transaction for resolving a crossing into planar wires on a square.
This contradicts the diagonal obstruction. We check the exact interface here,
including coefficient magnitude and reality.

This completes the implication from the metric and diagonal inputs to
the block obstruction, as an assembly step at the end.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

namespace Square

open Filter

abbrev S := Fin 4

/-! ### Real tables from a complex dyadic contraction -/

end Square

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_LateGhost
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

/-- R / k. -/
def Red (k : ℕ) (R : Type) [CommRing R] := R ⧸ Ideal.span {(k : R)}
deriving CommRing

namespace Red

variable {R : Type} [CommRing R]
variable (k : ℕ)

def mk : R →+* Red k R := Ideal.Quotient.mk _

lemma surj : Function.Surjective (mk k (R := R)) := Ideal.Quotient.mk_surjective

variable {k}

@[simp] lemma mk_eq_zero {x : R} : mk k x = 0 ↔ (k : R) ∣ x :=
  Ideal.Quotient.eq_zero_iff_dvd ..

@[simp] lemma cast_self : (k : Red k R) = 0 := by
  rw [← map_natCast (mk k), mk_eq_zero]

end Red
end OAI.NumberTheory.Beal.Jets

namespace OAI.NumberTheory.ABC.Witt.W
open OAI.NumberTheory.Beal.Jets

variable {R T : Type} [CommRing R] [CommRing T]
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

lemma map_surj (f : R →+* T) (hf : Function.Surjective f) :
    Function.Surjective (map (p := p) (s := n) f) := by
  intro x
  refine ⟨⟨fun j => Function.surjInv hf (x.slot j)⟩, ext (fun _ => Function.surjInv_eq ..)⟩

lemma slot_p_pow (hp : (p : R) = 0) (i : ℕ) (j : Fin n) :
    ((p : W p n R)^i).slot j = if j.val = i then 1 else 0 := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim ..
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← map_natCast ofFull, ← map_pow, slot_ofFull]
  split
  · subst i; exact WittVector.coeff_p_pow ..
  · rename_i h; exact WittVector.coeff_p_pow_eq_zero _ _ h

lemma p_pow_final (hp : (p : R) = 0) :
    (p : W p (n+1) R)^n = final 1 :=
  ext (slot_p_pow hp _)

lemma cast_p_pow (hp : (p : R) = 0) :
    ((p^n : ℕ) : W p n R) = 0 := by
  ext j
  rw [Nat.cast_pow, slot_p_pow hp, slot_zero, ite_eq_right j.isLt.ne]

lemma ker_late (h : n ≤ m+1) :
    RingHom.ker ((map (Red.mk p)).comp (trunc h)) ≤
      RingHom.ker ((Red.mk (p^n)).comp (ghost (p := p) (R := R))) := by
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply] at hx ⊢
  rw [Red.mk_eq_zero, Nat.cast_pow, ghost_def]
  refine Finset.dvd_sum fun i _ => ?_
  by_cases hi : i.val < n
  · have hh := congrArg (fun y => y.slot (⟨_,hi⟩ : Fin n)) hx
    rw [slot_map, slot_trunc, slot_zero, Red.mk_eq_zero] at hh
    have hl : m - i.val < p ^ (m - i.val) :=
      Nat.lt_pow_self (Fact.out (p := p.Prime)).one_lt
    refine (pow_dvd_pow _ (show n ≤ i.val + p ^ (m - i.val) by omega)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hh _)
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (le_of_not_gt hi)) _

/-- m-th ghost, from length n over R/p into R/p^n. -/
def late (h : n ≤ m+1) : W p n (Red p R) →+* Red (p^n) R :=
  RingHom.liftOfSurjective ((map (Red.mk p)).comp (trunc h))
    ((map_surj _ (Red.surj _)).comp (trunc_surjective h))
    ⟨_, ker_late h⟩

lemma late_trunc (h : n ≤ m+1) (x : W p (m+1) R) :
    late h (map (Red.mk p) (trunc h x)) = Red.mk (p^n) (ghost x) :=
  RingHom.liftOfSurjective_comp_apply ..

/-- The kernel dropping to length n over R/p lies in a Teichmüller ideal,
if a sufficiently high p-th root divides p. -/
lemma teich_dvd_of_reduction {r : R} (hr : r ^ (p^n) ∣ (p : R))
    (x : W p n R) (hx : map (Red.mk p) x = 0) : teich r ∣ x := by
  have hd (i : Fin n) : r ^ (p^i.val) ∣ x.slot i := by
    refine (pow_dvd_pow _ (Nat.pow_le_pow_right (Fact.out (p := p.Prime)).pos i.isLt.le)).trans
      (hr.trans ?_)
    rw [← Red.mk_eq_zero, ← slot_map, hx, slot_zero]
  choose y hy using hd
  refine ⟨mk y, ?_⟩
  ext
  rw [slot_teich_mul]
  exact hy _

end OAI.NumberTheory.ABC.Witt.W
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_WindowProtocol_Near
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ε-close to a real constant
-/

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Asymptotic
open Filter

variable {I : Type} {U : Ultrafilter I} {x y b : Asymptotic U} {r s ε : ℝ}

def Near (x : Asymptotic U) (r ε : ℝ) : Prop :=
  |x - const U r| ≤ const U ε

/-- Approaches a finite limit. -/
def Tracks (f : ℝ → Asymptotic U) (r : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ t in atTop, Near (f t) r ε

end OAI.NumberTheory.Beal.Asymptotic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_GCD
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Beal's conjecture in terms of the greatest common divisor

The namespace and proposition follow the Formal Conjectures statement.
-/

namespace BealConjecture

def bealConjecture : Prop := ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id

end BealConjecture
end


