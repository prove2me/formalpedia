-- Prove2me | Definitions.hex_af.hex_47.Def_OAIQ847CP001
-- name    : OAIQ847CP001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:14:03.269488+00:00
-- url     : https://prove2.me/theorems/af471256-7812-5918-a030-cc5fcc81a7e8
-- title:
--   Definitions bundle OAIQ847CP001 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1323 declarations of OpenAI's Lean: 764 definitions, 75 inductive types or structures, 47 instances, 435 theorems and 2 other declarations. The definitions and types are `OAI.NumberTheory.Transcendence.Arith.DiscreteCost`, `OAI.NumberTheory.Transcendence.Arith.Echelon.eqv`, `OAI.NumberTheory.Transcendence.Arith.Echelon.expense`, `OAI.NumberTheory.Transcendence.Arith.Echelon.interpolate`, `OAI.NumberTheory.Transcendence.Arith.Echelon.poles`, `OAI.NumberTheory.Transcendence.Arith.Echelon.select`, `OAI.NumberTheory.Transcendence.Arith.Emb`, `OAI.NumberTheory.Transcendence.Arith.Emb.Stage`, `OAI.NumberTheory.Transcendence.Arith.Emb.Stage.approx`, `OAI.NumberTheory.Transcendence.Arith.Emb.Stage.lift`, `OAI.NumberTheory.Transcendence.Arith.Emb.abv`, `OAI.NumberTheory.Transcendence.Arith.Emb.arch`, `OAI.NumberTheory.Transcendence.Arith.Emb.comap`, `OAI.NumberTheory.Transcendence.Arith.Emb.contribution`, `OAI.NumberTheory.Transcendence.Arith.Emb.light`, `OAI.NumberTheory.Transcendence.Arith.Emb.limLinear`, `OAI.NumberTheory.Transcendence.Arith.Emb.localMean`, `OAI.NumberTheory.Transcendence.Arith.Emb.mean`, `OAI.NumberTheory.Transcendence.Arith.Emb.place`, `OAI.NumberTheory.Transcendence.Arith.FinPlace`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.abv`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.comap`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.deg`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.e`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.f`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.idealOfBox`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.mathlib`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.place`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.step`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal`, `OAI.NumberTheory.Transcendence.Arith.FiniteLevels`, `OAI.NumberTheory.Transcendence.Arith.FracIdeal`, `OAI.NumberTheory.Transcendence.Arith.Gauge.Auerbach`, `OAI.NumberTheory.Transcendence.Arith.Gauge.CompatibleDet`, `OAI.NumberTheory.Transcendence.Arith.Gauge.Detect`, `OAI.NumberTheory.Transcendence.Arith.Gauge.Framed`, `OAI.NumberTheory.Transcendence.Arith.Gauge.Good`, `OAI.NumberTheory.Transcendence.Arith.Gauge.HasMean` and 799 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Arith_Adelic_Basic`, `Transcendence_Arith_Adelic_Defs`, `Transcendence_Arith_AlgHeight_Degree`, `Transcendence_Arith_AlgHeight_Orbit`, `Transcendence_Arith_AlgHeight_PowerSeries`, `Transcendence_Arith_Exponent_Basic`, `Transcendence_Arith_Exponent_Defs`, `Transcendence_Arith_Exponent_First`, `Transcendence_Arith_Gauge_Absolute`, `Transcendence_Arith_Gauge_Basic`, `Transcendence_Arith_Gauge_Defs`, `Transcendence_Arith_Gauge_Det`, `Transcendence_Arith_Gauge_Exact`, `Transcendence_Arith_Gauge_Minkowski`, `Transcendence_Arith_Gauge_NF`, `Transcendence_Arith_Gauge_Operations`, `Transcendence_Arith_Gauge_Pivot`, `Transcendence_Arith_Geometry_Count`, `Transcendence_Arith_Geometry_Minima`, `Transcendence_Arith_Geometry_Transfer`, `Transcendence_Arith_Lcm`, `Transcendence_Arith_Local_StdEmb`, `Transcendence_Arith_Place_Approx`, `Transcendence_Arith_Place_Budget`, `Transcendence_Arith_Place_Defs`, `Transcendence_Arith_Place_Infinity`, `Transcendence_Arith_Place_Padic`, `Transcendence_Arith_Place_Product`, `Transcendence_Arith_Place_Value`, `Transcendence_Arith_SUnit`, `Transcendence_Arith_Scl_Pack`, `Transcendence_Arith_Scl_Rules`, `Transcendence_Arith_Scl_Simplex`, `Transcendence_Compiler_Actions`, `Transcendence_Compiler_Basic`, `Transcendence_CurvePeriods_Approx_Defs`, `Transcendence_CurvePeriods_Approx_Height`, `Transcendence_CurvePeriods_Approx_Plan`, `Transcendence_CurvePeriods_Approx_Rank`, `Transcendence_CurvePeriods_Approx_Results`, `Transcendence_CurvePeriods_Approx_Spec`, `Transcendence_CurvePeriods_Armory_Assembly`, `Transcendence_CurvePeriods_Armory_Defs`, `Transcendence_CurvePeriods_Boost_Spec`, `Transcendence_CurvePeriods_Bridge_Amp`, `Transcendence_CurvePeriods_Bridge_Clock`, `Transcendence_CurvePeriods_Bridge_Exchange`, `Transcendence_CurvePeriods_Bridge_Joint`, `Transcendence_CurvePeriods_Bridge_Recovery`, `Transcendence_CurvePeriods_Bridge_Spec`, `Transcendence_CurvePeriods_Comparison`, `Transcendence_CurvePeriods_Core_Pace`, `Transcendence_CurvePeriods_Core_Pump`, `Transcendence_CurvePeriods_Count_Defs`, `Transcendence_CurvePeriods_Frames_Spec`, `Transcendence_CurvePeriods_Geometry_Box`, `Transcendence_CurvePeriods_Geometry_Cost`, `Transcendence_CurvePeriods_Geometry_Global`, `Transcendence_CurvePeriods_Geometry_Greedy`, `Transcendence_CurvePeriods_Geometry_Height`, `Transcendence_CurvePeriods_Geometry_IntegerHeight`, `Transcendence_CurvePeriods_Geometry_Integral`, `Transcendence_CurvePeriods_Geometry_Local`, `Transcendence_CurvePeriods_Geometry_Marks`, `Transcendence_CurvePeriods_Geometry_QMarks`, `Transcendence_CurvePeriods_Geometry_RankBasics`, `Transcendence_CurvePeriods_Geometry_Results`, `Transcendence_CurvePeriods_Key`, `Transcendence_CurvePeriods_Projective_Descent`, `Transcendence_CurvePeriods_Seed_Basic`, `Transcendence_CurvePeriods_Seed_Shape`, `Transcendence_CurvePeriods_Seed_ShapePrice`, `Transcendence_Curves_Continuation_Spec`, `Transcendence_Curves_Cover_Branch`, `Transcendence_Curves_Integrals_FormalHol`, `Transcendence_Curves_Localization_Defs`, `Transcendence_Curves_Paths_TWordsBasis`, `Transcendence_Curves_PeriodDefs`, `Transcendence_Curves_Punctured`, `Transcendence_Curves_Taylor_Echelon`, `Transcendence_Curves_Taylor_Lift`, `Transcendence_Deep_CDGA_Basic`, `Transcendence_Fields_Automorphism`, `Transcendence_Groups_RSys_Matrix`, `Transcendence_Lefschetz_Space`, `Transcendence_MatrixApprox_Coords`, `Transcendence_MatrixApprox_Defs`, `Transcendence_MatrixApprox_Factor`, `Transcendence_MatrixApprox_Route`, `Transcendence_MixedTate_Cell_Basic`, `Transcendence_Shared_AnalyticMatrix`, `Transcendence_Shared_Batcher`, `Transcendence_Shared_Einstein_Certificates`, `Transcendence_Shared_HullApprox`, `Transcendence_Shared_InHull`, `Transcendence_Shared_TaylorSeries`, `Transcendence_Tensor_Dual_SplitPower`, `Transcendence_Tensor_Layout`, `Transcendence_Tensor_Price`, `Transcendence_Tensor_Tropical_Crossing`, `Transcendence_Torsion_ZHat`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ847CP005`, `OAIQ847CP006`, `OAIQ847CP007`, `OAIQ847CP008`, `OAIQ847CP009` and `OAIQ847CP010`; the statement `OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiTranscendental.assembled_q847`.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Constructible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Irreducible
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.Matrix

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Adelic_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

section

-- Kept local; one may re-enable in client code.
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
attribute [local instance] primes_fact

/-- Algebraic closure of the corresponding completion of ℚ.
Reduces to `ℂ`/`PadicAlgCl` when the place has constructor form. -/
abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val

section
variable (p : Option Nat.Primes)

instance instNontriviallyNormedFieldClosureAt : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance

instance instCharZeroClosureAt : CharZero (closureAt p) := by cases p <;> infer_instance

instance instIsAlgClosedClosureAt : IsAlgClosed (closureAt p) := by cases p <;> infer_instance

lemma closureAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (closureAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance

end

/-- Embeddings into algebraic closures of completions of ℚ. -/
structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base

namespace Emb

variable {K L : Type*} [Field K] [Field L] (v : Emb K)

def abv : AbsoluteValue K ℝ := NumberField.place v.hom

@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl

lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..

/-- For losses at archimedean places only. -/
def arch (c : ℝ) : ℝ := if v.base = none then c else 0

@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]

lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl

def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩

section
variable (f : K →+* L) (w : Emb L)

@[simp] lemma base_comap : (w.comap f).base = w.base := rfl

@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl

@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl

end

/-- The domain of monotonicity we use: place costs dominated by summable functions
on rational places. -/
def light (f : Emb K → ℝ) : Prop :=
  ∃ g : Option Nat.Primes → ℝ, Summable g ∧ ∀ w, |f w| ≤ g w.base

end Emb

end

namespace Emb

/-! ## A linear summation functional -/

open Filter Topology

section
variable {ι : Type*} (l : Filter ι) [l.NeBot]

lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)

def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose

lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h

lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx

end

/-! ## Restricting embeddings -/

open scoped BigOperators

section

variable {E F A : Type*} [Field E] [Field F] [Field A]

/-- An embedding into an algebraically closed field extends across an algebraic extension. -/
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩

lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]

lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]

end

/-! ## Local mean via finite subextensions -/

variable (K : Type*) [Field K] [CharZero K]

structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field

namespace Stage

variable {K}

instance instNumberFieldSubtypeMemIntermediateFieldRatField (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd

instance instNonempty : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩

instance instPreorder : Preorder (Stage K) := Preorder.lift field

instance instIsDirectedOrder : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩

lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)

variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]

def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose

lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x

variable [CharZero A]

def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm

lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩

lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)

end Stage

variable [Algebra.IsAlgebraic ℚ K]

/-- Averaging over all embeddings at a fixed rational place.

For each finite subextension we average over one lift of each of its embeddings.
Pass to an ultrafilter limit over finite subextensions, giving a mean on bounded
functions. Extend linearly without any requirements to all functions.
-/
def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))

variable {K} {p : Option Nat.Primes}

lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)

/-- The local mean agrees with the usual probability on embeddings of any number
field in K. -/
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm

/-! ## Global mean -/

/-- Contribution at the rational place p. -/
@[expose] def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))

lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl

variable (K) in
/-- A linear functional summing local means whenever these are summable. -/
def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))

lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)

end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Adelic_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of adèlic embeddings and mean

* `light` calculus: the class of place costs dominated by summable functions of
  the place downstairs.
* `light.hasSum`: the global mean is the sum of local means on that class.
* `mean_mono`: monotonicity on that class.
* `mean_arch` and more generally mean of costs supported at one rational place.
* `mean_comap`: mean of a restriction from a number field.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

variable {K L : Type*} [Field K] [Field L]

/-! ## Domination -/

section

variable {ι : Type*} {f g : Emb K → ℝ}

lemma light.mono (hg : light g) (h : ∀ v, |f v| ≤ |g v|) : light f := by
  obtain ⟨G, hG, hb⟩ := hg
  exact ⟨G, hG, fun v ↦ (h v).trans (hb v)⟩

lemma light.add (hf : light f) (hg : light g) : light (fun v ↦ f v + g v) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨G, hG, hG'⟩ := hg
  exact ⟨_, hF.add hG, fun v ↦
    (abs_add_le _ _).trans (add_le_add (hF' v) (hG' v))⟩

lemma light.neg (hf : light f) : light (fun v ↦ -f v) :=
  hf.mono fun _ ↦ (abs_neg _).le

lemma light.sub (hf : light f) (hg : light g) : light (fun v ↦ f v - g v) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma light.bounded (hf : light f) : ∃ C, ∀ v, |f v| ≤ C := by
  obtain ⟨F, hF, hb⟩ := hf
  exact ⟨_, fun v ↦ (hb v).trans ((le_abs_self _).trans
    (hF.abs.le_tsum _ (fun _ _ ↦ abs_nonneg _)))⟩

end

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

section

variable {f g : (K →+* closureAt p) → ℝ}

lemma localMean_abs_le {b : ℝ} (h : ∀ σ, |f σ| ≤ b) : |localMean K p f| ≤ b :=
  abs_le.mpr (localMean_mem_Icc (fun σ ↦ abs_le.mp (h σ)))

@[simp] lemma localMean_const (a : ℝ) : localMean K p (fun _ ↦ a) = a :=
  let h := localMean_mem_Icc (p := p) (K := K) (f := fun _ ↦ a) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  le_antisymm h.2 h.1

end

variable {f g : Emb K → ℝ}

lemma light.hasSum (hf : light f) : HasSum (fun p ↦ contribution p f) (mean K f) := by
  obtain ⟨F, hF, hb⟩ := hf
  have hs : Summable (fun p ↦ contribution p f) :=
    hF.of_norm_bounded (fun p ↦ localMean_abs_le (fun σ ↦ hb ⟨p, σ⟩))
  rw [mean_eq_of_hasSum hs.hasSum]
  exact hs.hasSum

lemma contribution_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ contribution p f := by
  obtain ⟨c, hc⟩ := hf.bounded
  rw [contribution_apply]
  exact (localMean_mem_Icc (b := c) (fun σ ↦
    ⟨h ⟨p, σ⟩, (le_abs_self _).trans (hc ⟨p, σ⟩)⟩)).1

lemma mean_nonneg (hf : light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean K f :=
  hf.hasSum.nonneg (fun _ ↦ contribution_nonneg hf h)

lemma mean_mono (hf : light f) (hg : light g) (h : ∀ v, f v ≤ g v) :
    mean K f ≤ mean K g := by
  rw [← sub_nonneg, ← map_sub]
  exact mean_nonneg (hg.sub hf) (fun v ↦ sub_nonneg.mpr (h v))

lemma mean_eq_of_supported (p : Option Nat.Primes) (h : ∀ v, v.base ≠ p → f v = 0) :
    mean K f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := by
  rw [← contribution_apply]
  refine mean_eq_of_hasSum (hasSum_single p (fun q hq ↦ ?_))
  rw [contribution_apply, show (fun σ ↦ f ⟨q, σ⟩) = 0 from funext (fun _ ↦ h _ hq), map_zero]

/-! Linearity lemmas in lambda style -/

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Degree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree for families of algebraic numbers

The tuples need not be finite so long as their range is, allowing for example
families of all coefficients of sparse polynomials.

In applications over subfields of ℂ one may find
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`
helps align `Algebra ℚ` instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

variable {ι κ : Type*}

section

variable {α β γ : Type*} {x : ι → α}

lemma finiteRange_map (hx : (Set.range x).Finite) (f : α → β) :
    (Set.range (fun i ↦ f (x i))).Finite := by
  rw [← Function.comp_def, Set.range_comp]
  exact hx.image _

lemma finiteRange_map_iff {f : α → β} (hf : Function.Injective f) :
    (Set.range (fun i ↦ f (x i))).Finite ↔ (Set.range x).Finite := by
  refine ⟨fun h ↦ ?_, fun hx ↦ finiteRange_map hx _⟩
  rw [← Function.comp_def, Set.range_comp] at h
  exact h.of_finite_image hf.injOn

lemma finiteRange_option (hx : (Set.range x).Finite) (a : α) :
    (Set.range (fun i ↦ Option.elim i a x)).Finite := by
  rw [Option.range_elim]
  exact hx.insert _

end

open IntermediateField

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  {x : ι → K} {y : κ → K}

/-- The field generated by the family over ℚ. -/
def jointField (x : ι → K) : IntermediateField ℚ K := adjoin ℚ (Set.range x)

lemma mem_jointField (x : ι → K) (i : ι) : x i ∈ jointField x :=
  subset_adjoin ℚ _ ⟨i, rfl⟩

/-- The family considered as living in its own field. -/
def jointRep (x : ι → K) (i : ι) : jointField x := ⟨x i, mem_jointField x i⟩

@[simp] lemma coe_jointRep (x : ι → K) (i : ι) : (jointRep x i : K) = x i := rfl

lemma finiteRange_jointRep (h : (Set.range x).Finite) :
    (Set.range (jointRep x)).Finite :=
  (finiteRange_map_iff Subtype.val_injective).mp h

lemma jointField_map (f : K →ₐ[ℚ] L) (x : ι → K) :
    jointField (fun i ↦ f (x i)) = (jointField x).map f := by
  rw [jointField, ← Function.comp_def, Set.range_comp]
  exact (adjoin_map ℚ _ _).symm

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

section
noncomputable section

-- APIs intended for uniform use over number fields


open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

/-- Finite places, represented as prime ideals. Use the abbrev to
enable dot notation. -/
abbrev FinPlace := HeightOneSpectrum (𝓞 K)

/-- A place of a number field. -/
inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)

variable {K}
variable {L : Type*} [Field L] [NumberField L]

namespace FinPlace

variable (v : FinPlace K)

/-- The rational prime below a prime. -/
def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩

lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _

lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff

lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]

lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]

lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

abbrev place : Place K := .fin v

/-- Absolute ramification index. -/
def e : ℕ := v.asIdeal.ramificationIdx ℤ

/-- Absolute inertia degree. -/
def f : ℕ := v.asIdeal.inertiaDeg ℤ

def deg : ℕ := v.e * v.f

lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..

lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..

lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos

/-- The Mathlib finite place (alternative absolute value normalization). -/
def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v

lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))

/-- The absolute value extending the usual p-adic one. For Mathlib's
normalization `v.mathlib`, take this to the power `v.deg`. -/
def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)

lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'

lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'

/-- Restrict a finite place along a field embedding. -/
def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w

omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl

@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm

end FinPlace

/-- A finite place of specified residue characteristic `p`. -/
abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}

variable {p : ℕ}

namespace PPlace

def place (v : PPlace K p) : Place K := .fin v.val

def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩

end PPlace

namespace Place

variable (v : Place K)

/-- Normalized to extend the usual absolute values on ℚ. -/
def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv

def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg

/-- The place of ℚ below this place (`none` denotes infinity). -/
def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime

def IsInf : Prop := v.base = none

def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)

section
variable (w : InfinitePlace K) (z : FinPlace K)

@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl

end

lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean

/-- Restrict along a field embedding. -/
def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)

@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]

@[simp] lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]

end Place

lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x

namespace Place

variable (v : Place K)

lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)

/-- Wrapped completion of K. -/
structure Completion where
  toRaw : AbsoluteValue.Completion v.abv

def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cast of a rational in place completions is defined by composing
with the map from K. This avoids a diamond for the ℚ-algebra instance in
the special case K = ℚ. -/
instance instNormedFieldCompletion : NormedField v.Completion :=
  letI : NormedField v.Completion := fast_instance% v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }

def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

instance instAlgebraCompletion : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }

instance instCharZeroCompletion : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl

instance instCompleteSpaceCompletion : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance

@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)

lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : v.abv.Completion ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩

instance instNontriviallyNormedFieldCompletion : NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by simpa⟩⟩

lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b

instance instIsUltrametricDistCompletionFin (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
instance instIsUltrametricDistCompletionPlace (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)

section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)

include hf

omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)

/-- Extend a norm-preserving embedding to completion. -/
def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp v.completionEquiv.toRingHom

lemma extend_isometry : Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp v.completionEquiv_isometry

@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)

@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0

end

end Place

namespace PPlace
variable (v : PPlace K p)

@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Value
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

/-- Inverse norm of a uniformizer, i.e. the smallest value > 1. -/
def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹

lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))

lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step

lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'

lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]

lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step

/-- Translate a valuation into a normalized absolute value. -/
def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)

lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _

lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h

lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp [WithZero.exp]

@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl

@[simp] lemma valToReal_one : v.valToReal 1 = 1 := by simp [valToReal]

@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n

lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]

lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]

lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]

lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1

lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)

lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]

lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]

lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]

lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)

lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩

end FinPlace

lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top

namespace FinPlace

variable (v : FinPlace K)

lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw

lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))

lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let I : Ideal (𝓞 K) :=
    { carrier := {x | w x < 1}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime : I.IsPrime := by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K) : K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot : I ≠ ⊥ := by
    intro he
    have aux (x : 𝓞 K) (hx : x ≠ 0) : w x = 1 := by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he, Ideal.mem_bot]
    obtain ⟨z, hz, wz⟩ := hn
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      aux, aux, div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v : FinPlace K := ⟨I, prime, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩

lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x

@[simp] lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl

end FinPlace

namespace PPlace

@[simp] lemma abv_comap (f : K →+* L) (w : PPlace L p) (x : K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..

lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩

lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective

end PPlace

lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]

instance instSubsingletonPPlaceRat : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩

namespace Place

variable (v : Place K)

@[simp] lemma abv_comap (f : K →+* L) (w : Place L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..

lemma isNontrivial : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, v.abv.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩

lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)

lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)

lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)

open Filter

lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩

lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]

lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)

lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le

lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]

lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)

end Place

lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim

instance instFintypePPlace : Fintype (PPlace K p) :=
  (FinPlace.finite_resPrime K p).fintype

lemma Place.finite_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w, congrArg Subtype.val (Option.some.inj h), rfl⟩

instance instFiniteSubtypePlaceEqOptionPrimesBase (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype

lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm

instance instCountablePlace : Countable (Place K) :=
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Padic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite places, embeddings and completions

* `PPlace.ofHom` for an embedding into any ultrametric field over ℚ_p.
* Normed ℚ_p-algebra and finite dimensionality.
* Local-global correspondence of embeddings.
* `PPlace.finrank` and `PPlace.card_fiber` both giving the degree `e f`,
  proved by applying the norm to a generator of a principal power of a
  prime ideal.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace PPlace

variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]

lemma exists_place (σ : K →+* F) :
    ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]

/-- Place induced by an embedding to an ultrametric field over ℚ_p. -/
def ofHom (σ : K →+* F) : PPlace K p :=
  (exists_place p σ).choose

@[simp] lemma abv_ofHom (σ : K →+* F) (x) :
    (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, (exists_place p σ).choose_spec]

variable {p}

lemma ofHom_eq_iff (σ : K →+* F) (v : PPlace K p) :
    ofHom p σ = v ↔ ∀ x, ‖σ x‖ = v.val.abv x := by
  refine ⟨?_, fun h => abv_injective (AbsoluteValue.ext (by simpa))⟩
  rintro rfl
  simp

@[simp] lemma comap_ofHom (σ : L →+* F) (f : K →+* L) :
    (ofHom p σ).comap f = ofHom p (σ.comp f) :=
  ((ofHom_eq_iff _ _).mpr (by simp)).symm

abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ

instance instNonempty : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩

variable (v : PPlace K p)

lemma abv_ratCast (x : ℚ) : v.val.abv x = ‖(x : ℚ_[p])‖ := by
  have h : v.comap (Rat.castHom K) = ofHom p (Rat.castHom ℚ_[p]) := Subsingleton.elim ..
  simpa using ((ofHom_eq_iff _ _).mp h.symm x).symm

lemma exists_padicMap :
    ∃ f : ℚ_[p] →+* v.place.Completion, ∀ x, ‖f x‖ = ‖x‖ := by
  let w := v.comap (Rat.castHom K)
  let f := Rat.castHom ℚ_[p]
  let g := (algebraMap K v.place.Completion).comp (Rat.castHom K)
  have hf (x : ℚ) : ‖f x‖ = w.place.abv x := (v.abv_ratCast x).symm.trans
    (v.abv_comap (Rat.castHom K) x).symm
  have hg (x : ℚ) : ‖g x‖ = w.place.abv x := by simp only [w, g, RingHom.comp_apply,
    Place.norm_algebraMap, abv_place, abv_comap]
  have surj : Function.Surjective (w.place.extend f hf) := by
    intro x
    apply (w.place.extend_isometry f hf).isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (Padic.denseRange_ratCast p x)
    rintro _ ⟨q, rfl⟩
    exact ⟨_, w.place.extend_apply f hf q⟩
  let e := RingEquiv.ofBijective _ ⟨(w.place.extend f hf).injective, surj⟩
  refine ⟨(w.place.extend g hg).comp e.symm.toRingHom, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change ‖w.place.extend g hg (e.symm (e y))‖ = _
  rw [RingEquiv.symm_apply_apply, Place.norm_extend]
  exact (w.place.norm_extend f hf y).symm

instance instNormedAlgebraPadicCompletionPlace : NormedAlgebra ℚ_[p] v.place.Completion where
  toAlgebra := v.exists_padicMap.choose.toAlgebra
  norm_smul_le x y := by
    change ‖v.exists_padicMap.choose x * y‖ ≤ _
    rw [norm_mul, v.exists_padicMap.choose_spec]

variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
lemma exists_intermediate (σ : K →+* F) :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x, σ x ∈ E := by
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have h : IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) α).map σ.toRatAlgHom).tower_top
  let E := ℚ_[p]⟮σ α⟯
  refine ⟨E, adjoin.finiteDimensional h, fun x => ?_⟩
  have he : ⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom := by
    rw [← hα, adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤ : IntermediateField ℚ K) from mem_top)

instance instFiniteDimensionalPadicCompletionPlace : FiniteDimensional ℚ_[p] v.place.Completion := by
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩

instance proper : ProperSpace v.place.Completion :=
  FiniteDimensional.proper ℚ_[p] _

lemma continuous_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) : Continuous τ :=
  τ.toLinearMap.continuous_of_finiteDimensional

lemma exists_extension (σ : K →+* F) (h : ofHom p σ = v) :
    ∃ τ : v.place.Completion →ₐ[ℚ_[p]] F, ∀ x, τ (algebraMap K _ x) = σ x := by
  obtain ⟨E, fd, hE⟩ := exists_intermediate p σ
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] _
  let f := σ.codRestrict E hE
  have hf (x) : ‖f x‖ = v.place.abv x := ((ofHom_eq_iff σ v).mp h x)
  let g := E.val.toRingHom.comp (v.place.extend f hf)
  have hg : Continuous g :=
    continuous_subtype_val.comp (v.place.extend_isometry f hf).continuous
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  have comm (r : ℚ_[p]) : g (algebraMap ℚ_[p] _ r) = algebraMap ℚ_[p] F r := by
    refine (Padic.denseRange_ratCast p).induction_on r ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
    · intro q
      simp
  refine ⟨{ g with commutes' := comm }, fun x => ?_⟩
  exact congrArg Subtype.val (v.place.extend_apply f hf x)

lemma ofHom_restrict (τ : v.place.Completion →ₐ[ℚ_[p]] F) :
    ofHom p (τ.toRingHom.comp (algebraMap K _)) = v := by
  symm
  apply Subtype.ext
  apply FinPlace.eq_of_equiv
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.val.isNontrivial
  intro x hx
  have hy : ‖algebraMap K v.place.Completion x‖ < 1 := by simpa
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hy
  rw [abv_ofHom, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using ((v.continuous_algHom τ).tendsto 0).comp hy

lemma algHom_ext {τ₁ τ₂ : v.place.Completion →ₐ[ℚ_[p]] F}
    (h : ∀ x : K, τ₁ (algebraMap K _ x) = τ₂ (algebraMap K _ x)) :
    τ₁ = τ₂ :=
  DFunLike.coe_injective <| v.place.denseRange_algebraMap.equalizer
    (v.continuous_algHom _) (v.continuous_algHom _) (funext h)

/-- Extend a field embedding to a completion. -/
def extension (σ : K →+* F) (h : ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose

@[simp] lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x

variable (F) in
def extensionEquiv :
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ := v.extension σ.val σ.property
  invFun τ := ⟨_, v.ofHom_restrict τ⟩
  left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _ := v.algHom_ext (v.extension_apply _ _)

/-- A chosen embedding into an algebraic closure of ℚ_p. -/
def embedding : K →+* PadicAlgCl p :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).val

@[simp] lemma ofHom_embedding : ofHom p v.embedding = v :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).property

@[simp] lemma ofEmb_embedding : ofEmb v.embedding = v := v.ofHom_embedding

@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.val.abv x :=
  (ofHom_eq_iff _ _).mp v.ofHom_embedding x

end PPlace

namespace FinPlace

open scoped nonZeroDivisors

theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩

open IsDedekindDomain

lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]

lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))

end FinPlace

namespace PPlace

variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)

lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Product
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.localMean_const
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/

section
noncomputable section


open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place

omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj

@[to_additive]
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]

lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = ∏ᶠ v : FinitePlace K, v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx

lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]

end Place

open Function

section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}

lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))

lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl

lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))

lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)

end

namespace Emb

attribute [local instance] primes_fact

/-- Place induced by an embedding. -/
def place : Emb K → Place K
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place

@[simp] lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)

@[simp] lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)

lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff

lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim

variable {E : Type*} [Field E]

lemma light_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ : Emb E => f (σ.comap i).place := by
  have h : HasFiniteSupport fun v => |f v| :=
    hf.subset fun v hv h0 => hv (by simp [h0])
  refine ⟨_, (hasSum_fiber Place.base h).summable, fun σ => ?_⟩
  refine le_trans ?_ (single_le_finsum (σ.comap i).place ?_ ?_)
  · simp
  · exact hf.subset fun v hv h0 => hv (by simp [h0])
  · intro v
    split <;> simp

variable [CharZero E] [Algebra.IsAlgebraic ℚ E]

lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)

lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)

end Emb

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Budget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height budgets and denominators in number fields

* `Place.logHeight_eq`: rewrite Mathlib's logarithmic height per degree as
  a sum with the absolute weights.
* `Place.exists_denominator'`: simultaneous archimedean and denominator
  bounds for a tuple.
-/

section
noncomputable section


open NumberField Function Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

variable (v : Place K)

/-- Local sup of a tuple (intended for finite range). -/
def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)

@[simp] lemma abvMax_zero : v.abvMax (0 : ι → K) = 0 := by
  simp only [abvMax, Pi.zero_apply, map_zero, Real.iSup_const_zero]

variable {x : ι → K}

lemma le_abvMax (hx : (Set.range x).Finite) (i : ι) : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i

lemma abvMax_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr

lemma abvMax_pos (hx : (Set.range x).Finite) (hx0 : x ≠ 0) : 0 < v.abvMax x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact (v.abv.pos hi).trans_le (v.le_abvMax hx i)

lemma exists_eq_abvMax [Nonempty ι] (hx : (Set.range x).Finite) :
    ∃ i, v.abv (x i) = v.abvMax x := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
  exact ⟨i, (v.le_abvMax hx i).antisymm (v.abvMax_le (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩

lemma eventually_abvMax_le_one (hx : (Set.range x).Finite) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ z ∈ Set.range x, v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))

lemma eventually_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  filter_upwards [eventually_abvMax_le_one hx, eventually_one hi] with v hv hv'
  exact hv.antisymm (hv'.symm.le.trans (v.le_abvMax hx i))

lemma hasFiniteMulSupport_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x :=
  eventually_cofinite.mp (eventually_abvMax hx hx0)

lemma hasFiniteSupport_log_abvMax (hx : (Set.range x).Finite) :
    HasFiniteSupport fun v : Place K => Real.log (v.abvMax x) := by
  apply (eventually_cofinite (p := fun v : Place K => Real.log (v.abvMax x) = 0)).mp
  by_cases hx0 : x = 0
  · simp [hx0]
  filter_upwards [eventually_abvMax hx hx0] with v hv
  rw [hv, Real.log_one]

lemma abvMax_fin_pow [Nonempty ι] (w : FinPlace K) (hx : (Set.range x).Finite) :
    (fin w).abvMax x ^ w.deg = ⨆ i, w.mathlib (x i) := by
  obtain ⟨i, hi⟩ := (fin w).exists_eq_abvMax hx
  have h j : w.mathlib (x j) ≤ (fin w).abvMax x ^ w.deg := by
    rw [← w.abv_pow_deg]
    exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).le_abvMax hx j) _
  refine le_antisymm ?_ (ciSup_le h)
  rw [← hi, abv_fin, w.abv_pow_deg]
  exact le_ciSup (f := fun j => w.mathlib (x j))
    ⟨(fin w).abvMax x ^ w.deg, by rintro _ ⟨j,rfl⟩; exact h j⟩ i

lemma hasFiniteMulSupport_abvMax_pow (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x ^ v.deg := by
  refine (hasFiniteMulSupport_abvMax hx hx0).subset ?_
  intro v hv (he : v.abvMax x = 1)
  exact hv (by simp [he])

lemma mulHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Height.mulHeight x = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  have : Nonempty ι := (Function.ne_iff.mp hx0).nonempty
  rw [finprod_split (hasFiniteMulSupport_abvMax_pow hx hx0), NumberField.mulHeight_eq hx0]
  refine congrArg₂ _ rfl ?_
  simp_rw [deg_fin, abvMax_fin_pow _ hx]
  exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w => ⨆ i, w (x i))).symm

lemma logHeight_eq_finsum (hx : (Set.range x).Finite) :
    Height.logHeight x = ∑ᶠ v : Place K, v.deg * Real.log (v.abvMax x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [Height.logHeight, mulHeight_eq hx hx0,
    Real.log_finprod (fun v => pow_pos (v.abvMax_pos hx hx0) _)]
  simp_rw [Real.log_pow]

lemma logHeight_eq (x : ι → K) (hx : (Set.range x).Finite) :
    Height.logHeight x / Module.finrank ℚ K =
      ∑ᶠ v : Place K, v.weight * Real.log (⨆ i, v.abv (x i)) := by
  rw [logHeight_eq_finsum hx, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [weight, abvMax]
  ring

end Place

variable {x : ι → K}

namespace Emb

variable {E : Type*} [Field E]

lemma light_log_abvMax (i : K →+* E) (hx : (Set.range x).Finite) :
    light fun σ => Real.log (⨆ j, σ.abv (i (x j))) := by
  simpa only [Place.abvMax, place_abv, abv_comap] using
    light_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)

lemma mean_log_abvMax [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (i : K →+* E) (hx : (Set.range x).Finite) :
    mean E (fun σ => Real.log (⨆ j, σ.abv (i (x j)))) =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [Place.logHeight_eq x hx]
  simpa only [Place.abvMax, place_abv, abv_comap] using
    mean_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)

end Emb

lemma Place.normalized_logHeight_comp {L : Type*} [Field L] [NumberField L]
    (i : K →+* L) (hx : (Set.range x).Finite) :
    Height.logHeight (i ∘ x) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [← Emb.mean_log_abvMax i hx]
  exact (Emb.mean_log_abvMax (RingHom.id L) (x := i ∘ x)
    (by rw [Set.range_comp]; exact hx.image _)).symm

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Orbit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of conjugate families

One often has a good bound on the orbit of the **range** of a family under Galois,
but only a much worse bound on the orbit of the tuple itself (= joint degree).

* `affineHeight_allConjugates`: height bound for *all conjugates jointly*, paying
  only the size of the orbit of the range.
* `Emb.abv_le_conjugateRanges`: local size bound with the same loss.
* `ncard_conjugateRanges_le`: an easy way to bound this loss by a subgroup index.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open IntermediateField

variable {K ι : Type*} [Field K] [CharZero K] {x : ι → K}

/-- Galois orbit of a tuple. -/
def conjugateTuples (x : ι → K) : Set (ι → K) :=
  Set.range (fun g : Gal(K/ℚ) ↦ fun i ↦ g (x i))

/-- Galois orbit of the **range** of a tuple. -/
def conjugateRanges (x : ι → K) : Set (Set K) :=
  Set.range (fun g : Gal(K/ℚ) ↦ Set.range (fun i ↦ g (x i)))

/-- All the conjugate tuples, jointly. -/
def allConjugates (x : ι → K) (p : Gal(K/ℚ) × ι) : K :=
  p.1 (x p.2)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_PowerSeries
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height of polynomial expressions in power series

If a family of power series has joint affine height through degree n at most
A + Bn, applying integer polynomials of degree d costs (apart from archimedean
overheads) dA + Bn times the appropriate harmonic factor on the second term:
instead of d separate charges for a full through-degree-n list, sort the
orders of the participating coefficients. Their sum is at most n.

Includes local and global versions.
-/

section
noncomputable section

open Finset

namespace OAI.NumberTheory.Transcendence.Arith

open Real

variable {ι κ K : Type*}

open Emb
variable [Field K]

/-- The joint coefficients through degree n (inclusive). -/
def jetCoeffs (n : ℕ) (x : ι → PowerSeries K) : ι × Fin (n+1) → K :=
  fun t => PowerSeries.coeff t.2 (x t.1)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Exponent_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Diophantine approximation exponents

Conventions used especially for P6. A candidate system is specified by

* a predicate `P` cutting out the candidates (including required nonvanishings,
  e.g. of the approximation error);
* `height` and `error`, typically at least 1 and strictly positive respectively
  on candidates.

The ordinary exponent uses infinitely many candidates; the uniform one uses every
sufficiently large real bound on height.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith
open Filter

section

variable {α : Type*} (P : α → Prop) (height error : α → ℝ)

/-- The upper and lower bounds in a minimum asymptotic `H^(-r + o(1))`.
Existence of the minimum, as opposed to infimum, is separate; typically the
candidate set at bounded height is finite. -/
def HasMinAsymptotic (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℝ in atTop,
    (∀ x, P x → height x ≤ H → H ^ (-r - ε) ≤ error x) ∧
    ∃ x, P x ∧ height x ≤ H ∧ error x ≤ H ^ (-r + ε)

/-- Ordinary exponent (strict approximation). -/
def ordinaryExponent : EReal :=
  ⨆ w : ℝ, ⨆ (_ : {x | P x ∧ error x < height x ^ (-w)}.Infinite), (w : EReal)

/-- Ordinary exponent with weak inequality for approximation. -/
def ordinaryExponentWeak : EReal :=
  ⨆ w : ℝ, ⨆ (_ : {x | P x ∧ error x ≤ height x ^ (-w)}.Infinite), (w : EReal)

/-- Uniform exponent (strict approximation). -/
def uniformExponent : EReal :=
  ⨆ w : ℝ,
    ⨆ (_ : ∀ᶠ H : ℝ in atTop, ∃ x, P x ∧ height x ≤ H ∧ error x < H ^ (-w)),
      (w : EReal)

/-- Uniform exponent with weak inequality for approximation. -/
def uniformExponentWeak : EReal :=
  ⨆ w : ℝ,
    ⨆ (_ : ∀ᶠ H : ℝ in atTop, ∃ x, P x ∧ height x ≤ H ∧ error x ≤ H ^ (-w)),
      (w : EReal)

end

open Polynomial

/-- Mahler's classical polynomial approximation exponent `w_d(x)`. -/
def mahlerExponent (x : ℂ) (d : ℕ) : EReal :=
  ordinaryExponent (fun f : ℤ[X] ↦ f.natDegree ≤ d ∧ aeval x f ≠ 0)
    supNorm (fun f ↦ ‖aeval x f‖)

/-- Uniform version of Mahler's polynomial approximation exponent. -/
def mahlerUniformExponent (x : ℂ) (d : ℕ) : EReal :=
  uniformExponent (fun f : ℤ[X] ↦ f.natDegree ≤ d ∧ aeval x f ≠ 0)
    supNorm (fun f ↦ ‖aeval x f‖)

/-- Asymptotic growth rate used in Mahler's classification. -/
def mahlerType (x : ℂ) : EReal :=
  limsup (fun d : ℕ ↦ mahlerExponent x d / d) atTop

def IsSNumber (x : ℂ) : Prop :=
  0 < mahlerType x ∧ mahlerType x < ⊤

/-- Irrationality exponent: supremum of exponents for which there are infinitely
many denominators giving strict positive-error approximation. -/
def irrationalityExponent (x : ℝ) : EReal :=
  ⨆ w : ℝ,
    ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, x ≠ m / n ∧ |x - m / n| < n ^ (-w)),
      (w : EReal)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Exponent_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponent API

Basic tools for proving and translating between exponent bounds.

`MinLower` and `MinUpper` are the two halves of `HasMinAsymptotic`;
lower bounds correspond to *upper* bounds on approximation exponents.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter

variable {α : Type*} {P : α → Prop} {height error : α → ℝ} {r : ℝ}

def FiniteLevels (P : α → Prop) (height : α → ℝ) : Prop :=
  ∀ H, {x | P x ∧ height x ≤ H}.Finite

/-- Lower bound on minimum. -/
def MinLower (P : α → Prop) (height error : α → ℝ) (r : ℝ) : Prop :=
  ∀ w : ℝ, r < w → ∀ᶠ H : ℝ in atTop,
    ∀ x, P x → height x ≤ H → H ^ (-w) ≤ error x

/-- Upper bound on minimum. -/
def MinUpper (P : α → Prop) (height error : α → ℝ) (r : ℝ) : Prop :=
  ∀ w : ℝ, w < r → ∀ᶠ H : ℝ in atTop,
    ∃ x, P x ∧ height x ≤ H ∧ error x ≤ H ^ (-w)

/-! ## Constants -/

/-! ## Finite levels -/

/-! ## Uniform exponents -/

/-! ## Ordinary exponents -/

/-! ## Transfer -/

/-! ## Mahler exponents -/

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Approx_Height
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomials, coefficient vectors and naive heights

Support for approximation in fixed degree, including finite sets of bounded
height, and a height bound at a root via Mahler measure.
-/

section
noncomputable section
open Polynomial

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

/-! ## Coefficient vectors -/

abbrev Vec (d : ℕ) (R : Type*) := Fin (d+1) → R

variable {d : ℕ}

section
variable {R S : Type*} [Semiring R] [Semiring S]

open scoped Classical in
/-- `ofFn (d+1)`, hiding the `DecidableEq` instance. -/
def ofVec : Vec d R →ₗ[R] R[X] := ofFn (d+1)

open scoped Classical

@[simp] lemma toFn_ofVec (v : Vec d R) : toFn (d+1) (ofVec v) = v :=
  toFn_comp_ofFn_eq_id _ v

@[simp] lemma coeff_ofVec (v : Vec d R) (i : Fin (d+1)) :
    (ofVec v).coeff i = v i := congrFun (toFn_ofVec v) i

end

/-! ## supNorm -/

/-! ### Height bounds for divisors -/

/-! ## primitiveMinpoly -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Exponent_First
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First bounds on polynomial exponents

* The degree one Mahler exponent and irrationality.
* Elementary Dirichlet bound via pigeonholing boxes, for real
  and complex targets.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Polynomial CurvePeriods.Approx Filter

def mahlerCandidate (z : ℂ) (d : ℕ) (f : ℤ[X]) : Prop :=
  f.natDegree ≤ d ∧ aeval z f ≠ 0

def mahlerError (z : ℂ) (f : ℤ[X]) : ℝ := ‖aeval z f‖

/-! ## Irrationality exponent -/

/-! ## Dirichlet pigeonhole argument -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adelic gauges

Elementary norm and determinant-cost formalism common to

* the adelic estimates in the growing-cover argument (Paper 1 §R),
* the Minkowski arguments for number fields (in particular Paper 6).

We work on finite-dimensional vector spaces over a field with a system
of absolute values and product formula. Two important instances:

* places of a number field (local degrees, natural logs);
* all local embeddings of an algebraic extension of ℚ, using an integration
  functional, to avoid fixing fields of definition.

Both norms and local determinant costs are defined on the space over the
base field itself, **without** extending scalars to completions.

No inner products, lattices, or measures on the vector spaces are needed to
define the costs here. This is a technical adaptation for proofs of estimates
and is not how targets such as subspace-theorem conclusions are defined.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

/-- A family of absolute values; `P` determines `K`. -/
class System (P : Type*) (K : outParam (Type*)) [outParam (Field K)] where
  /-- Normalized absolute values. -/
  abv : P → AbsoluteValue K ℝ
  /-- Mark the archimedean places. -/
  IsArch : P → Prop
  nonarch (v : P) : ¬ IsArch v → IsNonarchimedean (abv v)
  /-- Weighted sum (or integral); used on light functions only. -/
  mean : (P → ℝ) → ℝ
  /-- Class of functions on which we integrate. -/
  light : (P → ℝ) → Prop

export System (abv IsArch mean)

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Class of functions on which we integrate. -/
abbrev Light (f : P → ℝ) : Prop := System.light f

/-- A cost paid at infinity only. -/
def arch (v : P) (c : ℝ) : ℝ := if IsArch v then c else 0

/-- The mean is positive and linear (on light functions). Product formula.
Only needed in proofs, not definitions; in particular local results do not
require this class. -/
class Laws (P : Type*) {K : outParam (Type*)} [outParam (Field K)] [outParam (System P K)] : Prop where
  light_arch (c : ℝ) : Light fun v : P => arch v c
  light_log (x : K) : Light fun v : P => log (abv v x)
  light_of_le {f g : P → ℝ} (hg : Light g)
    (h : ∀ v, |f v| ≤ |g v|) : Light f
  light_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    Light fun v => f v + g v
  light_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    Light fun v => c * f v
  mean_arch (c : ℝ) : mean (fun v : P => arch v c) = c
  product_formula (x : K) : mean (fun v : P => log (abv v x)) = 0
  mean_mono {f g : P → ℝ} (hf : Light f) (hg : Light g)
    (h : ∀ v, f v ≤ g v) : mean f ≤ mean g
  mean_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    mean (fun v => f v + g v) = mean f + mean g
  mean_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    mean (fun v => c * f v) = c * mean f

/-! ## Gauges -/

/-- Unbundled seminorm, at a place. The norms and absolute values are
written as functions; there is no change to any global instances on `V`
or the field when varying the place `v`. -/
structure IsSeminorm (v : P) (g : V → ℝ) : Prop where
  nonneg (x) : 0 ≤ g x
  add_le (x y) : g (x + y) ≤ g x + g y
  smul (a : K) (x) : g (a • x) = abv v a * g x
  nonarch : ¬ IsArch v → IsNonarchimedean g

/-- Local gauge: a seminorm for which all linear forms are bounded.
In particular a norm; plain nondegeneracy would not suffice (over an
incomplete base field). -/
structure IsGauge (v : P) (g : V → ℝ) : Prop extends IsSeminorm v g where
  bound (f : V →ₗ[K] K) : ∃ C : ℝ, ∀ x, abv v (f x) ≤ C * g x

/-- Global gauge: family of seminorms with a light bound for each
element and each linear form. Equivalently in finite dimension with `Laws`, the
norms are comparable to the sup norm in fixed coordinates, up to
`exp` of a light cost. -/
structure Good (g : P → V → ℝ) : Prop where
  seminorm (v) : IsSeminorm v (g v)
  upper (x) : ∃ E, Light E ∧ ∀ v, g v x ≤ exp (E v)
  lower (f : V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x, abv v (f x) ≤ exp (E v) * g v x

/-- Height (projective convention; natural log). -/
def height (g : P → V → ℝ) (x : V) : ℝ := mean fun v => log (g v x)

variable {ι : Type*}

/-- Local determinant cost with respect to basis `b`, evaluated on
a candidate frame `a`. -/
def frameCost [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b a : Basis ι K V) : ℝ :=
  (∑ i, log (g (a i))) - log (abv v (b.det a))

/-- Local determinant cost with respect to basis `b`. -/
def logDet [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b : Basis ι K V) : ℝ :=
  ⨅ a, frameCost v g b a

/-- The global cost ("λ"). We will prove it can be computed in any
basis. Choice of determinant cost convention at infinity can introduce
`O(n log n)` errors; this definition need not be zero in sup-norm
coordinates.
Intended on finite-dimensional spaces only. -/
def cost (g : P → V → ℝ) : ℝ :=
  if _ : FiniteDimensional K V then mean fun v => logDet v (g v) (Module.finBasis K V)
  else 0

/-! ## Constructions -/

/-- Coordinate sup norm. For empty index sets, relies on Mathlib's
convention that the empty `ℝ` supremum is zero. -/
def sup (v : P) (x : ι → K) : ℝ := ⨆ i, abv v (x i)

/-- Pullback of coordinate sup norm. -/
def test (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : ℝ := sup v (f x)

/-- A quotient gauge, for a surjective map. -/
def quotient (g : V → ℝ) (p : V →ₗ[K] W) (y : W) : ℝ :=
  sInf (g '' {x | p x = y})

/-- Product (sup) gauge on finitely many copies. -/
def copies (g : V → ℝ) (x : ι → V) : ℝ := ⨆ i, g (x i)

/-- Projective tensor gauge, by universal property: the largest
seminorm here bounded on simple tensors by product of norms. -/
def tensor (v : P) (g : V → ℝ) (h : W → ℝ) (z : V ⊗[K] W) : ℝ :=
  sSup { a | ∃ r, IsSeminorm v r ∧ (∀ x y, r (x ⊗ₜ y) ≤ g x * h y) ∧ r z = a }

/-- Every nonzero subspace is detected by some linear form; the bound
is required **only on that subspace**. This condition is stable under
passing to subspaces. -/
def Detect (g : P → V → ℝ) (E : P → ℝ) : Prop :=
  ∀ S : Submodule K V, S ≠ ⊥ →
    ∃ f : V →ₗ[K] K, (∃ x ∈ S, f x ≠ 0) ∧
      ∀ v, ∀ x ∈ S, abv v (f x) ≤ exp (E v) * g v x

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Absolute
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges over algebraic extensions
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

instance instSystemEmb : System (Emb K) K where
  abv := Emb.abv
  IsArch v := v.base = none
  nonarch := Emb.isNonarchimedean
  mean := Emb.mean K
  light := Emb.light

@[simp] theorem abv_emb (v : Emb K) : abv v = v.abv := rfl

@[simp] theorem isArch_emb (v : Emb K) : IsArch v ↔ v.base = none := Iff.rfl

@[simp] theorem arch_emb (v : Emb K) (c : ℝ) : arch v c = v.arch c := by
  simp [arch, Emb.arch]

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Basic gauge calculus
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}

/-! ## Archimedean losses -/

@[simp] lemma arch_zero (v : P) : arch v 0 = 0 := by simp [arch]

@[gcongr] lemma arch_mono (v : P) {a b : ℝ} (h : a ≤ b) : arch v a ≤ arch v b := by
  unfold arch
  split <;> [exact h; exact le_rfl]

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

/-- Handy packaging. -/
structure HasMean (f : P → ℝ) (m : ℝ) : Prop where
  light : Light f
  eq : mean f = m

/-! ## Local seminorms -/

/-! ## Local gauges -/

/-! ## Global gauges -/

/-! ## Sup and test gauges -/

/-! ## Estimates via a basis -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Det
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local and global determinant cost

* tests (bounds for the determinant of linear forms),
* change of basis and reindexing,
* height bounds and monotonicity,
* pivoting; existence of near-Auerbach bases.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ : Type*} {v : P}

/-! ## Evaluation matrices and determinant bounds -/

/-- Matrix testing `x` against `f` (vectors as columns). -/
def evalMatrix {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) : Matrix ι κ L :=
  Matrix.of fun i j => f i (x j)

@[simp]
theorem evalMatrix_apply {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) (i j) :
    evalMatrix f x i j = f i (x j) := rfl

variable [Fintype ι] [DecidableEq ι]

/-! ## Local lower bound -/

section

variable {g : V → ℝ}

@[simp]
theorem frameCost_self (v : P) (g : V → ℝ) (b : Basis ι K V) :
    frameCost v g b b = ∑ i, log (g (b i)) := by simp [frameCost, Basis.det_self]

end

/-! ## Change of basis -/

/-! ## Monotonicity -/

/-! ## Global cost -/

/-! ## Zero and rank one -/

/-! ## The standard sup gauge -/

/-! ## Pivoting -/

open Function (update)

/-- An Auerbach-type estimate, with deterioration factor contained in `ε`. -/
def Auerbach (v : P) (g : V → ℝ) (a : Basis ι K V) (ε : ℝ) : Prop :=
  ∀ x i, abv v (a.repr x i) * g (a i) ≤ exp ε * g x

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Operations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quotient, dual and tensor gauges
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v : P}

open Function (Surjective)

/-! ## Quotient -/

/-! ## Dual -/

/-! ## Tensor seminorm -/

/-! ## Contractions -/

/-- Apply a linear form on the left. -/
def evalLeft (f : V →ₗ[K] K) : V ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap.comp (f.rTensor W)

/-- Apply a linear form on the right. -/
def evalRight (f : W →ₗ[K] K) : V ⊗[K] W →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp (f.lTensor V)

@[simp]
theorem evalLeft_tmul (f : V →ₗ[K] K) (x : V) (y : W) :
    evalLeft f (x ⊗ₜ y) = f x • y := by simp [evalLeft]

@[simp]
theorem evalRight_tmul (f : W →ₗ[K] K) (x : V) (y : W) :
    evalRight f (x ⊗ₜ y) = f y • x := by simp [evalRight]

/-! ## Descent to a tensor of quotients -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Exact
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cost and exact sequences

For induced gauges (restriction and quotient), the cost of the middle term
is at most the sum of costs, and conversely up to a dimension loss at infinity
(affecting only the archimedean places). The latter uses a pivot exchange argument.

Applications include the `Detect` lower bound and its stability under tensor product.

We also prove the cost formulas for tensor product, dual and copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

open Function (Exact Injective Surjective)

variable {U : Type*} [AddCommGroup U] [Module K U] {ι κ : Type*} {v : P}

section
variable {i : U →ₗ[K] V} {p : V →ₗ[K] W}

/-! ## Compatible determinants -/

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Determinants compatible across a short exact sequence. -/
def CompatibleDet (i : U →ₗ[K] V) (p : V →ₗ[K] W) (b : Basis ι K U) (c : Basis κ K W)
    (d : Basis (ι ⊕ κ) K V) : Prop :=
  ∀ (x : ι → U) (y : κ → V), d.det (Sum.elim (i ∘ x) y) = b.det x * c.det (p ∘ y)

/-! ## Upper bound -/

/-! ## Lower bound -/

end

/-! ## Global estimates -/

/-! ## Detection -/

variable {g : P → V → ℝ} {h : P → W → ℝ} {E F : P → ℝ}

/-! ## Tensor detection -/

/-! ## Tensor and related cost formulas -/

variable [Fintype ι] [DecidableEq ι]

/-- Gauges with reference determinant `t` in nearly Auerbach frames. -/
def Framed (v : P) (g : V → ℝ) (b : Basis ι K V) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Basis ι K V, ∃ w : ι → ℝ,
    (∀ i, g (a i) ≤ exp (ε + w i)) ∧
    (∀ x i, abv v (a.repr x i) ≤ exp (ε - w i) * g x) ∧
    (∑ i, w i) - log (abv v (b.det a)) = t

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Geometry_Minima
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Successive minima

The same definitions are used for real lattices, for height costs
over number fields, and for their variants with integrality conditions.
In all cases it will suffice that the admissible set spans and that the
possible costs are discrete.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module (Basis finrank)
open scoped Classical

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Span of the points from `S` of cost at most `t`. -/
def lowSpan (S : Set V) (h : V → ℝ) (t : ℝ) : Submodule K V :=
  Submodule.span K {x ∈ S | h x ≤ t}

/-- Successive minimum (starting at index zero). -/
def minimum (S : Set V) (h : V → ℝ) (i : ℕ) : ℝ :=
  sInf {t | i < finrank K (lowSpan K S h t)}

/-- A hypothesis for attainment. -/
structure DiscreteCost (S : Set V) (h : V → ℝ) : Prop where
  span : Submodule.span K S = ⊤
  finite (t : ℝ) : (h '' {x ∈ S | h x ≤ t}).Finite

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_NF
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.frameCost_self _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges over number fields

* `Place K` as a Gauge system.
* Interface (`MinkowskiLaws`) for adelic minima and counts.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

universe u v

variable {K : Type u} [Field K] [NumberField K]

instance instSystemPlace : System (Place K) K where
  abv := Place.abv
  IsArch := Place.IsInf
  nonarch := Place.isNonarchimedean
  mean f := ∑ᶠ v, v.weight * f v
  light := Function.HasFiniteSupport

@[simp] theorem abv_place (w : Place K) : abv w = w.abv := rfl

@[simp] theorem isArch_place (w : Place K) : IsArch w ↔ w.IsInf := Iff.rfl

variable {V : Type v}

/-- Points in the adelic ball, with log dilation `t` at infinity. -/
def ball (g : Place K → V → ℝ) (t : ℝ) : Set V :=
  {x | ∀ w, g w x ≤ exp (arch w t)}

/-- `Rounds g E` budgets the possible loss from rounding finite norms **up**
to the value group. Examples: `E=0` for lattice norms. -/
structure Rounds (g : Place K → V → ℝ) (E : Place K → ℝ) : Prop where
  light : Light E
  nonneg (w) : 0 ≤ E w
  up (w : Place K) (hw : ¬ w.IsInf) (x : V) :
    ∃ a : K, g w x ≤ w.abv a ∧ w.abv a ≤ exp (E w) * g w x

variable [AddCommGroup V] [Module K V]

/-- Projective-height successive minimum (starting at index zero). -/
abbrev minHeight (g : Place K → V → ℝ) : ℕ → ℝ := minimum K Set.univ (height g)

variable (K)

/-- Cost of obtaining a bounded field basis of algebraic integers.
Can be bounded using any particular basis (the set in question is
nonempty). -/
def spanLoss : ℝ :=
  max 0 (sInf {t | 0 ≤ t ∧ ∃ b : Basis (Fin (finrank ℚ K)) ℚ K,
    (∀ i, IsIntegral ℤ (b i)) ∧ ∀ w : NumberField.InfinitePlace K,
      (∑ i, w (b i)) ≤ exp t})

/-- A field-dependent bound; not optimized. -/
def fieldLoss : ℝ :=
  100 + |log (NumberField.discr K)| / finrank ℚ K + spanLoss K

variable {K}

/-- Error per dimension. -/
def loss (n : ℕ) (E : Place K → ℝ) : ℝ :=
  fieldLoss K + mean E + 4 * log ((n : ℝ) + 1)

/-- Inhomogeneous scalar approximation (assembly interface). -/
class ScalarCover : Prop where
  cover {K : Type u} [Field K] [NumberField K] {R : Place K → ℝ} (hR : Light R)
    (hfinite : ∀ w : Place K, ¬ w.IsInf → ∃ a : K, w.abv a = exp (R w))
    (hmean : fieldLoss K ≤ mean R) (c : Place K → K) (hc : Function.HasFiniteSupport c) :
    ∃ a : K, a ≠ 0 ∧ ∀ w, w.abv (a - c w) ≤ exp (R w)

/-- Number-field minima and counts (assembly interface). -/
class MinkowskiLaws : Prop where
  finite {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) (t : ℝ) :
    (ball g t).Finite
  height_le {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {t : ℝ} {x : V}
    (hx : x ∈ ball g t) (hne : x ≠ 0) : height g x ≤ t
  represent {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {E : Place K → ℝ} (hE : Rounds g E)
    (x : V) :
    ∃ a : K, a ≠ 0 ∧ a • x ∈ ball g (height g x + fieldLoss K + mean E)
  discrete {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) :
    DiscreteCost K Set.univ (height g)
  sum_minHeight {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {E : Place K → ℝ} (hE : Rounds g E) :
    (∑ i ∈ Finset.range (finrank K V), minHeight g i) - cost g ∈
      Set.Icc 0 (finrank K V * loss (finrank K V) E)
  log_count {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {E : Place K → ℝ} (hE : Rounds g E)
    (t : ℝ) :
    |log (ball g t).ncard / finrank ℚ K -
        ∑ i ∈ Finset.range (finrank K V), max 0 (t - minHeight g i)| ≤
      finrank K V * loss (finrank K V) E

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Geometry_Count
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open Module (Basis finrank)
open scoped Classical

open Function

universe u

namespace Parity

variable {V : Type u} [AddCommGroup V]

/-- A bound for the number of points with all differences in `B`. -/
def Bound (B : Set V) (r : ℝ) : Prop :=
  ∀ (X : Type u) [Fintype X] (f : X → V), Injective f →
    (∀ x y, f x - f y ∈ B) → Fintype.card X ≤ r

end Parity

/-! ## Lattice counts -/

/-! ## Coordinate case -/

open MeasureTheory Fintype

/-! ## Mahler compactness -/

open Matrix

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Infinity
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.extension_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Infinite-place completions, orienting by a square root of -1

* Bridge `Place.inf` completions to Mathlib's `InfinitePlace` completions.
* Real normed-algebra structure, equivalences with ℝ or ℂ as appropriate.
* When `K` contains a square root of -1 (specified using `RootI`),
  `RootI.embedding` and `RootI.equiv` are oriented embeddings to ℂ.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place.Infinity

open NumberField.InfinitePlace

variable (v : InfinitePlace K)

def equivMathlib :
    (Place.inf v).Completion ≃ₐ[K] v.Completion where
  __ := (Place.inf v).completionEquiv.trans (InfinitePlace.Completion.equiv v).symm
  commutes' _ := rfl

lemma isometry_equivMathlib : Isometry (equivMathlib v) :=
  Isometry.of_dist_eq fun _ _ => rfl

def embedding : (Place.inf v).Completion →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding v).comp (equivMathlib v).toRingEquiv.toRingHom

lemma isometry_embedding : Isometry (embedding v) :=
  (InfinitePlace.Completion.isometry_extensionEmbedding v).comp (isometry_equivMathlib v)

@[simp] lemma embedding_algebraMap (x : K) :
    embedding v (algebraMap K (Place.inf v).Completion x) = v.embedding x :=
  InfinitePlace.Completion.extensionEmbedding_coe v (WithAbs.toAbs v.val x)

@[simp] lemma norm_embedding (x) : ‖embedding v x‖ = ‖x‖ :=
  (isometry_embedding v).norm_map_of_map_zero (map_zero _) x

variable {v}

def ringEquivReal (hv : v.IsReal) : (Place.inf v).Completion ≃+* ℝ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal hv)

@[simp] lemma coe_ringEquivReal (hv : v.IsReal) (x) :
    (ringEquivReal hv x : ℂ) = embedding v x :=
  InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv _

def ringEquivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃+* ℂ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv)

variable (v)

lemma exists_ofReal :
    ∃ f : ℝ →+* (Place.inf v).Completion, ∀ r, embedding v (f r) = r := by
  rcases v.isReal_or_isComplex with h | h
  · refine ⟨(ringEquivReal h).symm.toRingHom, fun r => ?_⟩
    rw [← coe_ringEquivReal h]
    exact congrArg (fun x : ℝ => (x:ℂ)) ((ringEquivReal h).apply_symm_apply r)
  · exact ⟨(ringEquivComplex h).symm.toRingHom.comp Complex.ofRealHom,
      fun r => (ringEquivComplex h).apply_symm_apply (r:ℂ)⟩

instance instNormedAlgebraRealCompletionInf : NormedAlgebra ℝ (Place.inf v).Completion where
  toAlgebra := (exists_ofReal v).choose.toAlgebra
  norm_smul_le r x := by
    change ‖(exists_ofReal v).choose r * x‖ ≤ _
    rw [norm_mul, ←norm_embedding, (exists_ofReal v).choose_spec, Complex.norm_real]

@[simp] lemma embedding_algebraMap_real (r : ℝ) :
    embedding v (algebraMap ℝ _ r) = r :=
  (exists_ofReal v).choose_spec r

variable {v}

def equivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃ₐ[ℝ] ℂ where
  __ := ringEquivComplex hv
  commutes' := embedding_algebraMap_real v

lemma isometry_equivComplex (hv : v.IsComplex) : Isometry (equivComplex hv) :=
  isometry_embedding v

@[simp] lemma norm_equivComplex (hv : v.IsComplex) (x) :
    ‖equivComplex hv x‖ = ‖x‖ :=
  norm_embedding _ _

@[simp] lemma equivComplex_algebraMap (hv : v.IsComplex) (x : K) :
    equivComplex hv (algebraMap K _ x) = v.embedding x :=
  embedding_algebraMap _ _

end Place.Infinity

/-- A chosen square root of -1. -/
@[ext] structure RootI (K : Type*) [Field K] where
  val : K
  sq : val ^ 2 = -1

namespace RootI
open NumberField.InfinitePlace

variable (i : RootI K) (v : InfinitePlace K)
include i

section
omit i
variable {A B : Type*} [Field A] [Field B]

def map (f : A →+* B) (j : RootI A) : RootI B where
  val := f j.val
  sq := by rw [← map_pow, j.sq, map_neg, map_one]

@[simp] lemma val_map (f : A →+* B) (j : RootI A) :
    (j.map f).val = f j.val := rfl

end

omit [NumberField K] in
lemma isComplex : v.IsComplex := by
  rw [← not_isReal_iff_isComplex]
  intro h
  have hsq := (i.map (embedding_of_isReal h)).sq
  linarith [sq_nonneg (i.map (embedding_of_isReal h)).val]

lemma exists_equiv : ∃ e : (Place.inf v).Completion ≃ₐ[ℝ] ℂ, Isometry e ∧
    e (algebraMap K _ i.val) = Complex.I := by
  let e := Place.Infinity.equivComplex (i.isComplex v)
  let z := algebraMap K (Place.inf v).Completion i.val
  have he : Isometry e := Place.Infinity.isometry_equivComplex _
  have h : e z ^ 2 = Complex.I ^ 2 := by rw [← map_pow]; simp [z, ← map_pow, i.sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨e, he, h⟩
  · refine ⟨e.trans Complex.conjAe, Complex.conjLIE.isometry.comp he, ?_⟩
    change (starRingEnd ℂ) (e z) = _
    simp [h]

def algEquiv : (Place.inf v).Completion ≃ₐ[ℝ] ℂ :=
  (i.exists_equiv v).choose

def equiv : (Place.inf v).Completion ≃+* ℂ :=
  (i.algEquiv v).toRingEquiv

def embedding : K →+* ℂ :=
  (i.equiv v).toRingHom.comp (algebraMap K _)

lemma isometry_equiv : Isometry (i.equiv v) :=
  (i.exists_equiv v).choose_spec.1

@[simp] lemma embedding_val : i.embedding v i.val = Complex.I :=
  (i.exists_equiv v).choose_spec.2

@[simp] lemma equiv_algebraMap (x : K) :
    i.equiv v (algebraMap K _ x) = i.embedding v x := rfl

@[simp] lemma equiv_algebraMap_real (x : ℝ) :
    i.equiv v (algebraMap ℝ _ x) = x :=
  (i.algEquiv v).commutes x

@[simp] lemma norm_equiv (x) : ‖i.equiv v x‖ = ‖x‖ :=
  (i.isometry_equiv v).norm_map_of_map_zero (map_zero _) x

@[simp] lemma norm_equiv_symm (x) : ‖(i.equiv v).symm x‖ = ‖x‖ := by
  rw [← i.norm_equiv v, RingEquiv.apply_symm_apply]

@[simp] lemma norm_embedding (x) : ‖i.embedding v x‖ = v x := by
  rw [← equiv_algebraMap, norm_equiv, Place.norm_algebraMap]
  rfl

@[simp] lemma mk_embedding : InfinitePlace.mk (i.embedding v) = v :=
  InfinitePlace.ext _ _ (i.norm_embedding v)

lemma embedding_eq_iff (σ : K →+* ℂ) :
    i.embedding v = σ ↔ InfinitePlace.mk σ = v ∧ σ i.val = Complex.I := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact ⟨i.mk_embedding _, i.embedding_val _⟩
  · rintro ⟨h, hs⟩
    rcases InfinitePlace.mk_eq_iff.mp ((i.mk_embedding v).trans h.symm) with e | e
    · exact e
    · rw [←e, ComplexEmbedding.conjugate_coe_eq, i.embedding_val, Complex.conj_I] at hs
      exfalso
      exact (neg_ne_self.mpr Complex.I_ne_zero) hs

lemma embedding_mk (σ : K →+* ℂ) (hσ : σ i.val = Complex.I) :
    i.embedding (.mk σ) = σ :=
  (i.embedding_eq_iff _ _).mpr ⟨rfl, hσ⟩

end RootI

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Approx
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Approximation, fractional ideals and completions

* Weak and strong (all finite places) approximation.
* Finite-place value groups in the completions.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
* Maps on completions and relative degrees.
-/

section
noncomputable section


open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-! ### Fractional ideals and radii -/

open FractionalIdeal

-- Name with no local notation involving section variables.
abbrev FracIdeal (K : Type*) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K

variable {I J : FracIdeal K}

namespace FinPlace

variable (v : FinPlace K)

/-- Round down a log-radius, in steps. -/
def floorLog (r : ℝ) : ℤ := ⌊r / Real.log v.step⌋

@[simp] lemma floorLog_zero : v.floorLog 0 = 0 := by simp [floorLog]

/-- Fractional ideal of a box. The input should have finite support. -/
def idealOfBox (R : FinPlace K → ℝ) : FracIdeal K :=
  ∏ᶠ w : FinPlace K, (w.asIdeal : FracIdeal K) ^ (- w.floorLog (R w))

end FinPlace

/-! ### Maps on completions -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Minkowski
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Minkowski bounds over a number field

We work directly over the field (the target centers in the field itself).
A log-radius will be assumed exact at finite places, not falling strictly
between two values. The homogeneous problem is Minkowski's theorem on a
convex body in a fractional ideal. Multiplying one such small element by
a bounded basis gives the inhomogeneous and counting versions.

For an adelic gauge, we deduce the following (the assembly node `MinkowskiLaws`):
* A representative of each line with good control at every place, and discreteness
  of costs.
* Asymptotic lower bound for counts in terms of the cost: induct by quotienting
  by a line. This uses inhomogeneous scalar counting in fibers. It avoids any
  calculation of a high-rank adelic volume.
* Upper bound by successive minima by parity splitting (as in real GoN).
* Lower bound by successive minima by combining independent vectors.
* Sum of minima estimate by comparing the asymptotic counts.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

open Filter NumberField

variable {K : Type*} [Field K] [NumberField K]

open mixedEmbedding MeasureTheory
open scoped NNReal ENNReal

/-! ## Finiteness -/

variable {V : Type*}
variable {g : Place K → V → ℝ} {E : Place K → ℝ}

variable [AddCommGroup V] [Module K V]

/-! ## Many scalar multiples -/

/-- Basic cost in the counting argument (leaving slack). -/
def baseLoss (E : Place K → ℝ) : ℝ := fieldLoss K + mean E - 40

/-! ## Counting in fibers -/

/-! ## Asymptotic lower count -/

def logCount (g : Place K → V → ℝ) (t : ℝ) : ℝ :=
  log (ball g t).ncard / finrank ℚ K

variable [FiniteDimensional K V]

/-! ## Parity upper bound -/

def profile (g : Place K → V → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (finrank K V), max 0 (t - minHeight g i)

/-! ## Counting for all radii -/

/-! ## Sum of minima -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Pivot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Pivot bases for a test gauge

A pivot basis consists of vectors mapped to an echelon basis of the test image.
We give an exchange lemma: update one pivot row, changing the basis by rank one.
Applications include

* a Plücker-type bound (all test entries of any pivot basis),
* existence of a small pivot basis locally,
* clipping arguments (controlling costs and rank).

Compare also the existing minor and interpolation lemmas in
`OAI.NumberTheory.Transcendence.MatrixApprox.Factor`, for a normed field/matrix formulation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {I J : Type*}

/-- In a pivot basis all coordinate functionals are among the tests. -/
def Pivot (f : V →ₗ[K] (J → K)) (b : Basis I K V) : Prop :=
  ∀ i, ∃ j, ∀ x, f x j = b.repr x i

/-! ## Determinant bound for free entries -/

/-! ## Tensor tests -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Geometry_Transfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transference interface for dual approximation arguments

Classical geometry of numbers: inhomogeneous approximation in terms of dual
obstructions. Polynomial losses suffice here. We use this to transport
information through algebraic approximations in the tensor arguments.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module Matrix
open scoped InnerProductSpace

/-- The subring of Gaussian integers in the complex numbers. -/
def gaussian : Subring ℂ := GaussianInt.toComplex.range

/-- Transference principles (assembly node). -/
class TransferLaws : Prop where
  /-- Inhomogeneous approximation in Euclidean space. -/
  euclidean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : E, ‖y‖ ≤ H →
        (∀ z ∈ Γ, ∃ n : ℤ, ⟪y,z⟫_ℝ = n) → ∃ n : ℤ, |⟪y,x⟫_ℝ - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (finrank ℝ E : ℝ)^2 / H
  /-- Coordinate formulation (sup norm). -/
  real {ι : Type} [Fintype ι]
      (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
        (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → ∃ n : ℤ, |y ⬝ᵥ x - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H
  /-- Complex torus approximation by a dictionary (dual obstruction only). -/
  torus {ι κ : Type} [Fintype ι] [Fintype κ]
      (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
      (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
        (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        p ⬝ᵥ y = 0) :
      ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
        ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Lcm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Common denominators of low weights

The product of lcm layers `denom m k` captures possible denominators arising by
dividing by positive integers of sum ≤ `m` and count ≤ `k`, or products of up to
`k` distinct positive integers ≤ `m`. It costs only `O(m log(k+1))` bits.

Used e.g. in p-adic logarithm moves with potentially large fixed nilpotence index.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith

open Finset Chebyshev
open Nat (lcmUpto lcmUpto_pos factorization_lcmUpto)

/-- Product of least-common-multiple layers. -/
def denom (m k : ℕ) : ℕ := ∏ i ∈ range k, lcmUpto (m / (i+1))

namespace denom

variable {m k n l : ℕ}

@[simp] theorem zero (m : ℕ) : denom m 0 = 1 := prod_range_zero _
@[simp] theorem one (m : ℕ) : denom m 1 = lcmUpto m := by simp [denom]

end denom
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Local_StdEmb
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A complex embedding of the p-adics

To fix matrices over a universal domain, we use a common (arbitrary) complex embedding
of the p-adics. Chosen with enough transcendence degree left over for extending.

No compatibility between different primes is assumed.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local

open Cardinal

variable (p : ℕ) [Fact p.Prime]

theorem mk_padic_le_continuum : #(ℚ_[p]) ≤ 𝔠 := by
  let f : ℚ_[p] → ℚ → ℝ := fun x q => dist x q
  have hf : Function.Injective f := by
    intro x y h
    have H : dist x = dist y :=
      (Padic.denseRange_ratCast p).equalizer (by fun_prop) (by fun_prop) h
    exact dist_eq_zero.mp ((congrFun H y).trans (dist_self _))
  apply (mk_le_of_injective hf).trans
  rw [mk_arrow, mk_real, Cardinal.mkRat, lift_id, lift_id, continuum_power_aleph0]

theorem embed_domain {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (h : #R = 𝔠) : ∃ f : R →+* ℂ, Function.Injective f := by
  let F := FractionRing R
  have hF : #F = 𝔠 := (mk_fractionRing R).trans h
  let L := AlgebraicClosure F
  have hi := (algebraMap F L).injective
  have hL : #L = 𝔠 := by
    apply le_antisymm _ (hF.ge.trans (mk_le_of_injective hi))
    exact (Algebra.IsAlgebraic.cardinalMk_le_max F L).trans
      (max_le hF.le aleph0_le_continuum)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := L) (L := ℂ)
    (aleph0_lt_continuum.trans_eq hL.symm)
    (Cardinal.eq.mp (hL.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp ((algebraMap F L).comp (algebraMap R F)),
    e.injective.comp (hi.comp (IsFractionRing.injective R F))⟩

theorem exists_emb :
    ∃ σ : ℚ_[p] →+* ℂ,
      ∃ f : MvPolynomial ℂ ℚ_[p] →+* ℂ,
        Function.Injective f ∧ f.comp MvPolynomial.C = σ := by
  have h : #(MvPolynomial ℂ ℚ_[p]) = 𝔠 := by
    rw [MvPolynomial.cardinalMk_eq_max, mk_complex, sup_eq_right.mpr (mk_padic_le_continuum p),
      sup_eq_left.mpr aleph0_le_continuum]
  obtain ⟨f, hf⟩ := embed_domain h
  exact ⟨_, f, hf, rfl⟩

section

/-- A fixed untopological embedding of the p-adic numbers into the complex numbers. -/
def stdEmb : ℚ_[p] →+* ℂ := (exists_emb p).choose

/-- The same embedding restricted to the p-adic integers. -/
@[expose] def stdEmbInt : ℤ_[p] →+* ℂ :=
  (stdEmb p).comp (algebraMap _ _)

end

end OAI.NumberTheory.Transcendence.Arith.Local
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_SUnit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# S-integers and S-units (inverting rational primes)

Given a set S of rational primes:

* `SIntegers K S` is the subalgebra of elements integral at all finite places not over S.
  It is also obtained by adjoining the inverses of primes in S to the ring of integers.
* `SUnits K S` is the subgroup of Kˣ of units in the S-integers.
  `PUnits K p` is the singleton-prime case. These form Mackey data:
  we give maps and norms.
* For any finite prime, some positive power is principal; a generator
  has absolute value 1 at other finite places and <1 there.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField

section

variable (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)

@[expose] def SIntegers : Subalgebra (𝓞 K) K where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x ≤ 1}
  add_mem' hx hy v h := (v.isNonarchimedean _ _).trans (max_le (hx v h) (hy v h))
  mul_mem' hx hy v h := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (hx v h)).trans (hy v h)
  algebraMap_mem' x v _ := v.abv_le_one x

variable {K S}

/-- The possible denominators. -/
@[expose] def SDenoms (S : Set Nat.Primes) : Submonoid ℕ :=
  Submonoid.closure (Subtype.val '' S)

variable {L : Type*} [Field L] [NumberField L]

@[expose] def SUnits (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) : Subgroup Kˣ where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x = 1}
  one_mem' _ _ := map_one _
  mul_mem' hx hy v h := by rw [Units.val_mul, map_mul, hx v h, hy v h, one_mul]
  inv_mem' hx v h := by rw [Units.val_inv_eq_inv_val, map_inv₀, hx v h, inv_one]

/-- Generator of a (positive) prime power ideal. -/
@[expose] def IsUniformizerPower (v : FinPlace K) (a : 𝓞 K) (n : ℕ) : Prop :=
  0 < n ∧ Ideal.span {a} = v.asIdeal ^ n

end
end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Simplex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Incremental sparse linear feasibility

A small dual-simplex engine for `scl`. We work homogeneously; for a finite
system with some strict inequalities, feasibility is equivalent by scaling
to feasibility replacing open zero bounds by one.
Row coefficients and infeasibility certificates are integers. The procedure
is an untrusted oracle; its certificates are turned into Lean proofs
separately.

## API

Open `OAI.NumberTheory.Transcendence.Arith.Scl`. The variables are `x[0]`, ..., `x[n-1]`,
ranging freely over the rationals or reals.

* Make a tableau `let t := Simplex.init n`.
* Assert constraints with `t := t.push rel form`. This doesn't yet check
  feasibility. `form` is a list of pairs `(variable index, coefficient)`,
  denoting a sum of terms. Variable indices must be less than `n`. A
  constraint is oriented `0 ≤ form` for `rel = .le` (similarly `.lt`, `.eq`).
* Use `t.repair pivotBudget`. If feasible, expect `some (.ok t')`,
  an updated tableau on the same system; can continue incrementally.
  If infeasible, expect `some (.error cert)`, a sparse certificate.
  `cert` is a list of pairs `(n + constraint index, coefficient)`.
  Constraint indices are 0-based, in order of assertion. Coefficients
  nonzero, positive except possibly for equations. The corresponding
  combination of constraints should be `0 < 0`. (Of course the user
  must produce the actual Lean proof in a separate step.)
  `none` means pivot budget would be exceeded.

## Implementation

Call the linear form of a constraint its slack variable. Each original
or slack variable has a nominal value (zero in general, one for strict
slacks). `Table.nonbasic` gives the nonbasic variables: the original
variables are linear forms on these (hence so are the slacks).
The current assignment sets the nonbasic variables to their nominal
values.

Repair picks the first violated constraint, computes its row on
nonbasic variables, and looks for a nonbasic variable which could
move in a feasible direction to restore this constraint. If there is
none we have a conflict: multiplying out the row gives our certificate.
Otherwise pivot, ignoring possible violation of other constraints
(which will be caught in subsequent iterations if still violated). The
sparse implementation has explicit rows only for the originals, and
keeps a conservative bitset of possibly violated constraints.

Intended for sparse, short forms in hundreds or maybe a few thousands
of variables; there's recursive code along lists of terms.
-/

meta section
namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Simplex

namespace Table

@[inline] def ok (v : Int) (strict : Bool) : Bool :=
  if strict then v > 0 else v ≥ 0

end Table
end Simplex
end OAI.NumberTheory.Transcendence.Arith.Scl
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Pack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl
noncomputable section
section
namespace RealTerm

-- Fixed operators, for convenient expression construction
abbrev zero : ℝ := 0
abbrev neg (a : ℝ) := -a
abbrev add (a b : ℝ) := a + b
abbrev scale (n : Nat) (a : ℝ) := n * a
abbrev le (a b : ℝ) := a ≤ b
abbrev lt (a b : ℝ) := a < b

end RealTerm
end
end

namespace Pack
open RealTerm

@[expose] def up (b d : Nat) : Nat := Nat.mul b.succ d

inductive Slots (b : Nat) : Nat → Type where
  | nil : Slots b 1
  | cons (d : Nat) (x : ℝ) (s : Slots b d) : Slots b (up b d)

variable {b c : Nat}

/-- There are integer coefficients of modulus ≤ m such that the linear
form evaluates to x in this environment, and evaluates to z at the
corresponding powers of the base b + 1. -/
def Reps {c : Nat} (s : Slots b c) (m : Nat) (x : ℝ) (z : ℤ) : Prop :=
  match s with
  | .nil => x = 0 ∧ z = 0
  | .cons d y t => ∃ a : ℤ, |a| ≤ m ∧ Reps t m (x - a * y) (z - a * d)

structure Env where
  b : Nat
  cap : Nat
  slots : Slots b cap

def Word (e : Env) (x : ℝ) (k : Nat) : Prop :=
  ∃ (m : Nat) (z : ℤ), Reps e.slots m x z ∧
    (e.cap : ℤ) ∣ k - z ∧ m * e.cap ≤ k

@[expose] def check (b c k : Nat) : Bool :=
  Nat.ble k.succ (up b c) && Nat.beq (Nat.mod k c) 0

def Suffix (s : Slots b c) {d : Nat} (t : Slots b d) : Prop :=
  d ≤ c ∧ ∀ m x z, Reps t m x z → Reps s m x z

@[expose] def pos (c d : Nat) := Nat.add (Nat.add c c) d
@[expose] def neg (c d : Nat) := Nat.sub (Nat.add c c) d

section
variable (e : Env)

/-- A word of score k is nonnegative (positive if s). -/
def Pass (k : Nat) (s : Bool) : Prop :=
  ∃ x, Word e x k ∧ (bif s then 0 < x else 0 ≤ x)

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

def den (binary : Bool) : ℝ := bif binary then Real.log 2 else 1

@[expose] def L (binary : Bool) (x : ℝ) : ℝ :=
  bif binary then Real.logb 2 x else Real.log x

theorem L_eq (b : Bool) (x : ℝ) : L b x = Real.log x / den b := by
  cases b
  · simp [L, den]
  · rfl

variable {b : Bool} {x y : ℝ}

section
def sgn (neg : Bool) (x : ℝ) : ℝ := bif neg then -x else x
def swell (n : Nat) (x : ℝ) : ℝ :=
  bif Nat.beq n 0 then x else (↑(2 ^ n : Nat):ℝ) * x
def amount (b : Bool) (n : Nat) (x : ℝ) : ℝ :=
  bif Nat.beq n 0 then L b x else L b x + (n : ℝ) * L b 2
end

local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

def Scale (z x : ℝ) (s : Bool) (n d : Nat) : Prop := z = sgn s ((n : ℝ) / d * x)

namespace Scale

@[expose] def coeff (n : Nat) (x : ℝ) := bif n.beq 1 then x else n ⋆ₗ x

def K (b : Bool) (n d : Nat) := L b ((n : ℝ) / d)

end Scale

theorem real_log_false (x : ℝ) : Real.log x = L false x := by simp [L_eq, den]

theorem logb_two_rule (x : ℝ) : Real.logb 2 x = L true x := by rw [L_eq]; rfl

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

/-- Even the first n iterated logs beat t. -/
def Wide (b : Bool) (t : ℝ) : ℕ → ℝ → Prop
  | 0, x => t < x
  | n + 1, x => t < x ∧ Wide b t n (Rules.L b x)

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem eventually_wide : ∀ᶠ x in atTop, Wide b t n x := by
  induction n with
  | zero => simpa [Wide] using eventually_gt_atTop t
  | succ n ih =>
    have ht : Tendsto (Rules.L b) atTop atTop := by
      cases b
      · simpa [← funext Rules.real_log_false] using Real.tendsto_log_atTop
      · simpa [← funext Rules.logb_two_rule] using (Real.tendsto_logb_atTop (b:=2) (by norm_num))
    simpa [Wide] using (eventually_gt_atTop t).and (ht.eventually ih)

theorem realTop (α : Type u) (l : Filter α) (f : α → ℝ)
    (h : Tendsto f l atTop) : ∀ᶠ i in l, Wide b t n (f i) :=
  h.eventually (eventually_wide ..)

theorem natTop (α : Type u) (l : Filter α) (f : α → ℕ)
    (h : Tendsto f l atTop) : ∀ᶠ i in l, Wide b t n (f i) :=
  realTop b t n α l _ (tendsto_natCast_atTop_atTop.comp h)

theorem idTendsto (α : Type u) (l : Filter α) :
    Tendsto (fun x => x) l l := tendsto_id

-- Build envelope of outer terms
def costOf (n : ℕ) (x : ℝ) : ℝ := |n * x|
def envelope (x y : ℝ) := max x y

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ847CP.Transcendence_Compiler_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomial sensor compiler: basic vocabulary

This directory is the elementary polynomial bridge to the sensor principle:
abstract versions/variants of paper 1 §L.4 (good operation) and §L.5
(terminal operation), shared across applications. This file does not
mention the arithmetic obstruction yet.

The state is split into *sectors* (labels, sheets, jet/mode indices,
etc.) and polynomial variables. We work backwards, since ideal actions
are polynomial substitutions, so we specify what an output evaluation
reads from the input. This agrees with `Tensor.Sensor.Gate`'s matrix
orientation. We say a row "plays" the row it reads.

Interpolation and terminal covers are tested on ordinary *point*
samples. This makes some packing issues invisible in the interface.
For example the terminal criterion will only ask that the points lie
on a union of few low-dimensional affine planes. A priori this may
seem too weak if the points are too scattered for packing cells;
our proof uses permanent idle copies and degeneration.

Logs in this directory are natural.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix

/-! ## Samples -/

/-! ## Terminal path expansions -/

section Expansion

variable {S B V U : Type} {W : S → B → ℂ}

/--
A finite sum of terms: an arbitrary matrix on sectors `S`, times a
polynomial kernel indexed by `V` (output) and `U` (input). The kernel
depends only on a point `W` attached to each sector. Sector matrix is
block-diagonal along the fibers of `W`.

A tag can for instance record paths and carries. `U` and `V` include
both polynomial state indices and memory indices.
-/
structure Expansion (W : S → B → ℂ) (V U : Type) where
  Tag : Type
  [finiteTag : Fintype Tag]
  aux : Tag → Matrix S S ℂ
  respect : ∀ t i j, aux t i j ≠ 0 → W i = W j
  ker : Tag → Matrix V U (MvPolynomial B ℂ)

attribute [instance] Expansion.finiteTag

/-! ## Good behavior -/

end Expansion

/-! ## Quantitative compiler parameters -/

/--
Fixed for the obstruction. **Not** the actual gate ports.
* `B`: base point variables read from each sector.
* `H`: other state-polynomial variables, to be exchanged.
* `k`: per-coordinate grid size for the ideal target.
* `I`: idle index for the ideal target, indexing disjoint
  interpolation blocks.
* `Λ`: controls dimension slack, read/terminal deficit and
  constants in the price obstruction; chosen before `k`.
* `L`: format log-allowance also paying for the catalyst; can be
  chosen with knowledge of all other parameters.

Natural logs. All inequalities needed for validity are listed
below.
-/
structure Setup where
  B : Type
  H : Type
  I : Type
  [finB : Fintype B]
  [finH : Fintype H]
  [finI : Fintype I]
  k : ℕ
  Λ : ℝ
  L : ℝ

attribute [instance] Setup.finB Setup.finH Setup.finI

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Compiler_Actions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Actions on rows, path expansions

The two criteria compose: good behavior reads evaluation rows across
a chain of gates; terminal behavior uses products of kernels.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix Kronecker

variable {S B U V T : Type}

/-! ## Moves and play -/

/-! ## Monomial exponents -/

/-! ## Common kernels

For a family of expansions (e.g., one in each block of a block diagonal
matrix), we may need a *common* set of kernel polynomials. We package
these separately from the sector witnesses.
-/

/-- The kernel part of `Expansion`. -/
structure Kernel (B V U : Type) where
  Tag : Type
  [finTag : Fintype Tag]
  ker : Tag → Matrix V U (MvPolynomial B ℂ)

attribute [instance] Kernel.finTag

/-! ## Kernel chains -/

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Approx_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharp approximation: definitions

Statements at fixed fields of coefficients for the section
“Sharp approximation and the rank of evaluation” in the sharp
approximation paper.

`MinResult` and `PolynomialApprox` package up minimum and
exponent conclusions. For the ordinary exponent we use the infinitely-many
convention. Thus when asserting the ordinary exponent of a list is
its rational rank minus one, we take that exponent positive. Thus,
for example, we read ordinary polynomial exponents on lists of all
monomials with degree and number of variables positive; the case of
constants alone would not give this ordinary exponent. The minimum
estimates themselves
do not need this positivity condition.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

open Arith Filter Module Polynomial

/-- The minimum is H^(-w+o(1)), and exponents. In particular it
exists for all large H, as we have both finiteness and nonemptiness. -/
structure MinResult {α : Type} (P : α → Prop) (height error : α → ℝ) (w : ℝ) : Prop where
  finite (H : ℝ) : {x | P x ∧ height x ≤ H}.Finite
  asymptotic : HasMinAsymptotic P height error w
  ordinary (hw : 0 < w) : ordinaryExponent P height error = w
  uniform : uniformExponent P height error = w
  ordinaryWeak (hw : 0 < w) : ordinaryExponentWeak P height error = w
  uniformWeak : uniformExponentWeak P height error = w

/-! ## Rank formula -/

namespace Rank

variable {m n : Type} [Fintype n] (A : Matrix m n ℝ)

def applyQ : (n → ℚ) →ₗ[ℚ] (m → ℝ) :=
  (A.mulVecLin.restrictScalars ℚ).comp
    (LinearMap.pi fun i ↦ (Algebra.linearMap ℚ ℝ).comp (LinearMap.proj i))

/-- K in the rank theorem. -/
def kernel : Submodule ℚ (n → ℚ) := (applyQ A).ker

/-- Real rank on a rational subspace. -/
def rank (W : Submodule ℚ (n → ℚ)) : ℕ :=
  finrank ℝ (Submodule.span ℝ ((applyQ A) '' (W : Set (n → ℚ))))

def ratio (W : Submodule ℚ (n → ℚ)) : ℝ :=
  ((finrank ℚ W : ℝ) - finrank ℚ (kernel A)) / (rank A W) - 1

def ratios : Set ℝ :=
  {r | ∃ W : Submodule ℚ (n → ℚ), kernel A < W ∧ r = ratio A W}

/-- ω in the rank theorem. -/
def exponent : ℝ := sSup (ratios A)

def value (x : n → ℤ) : m → ℝ := A.mulVec (fun i ↦ x i)

structure Conclusion [Fintype m] : Prop where
  greatest : IsGreatest (ratios A) (exponent A)
  nonneg : 0 ≤ exponent A
  minResult : MinResult (fun x ↦ value A x ≠ 0) norm (fun x ↦ ‖value A x‖) (exponent A)
  discrete (h : exponent A = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, value A x ≠ 0 → c ≤ ‖value A x‖

end Rank

/-- Small nonzero values (`thm:rank`). -/
def RankLaw (E : IntermediateField ℚ ℝ) : Prop :=
  ∀ {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ),
    A ≠ 0 → (∀ i j, A i j ∈ E) → Rank.Conclusion A

/-! ## List laws -/

variable {ι : Type}

def rationalRank {K : Type} [Field K] [CharZero K] (y : ι → K) : ℕ :=
  finrank ℚ (Submodule.span ℚ (Set.range y))

def combination {K : Type} [Ring K] [Fintype ι] (y : ι → K) (x : ι → ℤ) : K :=
  ∑ i, (x i : K) * y i

def ListResult [Fintype ι] (y : ι → ℝ) (w : ℝ) : Prop :=
  MinResult (fun x ↦ combination y x ≠ 0) norm (fun x ↦ |combination y x|) w

section
variable [Fintype ι]

/-- ‖q θ - p‖ minimized over p. -/
def simError (θ : ι → ℝ) (q : ℤ) : ℝ :=
  Metric.infDist ((q : ℝ) • θ) (Set.range fun p : ι → ℤ ↦ (fun i ↦ (p i : ℝ)))

/-- Simultaneous approximation (ordinary exponent uses infinitely
many positive integer denominators). -/
structure Simultaneous (θ : ι → ℝ) (w : ℝ) : Prop where
  least (q : ℤ) :
    IsLeast (Set.range fun p : ι → ℤ ↦ ‖fun i ↦ (q : ℝ) * θ i - p i‖) (simError θ q)
  pos {q : ℤ} : 1 ≤ q → 0 < simError θ q
  minResult : MinResult (fun q : ℤ ↦ 1 ≤ q) (fun q ↦ q) (simError θ) w
  ordinary : ordinaryExponent (fun q : ℤ ↦ 1 ≤ q) (fun q ↦ q) (simError θ) = w

end

/-- Lists and simultaneous approximation (`cor:lists`). -/
structure ListLaw (E : IntermediateField ℚ ℝ) : Prop where
  linear {ι : Type} [Fintype ι] (y : ι → ℝ) (hy : y ≠ 0) (hmem : ∀ i, y i ∈ E) :
    ListResult y (rationalRank y - 1)
  independent {ι : Type} [Fintype ι] [Nonempty ι] (y : ι → ℝ)
      (hy : LinearIndependent ℚ y) (hmem : ∀ i, y i ∈ E) :
    ListResult y ((Fintype.card ι : ℝ) - 1)
  simultaneous {ι : Type} [Fintype ι] (θ : ι → ℝ) (hmem : ∀ i, θ i ∈ E)
      (s : ℕ) (hs : 0 < s) (hr : rationalRank (fun i : Option ι ↦ i.elim 1 θ) = s + 1) :
    Simultaneous θ (1 / s)

/-! ## Fixed monomials -/

/-! ## Real-target consequences -/

/-- Polynomial approximation conclusions at a transcendental argument. -/
structure PolynomialApprox (x : ℂ) (d : ℕ) (w : ℝ) : Prop where
  minResult : MinResult (fun f : ℤ[X] ↦ f ≠ 0 ∧ f.natDegree ≤ d)
    supNorm (fun f ↦ ‖aeval x f‖) w
  ordinary : mahlerExponent x d = w
  uniform : mahlerUniformExponent x d = w

/-- Headline real approximation conclusions, including Mahler type,
irrationality exponent and λ_d (via `Simultaneous`). -/
structure Headline (x : ℝ) : Prop where
  transcendental : Transcendental ℚ x
  poly (d : ℕ) (hd : 1 ≤ d) : PolynomialApprox x d d
  sNumber : IsSNumber x
  type_one : mahlerType x = 1
  irrExponent : irrationalityExponent x = 2
  simultaneous (d : ℕ) (hd : 1 ≤ d) :
    Simultaneous (fun i : Fin d ↦ x ^ (i.val + 1)) (1 / d)

/-- The real theorem as in `thm:pi`, and irrationality exponent. -/
structure RealLaw (E : IntermediateField ℚ ℝ) : Prop where
  headline (x : ℝ) (hx : x ∈ E) (ht : Transcendental ℚ x) : Headline x
  irrational (x : ℝ) (hx : x ∈ E) (hi : Irrational x) : irrationalityExponent x = 2

/-! ## Approximation by algebraic numbers -/

/-! ## Nonreal approximation -/

/-! ## Approximation for forms on varieties and algebraic extensions -/

open scoped ComplexConjugate IntermediateField

/-! ## Explicit examples -/

def PiHeadline : Prop := Headline Real.pi

/-! ## Minimum convention -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Count_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prescribing conjugates: setup

See “Counting conjugates in shrinking balls” in the sharp approximation paper.
This file defines the data, counts, densities (with the choices of coordinate
rows, and including finite primes with the radius rounding), and conclusions.

A constant term prescription is encoded by a nonzero `Family.c`.
The Galois condition is stated as existence of all permutations by
automorphisms of the splitting field over ℚ, on d distinct roots.
-/

section
noncomputable section

open Filter MeasureTheory Polynomial

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Count

/-! ## Families -/

/-! ## Targets and rates -/

scoped instance factPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩
abbrev Local (p : Nat.Primes) := ℚ_[(p : ℕ)]

/-! ## Main term -/

/-! ## Conclusions -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Count
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Local
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Subspace property and local test systems

Definitions for the Diophantine side of paper 6.

* `IntegerProduct`: formulation of a subspace property on integer vectors.
* `Tests`: weighted finite family of local rows.
* `Tests.Pulls`: filtered maps.
* `Tests.cost`: maximum total weight of a test basis.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods


/-- A subspace property on integer vectors. At each of ∞ and the finitely
many primes in S, take an independent system (a square matrix with linearly
independent rows). Then all nonzero integer vectors with small product of
values lie in a finite union of proper rational linear subspaces. To allow
coefficient fields of different types this definition is parametric in the
local normed fields A (at ∞), P p (at p) and subfields of allowable
coefficients E and D p respectively. -/
def IntegerProduct (S : Finset Nat.Primes) {A : Type} [NormedField A] [CharZero A]
    (E : IntermediateField ℚ A)
    {P : S → Type} [∀ p, NormedField (P p)] [∀ p, CharZero (P p)]
    (D : ∀ p, IntermediateField ℚ (P p)) : Prop :=
  ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
  ∀ (a : Matrix d d A) (b : ∀ p, Matrix d d (P p)),
  LinearIndependent A a.row → (∀ p, LinearIndependent (P p) (b p).row) →
  (∀ i j, a i j ∈ E) → (∀ p i j, b p i j ∈ D p) →
  ∀ ε : ℝ, 0 < ε →
    ∃ W : Finset (Submodule ℚ (d → ℚ)), (∀ w ∈ W, w ≠ ⊤) ∧
      ∀ x : d → ℤ, x ≠ 0 →
      (∏ i, ‖a.mulVec (fun j => x j) i‖) *
        (∏ p : S, ∏ i, ‖(b p).mulVec (fun j => x j) i‖) ≤ ‖x‖ ^ (-ε) →
      ∃ w ∈ W, (fun j => (x j : ℚ)) ∈ w

/-- A finite family of weighted rows over an extension L of K, evaluated
on the K-space V. A row means a K-linear map V → L; equivalently a
linear form on V after scalar extension to L. -/
structure Tests (K L V : Type) [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] where
  ι : Type
  [finite : Finite ι]
  row : ι → V →ₗ[K] L
  wt : ι → ℝ

attribute [instance] Tests.finite

namespace Tests

open Module

variable {K L V W : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The rows span the space of L-valued linear forms. -/
def Spans (A : Tests K L V) : Prop :=
  Submodule.span L (Set.range A.row) = ⊤

/-- This agrees with asking that all coefficients of all rows (in any
K-basis of V) belong to E. -/
def DefinedOver (A : Tests K L V) (E : IntermediateField K L) : Prop :=
  ∀ j x, A.row j x ∈ E

@[implicit_reducible]
def comp (B : Tests K L W) (f : V →ₗ[K] W) : Tests K L V where
  ι := B.ι
  row j := (B.row j).comp f
  wt := B.wt

@[implicit_reducible]
def restrict (A : Tests K L V) (U : Submodule K V) : Tests K L U :=
  A.comp U.subtype

@[implicit_reducible]
def sub (A : Tests K L V) {J : Type} [Finite J] (f : J → A.ι) : Tests K L V where
  ι := J
  row j := A.row (f j)
  wt j := A.wt (f j)

@[implicit_reducible]
def append (A B : Tests K L V) : Tests K L V where
  ι := A.ι ⊕ B.ι
  row := Sum.elim A.row B.row
  wt := Sum.elim A.wt B.wt

/-- That rows selected from the list form a basis. -/
def IsBasis (A : Tests K L V) {J : Type} [Finite J] (r : J → A.ι) : Prop :=
  (A.sub r).Spans ∧ LinearIndependent L (A.row ∘ r)

/-- Local determinant weight: maximum total weight of a basis. -/
def cost (A : Tests K L V) : ℝ :=
  sSup {b | ∃ r : Fin (finrank K V) → A.ι, A.IsBasis r ∧ ∑ i, A.wt (r i) = b}

/-- Local maximum at time t. We scale via exp rather than exp₂;
correspondingly our height costs will also use natural logs.
Including 0 ensures the correct result in case there are no rows. -/
def mag [Norm L] (A : Tests K L V) (t : ℝ) (x : V) : ℝ :=
  sSup (insert 0 (Set.range fun j => Real.exp (A.wt j * t) * ‖A.row j x‖))

/-! ## Matrix input -/

variable {J d : Type} [Finite J]

/-- A family on coordinate space given by a matrix and a list of weights
on its rows. -/
@[implicit_reducible]
def ofMatrix (K : Type) [Field K] [Algebra K L] [Finite d]
    (M : Matrix J d L) (a : J → ℝ) : Tests K L (d → K) where
  ι := J
  row j := (Pi.basisFun K d).constr L (M j)
  wt := a

/-- The matrix of coefficients. -/
def matrix [Finite d] (A : Tests K L (d → K)) : Matrix A.ι d L :=
  Matrix.of fun j => ((Pi.basisFun K d).constr L).symm (A.row j)

variable (K)

lemma ofMatrix_spans [Finite d] {M : Matrix d d L}
    (h : LinearIndependent L M.row) (a : d → ℝ) :
    (ofMatrix K M a).Spans := by
  let := Fintype.ofFinite d
  let e := (Pi.basisFun K d).constr (M' := L) L
  change Submodule.span L (Set.range (e.toLinearMap ∘ M.row)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, h.span_eq_top_of_card_eq_finrank'
    (finrank_fintype_fun_eq_card L).symm, Submodule.map_top]
  exact e.range

/-- The standard coordinate rows (weight zero). -/
@[implicit_reducible]
def coords (L d : Type) [Field L] [Algebra K L] [Finite d] :
    Tests K L (d → K) where
  ι := d
  row i := (Algebra.linearMap K L).comp (LinearMap.proj i)
  wt _ := 0

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Approx_Plan
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approximation and counting: generic interfaces

We first state the results over arbitrary fields satisfying
a suitable subspace property.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Approx

def ArchProperty {K : Type} [NormedField K] [CharZero K]
    (E : IntermediateField ℚ K) : Prop :=
  IntegerProduct ∅ E (fun p ↦ (⊥ : IntermediateField ℚ (Count.Local p)))

def RankCore : Prop := ∀ E, ArchProperty E → RankLaw E

def ListsCore : Prop := ∀ E, RankLaw E → ListLaw E

def RealCore : Prop := ∀ E, ListLaw E → RealLaw E

end Approx

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Approx_Results
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponent results and the real polynomial law

Packages tools for working with the minimum and exponent conclusions of
`Approx.Defs`. Reduces real polynomial approximation (`RealLaw`) to
the list law. Also records elementary results on Koksma exponents, in
particular the lower bound on algebraic approximation from a lower bound
on polynomial approximation. Finally works out multivariate consequences
of the list law (real exponents) and the algebraic-extension result
(complex lower bounds).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

open Filter Module Polynomial Arith

variable {α : Type} {P : α → Prop} {h e : α → ℝ} {w : ℝ} {d : ℕ}

/-! ## Koksma exponents -/

/-! ## Rational rank -/

section

variable {ι κ K : Type} [Field K] [CharZero K]

def powers (x : K) (d : ℕ) (i : Fin (d+1)) := x ^ (i : ℕ)

end

/-! ## Real polynomial law -/

/-! ## Multivariate polynomial approximation -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Box
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Determinant polygons and integral boxes

Shared definitions and proof-independent statements for paper 6
(cor:boxes and cor:critical). The two main claims in this file are
`IntegralBoxTheorem` and `CriticalBoxTheorem`.

We phrase power-exponent conclusions with arbitrary real losses, and
perturbations with inclusions (all bounds tightened or loosened by the
common power); in particular, the formulation handles factor-by-factor
`H^{o(1)}` perturbations.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open Filter Module

/-! ## Determinant polygon conventions

Rather than specifying a polygon as a subset of the plane we specify
its slopes. We give the characterization of "lower convex envelope"
by nondecreasing slopes, domination by the data points, and attainment
at vertices. We will also prove this implies maximality of the polygon
among all nondecreasing slopes satisfying the domination property.

Quantities indexed by slope index are numbered from 0. -/

def IsVertex (n : ℕ) (γ : ℕ → ℝ) (g : ℕ) : Prop :=
  g ≤ n ∧ (g = 0 ∨ g = n ∨ γ (g - 1) < γ g)

def numSlopesLE (n : ℕ) (γ : ℕ → ℝ) (s : ℝ) : ℕ :=
  ((Finset.range n).filter (γ · ≤ s)).card

section
variable {K d : Type} [Field K] [Fintype d]

def ordinate (γ : ℕ → ℝ) (g : ℕ) : ℝ := ∑ i ∈ Finset.range g, γ i

structure IsLowerPolygon (c : Submodule K (d → K) → ℝ) (γ : ℕ → ℝ) : Prop where
  mono : MonotoneOn γ (Set.Iio (Fintype.card d))
  le (W : Submodule K (d → K)) : ordinate γ (finrank K W) ≤ c W
  attains {g : ℕ} : IsVertex (Fintype.card d) γ g →
    ∃ W : Submodule K (d → K), finrank K W = g ∧ c W = ordinate γ g

def score (c : Submodule K (d → K) → ℝ) (s : ℝ) (W : Submodule K (d → K)) : ℝ :=
  s * finrank K W - c W

/-- Assertion that W is the largest maximizing space. -/
structure IsLargest (c : Submodule K (d → K) → ℝ) (s : ℝ)
    (W : Submodule K (d → K)) : Prop where
  le (U) : score c s U ≤ score c s W
  greatest {U} : score c s U = score c s W → U ≤ W

/-- Result about maximizing spaces. -/
structure HasFace (c : Submodule K (d → K) → ℝ) (γ : ℕ → ℝ)
    (s : ℝ) (W : Submodule K (d → K)) : Prop extends IsLargest c s W where
  score_eq : score c s W = ∑ i ∈ Finset.range (Fintype.card d), max (s - γ i) 0
  dim_eq : finrank K W = numSlopesLE (Fintype.card d) γ s
end

/-! ## Box conclusions -/

section

variable {X : Type}

/-- A robust count exponent: the lower and upper estimates with each
loss ε hold still with an arbitrary set sandwiched between tightening
and loosening all marked bounds by a certain power δ. -/
def HasCount (box : ℝ → ℝ → Set X) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ H : ℝ in atTop, ∀ T : Set X, box H (-δ) ⊆ T → T ⊆ box H δ →
      T.Finite ∧ H ^ (a - ε) ≤ (T.ncard : ℝ) ∧ (T.ncard : ℝ) ≤ H ^ (a + ε)

variable {K d : Type} [Field K] [Fintype d]

/-- Box results for a given s. Here `box H s e` is a set of lattice
points, with dilation parameter (at infinity) s and relaxation e at
all marked places, i.e. multiplying all marked bounds by `H^e`. -/
structure HasBoxFace (ι : X → d → K) (box : ℝ → ℝ → ℝ → Set X)
    (D : ℝ) (c : Submodule K (d → K) → ℝ) (γ : ℕ → ℝ)
    (s : ℝ) (W : Submodule K (d → K)) : Prop extends HasFace c γ s W where
  count : HasCount (fun H => box H s) (D * score c s W)
  upper : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
    Submodule.span K (ι '' box H s δ) ≤ W
  lower (r : ℝ) (h : ∀ i < Fintype.card d, γ i ≤ s → γ i < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
      W ≤ Submodule.span K (ι '' box H r (-δ))

/-- Box minima have the specified exponents. We state this directly
in terms of rank (the defining condition on a successive minimum):
at target exponent ± ε we have passed the threshold in the
respective directions, even allowing independent row-bound
perturbations by an appropriately small power.

Explicitly, when measured from a baseline dilation parameter s, to
dilate the infinity bounds by `H^{γ i - s + ε}` means changing
the parameter to γ i + ε. By `past`, the resulting lattice points
include i+1 independent ones, and with −ε in place of +ε they include
no such list. Thus the (i+1)st successive minimum (infimum of dilation
factors giving that rank) is `H^{γ i - s + o(1)}`. -/
structure HasBoxMinima (ι : X → d → K) (box : ℝ → ℝ → ℝ → Set X)
    (γ : ℕ → ℝ) : Prop where
  past (i : ℕ) (hi : i < Fintype.card d) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
      i < finrank K (Submodule.span K (ι '' box H (γ i + ε) (-δ))) ∧
      finrank K (Submodule.span K (ι '' box H (γ i - ε) δ)) ≤ i

end

/-! ## Integral boxes (cor:boxes) -/

scoped instance boxFactPrime (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩

/-- Integral weighted-box data at the given primes and infinity. -/
structure BoxData (S : Finset Nat.Primes) (d : Type) where
  real : Tests ℚ ℝ (d → ℚ)
  padic : ∀ p : S, Tests ℚ ℚ_[p.1] (d → ℚ)

namespace BoxData

variable {S : Finset Nat.Primes} {d : Type}

def cast (x : d → ℤ) : d → ℚ := fun i => x i

variable [Fintype d]

/-- Integral vectors in the weighted box, using dilation parameter s at
infinity in place of s=1, and relaxation e at all places. -/
def box (B : BoxData S d) (H s e : ℝ) : Set (d → ℤ) :=
  {x | ‖x‖ ≤ H ^ (s + e) ∧
    (∀ j, ‖B.real.row j (cast x)‖ ≤ H ^ (s - B.real.wt j + e)) ∧
    ∀ p j, ‖(B.padic p).row j (cast x)‖ ≤ H ^ (-(B.padic p).wt j + e)}

def cost (B : BoxData S d) (W : Submodule ℚ (d → ℚ)) : ℝ :=
  ((B.real.append (Tests.coords ℚ ℝ d)).restrict W).cost +
    ∑ p : S, (((B.padic p).append (Tests.coords ℚ _ d)).restrict W).cost

def DefinedOver (B : BoxData S d) (E : IntermediateField ℚ ℝ)
    (D : ∀ p : S, IntermediateField ℚ ℚ_[p.1]) : Prop :=
  B.real.DefinedOver E ∧ ∀ p, (B.padic p).DefinedOver (D p)

structure Conclusions (B : BoxData S d) : Prop where
  polygon : ∃ γ, IsLowerPolygon B.cost γ ∧
    (∀ s, ∃ W, HasBoxFace cast B.box 1 B.cost γ s W) ∧
    HasBoxMinima cast B.box γ
  only_zero (s : ℝ) : (∀ W : Submodule ℚ (d → ℚ), W ≠ ⊥ → s * finrank ℚ W < B.cost W) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H in atTop, B.box H s δ = {0}

end BoxData

/-! ## Common-rate version (cor:critical) -/

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Greedy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Optimal bases of local tests

Existence and properties of a greedy (maximum weight) basis, and
basic API for flags and linear maps respecting them (`Pulls`).
To compare costs via arbitrary linear combinations see also
`le_cost_of_mem_flag`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

variable {A : Tests K L V} {B : Tests K L W} {C : Tests K L X}
  {E : IntermediateField K L}

/-! ## Flags and filtered morphisms -/

/-- Precomposition by f. -/
def pre (L : Type) [Field L] [Algebra K L] (f : V →ₗ[K] W) :
    (W →ₗ[K] L) →ₗ[L] (V →ₗ[K] L) where
  toFun ℓ := ℓ.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


lemma pre_apply (f : V →ₗ[K] W) (g : W →ₗ[K] L) : pre L f g = g.comp f := rfl

lemma pre_surjective (L : Type) [Field L] [Algebra K L] {f : V →ₗ[K] W}
    (hf : Injective f) : Surjective (pre L f) := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro ℓ
  exact ⟨ℓ.comp g, by rw [pre_apply, LinearMap.comp_assoc, hg]; rfl⟩

lemma Spans.comp (h : B.Spans) {f : V →ₗ[K] W} (hf : Injective f) :
    (B.comp f).Spans := by
  change Submodule.span L (Set.range (pre L f ∘ B.row)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, h, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (pre_surjective L hf)

/-! ## Bases -/

lemma IsBasis.spans [Finite J] {r : J → A.ι} (h : A.IsBasis r) : A.Spans := by
  apply top_unique
  refine h.1.ge.trans (Submodule.span_mono ?_)
  rintro _ ⟨i,rfl⟩
  exact ⟨r i,rfl⟩

def IsBasis.basis [Finite J] {r : J → A.ι} (h : A.IsBasis r) :
    Basis J L (V →ₗ[K] L) :=
  Basis.mk h.2 h.1.ge

section
variable [FiniteDimensional K V]

lemma IsBasis.card [Fintype J] {r : J → A.ι} (h : A.IsBasis r) :
    Fintype.card J = finrank K V := by
  rw [← finrank_linearMap_self K L, finrank_eq_card_basis h.basis]

lemma isBasis_of_li [Fintype J] {r : J → A.ι} (hc : Fintype.card J = finrank K V)
    (h : LinearIndependent L (A.row ∘ r)) : A.IsBasis r :=
  ⟨h.span_eq_top_of_card_eq_finrank' (by rw [hc, finrank_linearMap_self]), h⟩

lemma IsBasis.reindex [Fintype J] {r : J → A.ι} (h : A.IsBasis r)
    {I : Type} [Fintype I] (e : I ≃ J) : A.IsBasis (r ∘ e) :=
  isBasis_of_li ((Fintype.card_congr e).trans h.card) (h.2.comp _ e.injective)

lemma Spans.exists_isBasis (h : A.Spans) :
    ∃ r : Fin (finrank K V) → A.ι, A.IsBasis r := by
  obtain ⟨I,r,hr,span,li⟩ := exists_linearIndependent' L A.row
  have : Finite I := .of_injective _ hr
  let := Fintype.ofFinite I
  have hr : A.IsBasis r := ⟨span.trans h,li⟩
  exact ⟨_, hr.reindex (Fintype.equivFinOfCardEq hr.card).symm⟩

/-! ## Exchange -/

/-! ## Restriction and quotient inequalities -/

end

/-! ## Coordinate API -/

variable [Finite d] [Finite J]

lemma matrix_apply (T : Tests K L (d → K)) (i : T.ι) (j : d) :
    T.matrix i j = T.row i (Pi.basisFun K d j) :=
  Basis.constr_symm_apply _ _ _ _

lemma matrix_li_iff (T : Tests K L (d → K)) :
    LinearIndependent L T.matrix.row ↔ LinearIndependent L T.row := by
  -- row coordinates are via a linear equivalence
  let e := ((Pi.basisFun K d).constr (M' := L) L).symm
  exact ⟨LinearIndependent.of_comp e.toLinearMap, fun h => h.map' e.toLinearMap e.ker⟩

variable (K L d)

lemma coords_apply (i : d) (x : d → K) :
    (coords K L d).row i x = algebraMap K L (x i) := rfl

lemma matrix_coords [DecidableEq d] :
    (coords K L d).matrix = (1 : Matrix d d L) := by
  ext i j
  rw [matrix_apply, coords_apply, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
  split <;> simp

lemma coords_li : LinearIndependent L (coords K L d).row := by
  classical
  let := Fintype.ofFinite d
  rw [← matrix_li_iff, matrix_coords]
  exact (Matrix.linearIndependent_rows_iff_isUnit (A := (1 : Matrix d d L))).mpr isUnit_one

lemma coords_spans : (coords K L d).Spans := by
  let h : Fintype d := Fintype.ofFinite d
  let : Fintype (coords K L d).ι := h
  apply (coords_li K L d).span_eq_top_of_card_eq_finrank'
  rw [finrank_linearMap_self, finrank_fintype_fun_eq_card]
  rfl

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_RankBasics
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic rank identifications

Rank API and concatenation of rows; see also `Rank`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

/-! ## Extension to a basis -/


variable {A B : Tests K L V}

/-! ## Rank -/

/-! ## Concatenation -/

lemma Spans.append_left (hb : B.Spans) (A : Tests K L V) : (A.append B).Spans := by
  refine top_unique (hb.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨i,rfl⟩
  exact ⟨Sum.inr i,rfl⟩

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Groups_RSys_Matrix
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrix tensor operations and tensor expressions

Low-level API over arbitrary commutative rings. Column vectors.
* `FI` bundles finite index types.
* `glSum`, `glTens`, `glDual`: blocks, Kronecker product, contragredient,
  bundled as group morphisms.
* `TensorExpr`: formal +,⊗,dual expressions in a generator and the tensor unit.
  `TensorExpr.eval` on invertible matrices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker TensorProduct

section linear

variable {m n R S : Type*} [CommRing R] [CommRing S]
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

/-- Direct sum of invertible matrices. -/
def glSum : GL m R × GL n R →* GL (m ⊕ n) R :=
  MonoidHom.toHomUnits
    { toFun := fun x ↦ fromBlocks x.1.val 0 0 x.2.val
      map_one' := fromBlocks_one
      map_mul' := fun x y ↦ by simp [fromBlocks_multiply] }

@[simp]
lemma glSum_val (x : GL m R × GL n R) :
    (glSum x).val = fromBlocks x.1.val 0 0 x.2.val := rfl

@[simp]
lemma glSum_inv_val (x : GL m R × GL n R) :
    ((glSum x)⁻¹).val = fromBlocks (x.1⁻¹).val 0 0 (x.2⁻¹).val := rfl

/-- Kronecker product of invertible matrices. -/
def glTens : GL m R × GL n R →* GL (m × n) R where
  toFun x := x.1.kronecker x.2
  map_one' := Units.ext one_kronecker_one
  map_mul' x y := Units.ext (mul_kronecker_mul x.1.val y.1.val x.2.val y.2.val)

@[simp]
lemma glTens_val (x : GL m R × GL n R) :
    (glTens x).val = x.1.val ⊗ₖ x.2.val := rfl

@[simp]
lemma glTens_inv_val (x : GL m R × GL n R) :
    ((glTens x)⁻¹).val = (x.1⁻¹).val ⊗ₖ (x.2⁻¹).val := rfl

/-- Contragredient. -/
def glDual : GL n R →* GL n R :=
  MonoidHom.toHomUnits
    { toFun := fun x ↦ (x⁻¹).valᵀ
      map_one' := transpose_one
      map_mul' := fun x y ↦ (transpose_mul (y⁻¹).val (x⁻¹).val) }

@[simp]
lemma glDual_val (x : GL n R) : (glDual x).val = (x⁻¹).valᵀ := rfl

@[simp]
lemma glDual_inv_val (x : GL n R) : ((glDual x)⁻¹).val = x.valᵀ := rfl

@[simp]
lemma glDual_glDual (x : GL n R) : glDual (glDual x) = x := rfl

/-- Reindexing. -/
def glReindex (e : m ≃ n) : GL m R ≃* GL n R :=
  Units.mapEquiv (reindexRingEquiv R e).toMulEquiv

@[simp]
lemma glReindex_symm (e : m ≃ n) : (glReindex (R := R) e).symm = glReindex e.symm := rfl

@[simp]
lemma glReindex_val (e : m ≃ n) (x : GL m R) :
    (glReindex e x).val = reindex e e x.val := rfl

@[simp]
lemma glReindex_inv_val (e : m ≃ n) (x : GL m R) :
    ((glReindex e x)⁻¹).val = reindex e e (x⁻¹).val := rfl

end linear

/-! ## Column vectors and the usual direct sum, tensor product and dual

We give the correspondence also on general rectangular matrices (not just GL).
-/

variable {m n m' n' R : Type*} [CommRing R]

section sum

variable (m n R) in
/-- Column vectors and direct sum. In this direction it's `Sum.elim`. -/
def vecSumEquiv : ((m → R) × (n → R)) ≃ₗ[R] (m ⊕ n → R) :=
  (LinearEquiv.sumArrowLequivProdArrow ..).symm

@[simp]
lemma vecSumEquiv_apply (p : (m → R) × (n → R)) :
    vecSumEquiv m n R p = Sum.elim p.1 p.2 := rfl

@[simp]
lemma vecSumEquiv_symm_apply (v : m ⊕ n → R) :
    (vecSumEquiv m n R).symm v = (v ∘ Sum.inl, v ∘ Sum.inr) := rfl

variable [Fintype m] [Fintype n]

lemma fromBlocks_mulVec_sumElim
    (A : Matrix m' m R) (B : Matrix m' n R) (C : Matrix n' m R) (D : Matrix n' n R)
    (x : m → R) (y : n → R) :
    fromBlocks A B C D *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) :=
  fromBlocks_mulVec ..

lemma fromBlocks_mulVec_sumElim_diag
    (A : Matrix m' m R) (D : Matrix n' n R) (x : m → R) (y : n → R) :
    fromBlocks A 0 0 D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x) (D *ᵥ y) := by
  rw [fromBlocks_mulVec_sumElim, zero_mulVec, zero_mulVec, add_zero, zero_add]

end sum

section tensor

/-- Pure tensors in columns. -/
def vecTensor : (m → R) →ₗ[R] (n → R) →ₗ[R] (m × n → R) :=
  LinearMap.mk₂ R (fun x y i => x i.1 * y i.2)
    (fun _ _ _ => funext fun _ => add_mul ..) (fun _ _ _ => funext fun _ => mul_assoc ..)
    (fun _ _ _ => funext fun _ => mul_add ..) (fun _ _ _ => funext fun _ => mul_left_comm ..)

@[simp]
lemma vecTensor_apply (x : m → R) (y : n → R) (i : m × n) :
    vecTensor x y i = x i.1 * y i.2 := rfl

lemma vecTensor_single_single [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) (a b : R) :
    vecTensor (Pi.single i a) (Pi.single j b) = Pi.single (i, j) (a * b) := by
  funext ⟨k, l⟩
  by_cases h : l = j <;> simp [Pi.single_apply, h, ite_mul]

section equivalence

variable [Finite m] [Finite n]

variable (m n R) in
/-- Columns with product indexing realize the tensor product of column spaces. -/
def vecTensorEquiv : (m → R) ⊗[R] (n → R) ≃ₗ[R] (m × n → R) :=
  ((Pi.basisFun R m).tensorProduct (Pi.basisFun R n)).equivFun

@[simp]
lemma vecTensorEquiv_tmul (x : m → R) (y : n → R) :
    vecTensorEquiv m n R (x ⊗ₜ[R] y) = vecTensor x y := by
  funext ⟨i, j⟩
  rw [vecTensorEquiv, Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Pi.basisFun_repr, Pi.basisFun_repr]
  exact _root_.mul_comm ..

@[simp]
lemma vecTensorEquiv_symm_vecTensor (x : m → R) (y : n → R) :
    (vecTensorEquiv m n R).symm (vecTensor x y) = x ⊗ₜ[R] y := by
  rw [← vecTensorEquiv_tmul, LinearEquiv.symm_apply_apply]

/-- Induct on column vectors using pure tensors. -/
@[elab_as_elim]
lemma vecTensor_induction {motive : (m × n → R) → Prop} (v : m × n → R)
    (tmul : ∀ x y, motive (vecTensor x y))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive v := by
  obtain ⟨t, rfl⟩ := (vecTensorEquiv m n R).surjective v
  induction t with
  | zero => rw [map_zero]; simpa using tmul 0 0
  | tmul x y => rw [vecTensorEquiv_tmul]; exact tmul ..
  | add x y ih jh => rw [map_add]; exact add _ _ ih jh

end equivalence

variable [Fintype m] [Fintype n]

lemma dotProduct_vecTensor_vecTensor (x : m → R) (y : n → R) (x' : m → R) (y' : n → R) :
    vecTensor x y ⬝ᵥ vecTensor x' y' = (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  unfold dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma kronecker_mulVec_vecTensor
    (A : Matrix m' m R) (B : Matrix n' n R) (x : m → R) (y : n → R) :
    (A ⊗ₖ B) *ᵥ vecTensor x y = vecTensor (A *ᵥ x) (B *ᵥ y) := by
  funext i
  exact dotProduct_vecTensor_vecTensor (A i.1) (B i.2) x y

end tensor

end OAI.NumberTheory.Transcendence.Groups
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Approx_Rank
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The rank theorem

Includes `critical_span`, the stronger supply of small vectors needed to
obtain complex approximation by algebraic numbers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

open Groups Module Filter

namespace Rank

/-! ## Elementary facts about ranks -/

variable {m n : Type} [Fintype n] (A : Matrix m n ℝ)
variable {W : Submodule ℚ (n → ℚ)}

variable [Fintype m]

/-! ## Discreteness -/

/-! ## Boxes -/

def data (u : ℝ) : BoxData ∅ n where
  real := { ι := m, row := fun i ↦ (LinearMap.proj i).comp (applyQ A), wt := fun _ ↦ u }
  padic p := isEmptyElim p

end Rank

/-! ## Linear forms -/

namespace Single

variable {n : Type} [Fintype n] (y : n → ℝ)

def row : Matrix Unit n ℝ := Matrix.of fun _ ↦ y

end Single

/-! ## Rational rank as dimension of a carrier -/

/-! ## Simultaneous approximation -/

namespace Sim

variable {n : Type} (θ : n → ℝ)

def v (i : Option n) : ℝ := i.elim 1 θ

def A : Matrix n (Option n) ℝ := by
  classical
  exact Matrix.of fun i j ↦ j.elim (θ i) fun k ↦ if k = i then -1 else 0

end Sim

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Marks
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Marked places

Finite sets of marked places containing all infinite places, for paper 6.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open OAI.NumberTheory.Transcendence.Arith NumberField

/-- A finite set of places containing all infinite ones. -/
structure Marks (K : Type) [Field K] [NumberField K] where
  finite : Finset (FinPlace K)

namespace Marks

variable {K : Type} [Field K] [NumberField K]
variable (S : Marks K)

instance instMembershipPlace : Membership (Place K) (Marks K) :=
  ⟨fun S v => match v with
   | .inf _ => True
   | .fin p => p ∈ S.finite⟩

@[simp] lemma mem_inf (v : InfinitePlace K) : Place.inf v ∈ S := trivial
@[simp] lemma mem_fin (p : FinPlace K) : Place.fin p ∈ S ↔ p ∈ S.finite := Iff.rfl

instance instCoeSortType : CoeSort (Marks K) (Type 0) := ⟨fun S => {v : Place K // v ∈ S}⟩

abbrev inf (v : InfinitePlace K) : S := ⟨Place.inf v, trivial⟩
abbrev fin (p : S.finite) : S := ⟨Place.fin p.val, p.prop⟩

@[simp] lemma inf_val (v : InfinitePlace K) : (S.inf v).val = Place.inf v := rfl
@[simp] lemma fin_val (p : S.finite) : (S.fin p).val = Place.fin p.val := rfl


/-- Define a dependent or ordinary function on marked places by
giving its infinite and finite components. -/
def elim {motive : S → Sort*}
    (arch : ∀ v, motive (S.inf v)) (nonarch : ∀ p, motive (S.fin p)) :
    (x : S) → motive x
  | ⟨.inf v, _⟩ => arch v
  | ⟨.fin p, hp⟩ => nonarch ⟨p,hp⟩

@[simp] lemma elim_inf {motive : S → Sort*}
    (a : ∀ v, motive (S.inf v)) (b : ∀ p, motive (S.fin p)) (v) :
    S.elim (motive := motive) a b (S.inf v) = a v := rfl

@[simp] lemma elim_fin {motive : S → Sort*}
    (a : ∀ v, motive (S.inf v)) (b : ∀ p, motive (S.fin p)) (p) :
    S.elim (motive := motive) a b (S.fin p) = b p := rfl

def equiv : InfinitePlace K ⊕ S.finite ≃ S where
  toFun := Sum.elim S.inf S.fin
  invFun := S.elim Sum.inl Sum.inr
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_|_, _⟩ <;> rfl

instance instFintypeSubtypePlaceMem : Fintype S := Fintype.ofEquiv _ S.equiv

end Marks

/-! ## Ordinary height and joint property -/

variable {K : Type} [Field K] [NumberField K]

def supNormAt {d : Type} (v : Place K) (x : d → K) : ℝ :=
  ⨆ i, v.abv (x i)

/-- Absolute logarithmic projective height. The uses here are with
finite d. Natural logs throughout; divide by log 2 for heights in bits. -/
def projHt {d : Type} (x : d → K) : ℝ :=
  ∑ᶠ v : Place K, v.weight * Real.log (supNormAt v x)

/-- The coefficient fields at the marked places. -/
abbrev LocalCoeff (S : Marks K) :=
  ∀ v : S, IntermediateField K v.val.Completion

/-- Normalized product tested by the subspace property. -/
def testProduct {S : Marks K} {d : Type} [Fintype d]
    (M : ∀ v : S, Matrix d d v.val.Completion) (x : d → K) : ℝ :=
  ∏ v : S, ∏ i, (‖(M v).mulVec (fun j => algebraMap K _ (x j)) i‖ /
    supNormAt v.val x) ^ v.val.weight

/-- Joint subspace property (paper 6 def:joint). -/
def JointSubspace (S : Marks K) (E : LocalCoeff S) : Prop :=
  ∀ (d : Type) [Fintype d], 2 ≤ Fintype.card d →
  ∀ (M : ∀ v : S, Matrix d d v.val.Completion),
  (∀ v : S, LinearIndependent v.val.Completion (M v).row) → (∀ v i j, M v i j ∈ E v) →
  ∀ ε : ℝ, 0 < ε →
    ∃ U : Finset (Submodule K (d → K)), (∀ W ∈ U, W ≠ ⊤) ∧
      ∀ x : d → K, x ≠ 0 →
        testProduct M x < Real.exp ((-(Fintype.card d + ε)) * projHt x) →
        ∃ W ∈ U, x ∈ W

/-- Escape from proper subspaces along a given filter. The nonzero
condition is kept separate. -/
def Escapes (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    {X : Type} (x : X → V) (l : Filter X) : Prop :=
  ∀ W : Submodule K V, W ≠ ⊤ → ∀ᶠ i in l, x i ∉ W

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_PeriodDefs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Curve periods

Data-level definition of the field generated by iterated integrals of regular
1-forms on smooth affine curves, over the algebraic numbers.

Paths piecewise smooth on `[0,1]`, with algebraic endpoints. We allow piecewise
C¹; the field is the same with C∞ paths via homotopy invariance. The smoothness
condition is on all regular functions on the curve (in particular, on coordinates
for a closed immersion in affine space). Integrals specified as actual nested
ordinary integrals using finite expressions ∑ f dg. We write words in
*reverse chronological* order. Values of derivatives at breakpoints don't matter.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {ι : k →+* ℂ}

/-- Iterated interval integral of coefficients, from zero to a variable endpoint. -/
def wordIntegral {ι' : Type*} (w : ι' → ℝ → ℂ) : List ι' → ℝ → ℂ
  | [], _ => 1
  | a :: l, t => ∫ s in (0:ℝ)..t, w a s * wordIntegral w l s

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Approx_Spec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharp approximation for periods: statements

For the conditional counting theorem (including targets at finite
places) see also `Count.IntegerCount` in `Approx.Plan`.
For concrete examples not mentioning the period field, see also
`Approx.Defs`.
-/

section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

/-! ## Auxiliary inputs -/

namespace Approx

open scoped ComplexConjugate

def PiTranscendental : Prop := Transcendental ℚ Real.pi

end Approx

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Comparison
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparisons (paper 6)

We work over one number field at a time, later passing up to larger fields.
A `Comparison` is an invertible complex matrix per infinite place. Matrices act
on the left, taking Betti-basis columns to de Rham-basis columns as in §fields.
A `Projection` is a common rational surjection (same on both sides).

For the Diophantine reduction we want any family of comparisons closed under
direct sums, tensor products and projections, and containing trivial comparisons.
See `CmpFamily`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open NumberField
open scoped Kronecker

variable (K : Type) [Field K]

/-- Comparison matrices, allowing dimension zero.
We express invertibility by surjectivity to avoid a DecidableEq parameter;
use `unit` and `ofUnit` to work with IsUnit. -/
structure Comparison (n : Type) [Fintype n] where
  mat : InfinitePlace K → Matrix n n ℂ
  surjective (v) : Function.Surjective (mat v).mulVec

variable {K} {n m l n' m' : Type}
  [Fintype n] [Fintype m] [Fintype l] [Fintype n'] [Fintype m']

namespace Comparison

@[ext] lemma ext (c d : Comparison K n) (h : ∀ v, c.mat v = d.mat v) : c = d := by
  cases c; cases d
  cases funext h
  rfl

lemma unit (c : Comparison K n) (v : InfinitePlace K) [DecidableEq n] : IsUnit (c.mat v) :=
  Matrix.mulVec_surjective_iff_isUnit.mp (c.surjective v)

def ofUnit [DecidableEq n] (M : InfinitePlace K → Matrix n n ℂ)
    (h : ∀ v, IsUnit (M v)) : Comparison K n where
  mat := M
  surjective v := Matrix.mulVec_surjective_iff_isUnit.mpr (h v)

@[simp] lemma mat_ofUnit [DecidableEq n] (M : InfinitePlace K → Matrix n n ℂ)
    (h) : (ofUnit M h).mat = M := rfl

open scoped Classical in
/-- Trivial comparison of any size. -/
instance : One (Comparison K n) := ⟨ofUnit (fun _ => 1) fun _ => isUnit_one⟩

@[simp] lemma mat_one [D : DecidableEq n] (v : InfinitePlace K) :
    (1 : Comparison K n).mat v = 1 := by
  rw [Subsingleton.elim D (Classical.typeDecidableEq n)]
  rfl

open scoped Classical

/-- Direct sum in block bases. -/
def sum (c : Comparison K n) (d : Comparison K m) : Comparison K (n ⊕ m) :=
  ofUnit (fun v => Matrix.fromBlocks (c.mat v) 0 0 (d.mat v)) fun v =>
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨c.unit v, d.unit v⟩

@[simp] lemma mat_sum (c : Comparison K n) (d : Comparison K m) (v) :
    (c.sum d).mat v = Matrix.fromBlocks (c.mat v) 0 0 (d.mat v) := rfl

@[simp] lemma sum_one_one :
    (1 : Comparison K n).sum (1 : Comparison K m) = 1 :=
  ext _ _ fun v => by simp

/-- Tensor product in tensor-product bases. -/
def prod (c : Comparison K n) (d : Comparison K m) : Comparison K (n × m) :=
  ofUnit (fun v => c.mat v ⊗ₖ d.mat v) fun v =>
    Matrix.IsUnit.kronecker (c.unit v) (d.unit v)

@[simp] lemma mat_prod (c : Comparison K n) (d : Comparison K m) (v) :
    (c.prod d).mat v = c.mat v ⊗ₖ d.mat v := rfl

@[simp] lemma prod_one_one :
    (1 : Comparison K n).prod (1 : Comparison K m) = 1 :=
  ext _ _ fun v => by simp

end Comparison

/-- A rational quotient map respecting comparison. In our applications we
can take the **same** projection matrix in every basis. -/
structure Projection (c : Comparison K n) (d : Comparison K m) where
  mat : Matrix m n ℚ
  surjective : Function.Surjective mat.mulVec
  intertwine (v) :
    mat.map (algebraMap ℚ ℂ) * c.mat v = d.mat v * mat.map (algebraMap ℚ ℂ)

namespace Projection
variable {c : Comparison K n} {d : Comparison K m} {e : Comparison K l}
  {c' : Comparison K n'} {d' : Comparison K m'}

lemma exists_rightInverse [DecidableEq m] (p : Projection c d) :
    ∃ B : Matrix n m ℚ, p.mat * B = 1 :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mp p.surjective

def refl [DecidableEq n] (c : Comparison K n) : Projection c c where
  mat := 1
  surjective := Matrix.mulVec_surjective_iff_isUnit.mpr isUnit_one
  intertwine _ := by rw [Matrix.map_one _ (map_zero _) (map_one _)]; simp

def trans (p : Projection c d) (q : Projection d e) : Projection c e where
  mat := q.mat * p.mat
  surjective := by
    intro y
    rcases q.surjective y with ⟨z, rfl⟩
    rcases p.surjective z with ⟨_, rfl⟩
    rw [Matrix.mulVec_mulVec]
    exact ⟨_, rfl⟩
  intertwine v := by
    rw [Matrix.map_mul, Matrix.mul_assoc, p.intertwine, ← Matrix.mul_assoc, q.intertwine,
      Matrix.mul_assoc]

open scoped Classical

def sum (p : Projection c d) (q : Projection c' d') :
    Projection (c.sum c') (d.sum d') where
  mat := Matrix.fromBlocks p.mat 0 0 q.mat
  surjective := by
    obtain ⟨a, ha⟩ := p.exists_rightInverse
    obtain ⟨b, hb⟩ := q.exists_rightInverse
    refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
      ⟨Matrix.fromBlocks a 0 0 b, ?_⟩
    simp [Matrix.fromBlocks_multiply, ha, hb]
  intertwine v := by
    simp only [Matrix.fromBlocks_map, Comparison.mat_sum, Matrix.map_zero _ (map_zero _),
      Matrix.fromBlocks_multiply, p.intertwine, q.intertwine, Matrix.mul_zero, Matrix.zero_mul]

def prod (p : Projection c d) (q : Projection c' d') :
    Projection (c.prod c') (d.prod d') where
  mat := p.mat ⊗ₖ q.mat
  surjective := by
    obtain ⟨a, ha⟩ := p.exists_rightInverse
    obtain ⟨b, hb⟩ := q.exists_rightInverse
    refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨a ⊗ₖ b, ?_⟩
    rw [← Matrix.mul_kronecker_mul, ha, hb, Matrix.one_kronecker_one]
  intertwine v := by
    have h : (p.mat ⊗ₖ q.mat).map (algebraMap ℚ ℂ) =
        p.mat.map (algebraMap ℚ ℂ) ⊗ₖ q.mat.map (algebraMap ℚ ℂ) := by
      ext i j
      exact map_mul (algebraMap ℚ ℂ) _ _
    simp only [h, Comparison.mat_prod, ← Matrix.mul_kronecker_mul, p.intertwine, q.intertwine]

lemma eq_one (p : Projection c d) (h : c = 1) : d = 1 := by
  subst c
  obtain ⟨B, hB⟩ := p.exists_rightInverse
  apply Comparison.ext
  intro v
  rw [Comparison.mat_one]
  have hB' : p.mat.map (algebraMap ℚ ℂ) * B.map (algebraMap ℚ ℂ) = 1 := by
    rw [← Matrix.map_mul, hB, Matrix.map_one _ (map_zero _) (map_one _)]
  calc d.mat v
      _ = d.mat v * (p.mat.map (algebraMap ℚ ℂ) * B.map (algebraMap ℚ ℂ)) := by rw [hB', mul_one]
      _ = 1 := by rw [← Matrix.mul_assoc, ← p.intertwine, Comparison.mat_one, Matrix.mul_one, hB']

end Projection

/-- Formal closure properties of the families used in the reductions. -/
structure CmpFamily (K : Type) [Field K] where
  mem : ∀ {n : Type} [Fintype n], Comparison K n → Prop
  one : ∀ {n : Type} [Fintype n], mem (1 : Comparison K n)
  sum : ∀ {n m : Type} [Fintype n] [Fintype m]
        {c : Comparison K n} {d : Comparison K m},
        mem c → mem d → mem (c.sum d)
  prod : ∀ {n m : Type} [Fintype n] [Fintype m]
        {c : Comparison K n} {d : Comparison K m},
        mem c → mem d → mem (c.prod d)
  quot : ∀ {n m : Type} [Fintype n] [Fintype m]
        {c : Comparison K n} {d : Comparison K m},
        Projection c d → mem c → mem d

namespace CmpFamily

variable (K) in
/-- Trivial comparisons form a family all by themselves. -/
def trivial : CmpFamily K where
  mem c := c = 1
  one := rfl
  sum := by rintro _ _ _ _ _ _ rfl rfl; exact Comparison.sum_one_one
  prod := by rintro _ _ _ _ _ _ rfl rfl; exact Comparison.prod_one_one
  quot p := p.eq_one

@[simp] lemma trivial_mem (c : Comparison K n) : (trivial K).mem c ↔ c = 1 := Iff.rfl

end CmpFamily
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Armory_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arms (paper 6)

Interface between the curve-theoretic source of comparisons, the loop gate, and
the arithmetic exchange proof. An `Arm` is a comparison equipped with a family
of elementary "loop actions", and additional modular data for transporting
sheet labels across embeddings.

Ultimately we need comparisons assembled by tensor products and sums. They
have loop actions coming from *a single factor each*, embedded in a bigger
matrix space; simultaneously we embed the modular position groups. To permit
a loop-gate proof independent of the precise details of the assembly, we give
the notion `Repeat` and ask for the gate for a primitive loop uniformly for
every `Repeat`.

Every construction, including the modular data, is made over a single base
number field `K`, enlarged at the outset to contain the fields for all the
relevant curves.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open NumberField Arith
open scoped Matrix

/-! ## Repetition of an action -/

/-! ## Arms -/

variable (K n : Type) [Field K] [Fintype n] [DecidableEq n]

variable {K n} {m : Type} [Fintype m] [DecidableEq m]

variable [NumberField K]

/-- Archimedean entry field, including base-field scalars. -/
def Comparison.entryField (c : Comparison K n) (i : RootI K) (v : InfinitePlace K) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range (i.embedding v) ∪ {z | ∃ k l, c.mat v k l = z})

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Global
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adelic systems of tests and the polygon theorem

Shared definitions and proof-independent statements for paper 6
(thm:polygon and prop:adelic-count). For the polygon and counting
conventions see `Geometry.Box`. In particular, all minima and slope
indices start at **zero**.

We use natural logs and scale weights via exp. Dividing our logarithmic
heights, logarithmic minima **and time t** by log 2 gives the paper's
notation exactly; slopes and limits are unaffected.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Filter Module
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K]

/-- A system of local weighted tests, spanning at each marked place. -/
structure TestSystem (S : Marks K) (d : Type) where
  test : ∀ v : S, Tests K v.val.Completion (d → K)
  spans : ∀ v, (test v).Spans

namespace TestSystem

variable {S : Marks K} {d : Type} (A : TestSystem S d)

def DefinedOver (E : LocalCoeff S) : Prop :=
  ∀ v, (A.test v).DefinedOver (E v)

/-- Determinant cost of an arbitrary K-subspace. -/
def cost (W : Submodule K (d → K)) : ℝ :=
  ∑ v : S, v.val.weight * ((A.test v).restrict W).cost

/-- Local norm: the moving max on S, ordinary max elsewhere. -/
def mag (t : ℝ) (v : Place K) (x : d → K) : ℝ :=
  if h : v ∈ S then (A.test ⟨v,h⟩).mag t x else supNormAt v x

/-- Cost (moving height) of a line. -/
def ht (t : ℝ) (x : d → K) : ℝ :=
  ∑ᶠ v : Place K, v.weight * Real.log (A.mag t v x)

/-- Space spanned by vectors of line cost ≤ r. -/
def low (t r : ℝ) : Submodule K (d → K) :=
  Submodule.span K {x | A.ht t x ≤ r}

/-- (i+1)st log minimum. -/
def minimum (t : ℝ) (i : ℕ) : ℝ :=
  sInf {r | i < finrank K (A.low t r)}

variable [Fintype d]

/-- Basis realizing the minima, in order. -/
def Realizes (t : ℝ) (b : Basis (Fin (Fintype.card d)) K (d → K)) : Prop :=
  ∀ i, A.ht t (b i) = A.minimum t i.val

def HasLimits (γ : ℕ → ℝ) : Prop :=
  ∀ i < Fintype.card d,
    Tendsto (fun t => A.minimum t i / t) atTop (𝓝 (γ i))

def Converges : Prop := ∃ γ, A.HasLimits γ

/-- Generic bound for escaping sequences. The liminf conclusion
is given by the equivalent eventual inequalities. -/
def Generic : Prop :=
  ∀ (t : ℕ → ℝ), Tendsto t atTop atTop →
    ∀ x : ℕ → d → K, (∀ᶠ n in atTop, x n ≠ 0) → Escapes K x atTop →
      ∀ s < A.cost ⊤ / Fintype.card d,
        ∀ᶠ n in atTop, s ≤ A.ht (t n) (x n) / t n

/-- Polygon and vertex conclusions for a system. -/
structure PolygonConclusions (γ : ℕ → ℝ) : Prop extends IsLowerPolygon A.cost γ where
  vertex {g} : IsVertex (Fintype.card d) γ g →
    ∃ W : Submodule K (d → K), finrank K W = g ∧ A.cost W = ordinate γ g ∧
      (∀ U : Submodule K (d → K), finrank K U = g →
        A.cost U = ordinate γ g → U = W) ∧
      ∀ᶠ t in atTop, ∀ b, A.Realizes t b →
        Submodule.span K (b '' {i | i.val < g}) = W

/-- The set of lattice points in the box. Here H = exp t.
In terms of the paper's notation, `box H s 0` =
Λ ∩ exp(st) B, and `box H s e` adds a factor exp(et)
in all marked row bounds. -/
def box (H s e : ℝ) : Set (d → K) :=
  {x | ∀ v, A.mag (Real.log H) v x ≤
    if v.IsInf then H ^ (s + e) else if v ∈ S then H ^ e else 1}

/-- Stable low span (indeed independent of time once in the
interior of the gap). -/
structure StableHull (s : ℝ) (W : Submodule K (d → K)) : Prop where
  upper : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in atTop, A.low t ((s + ε) * t) ≤ W
  lower (s' : ℝ) : s < s' → ∀ᶠ t in atTop, W ≤ A.low t (s' * t)

/-- Face conclusions. `StableHull.upper` in particular gives containment
for lines of cost up to st+o(t). The linear margin here handles rowwise
`H^{o(1)}` perturbations since even relaxing all row bounds by `H^c`
can only reduce costs by `c*t` times the fixed sum of marked local weights
(place weights v.weight). -/
structure FaceConclusions (γ : ℕ → ℝ) (s : ℝ)
    (W : Submodule K (d → K)) : Prop where
  boxFace : HasBoxFace id A.box (finrank ℚ K) A.cost γ s W
  stable : A.StableHull s W

end TestSystem

def AllGeneric {S : Marks K} (E : LocalCoeff S) : Prop :=
  ∀ (d : Type) [Fintype d] (A : TestSystem S d), A.DefinedOver E → A.Generic

def AllConverge {S : Marks K} (E : LocalCoeff S) : Prop :=
  ∀ (d : Type) [Fintype d] (A : TestSystem S d), A.DefinedOver E → A.Converges

/-- prop:adelic-count. -/
def AdelicBoxTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {S : Marks K} {E : LocalCoeff S},
  JointSubspace S E →
  ∀ {d : Type} [Fintype d] (A : TestSystem S d), A.DefinedOver E →
    ∃ γ, A.HasLimits γ ∧ A.PolygonConclusions γ ∧
      (∀ s, ∃ W, A.FaceConclusions γ s W) ∧
      HasBoxMinima id A.box γ

/-! ## Square systems for the proof -/

/-- Special case where at every marked place the family of rows is a basis,
indexed by the same type as the coordinates. -/
structure BasisSystem (S : Marks K) (d : Type) where
  matrix : ∀ v : S, Matrix d d v.val.Completion
  wt : S → d → ℝ
  li : ∀ v : S, LinearIndependent v.val.Completion (matrix v).row

@[implicit_reducible]
def BasisSystem.toTest {S : Marks K} {d : Type} [Finite d]
    (B : BasisSystem S d) : TestSystem S d where
  test v := Tests.ofMatrix K (B.matrix v) (B.wt v)
  spans v := Tests.ofMatrix_spans K (B.li v) _

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Key
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The key obstruction, and interface of the reduction

Paper 6. `Key` is used first with trivial comparisons in order to get
algebraic subspace theorems without assuming an algebraic Subspace
Theorem as input. For that purpose, we need it also with the tilt tested
at a *finite* place (but then only with the trivial comparison).

All constants and cutoffs use exponentials with base `e`.
-/

section
noncomputable section

open NumberField Matrix
open Real (exp)
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Transcendence.CurvePeriods

section
variable {n R : Type*}

/-- A square matrix is block-diagonal for a given partition by weights. -/
def RespectsWeight [Zero R] (wt : n → ℝ) (M : Matrix n n R) : Prop :=
  ∀ ⦃i j⦄, wt i ≠ wt j → M i j = 0

end

variable {K : Type} [Field K] [NumberField K]
variable {n : Type} [Fintype n] [DecidableEq n]

/-- We only need the restricted version of def:betti where the finite
bases are rational and work as weight-block bases also on the Betti side.
At such a finite place we require the comparison (at every archimedean
place) to respect that grading; see `compat`. -/
structure Betti (S : Marks K) (cmp : Comparison K n) where
  r : S → Matrix n n ℚ
  unit (u) : IsUnit (r u)
  wt : S → n → ℝ
  compat (p : S.finite) (v : InfinitePlace K) :
    RespectsWeight (wt (S.fin p))
      ((r (S.fin p)).map (algebraMap ℚ ℂ) * (cmp.mat v)ᵀ *
        ((r (S.fin p)).map (algebraMap ℚ ℂ))⁻¹)

variable {S : Marks K} {cmp : Comparison K n}

namespace Betti

variable (i : RootI K) (B : Betti S cmp)

/-- Rational change of basis times transposed comparison. -/
def chart (v : InfinitePlace K) (u : S) : Matrix n n ℂ :=
  (B.r u).map (algebraMap ℚ ℂ) * (cmp.mat v)ᵀ

lemma unit_r_map (u : S) (F : Type*) [Semiring F] [Algebra ℚ F] :
    IsUnit ((B.r u).map (algebraMap ℚ F)) :=
  (B.unit u).map (algebraMap ℚ F).mapMatrix

lemma unit_chart (v : InfinitePlace K) (u : S) : IsUnit (B.chart v u) :=
  (B.unit_r_map u ℂ).mul (by rw [isUnit_transpose]; exact cmp.unit v)

def test : ∀ u : S, Matrix n n u.val.Completion :=
  S.elim (fun v ↦ (B.chart v (S.inf v)).map (i.equiv v).symm)
    (fun p ↦ (B.r (S.fin p)).map (algebraMap ℚ _))

lemma unit_test : ∀ u : S, IsUnit (B.test i u) :=
  S.elim (fun v ↦ (B.unit_chart v _).map (i.equiv v).symm.toRingHom.mapMatrix)
    (fun _ ↦ B.unit_r_map _ _)

/-- Associated system of weighted tests. -/
def system : BasisSystem S n where
  matrix := B.test i
  wt := B.wt
  li u := linearIndependent_rows_of_isUnit (B.unit_test i u)

/-- Base-field version corresponding to a finite test. -/
def finiteTest (p : S.finite) : Matrix n n K :=
  (B.r (S.fin p)).map (algebraMap ℚ K)

/-- Apply test rows to a square matrix. -/
def eval (u : S) (X : Matrix n n K) : Matrix n n u.val.Completion :=
  B.test i u * X.map (algebraMap K _)

end Betti

/-- Data apart from the small vectors, in a would-be counterexample to
the key obstruction. The star is the archimedean place used for high
jets. In the main application this is also where the tilt is measured;
otherwise the comparison is trivial and tilt can be measured at a
finite place. -/
structure KeyData (_i : RootI K) (cmp : Comparison K n) (S : Marks K)
    extends Betti S cmp where
  κ : ℝ
  κ_pos : 0 < κ
  mean (u) : κ * Fintype.card n ≤ ∑ j, wt u j
  tilt : S
  star : InfinitePlace K
  tilt_case : tilt = S.inf star ∨ (cmp = 1 ∧ ∃ p, tilt = S.fin p)
  k : n
  y : n
  z : n
  yz : y ≠ z
  a : ℝ
  A : ℝ
  a_pos : 0 < a
  A_pos : 0 < A

namespace KeyData

variable {i : RootI K} (D : KeyData i cmp S)

/-- High and low charts. `H` is an integer scalar typically used to
clear denominators on lifting a basis. `L` clears denominators in the
other direction for all the low charts. -/
def High (H : ℕ) : Matrix n n ℂ :=
  (H : ℂ) • D.chart D.star D.tilt

def Low (L : ℕ) (t : InfinitePlace K × S) : Matrix n n ℂ :=
  (L : ℂ)⁻¹ • D.chart t.1 t.2

/-- Absolute values of coefficients of the hyperplane equation in test
coordinates, in the normalization given by a completing vector. -/
def tiltAbs (X : Matrix n n K) (j : n) : ℝ :=
  ‖(D.eval i D.tilt X)⁻¹ D.k j‖

/-- A sample of the small vectors: they are columns, completed in slot
`k` to a basis. For convenience, we ask for coarse bounds on the basis
and its inverse. The last clauses encode the tilt between two positive
exponential rates, recalling that only the ratios of the coefficients
of a hyperplane equation matter. -/
structure Sample (w : ℕ) (X : Matrix n n K) : Prop where
  pos : 0 < w
  unit : IsUnit X
  integral {v : Place K} : v ∉ S → ∀ j k, v.abv (X j k) ≤ 1
  small (u : S) (j k) : k ≠ D.k → ‖D.eval i u X j k‖ ≤ exp (-D.wt u j * w)
  eval_le (u : S) (j k) : ‖D.eval i u X j k‖ ≤ exp (D.A * w)
  bound (u : S) (j k) : u.val.abv (X j k) ≤ exp (D.A * w)
  bound_inv (u : S) (j k) : u.val.abv (X⁻¹ j k) ≤ exp (D.A * w)
  tilt_max (j) : D.tiltAbs X j ≤ D.tiltAbs X D.z
  tilt_pos : 0 < D.tiltAbs X D.z
  tilt_lo : exp (-D.A * w) ≤ D.tiltAbs X D.y / D.tiltAbs X D.z
  tilt_hi : D.tiltAbs X D.y / D.tiltAbs X D.z ≤ exp (-D.a * w)

def HighX (H : ℕ) (X : Matrix n n K) : Matrix n n ℂ :=
  D.High H * X.map (i.embedding D.star)

end KeyData

def BettiConverge (i : RootI K) (S : Marks K) (cmp : Comparison K n) : Prop :=
  ∀ (B : Betti S cmp), (B.system i).toTest.Converges

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Armory_Assembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Assembling comparisons (paper 6)

Given a class of primitive armed comparisons, we form a `CmpFamily` containing
all primitive comparisons, and still small enough to inherit Key via
`KeyFromArm`. Namely we take projections of arbitrary armed comparisons in
which every elementary loop action comes from a primitive factor.

The point is that this relaxed class is already closed under direct sums and
tensor products. The two constructions are similar: loops inherited from each of
two factors independently; their block actions on combined matrices obey
conjugation compatibilities by functoriality. Orbit-span arguments for these
loops reduce to separating the two factors. We package each construction
as a `Join`, to expose and prove the common features once for both.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Matrix NumberField
open scoped Kronecker

variable {K : Type} [Field K]
variable {n m d : Type} [Fintype n] [Fintype m] [Fintype d]
  [DecidableEq n] [DecidableEq m] [DecidableEq d]
variable {a : n → ℕ} {b : m → ℕ} {e : d → ℕ}

/-! ## Common construction -/

namespace Arm

/-- Loop orbits. -/
def orbits (L : Set (Matrix n n ℤ)) (U : Set (n → ℤ)) : Set (n → ℤ) :=
  {x | ∃ l : List (Matrix n n ℤ), (∀ g ∈ l, g ∈ L) ∧ ∃ u ∈ U, l.prod *ᵥ u = x}

lemma zero_mem_orbits (L : Set (Matrix n n ℤ)) (U : Set (n → ℤ)) :
    0 ∈ orbits L (insert 0 U) :=
  ⟨[], by simp, 0, Set.mem_insert _ _, mulVec_zero _⟩

def Selector
    (f : ∀ {R : Type} [CommRing R], Matrix n n R → Matrix d d R) : Prop :=
  ∀ (i j : d),
    (∀ {R : Type} [CommRing R] (M : Matrix n n R), f M i j = (1 : Matrix d d R) i j) ∨
    (∃ k l, ∀ {R : Type} [CommRing R] (M : Matrix n n R), f M i j = M k l)

/-! ## Direct sums -/

open Groups

/-! ## Tensor products -/

lemma strict_add {x y : ℕ × ℕ} (h : x < y) : x.1 + x.2 < y.1 + y.2 := by
  have h₁ := h.le.1
  have h₂ := h.le.2
  have : ¬(y.1 ≤ x.1 ∧ y.2 ≤ x.2) := h.not_ge
  omega

/-! ## The family -/

end Arm

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Core_Pace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pace of asymptotics in the Sharp proof

Parameters from §i7 'Scales and order of limits' of Paper 6. The asymptotics
are for `L` tending to infinity, then along the `fast L` filter of compatible
data, called Paces. This just takes sample scales increasing sufficiently
fast (but not according to any particular formula), and requires divisibility
to avoid rounding lengths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Pace
def m (L : ℕ) : ℕ := 2 ^ L
def r (L : ℕ) : ℕ := L ^ 5
def H (L : ℕ) : ℕ := (m L)^2 * L^2
def R (L : ℕ) : ℕ := L ^ 20
def depth (L : ℕ) : ℕ := L ^ 8
def lam (L : ℕ) : ℝ := ((2 : ℝ) ^ (L ^ 2))⁻¹
/-- bend = γ -/
def bend (L : ℕ) : ℝ := R L / (H L : ℝ)
/-- Offset budget (padding by ≤1 bit vs manuscript) -/
def K (L s : ℕ) : ℕ := 2 ^ (3 * m L * L^2 / r L + 1 + s * (L * R L))

abbrev Lane (L : ℕ) := Fin (r L)
abbrev Samples (L : ℕ) := Fin (m L)
abbrev Vars (L : ℕ) := Lane L × Samples L
end Pace

open Pace

structure Pace (L : ℕ) where
  T : ℕ
  N : ℕ
  w : Samples L → ℕ
  D : Samples L → ℕ
  T_pos : 0 < T
  N_eq : ∀ i, w i * D i = N
  w_lb : ∀ i, T^10 ≤ w i
  D_lb : ∀ i, T^10 ≤ D i
  sep : ∀ {i j}, i < j → T * w i ≤ w j
  div : ∀ {d : ℕ}, d ≠ 0 → d ≤ T → ∀ i, d ∣ D i

namespace Pace
open Filter

def fast (L : ℕ) : Filter (Pace L) := comap T atTop

variable {L : ℕ} (p : Pace L)

/-- Handy fixed o(N) budget much larger than the clock lengths. -/
def light : ℝ := p.N / (p.T : ℝ)

end Pace

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Core_Pump
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Variable changes (pumps) in the selected lanes

Variable set `ℓ × σ`: lanes × samples. In a pump step we select lanes by an injection
`e : ι ↪ ℓ`, then apply linear changes of these variables, independently for each sample.
Thus on monomials, the total degree in each selected block, and degrees off the selected
lanes, are preserved (`SameGrade`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open MvPolynomial

variable {ι ℓ σ : Type*} [Fintype ι]

/-- Degree in one selected block. -/
def blockDeg (e : ι ↪ ℓ) (d : ℓ × σ →₀ ℕ) (i : σ) : ℕ :=
  ∑ j, d (e j, i)

structure SameGrade (e : ι ↪ ℓ) (d d' : ℓ × σ →₀ ℕ) : Prop where
  off (l : ℓ) : l ∉ Set.range e → ∀ i, d (l, i) = d' (l, i)
  block : blockDeg e d = blockDeg e d'

namespace SameGrade

variable {e : ι ↪ ℓ} {a b c d : ℓ × σ →₀ ℕ}

@[refl]
lemma refl (e : ι ↪ ℓ) (a : ℓ × σ →₀ ℕ) : SameGrade e a a :=
  ⟨fun _ _ _ => rfl, rfl⟩

@[symm]
lemma symm (h : SameGrade e a b) : SameGrade e b a :=
  ⟨fun l hl i => (h.off l hl i).symm, h.block.symm⟩

end SameGrade

variable {e : ι ↪ ℓ} {d d' : ℓ × σ →₀ ℕ}

section Mass

variable [Fintype σ]

/-- Degree in a lane summed over samples, weighted by sample scales. -/
def laneMass (w : σ → ℕ) (d : ℓ × σ →₀ ℕ) (l : ℓ) : ℝ :=
  ∑ i, (w i : ℝ) * d (l, i)

/-- Sum of selected lane masses. -/
def blockMass (e : ι ↪ ℓ) (w : σ → ℕ) (d : ℓ × σ →₀ ℕ) : ℝ :=
  ∑ j, laneMass w d (e j)

/-- Weighted sum of selected lane masses. -/
def charge (e : ι ↪ ℓ) (w : σ → ℕ) (ν : ι → ℝ) (d : ℓ × σ →₀ ℕ) : ℝ :=
  ∑ j, ν j * laneMass w d (e j)

end Mass

section Pump

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (e) (M : σ → Matrix ι ι R)

/-- Variable change: column of variables ↦ matrix × column. -/
def pump : MvPolynomial (ℓ × σ) R →ₐ[R] MvPolynomial (ℓ × σ) R :=
  bind₁ fun (l, i) =>
    Function.extend e (fun j => ∑ k, C (M i j k) * X (e k, i)) (fun l => X (l, i)) l

@[simp] lemma pump_C (a : R) : pump e M (C a) = C a := bind₁_C_right _ _

end Pump

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Dual_SplitPower
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Split powers

Coordinates for the degree-`j` term of `(a+t*b)^{⊗ n}`. These are used for vanishing
to high multiplicity against an integral linear functional.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Polynomial Finset

section SplitPower
variable {I R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Coefficient of degree `j` in `(a+t*b)^{⊗ n}`. -/
def splitPower (n j : ℕ) (a b : I → R) (i : Fin n → I) : R :=
  (∏ k, (C (a (i k)) + X * C (b (i k)))).coeff j

end SplitPower

section SplitDot
variable {I R S : Type*} [Finite I] [CommRing R] [CommRing S] {n : ℕ}

/-- Pair a split power with an integral functional `f`. -/
def splitDot (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) : R :=
  letI := Fintype.ofFinite (Fin n → I)
  ∑ i, (f i : R) * splitPower n j a b i

end SplitDot

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Boost_Spec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Booster interface

One-step arithmetic amplification for the Key Lemma of paper 6. This
replaces the Boost Lemma (lem:boost) with a dual transfer of *nonvanishing*
against a small integral probe.

We use probes on tensor powers and their coefficients in directions,
`splitDot f j A E`. Counting the number of "bad seeds" in the Boost Lemma is
replaced by keeping track of the order `j`. The conclusion of an amplification
step is a *single* descendant retaining nonvanishing, with the same
(unselected exponents and block-)grade, biased distribution, and controlled
order increase. There is no branching count or real error term.

An input for this form of boosting is the bridge deformation property
of the tensors; it is abstracted as the hypothesis `hdeform` below.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open NumberField OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {i : RootI K}
  {n : Type} [Fintype n] [DecidableEq n]
  {cmp : Comparison K n} {S : Marks K}

namespace Boost

open Filter MvPolynomial Pace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)

variable {L : ℕ}

/-- Budget for input heights (logarithmic, per copy). -/
def budget (p : Pace L) : ℝ := (L : ℝ)^100 * p.light

def height (p : Pace L) : ℝ := lam L ^ 3 * p.N

def precision (p : Pace L) : ℝ := (m L : ℝ)^10 * p.N

structure SmallProbe (p : Pace L) {I : Type} [Fintype I] {k : ℕ}
    (f : (Fin k → I) → ℤ) : Prop where
  pos : 0 < k
  card : (Fintype.card I : ℝ) ≤ exp (budget p)
  bound w : |(f w : ℝ)| ≤ exp (budget p * k)

end Boost

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Clock
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint clock spaces and operator filtration

Paper 6 §i15 (algebra) and §i16 (space for one active slot), with
**dual scalar clocks**. Scalar registers are now ordinary polynomials:
offsets translate the variables instead of multiplying by exponentials.
This turns all the gauges needed during exchange into affine substitutions,
which preserve a joint downward-closed finite mask (`Clock`).

We also replace explicit Weyl/shadow calculus with a finite matrix
filtration (`Filtered`). It has two types of conditions:

* limited degree rise, for joint and scalar degrees;
* limited degree drop **at every translated origin**, for flags consisting
  of a scalar variable and the slow variables in the same sample slice.

The former lets us budget space without boundary/truncation errors.
The latter will make it easy to conjugate filtered operators by gauges,
compose them, and re-express them via limited-order divided derivatives.

Here are standalone definitions and basic lemmas; in particular these
definitions are independent of estimates/parameters for their use in the
loop construction and arithmetic bridge.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

/-- Mask lengths for the active slot (inclusive degree bounds). `I` indexes
samples, `C` scalar cells, and `Y` slow-clock coordinates. -/
structure Clock (I C Y : Type) where
  scalar : I → ℕ
  total : I → ℕ

namespace Clock

abbrev Alphabet (I C Y : Type) := (C ⊕ Y) × I

abbrev Mon (I C Y : Type) := Alphabet I C Y →₀ ℕ

variable {I C Y : Type}

/-! ## Degree functions -/

open Classical in
def totalGrade (i : I) : Mon I C Y →+ ℕ :=
  Finsupp.weight (fun x ↦ if x.2 = i then 1 else 0)

/-- `none` for the total, `some c` for the scalar cell. -/
def grade (i : I) : Option C → (Mon I C Y →+ ℕ)
  | none => totalGrade i
  | some c => ⟨⟨fun d ↦ d (.inl c, i), rfl⟩, fun _ _ ↦ rfl⟩

def InFlag (i : I) (c : C) : Alphabet I C Y → Prop
  | (.inl c', j) => j = i ∧ c' = c
  | (.inr _, j) => j = i

open Classical in
/-- Degree in a scalar variable combined with all the slow variables
of its slice. -/
def flag (i : I) (c : C) : Mon I C Y →+ ℕ :=
  Finsupp.weight (fun x ↦ if InFlag i c x then 1 else 0)

@[simp] theorem grade_none (i : I) : (grade (Y := Y) (C := C) i none) = totalGrade i := rfl

@[simp] theorem grade_some (i : I) (c : C) (d : Mon I C Y) :
    grade i (some c) d = d (.inl c, i) := rfl

section
variable [Fintype I] [Fintype C] [Fintype Y]

theorem totalGrade_eq_sum (i : I) (d : Mon I C Y) :
    totalGrade i d = ∑ x, d (x, i) := by
  classical
  rw [totalGrade, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type_right,
      Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp
  · simp

end

/-! ## Indices -/

variable (k : Clock I C Y)

def cap (i : I) : Option C → ℕ
  | none => k.total i
  | some _ => k.scalar i

def Allows (d : Mon I C Y) : Prop :=
  ∀ i c, grade i c d ≤ k.cap i c

@[ext]
structure Idx where
  val : Mon I C Y
  mem : k.Allows val

def order [Fintype I] : ℕ :=
  ∑ i, k.total i

variable {k}

namespace Idx

instance instZero : Zero k.Idx :=
  ⟨⟨0, fun _ _ ↦ by rw [map_zero]; exact Nat.zero_le _⟩⟩

@[simp] theorem val_zero : (0 : k.Idx).val = 0 := rfl

theorem val_injective : Function.Injective (val (k := k)) :=
  fun _ _ ↦ Idx.ext

instance instDecidableEq [DecidableEq I] [DecidableEq C] [DecidableEq Y] : DecidableEq k.Idx :=
  val_injective.decidableEq

theorem total_le (d : k.Idx) (i : I) : totalGrade i d.val ≤ k.total i :=
  d.mem i none

variable [Fintype I] [Fintype C] [Fintype Y]

theorem degree_le (d : k.Idx) : d.val.degree ≤ k.order := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type_right]
  apply Finset.sum_le_sum
  intro i _
  rw [← totalGrade_eq_sum]
  exact d.total_le i

end Idx

/-! ## Affine substitutions -/

end Clock

/-! ## Matrix support relations -/

section
variable {m n k R S : Type*}

/-- A matrix has support contained in a given relation (output first). -/
def Routed [Zero R] (p : m → n → Prop) (M : Matrix m n R) : Prop :=
  ∀ ⦃x y⦄, M x y ≠ 0 → p x y

end

/-! ## Operator filtration -/

namespace Clock

variable {I C Y : Type} {k k' k'' : Clock I C Y} {R : Type*}

/-- Allowed degree rise measured relative to the respective caps. -/
def RiseOK (k' k : Clock I C Y) (d e : Mon I C Y) : Prop :=
  ∀ i c, grade i c d + k.cap i c ≤ grade i c e + k'.cap i c

def RiseRel (d : k'.Idx) (e : k.Idx) : Prop :=
  RiseOK k' k d.val e.val

def DropRel (q : I → ℕ) (d : k'.Idx) (e : k.Idx) : Prop :=
  ∀ i c, flag i c e.val ≤ flag i c d.val + q i

end Clock
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_Shape
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The four-site external interface for P6

Tensor arrays, local maps, restrictions, in coordinates. We work over arbitrary
commutative semirings (eventually polynomial rings). The parameterization of restriction
maps is used for universal-coefficient arguments: all local entries independently
variable.

This is just a convenience wrapper keyed to sites W, A, B, C. For pricing we'll
use the common Tensor library (ShapePrice).

* `Shape`: format. `T : X.Idx → R`: tensor of shape X.
* `Shape.act`: apply tuple of local maps (in `X.Local Y R`).
* `Shape.Res T U` when T can realize U (U is a restriction of T).
* `Shape.tmul`: tensor product grouping at the sites, on shape `X.prod Y`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

structure Shape where
  W : Type
  A : Type
  B : Type
  C : Type
  [finW : Fintype W]
  [finA : Fintype A]
  [finB : Fintype B]
  [finC : Fintype C]

namespace Shape

attribute [instance] finW finA finB finC

abbrev Idx (X : Shape) := X.W × X.A × X.B × X.C

abbrev Param (X Y : Shape) :=
  X.W × Y.W ⊕ X.A × Y.A ⊕ X.B × Y.B ⊕ X.C × Y.C

abbrev Local (X Y : Shape) (R : Type) := X.Param Y → R

variable {X Y Z X' Y' Z' : Shape} {R S : Type}

namespace Local

/-- Assemble a family of local maps from four matrices (indexed input, output). -/
def mk (w : X.W → Y.W → R) (a : X.A → Y.A → R) (b : X.B → Y.B → R) (c : X.C → Y.C → R) :
    X.Local Y R :=
  Sum.elim (Function.uncurry w) <| Sum.elim (Function.uncurry a) <|
    Sum.elim (Function.uncurry b) (Function.uncurry c)

def w (p : X.Local Y R) (i : X.W) (j : Y.W) : R :=
  p (.inl (i, j))

def a (p : X.Local Y R) (i : X.A) (j : Y.A) : R :=
  p (.inr (.inl (i, j)))

def b (p : X.Local Y R) (i : X.B) (j : Y.B) : R :=
  p (.inr (.inr (.inl (i, j))))

def c (p : X.Local Y R) (i : X.C) (j : Y.C) : R :=
  p (.inr (.inr (.inr (i, j))))

section
variable (w : X.W → Y.W → R) (a : X.A → Y.A → R) (b : X.B → Y.B → R) (c : X.C → Y.C → R)

@[simp] theorem w_mk : (mk w a b c).w = w := rfl
@[simp] theorem a_mk : (mk w a b c).a = a := rfl
@[simp] theorem b_mk : (mk w a b c).b = b := rfl
@[simp] theorem c_mk : (mk w a b c).c = c := rfl
end

end Local

section act

variable [CommSemiring R]

def Local.kernel (p : X.Local Y R) (x : X.Idx) (y : Y.Idx) : R :=
  p.w x.1 y.1 * p.a x.2.1 y.2.1 * p.b x.2.2.1 y.2.2.1 * p.c x.2.2.2 y.2.2.2

def act (p : X.Local Y R) (T : X.Idx → R) (y : Y.Idx) : R :=
  ∑ x, T x * p.kernel x y

def Res (T : X.Idx → R) (U : Y.Idx → R) : Prop :=
  ∃ p : X.Local Y R, U = act p T

end act

/-- Joint external format (product with legs paired). -/
abbrev prod (X Y : Shape) : Shape :=
  ⟨X.W × Y.W, X.A × Y.A, X.B × Y.B, X.C × Y.C⟩

/-- Interpret a joint assignment as a pair. -/
def split (X Y : Shape) : (X.prod Y).Idx ≃ X.Idx × Y.Idx where
  toFun z :=
    ((z.1.1, z.2.1.1, z.2.2.1.1, z.2.2.2.1),
     (z.1.2, z.2.1.2, z.2.2.1.2, z.2.2.2.2))
  invFun p :=
    ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), (p.1.2.2.1, p.2.2.2.1), (p.1.2.2.2, p.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def pair (x : X.Idx) (y : Y.Idx) : (X.prod Y).Idx :=
  (split X Y).symm (x, y)

def tmul [Mul R] (T : X.Idx → R) (U : Y.Idx → R) (z : (X.prod Y).Idx) : R :=
  T (split X Y z).1 * U (split X Y z).2

@[simp] theorem tmul_pair [Mul R] (T : X.Idx → R) (U : Y.Idx → R) (x y) :
    tmul T U (pair x y) = T x * U y := rfl

end Shape
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The P6 seed

Counterpart of `sec:i8`. The carrier containing many clocks from A to C is the
*scalar register*. Here we use **dual clocks**: polynomials in the ordinary
monomial basis on the input side; a "shift" translates them. On top of
this translation one may apply small divided derivatives and monomial
multiplications. The translation steps depend on a family of variables
indexed by `Pace.Vars`, the same variables in every stage of descent.

`scalar` is a four-site polynomial tensor carrying this register with
the choice of operation at B. `Bundle.tensor` is an auxiliary tensor
**without** variables. One such bundle is available for each step of
descent; think of it as a dormant package, containing slow clocks on
a simplex and some free labels/wires.

Crucially these are raw resources: they do not specify a final external
format or local restrictions. Actual tensor terms can then be built by
taking their products, tensoring passive wires (or other already-bounded
tensors), and restricting by local maps.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Pace

/-! ## Indices -/

/-- Simplex of slow-clock monomial indices. -/
@[ext] structure Simplex (d : Type) [Fintype d] (n : ℕ) where
  val : d → ℕ
  bound : ∑ j, val j ≤ n

namespace Simplex

variable {d : Type} [Fintype d] {n : ℕ}

theorem le (x : Simplex d n) (j) : x.val j ≤ n := by
  apply le_trans _ x.bound
  exact Finset.single_le_sum (f := x.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

instance instFintype : Fintype (Simplex d n) := by
  classical
  let f (x : Simplex d n) (j : d) : Fin (n+1) := ⟨x.val j, Nat.lt_succ_of_le (x.le j)⟩
  exact Fintype.ofInjective f fun x y h =>
    Simplex.ext (funext fun j => congrArg Fin.val (congrFun h j))

end Simplex

/-- Orders (divided derivative, multiplication), constrained in
differential order and in amount of degree increase. -/
@[ext] structure Orders (growth extra : ℕ) where
  deriv : ℕ
  mul : ℕ
  deriv_le : deriv ≤ growth
  mul_le : mul ≤ deriv + extra

namespace Orders
variable {g e : ℕ}

def bound : Orders g e ↪ Fin (g+1) × Fin (g+e+1) where
  toFun t :=
    (⟨t.deriv, Nat.lt_succ_of_le t.deriv_le⟩,
     ⟨t.mul, Nat.lt_succ_of_le (t.mul_le.trans (Nat.add_le_add_right t.deriv_le e))⟩)
  inj' _ _ h :=
    Orders.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)

instance instFintype : Fintype (Orders g e) := by
  classical
  exact Fintype.ofInjective _ Orders.bound.injective

end Orders

/-! ## Scalar register -/

def pascal {R : Type} [CommSemiring R] (x : R) (k i : ℕ) : R :=
  (i.choose k : R) * x ^ (i-k)

/-- Coefficient of u^k in u^b ∂^[a] (u+x)^i. -/
def op {R : Type} [CommSemiring R] (x : R) (a b k i : ℕ) : R :=
  if b ≤ k then
    ((k-b+a).choose a : R) * pascal x (k-b+a) i
  else 0

variable {L : ℕ}

def extra (p : Pace L) (i : Samples L) : ℕ :=
  p.D i / 2 ^ (L ^ 2)

def growth (p : Pace L) (s : ℕ) (i : Samples L) : ℕ :=
  extra p i + s * (p.D i / (2 ^ (L ^ 2)) ^ 2)

def Dplus (p : Pace L) (i : Samples L) : ℕ :=
  p.D i + extra p i

abbrev Cells (L : ℕ) := Fin (m L)

/-- Offset vector for one cell. -/
abbrev Offset (L s : ℕ) :=
  Lane L → ↥(Set.Icc (-(K L s : ℤ)) (K L s : ℤ))

abbrev CellOps (p : Pace L) (s : ℕ) :=
  Offset L s × (∀ i : Samples L, Orders (growth p s i) (extra p i))

abbrev scalarShape (p : Pace L) (s : ℕ) : Shape where
  W := Unit
  A := Cells L → ∀ i, Fin (p.D i)
  B := Cells L → CellOps p s
  C := Cells L → ∀ i, Fin (Dplus p i)

def step {R : Type} [CommRing R] {s : ℕ} (x : Vars L → R)
    (z : Offset L s) (i : Samples L) : R :=
  ∑ l, ((z l).val : R) * x (l, i)

/-- Scalar register over arbitrary coefficients. -/
def scalarAt {R : Type} [CommRing R] (p : Pace L) (s : ℕ) (x : Vars L → R)
    (e : (scalarShape p s).Idx) : R :=
  let input := e.2.1
  let off := fun c => (e.2.2.1 c).1
  let ord := fun c => (e.2.2.1 c).2
  let output := e.2.2.2
  ∏ c : Cells L, ∏ i : Samples L,
    op (step x (off c) i) (ord c i).deriv (ord c i).mul
      (output c i).val (input c i).val

/-- The polynomial version. -/
def scalar (p : Pace L) (s : ℕ) : (scalarShape p s).Idx → MvPolynomial (Vars L) ℂ :=
  scalarAt p s MvPolynomial.X

/-! ## Slow clock and bundles -/

def slowLen (p : Pace L) (i : Samples L) : ℕ :=
  m L ^ 100 * p.D i

def slowGrowth (p : Pace L) (i : Samples L) : ℕ :=
  slowLen p i / (2 ^ (L ^ 2)) ^ 5

abbrev SlowMono (p : Pace L) (d : Type) [Fintype d] :=
  ∀ i : Samples L, Simplex d (slowLen p i)

abbrev SlowOps (p : Pace L) (d : Type) [Fintype d] :=
  ∀ i : Samples L, Simplex d (slowGrowth p i) × Simplex d (slowGrowth p i)

def slow {R : Type} [CommSemiring R] {p : Pace L} {d : Type} [Fintype d]
    (b : SlowOps p d) (k i : SlowMono p d) : R :=
  ∏ s : Samples L, ∏ j : d, op 0 ((b s).1.val j) ((b s).2.val j) ((k s).val j) ((i s).val j)

/-- Bundle metadata (two free label types). -/
structure Bundle where
  A : Type
  W : Type
  [finA : Fintype A]
  [finW : Fintype W]
  [neA : Nonempty A]
  [neW : Nonempty W]

namespace Bundle
attribute [instance] finA finW neA neW

def Small (b : Bundle) (p : Pace L) : Prop :=
  (Fintype.card b.A : ℝ) * Fintype.card b.W ≤ Real.exp (p.light / 100)

variable (b : Bundle) (p : Pace L) (d : Type) [Fintype d]

abbrev shape : Shape where
  W := b.W
  A := SlowMono p d × b.A
  B := SlowOps p d × b.A × b.A
  C := SlowMono p d × b.A × b.W

open Classical in
/-- Payload: A–B label and B–C label. Through: W–C label. Plus slow clocks. -/
def tensorOver (R : Type) [CommSemiring R] (e : (b.shape p d).Idx) : R :=
  let i := e.2.1
  let a := e.2.2.1
  let k := e.2.2.2
  if i.2 = a.2.1 ∧ a.2.2 = k.2.1 ∧ e.1 = k.2.2 then slow a.1 k.1 i.1 else 0

def tensor : (b.shape p d).Idx → ℂ :=
  b.tensorOver p d ℂ

end Bundle
end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Exchange
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exchange interface

Counterpart of paper 6 §i16. The central specification here is
`AdmitsSwap`, for one high and a family of low charts (constant
matrices, repeated across the samples). All its high and low models
are given **in base coordinates** as are all norms and errors.

Exchange acts on

* the active clock mask,
* a **slot**: (payload, buffer) × (coarse, carrier).

The position at which to take a gauge consists only of payload and
coarse coordinates. Exchange is to swap payload with carrier at high,
in the gauge frame and up to small faults. A displacement of payload
afterwards can give a desired scalar translation at high, while at low
the same displacement gives *some* affordable scalar translation.

We thus allow nonzero moves even at low. In return the low model for
the exchange itself can be cleaner: in the gauge frame just a filtered
operator (blockwise on the clocks), plus thin rank loss.
-/

section
noncomputable section

set_option maxSynthPendingDepth 4

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open scoped Matrix

namespace Bridge

open Pace Seed

open scoped Kronecker

/-! ## Matrix tools -/

section
variable {m n v k l h R S : Type*}

/-- Take a block by fixing the second component in both row and column. -/
def cut (A : Matrix (m × k) (n × l) R) (i : k) (j : l) : Matrix m n R :=
  A.submatrix (·, i) (·, j)

@[simp] theorem cut_apply (A : Matrix (m × k) (n × l) R) (i j x y) :
    cut A i j x y = A (x, i) (y, j) := rfl

end

section
variable {m n k l R S : Type} {r s : ℝ}

/-- Factor-rank bound (used over polynomial rings as well as fields). -/
def Factors [Semiring R] (r : ℝ) (A : Matrix m n R) : Prop :=
  ∃ (d : Type) (_ : Fintype d), (Fintype.card d : ℝ) ≤ r ∧
    ∃ (U : Matrix m d R) (V : Matrix d n R), U * V = A

end

/-! ## Arithmetic gate height -/

/-! ## Parameters -/

variable {L : ℕ}

/-- Length of the loop buffer. -/
def M (p : Pace L) : ℕ := ⌊lam L ^ 20 * (p.N : ℝ)⌋₊

abbrev Buffer (p : Pace L) := Fin (M p)

abbrev StageClock (L : ℕ) (Y : Type) := Clock (Samples L) (Cells L) Y

/-- Mask on the input side of the bend (in particular, used during exchange).
Slow-clock total plus enough allowance for all scalar cells. -/
def aMask (p : Pace L) (Y : Type) : StageClock L Y where
  scalar i := p.D i - 1
  total i := slowLen p i + m L * p.D i

/-- Mask on the output side of the bend. -/
def cMask (p : Pace L) (Y : Type) : StageClock L Y where
  scalar i := Dplus p i - 1
  total i := slowLen p i + 3 * m L * p.D i

/-- Additional filtration budget in the low model of the exchange. -/
def added (p : Pace L) (i : Samples L) : ℕ := ⌊lam L ^ 4 * (p.D i : ℝ)⌋₊

def gateBudget (p : Pace L) : ℝ := lam L ^ 6 * (p.N : ℝ)

def gateError (p : Pace L) : ℝ := Real.exp (-((m L : ℝ) ^ 30 * p.N))

abbrev Poly (L : ℕ) := MvPolynomial (Vars L) ℂ

/-- Offset box for boosted lanes. -/
abbrev Jump (L s : ℕ) (n : Type) :=
  Cells L → n → ↥(Set.Icc (-(K L s : ℤ)) (K L s : ℤ))

open MvPolynomial in
/-- Scalar shift vector from a boosted offset, expressed in base coordinates. -/
def vector {n Y : Type} [Fintype n] (e : n ↪ Lane L) (T : Matrix n n ℂ)
    {s : ℕ} (z : Jump L s n) :
    Clock.Alphabet (Samples L) (Cells L) Y → Poly L
  | (.inl c, i) => ∑ j, ((z c j).val : Poly L) * ∑ l, C (T j l) * X (e l, i)
  | (.inr _, _) => 0

/-! ## Positions and slot labels -/

/-- Data chosen at fixed stage, before sending sample sizes to infinity. -/
structure Tiles where
  P : Type -- payload (also carrier)
  D : Type -- coarse label
  Start : Type
  [finP : Fintype P]
  [finD : Fintype D]
  [finStart : Fintype Start]
  [decP : DecidableEq P]
  [decD : DecidableEq D]
  [neD : Nonempty D]
  [neStart : Nonempty Start]
  start : Start ↪ P
  score : P → ℂ
  inj : Function.Injective (score ∘ start)

namespace Tiles

attribute [instance] finP finD finStart decP decD neD neStart

variable (t : Tiles)

instance instNonemptyP : Nonempty t.P := Nonempty.map t.start inferInstance

structure Good (L : ℕ) : Prop where
  payload : Fintype.card t.P ≤ 2 ^ H L
  coarse : Fintype.card t.D ≤ 2 ^ (m L * L ^ 40)
  full : (Fintype.card t.P : ℝ) ≤ (Fintype.card t.Start : ℝ) * (1 + lam L ^ 50)

abbrev Pos := t.P × t.D

abbrev Track := t.D × t.P

variable (p : Pace L)

abbrev Head := t.P × Buffer p

abbrev Slot := t.Head p × t.Track

abbrev GateIdx (Y : Type) := (aMask p Y).Idx × t.Slot p

variable {p} in
def pos (x : t.Slot p) : t.Pos := (x.1.1, x.2.1)

def swap : Equiv.Perm (t.Slot p) where
  toFun x := ((x.2.2, x.1.2), x.2.1, x.1.1)
  invFun x := ((x.2.2, x.1.2), x.2.1, x.1.1)

def swapMat (R : Type*) [Zero R] [One R] : Matrix (t.Slot p) (t.Slot p) R :=
  (1 : Matrix (t.Slot p) (t.Slot p) R).submatrix id (t.swap p)

end Tiles

/-! ## Exchange specification -/

open Filter

end Bridge
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MatrixApprox_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approximation modulo low rank: shared definitions

`Near r h A B` means the matrices over a normed field differ by
a sum of a matrix of rank at most `r` and a matrix with entries of
norm at most `exp h`. No norm bound on the low rank part is required.

Absolute rather than relative rank; natural logs throughout. Keep
track that a sum over `d` terms may cost `Real.log d` in norm.

`Coord m n K` packages a change of coordinates from `n` to `m`.
`piKronecker` is the finite family variant of the Kronecker product.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

variable {m n K : Type*}

/-- A change of coordinates carrying columns indexed by `n` to columns indexed by `m`. -/
structure Coord (m n K : Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat : Matrix m n K
  inv : Matrix n m K
  mat_inv [DecidableEq m] : mat * inv = 1
  inv_mat [DecidableEq n] : inv * mat = 1

namespace Coord
variable {p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Semiring K]

attribute [simp] mat_inv inv_mat

/-- Inverse change of coordinates. -/
def symm (G : Coord m n K) : Coord n m K where
  mat := G.inv
  inv := G.mat
  mat_inv := G.inv_mat
  inv_mat := G.mat_inv

/-- Change coordinates on the output and input of a linear map. -/
def change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) : Matrix m p K :=
  G.mat * A * H.inv

end Coord

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Amp
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amplification deck

Amplify fault suppression at high (paper 6 §i17). We use many
tracks (through-wires), but we share the same head (payload and
buffer) for all of them. A summand of the bridge protocol has one
active track; its exchange uses *only* the head and this track, besides
the clocks. Its postprocessing can use all the tracks.

Here we work without the clocks.

* Moment code on all tracks at once.
* Operators on the deck = head × all tracks.
* Given a faulty swap matrix and a desired deck operator, express
  this operator, up to a remainder of high order in the faults, by a
  sum, over active tracks, of
  (swap) × (postprocessing) × (faulty swap).
  If the desired operator acts by specified moves on the tracks,
  the postprocessing obeys those moves on the **position** for the
  active track (so here it is the payload that moves).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed
open scoped Matrix Kronecker

/-! ## The through-wires -/

def spare (L : ℕ) : ℕ := (2 ^ (L ^ 2)) ^ 30

def copies (L : ℕ) : ℕ := spare L + 1

abbrev Rep (L : ℕ) := Fin (copies L)

variable {L : ℕ}

namespace Tiles
variable (t : Tiles)

abbrev Tracks (L : ℕ) := Rep L → t.Track
abbrev Origins (L : ℕ) := Rep L → t.D × t.Start

abbrev wire (L : ℕ) := Fintype.card (t.Origins L)
abbrev Code (L : ℕ) := Fin (t.wire L)
abbrev Rest (L : ℕ) := Fin (spare L) → t.Track
abbrev Deck (p : Pace L) := t.Head p × t.Tracks L

abbrev bundle (p : Pace L) [NeZero (M p)] : Bundle where
  A := t.Head p
  W := t.Code L

/-! ## The active track -/

/-! ## Telescope -/

/-! ## Targeting a matrix unit while moving all tracks -/

end Tiles
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Joint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint clocks on the bend

On the high side of the bridge we must implement a given choice
of scalar and slow-clock operator. We pack both into a joint clock,
forming the desired operator by a Weyl term after translation.

At low, resulting joint operators between particular gauge frames
must be realizable using a resource: the **next** scalar seed,
and some slow-clock space (only slightly larger than the original).
The linear condition `Covered` will let us check such realizability.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Clock Filter MvPolynomial

/-! ## Packing clocks -/

variable {L : ℕ}

section
variable (p : Pace L) (Y : Type)

abbrev Key (s : ℕ) := (scalarShape p s).B
end

/-! ## Splitting the translations -/

/-! ## Bend orders -/

/-! ## Recovering with the next scalar register -/

/-! ## Local gauge alignment

We pay a fixed toll for unboosted lanes in any embedded protocol.
After this translation apply a filtered operator, ending the bend on
the output mask. Express this transition `cross` between the gauge
frames selected before and after the move.

At high, the filtered operator is chosen to recover the target
exactly between frames. At low we only need filteredness and obtain
coverage, including the extra operator from low exchange.
-/

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Layout
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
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
theorem rel_map (f : S → S') (t : S') (x y : X) :
    (L.map f).rel t x y ↔ ∀ s, f s = t → L.rel s x y := Iff.rfl

/-- A function depending only on the site `s`. -/
def At (s : S) (f : X → K) : Prop :=
  ∀ x y, L.rel s x y → f x = f y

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

/-! ## Shared labels -/

open Classical

def wire (X K : Type) [Zero K] [One K] : X × X → K :=
  fun p => if p.1 = p.2 then 1 else 0

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Price
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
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

structure Wires (S : Type) where
  E : Type
  [finE : Fintype E]
  src : E → S
  dst : E → S
  alphabet : E → Type
  [finA : ∀ i, Fintype (alphabet i)]
  [nonempty : ∀ i, Nonempty (alphabet i)]

attribute [instance] Wires.finE Wires.finA Wires.nonempty

namespace Wires

variable (W : Wires S)

abbrev Index := ∀ i, W.alphabet i × W.alphabet i

def layout : Layout S W.Index :=
  Layout.pi fun i => Layout.wire (W.src i) (W.dst i) (W.alphabet i)

def tensor (K : Type) [CommSemiring K] : W.Index → K :=
  tpi fun i => wire (W.alphabet i) K

def cost [Dist S] : ℝ :=
  ∑ i, dist (W.src i) (W.dst i) * bits (W.alphabet i)

end Wires

variable [Dist S]

/-- Exact restriction of wires costing at most `p`. -/
def Supply (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∃ W : Wires S, W.cost ≤ p ∧ W.layout.Res (W.tensor ℂ) L T

/-- Short sum of exact supplies; `r` is the log-cardinality budget (bits). -/
def ShortSupply (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → X → ℂ),
    (Fintype.card I : ℝ) ≤ (2 : ℝ)^r ∧ (∀ i, Supply L (U i) p) ∧ T = ∑ i, U i

/-- Tensor price upper bound, via asymptotic supply. -/
def TP (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ShortSupply (L.pow n) (tpow T n) ((p + ε) * n) (ε * n)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_ShapePrice
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The four sites and pricing language in P6

We use a bent triangle as in §i7. Here we take BC and WB a little
longer; this helps an optional move involving a catalyst, to get a
particularly simple equality-label target whose price is the full
gathering cost.

Also in this file: degeneration (ordinary closure of restrictions),
and size & price conditions used in the seed proofs.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Shape

open OAI.NumberTheory.Transcendence.Tensor (bits Plane Layout TP )

/-! ## The four sites -/

def angleBudget (L : ℕ) := min (Pace.bend L) 1

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

def aX (L : ℕ) := (401 - (21 - angleBudget L)^2) / 40

def siteA (L : ℕ) : Plane :=
  point (aX L) (Real.sqrt (1 - aX L ^ 2))

def siteW : Plane := point (-20) 0
def siteB : Plane := point 0 0
def siteC : Plane := point 20 0

/-! ## Degeneration -/

variable {X Y Z X' Y' : Shape} {I : Type}

variable {T : X.Idx → ℂ} {U : Y.Idx → ℂ} {V : Z.Idx → ℂ}

variable [Fintype I] [DecidableEq I] {D D' : I → Shape}

/-! ## Price and resource conditions -/

def layout (L : ℕ) (X : Shape) : Layout Plane X.Idx :=
  (Layout.atom siteW X.W).prod <| (Layout.atom (siteA L) X.A).prod <|
    (Layout.atom siteB X.B).prod (Layout.atom siteC X.C)

/-- Price bound. -/
def Price (L : ℕ) (T : X.Idx → ℂ) (cost : ℝ) : Prop :=
  TP (layout L X) T cost

/-- Cost of transporting every leg to B. -/
def gather (X : Shape) : ℝ :=
  20 * bits X.W + bits X.A + 20 * bits X.C

/-- A resource with controlled size of the format and of the entries,
integral, and with an upper bound for its price. -/
structure Passive (L : ℕ) (T : X.Idx → ℂ) (size cost : ℝ) : Prop where
  card : (Fintype.card X.Idx : ℝ) ≤ Real.exp size
  norm (x) : ‖T x‖ ≤ Real.exp size
  integer (x) : T x ∈ (⊥ : Subring ℂ)
  price : Price L T cost

/-! ## Layout basics -/

/-! ## Four-wire mesh -/

section
variable (WA WB AB BC : Type) [Fintype WA] [Fintype WB] [Fintype AB] [Fintype BC]

abbrev mesh : Shape where
  W := WA × WB
  A := WA × AB
  B := AB × WB × BC
  C := BC

open Classical in
def meshTensorOver (R : Type) [Zero R] [One R] (x : (mesh WA WB AB BC).Idx) : R :=
  if x.1.1 = x.2.1.1 ∧ x.1.2 = x.2.2.1.2.1 ∧ x.2.1.2 = x.2.2.1.1 ∧ x.2.2.1.2.2 = x.2.2.2
    then 1 else 0

def meshTensor : (mesh WA WB AB BC).Idx → ℂ :=
  meshTensorOver WA WB AB BC ℂ

end

end OAI.NumberTheory.Transcendence.CurvePeriods.Shape
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Spec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bridge interface on raw stock

The stock here consists of a single scalar register with one dormant
bundle, not yet restricted and not tensored with other resources.
`BridgeStep` deforms it and requests arithmetic approximations on
the unit circle. For low models of the approximations:

* part of the stock is "cashed in", retaining only a passive resource,
  with a large saving on the price;
* part remains active, realized using the next scalar register and a
  budgeted passive resource.

Everything is stated in base variables. Thus on either side of the
bridge the scalar register must be transformed by its chart.

This is our variant of the Bridge Lemma (§i12, i17–18) adapted to
the dual obstruction approach and our descent organization.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Filter Pace Seed Shape

variable {L : ℕ} {n τ : Type} [Fintype n]

section
variable (p : Pace L) (s : ℕ) (Y : Type) [Fintype Y] (b : Bundle)

abbrev stockShape : Shape := (scalarShape p s).prod (b.shape p Y)

def stock : (stockShape p s Y b).Idx → MvPolynomial (Vars L) ℂ :=
  tmul (scalar p s) (MvPolynomial.C ∘ b.tensor p Y)

def regularCost : ℝ :=
  (b.shape p Y).gather + (L : ℝ) ^ 10

def thinCost : ℝ :=
  (b.shape p Y).gather + (scalarShape p s).gather - R L

variable (e : n ↪ Lane L)

/-- Low model after spending the dormant bundle. Both restrictions are
over the polynomial ring. -/
def LowModel (T : Matrix n n ℂ)
    (X : (stockShape p s Y b).Idx → MvPolynomial (Vars L) ℂ) : Prop :=
  ∃ reg thin, X = reg + thin ∧
    (∃ (S : Shape) (f : S.Idx → ℂ), Passive L f p.light (regularCost p Y b) ∧
      Res (tmul (pump e (fun _ ↦ T) ∘ scalar p (s + 1)) (MvPolynomial.C ∘ f)) reg) ∧
    (∃ (S : Shape) (f : S.Idx → ℂ), Passive L f p.light (thinCost p s Y b) ∧
      Res (MvPolynomial.C ∘ f) thin)

end

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_Einstein_Certificates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certificates for the `einstein` tactic

We elaborate a contraction (iterated sums, multiplications, etc.) to a
variable-assignment combinatorics. A world is a valid assignment — satisfying
all filters, deltas, etc. `Rep` asserts that the contraction equals the total
weight of this finite world type. It composes easily; the types are finite by
construction, not requiring inference of any new finite instances in the tactic.

To compare two contractions, it suffices to build a weight-preserving bijection.
`certify` uses the following certificate format. We parameterize the graph of
the bijection, via its universal quantifier `G`. Provide maps assigning the
other world, with correctness w.r.t. `G`, and computation rules on the graph
to ensure they are inverses. Provide also weight equality on the graph.

This is designed for `G p = (∀ parameters, conditions → p (worldL ...) (worldR ...))`
where the maps are defined via dependent pattern matching with definitional
computation rule.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.Einstein

universe u v w

variable (R : Type u) [CommSemiring R]

/-- A chosen partner of `a`, satisfying the graph condition. -/
structure RightPartner (X : Type v) (Y : Type w) (G : (X → Y → Prop) → Prop) (a : X) where
  b : Y
  spec : ∀ p, G p → p a b

structure LeftPartner (X : Type v) (Y : Type w) (G : (X → Y → Prop) → Prop) (b : Y) where
  a : X
  spec : ∀ p, G p → p a b

/-- Opposite-orientation analogue of Eq.rec. -/
def recLeft (A : Sort v) (a : A) (motive : (b : A) → b = a → Sort u) (h : motive a rfl)
    (b : A) (e : b = a) : motive b e :=
  Eq.rec (motive := fun x h => motive x h.symm) h e.symm

end OAI.NumberTheory.Transcendence.Shared.Einstein
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Recovery
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Paying for low-side recovery

Two protocols as tensor restrictions:

* When using a regular low gate, between the gauge frames the whole
  central part of the computation is obtained using the next scalar
  register. We need passive wires in addition; in particular, to let
  the input see its position, a coarse label for the active track
  takes a detour (W–A–B).
* When using a rank loss term, we send even the carrier for this track
  on that detour. Now the gate itself can be executed at the input,
  up to factoring, so this time our A–B wire is thin.

Both price estimates and asymptotics will be handled separately.
Here we check shapes and the tensor algebra.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

set_option maxSynthPendingDepth 4
open Pace Seed MvPolynomial Tiles
open scoped Matrix Kronecker

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y n : Type} [Fintype Y] [DecidableEq Y]
variable [Fintype n] {e : n ↪ Lane L} {s : ℕ} {hi : Matrix n n ℂ}

open Shape

/-! ## Paying for a sum with broadcast from B -/

def broadcast (J : Type) [Fintype J] : (mesh Unit J J J).Idx → ℂ :=
  meshTensor Unit J J J

@[reducible] noncomputable def ec20782_2128_1_0 :
    OAI.NumberTheory.Transcendence.CurvePeriods.Shape → Type → Type :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X)

@[reducible] noncomputable def ec20782_2128_1_1 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → {β : Type} → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → β → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) β :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @Prod.mk (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X)

@[reducible] noncomputable def ec20782_2128_1_2 :
    (J : Type) → J → J → Prod J J :=
  fun (J : Type) ↦ @Prod.mk J J

@[reducible] noncomputable def ec20782_2128_1_3 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → {β : Type} → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) β → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X)

@[reducible] noncomputable def ec20782_2128_1_6 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → {β : Type} → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → β → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) β :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @Prod.mk (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X)

@[reducible] noncomputable def ec20782_2128_1_7 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → {β : Type} → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → β → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) β :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @Prod.mk (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X)

@[reducible] noncomputable def ec20782_2128_1_8 :
    (J : Type) → Prod J J → J :=
  fun (J : Type) ↦ @Prod.snd J J

@[reducible] noncomputable def ec20782_2128_1_10 :
    OAI.NumberTheory.Transcendence.CurvePeriods.Shape → Type → Type :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X)

@[reducible] noncomputable def ec20782_2128_1_12 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → {β : Type} → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) β → β :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X)

@[reducible] noncomputable def ec20782_2128_1_14 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → {β : Type} → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) β → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X)

@[reducible] noncomputable def ec20782_2128_1_15 :
    (J : Type) → Prod J J → J :=
  fun (J : Type) ↦ @Prod.fst J J

@[reducible] noncomputable def ec20782_2128_1_16 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → {β : Type} → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) β → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X)

@[reducible] noncomputable def ec20782_2128_1_18 :
    (J : Type) → Prod Unit J → J :=
  fun (J : Type) ↦ @Prod.snd Unit J

@[reducible] noncomputable def ec20782_2128_1_20 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → {β : Type} → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) β → β :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X)

@[reducible] noncomputable def ec20782_2128_1_21 :
    (P : Type) → CommSemiring P → Semiring P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ @CommSemiring.toSemiring P ec_h0

@[reducible] noncomputable def ec20782_2128_1_22 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → {β : Type} → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) β → β :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X)

@[reducible] noncomputable def ec20782_2128_1_23 :
    Type → Type :=
  Prod (Prod Unit Unit)

@[reducible] noncomputable def ec20782_2128_1_24 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ @Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J

@[reducible] noncomputable def ec20782_2128_1_25 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C Z → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local.c X Z P

@[reducible] noncomputable def ec20782_2128_1_26 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A Z → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local.a X Z P

@[reducible] noncomputable def ec20782_2128_1_27 :
    {β : Type} → Prod (Prod Unit Unit) β → β :=
  @Prod.snd (Prod Unit Unit)

@[reducible] noncomputable def ec20782_2128_1_28 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W Z → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local.w X Z P

@[reducible] noncomputable def ec20782_2128_1_30 :
    {β : Type} → Prod (Prod Unit Unit) β → Prod Unit Unit :=
  @Prod.fst (Prod Unit Unit)

@[reducible] noncomputable def ec20782_2128_1_31 :
    {β : Type} → Prod Unit Unit → β → Prod (Prod Unit Unit) β :=
  @Prod.mk (Prod Unit Unit)

@[reducible] noncomputable def ec20782_2128_1_32 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B Z → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local.b X Z P

@[reducible] noncomputable def ec20782_2128_1_33 :
    (J : Type) → J → Prod Unit J :=
  fun (J : Type) ↦ @Prod.mk Unit J PUnit.unit

@[reducible] noncomputable def ec20782_2128_1_34 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ @Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J

@[reducible] noncomputable def ec20782_2128_1_35 :
    (J : Type) → J → Prod J J → Prod J (Prod J J) :=
  fun (J : Type) ↦ @Prod.mk J (Prod J J)

@[reducible] noncomputable def ec20782_2128_1_36 :
    (J : Type) → Prod J (Prod J J) → J :=
  fun (J : Type) ↦ @Prod.fst J (Prod J J)

@[reducible] noncomputable def ec20782_2128_1_37 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @ec20782_2128_1_16 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)

@[reducible] noncomputable def ec20782_2128_1_38 :
    Prod Unit Unit :=
  @Prod.mk Unit Unit Unit.unit Unit.unit

@[reducible] noncomputable def ec20782_2128_1_39 :
    (P : Type) → CommSemiring P → AddCommMonoid P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ @Semiring.toAddCommMonoid P (ec20782_2128_1_21 P ec_h0)

@[reducible] noncomputable def ec20782_2128_1_40 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @ec20782_2128_1_12 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)

@[reducible] noncomputable def ec20782_2128_1_41 :
    (J : Type) → Prod J (Prod J J) → Prod J J :=
  fun (J : Type) ↦ @Prod.snd J (Prod J J)

@[reducible] noncomputable def ec20782_2128_1_42 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @ec20782_2128_1_1 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)

@[reducible] noncomputable def ec20782_2128_1_43 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ @ec20782_2128_1_3 X (Prod Unit J)

@[reducible] noncomputable def ec20782_2128_1_44 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (Prod Unit J) → Prod Unit J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ @ec20782_2128_1_22 X (Prod Unit J)

@[reducible] noncomputable def ec20782_2128_1_46 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (Prod Unit J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ @ec20782_2128_1_14 X (Prod Unit J)

@[reducible] noncomputable def ec20782_2128_1_47 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J) → Prod Unit J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ @ec20782_2128_1_20 X (Prod Unit J)

@[reducible] noncomputable def ec20782_2128_1_48 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @ec20782_2128_1_14 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X))

@[reducible] noncomputable def ec20782_2128_1_49 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (Prod J (Prod J J)) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ @ec20782_2128_1_16 X (Prod J (Prod J J))

@[reducible] noncomputable def ec20782_2128_1_50 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (Prod J (Prod J J)) → Prod J (Prod J J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ @ec20782_2128_1_12 X (Prod J (Prod J J))

@[reducible] noncomputable def ec20782_2128_1_51 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)) → ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @ec20782_2128_1_22 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X))

@[reducible] noncomputable def ec20782_2128_1_52 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @ec20782_2128_1_7 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X))

@[reducible] noncomputable def ec20782_2128_1_53 :
    (J : Type) → Fintype J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape :=
  fun (J : Type) (ec_h1 : Fintype J) ↦ @OAI.NumberTheory.Transcendence.CurvePeriods.Shape.mesh Unit J J J PUnit.fintype ec_h1 ec_h1 ec_h1

@[reducible] noncomputable def ec20782_2128_1_54 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (ec20782_2128_1_10 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X))) → ec20782_2128_1_10 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @ec20782_2128_1_20 X (ec20782_2128_1_10 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)))

@[reducible] noncomputable def ec20782_2128_1_55 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → Type :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ Prod Unit (Prod (ec20782_2128_1_23 Unit) Unit)

@[reducible] noncomputable def ec20782_2128_1_56 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → ec20782_2128_1_10 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (ec20782_2128_1_10 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @ec20782_2128_1_6 X (ec20782_2128_1_10 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)))

@[reducible] noncomputable def ec20782_2128_1_57 :
    OAI.NumberTheory.Transcendence.CurvePeriods.Shape → (J : Type) → Fintype J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ OAI.NumberTheory.Transcendence.CurvePeriods.Shape.prod X (ec20782_2128_1_53 J ec_h1)

@[reducible] noncomputable def ec20782_2128_1_58 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (ec20782_2128_1_10 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X))) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @ec20782_2128_1_3 X (ec20782_2128_1_10 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)))

@[reducible] noncomputable def ec20782_2128_1_59 :
    (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A Z) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B Z) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C Z)) :=
  fun (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ @Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W Z) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A Z) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B Z) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C Z))) x

@[reducible] noncomputable def ec20782_2128_1_60 :
    (P : Type) → CommSemiring P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ @OfNat.ofNat P (nat_lit 0) (@Zero.toOfNat0 P (@MulZeroClass.toZero P (@instMulZeroClassOfSemiring P (ec20782_2128_1_21 P ec_h0))))

@[reducible] noncomputable def ec20782_2128_1_61 :
    (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W Z :=
  fun (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ @Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W Z) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A Z) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B Z) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C Z))) x

@[reducible] noncomputable def ec20782_2128_1_62 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ @ec20782_2128_1_1 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_53 J ec_h1))

@[reducible] noncomputable def ec20782_2128_1_63 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ @ec20782_2128_1_7 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_53 J ec_h1))

@[reducible] noncomputable def ec20782_2128_1_64 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) → ec20782_2128_1_0 X (Prod J (Prod J J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ @Prod.fst (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)

@[reducible] noncomputable def ec20782_2128_1_65 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ @Prod.snd (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)

@[reducible] noncomputable def ec20782_2128_1_66 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ @ec20782_2128_1_6 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_53 J ec_h1))

@[reducible] noncomputable def ec20782_2128_1_67 :
    (P : Type) → CommSemiring P → P → P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ @HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (ec20782_2128_1_21 P ec_h0))))

@[reducible] noncomputable def ec20782_2128_1_68 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ @Prod.mk (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1))

@[reducible] noncomputable def ec20782_2128_1_69 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (fst : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) → ec20782_2128_1_55 X fst → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (ec20782_2128_1_55 X) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @Sigma.mk (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (ec20782_2128_1_55 X)

@[reducible] noncomputable def ec20782_2128_1_70 :
    OAI.NumberTheory.Transcendence.CurvePeriods.Shape → (J : Type) → J → Type :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (c : J) ↦ @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (ec20782_2128_1_55 X)

@[reducible] noncomputable def ec20782_2128_1_71 :
    (P : Type) → CommSemiring P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ @OfNat.ofNat P (nat_lit 1) (@One.toOfNat1 P (@AddMonoidWithOne.toOne P (@AddCommMonoidWithOne.toAddMonoidWithOne P (@NonAssocSemiring.toAddCommMonoidWithOne P (@Semiring.toNonAssocSemiring P (ec20782_2128_1_21 P ec_h0))))))

@[reducible] noncomputable def ec20782_2128_1_72 :
    (P : Type) → CommSemiring P → Unit → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (x : Unit) ↦ ec20782_2128_1_71 P ec_h0

@[reducible] noncomputable def ec20782_2128_1_73 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (fst : J) → ec20782_2128_1_70 X J fst → @Sigma J (ec20782_2128_1_70 X J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ @Sigma.mk J (ec20782_2128_1_70 X J)

@[reducible] noncomputable def ec20782_2128_1_74 :
    (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A Z :=
  fun (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ @Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A Z) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B Z) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C Z)) (ec20782_2128_1_59 Z x)

@[reducible] noncomputable def ec20782_2128_1_75 :
    (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B Z) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C Z) :=
  fun (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ @Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A Z) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B Z) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C Z)) (ec20782_2128_1_59 Z x)

@[reducible] noncomputable def ec20782_2128_1_76 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ @Prod.snd (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J))

@[reducible] noncomputable def ec20782_2128_1_77 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) → ec20782_2128_1_10 X (Prod Unit J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ @Prod.fst (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J))

@[reducible] noncomputable def ec20782_2128_1_78 :
    (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C Z :=
  fun (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ @Prod.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B Z) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C Z) (ec20782_2128_1_75 Z x)

@[reducible] noncomputable def ec20782_2128_1_79 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ @Prod.mk (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))

@[reducible] noncomputable def ec20782_2128_1_80 :
    (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B Z :=
  fun (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ @Prod.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B Z) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C Z) (ec20782_2128_1_75 Z x)

@[reducible] noncomputable def ec20782_2128_1_81 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J)) (Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J))) → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ @Prod.snd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J)) (Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)))

@[reducible] noncomputable def ec20782_2128_1_82 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J)) (Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J))) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ @Prod.fst (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J)) (Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)))

@[reducible] noncomputable def ec20782_2128_1_83 :
    Prod Unit (Prod (ec20782_2128_1_23 Unit) Unit) :=
  @Prod.mk Unit (Prod (ec20782_2128_1_23 Unit) Unit) Unit.unit (@Prod.mk (ec20782_2128_1_23 Unit) Unit (@ec20782_2128_1_31 Unit ec20782_2128_1_38 Unit.unit) Unit.unit)

@[reducible] noncomputable def ec20782_2128_1_84 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → Fintype (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (ec20782_2128_1_10 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) ↦ @instFintypeProd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (ec20782_2128_1_10 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X))) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.finW X) (@instFintypeProd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.finA X) (@instFintypeProd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.finB X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.finC X)))

@[reducible] noncomputable def ec20782_2128_1_85 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ @Prod.mk (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))

@[reducible] noncomputable def ec20782_2128_1_86 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ @Prod.mk (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))))

@[reducible] noncomputable def ec20782_2128_1_87 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → Fintype (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ @instFintypeProd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.finW (ec20782_2128_1_57 X J ec_h1)) (@instFintypeProd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.finA (ec20782_2128_1_57 X J ec_h1)) (@instFintypeProd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.finB (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.finC (ec20782_2128_1_57 X J ec_h1))))

@[reducible] noncomputable def ec20782_2128_1_88 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) ↦ @Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) P (ec20782_2128_1_39 P ec_h0) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (ec20782_2128_1_84 X)) fun (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_67 P ec_h0 (f x_1) (ec20782_2128_1_67 P ec_h0 (ec20782_2128_1_67 P ec_h0 (ec20782_2128_1_67 P ec_h0 (ec20782_2128_1_28 P X Z (F c) (ec20782_2128_1_58 X x_1) (ec20782_2128_1_61 Z x)) (ec20782_2128_1_26 P X Z (F c) (ec20782_2128_1_48 X (ec20782_2128_1_54 X x_1)) (ec20782_2128_1_74 Z x))) (ec20782_2128_1_32 P X Z (F c) (ec20782_2128_1_37 X (ec20782_2128_1_51 X (ec20782_2128_1_54 X x_1))) (ec20782_2128_1_80 Z x))) (ec20782_2128_1_25 P X Z (F c) (ec20782_2128_1_40 X (ec20782_2128_1_51 X (ec20782_2128_1_54 X x_1))) (ec20782_2128_1_78 Z x)))

@[reducible] noncomputable def ec20782_2128_1_89 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (ec20782_2128_1_55 X) → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (p : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (ec20782_2128_1_55 X)) ↦ ec20782_2128_1_67 P ec_h0 (f (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (ec20782_2128_1_55 X) p)) (ec20782_2128_1_67 P ec_h0 (ec20782_2128_1_67 P ec_h0 (ec20782_2128_1_67 P ec_h0 (ec20782_2128_1_28 P X Z (F c) (ec20782_2128_1_58 X (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (ec20782_2128_1_55 X) p)) (ec20782_2128_1_61 Z x)) (ec20782_2128_1_26 P X Z (F c) (ec20782_2128_1_48 X (ec20782_2128_1_54 X (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (ec20782_2128_1_55 X) p))) (ec20782_2128_1_74 Z x))) (ec20782_2128_1_32 P X Z (F c) (ec20782_2128_1_37 X (ec20782_2128_1_51 X (ec20782_2128_1_54 X (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (ec20782_2128_1_55 X) p)))) (ec20782_2128_1_80 Z x))) (ec20782_2128_1_25 P X Z (F c) (ec20782_2128_1_40 X (ec20782_2128_1_51 X (ec20782_2128_1_54 X (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (ec20782_2128_1_55 X) p)))) (ec20782_2128_1_78 Z x)))

@[reducible] noncomputable def ec20782_2128_1_90 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Type :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ Prod (Prod Unit (@Subtype Unit fun (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J x))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x)))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x)))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x)))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x))))))))) (Prod (ec20782_2128_1_23 (@Subtype Unit fun (_z : Unit) ↦ And (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x))))))) (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x))))) (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x))))))))) Unit)

@[reducible] noncomputable def ec20782_2128_1_91 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (fst : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) → ec20782_2128_1_90 X J ec_h1 fst → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ @Sigma.mk (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)

@[reducible] noncomputable def ec20782_2128_1_92 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_67 P ec_h0 (ec20782_2128_1_67 P ec_h0 (f (ec20782_2128_1_56 X (ec20782_2128_1_43 X J (ec20782_2128_1_82 X J x_1)) (ec20782_2128_1_52 X (ec20782_2128_1_46 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x_1))) (ec20782_2128_1_42 X (ec20782_2128_1_49 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))) (ec20782_2128_1_24 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))))) (@ite P (And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J x_1))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x_1)))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))))) (@instDecidableAnd True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J x_1))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x_1)))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))) instDecidableTrue (@instDecidableAnd (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J x_1))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x_1)))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (Classical.propDecidable (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J x_1))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))))) (@instDecidableAnd (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x_1)))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))) (Classical.propDecidable (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x_1)))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))) (Classical.propDecidable (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))))) (ec20782_2128_1_71 P ec_h0) (ec20782_2128_1_60 P ec_h0))) (ec20782_2128_1_67 P ec_h0 (ec20782_2128_1_67 P ec_h0 (ec20782_2128_1_67 P ec_h0 (ec20782_2128_1_28 P X Z (F (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J x_1)))) (ec20782_2128_1_43 X J (ec20782_2128_1_82 X J x_1)) (ec20782_2128_1_61 Z x)) (ec20782_2128_1_26 P X Z (F (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x_1))))) (ec20782_2128_1_46 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x_1))) (ec20782_2128_1_74 Z x))) (@ite P (And (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))) (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))) (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))))) (@instDecidableAnd (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))) (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))) (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))) (Classical.propDecidable (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))))) (Classical.propDecidable (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))) (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))))) (ec20782_2128_1_32 P X Z (F (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (ec20782_2128_1_49 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))) (ec20782_2128_1_80 Z x)) (ec20782_2128_1_60 P ec_h0))) (ec20782_2128_1_25 P X Z (F (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))) (ec20782_2128_1_24 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))) (ec20782_2128_1_78 Z x)))

@[reducible] noncomputable def ec20782_2128_1_93 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) → Prod (Prod Unit (@Subtype Unit fun (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J x))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x)))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x)))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x)))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x))))))))) (Prod (ec20782_2128_1_23 (@Subtype Unit fun (_z : Unit) ↦ And (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x))))))) (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x))))) (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x))))))))) Unit) → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (p : Prod (Prod Unit (@Subtype Unit fun (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J x_1))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x_1)))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))))) (Prod (ec20782_2128_1_23 (@Subtype Unit fun (_z : Unit) ↦ And (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))) (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))) (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))))) Unit)) ↦ ec20782_2128_1_67 P ec_h0 (ec20782_2128_1_67 P ec_h0 (f (ec20782_2128_1_56 X (ec20782_2128_1_43 X J (ec20782_2128_1_82 X J x_1)) (ec20782_2128_1_52 X (ec20782_2128_1_46 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x_1))) (ec20782_2128_1_42 X (ec20782_2128_1_49 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))) (ec20782_2128_1_24 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))))) (ec20782_2128_1_72 P ec_h0 (@Subtype.val Unit (fun (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J x_1))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x_1)))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))))) (@Prod.snd Unit (@Subtype Unit fun (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J x_1))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x_1)))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))))) (@Prod.fst (Prod Unit (@Subtype Unit fun (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J x_1))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x_1)))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))))) (Prod (ec20782_2128_1_23 (@Subtype Unit fun (_z : Unit) ↦ And (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))) (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))) (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))))))) Unit) p))))) (ec20782_2128_1_67 P ec_h0 (ec20782_2128_1_67 P ec_h0 (ec20782_2128_1_67 P ec_h0 (ec20782_2128_1_28 P X Z (F (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J x_1)))) (ec20782_2128_1_43 X J (ec20782_2128_1_82 X J x_1)) (ec20782_2128_1_61 Z x)) (ec20782_2128_1_26 P X Z (F (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x_1))))) (ec20782_2128_1_46 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J x_1))) (ec20782_2128_1_74 Z x))) (ec20782_2128_1_32 P X Z (F (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))))) (ec20782_2128_1_49 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))) (ec20782_2128_1_80 Z x))) (ec20782_2128_1_25 P X Z (F (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1))))) (ec20782_2128_1_24 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J x_1)))) (ec20782_2128_1_78 Z x)))

@[reducible] noncomputable def ec20782_2128_1_95 :
    (J : Type) → J → Prod Unit J :=
  fun (J : Type) (c : J) ↦ ec20782_2128_1_33 J c

@[reducible] noncomputable def ec20782_2128_1_99 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x1 (ec20782_2128_1_95 J c)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x21 (ec20782_2128_1_95 J c)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_68 X J ec_h1 x222 c)))

@[reducible] noncomputable def ec20782_2128_1_100 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_81 X J (ec20782_2128_1_99 X J ec_h1 c x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_101 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_76 X J (ec20782_2128_1_100 X J ec_h1 c x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_102 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → Prod J (Prod J J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_101 X J ec_h1 c x1 x21 x221 x222))

@[reducible] noncomputable def ec20782_2128_1_103 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → Prod J J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_41 J (ec20782_2128_1_102 X J ec_h1 c x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_104 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_36 J (ec20782_2128_1_102 X J ec_h1 c x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_105 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_15 J (ec20782_2128_1_103 X J ec_h1 c x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_106 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_8 J (ec20782_2128_1_103 X J ec_h1 c x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_107 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → J → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ @Eq J (ec20782_2128_1_104 X J ec_h1 c x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_108 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (_z : Unit) ↦ And (ec20782_2128_1_107 X J ec_h1 c x1 x21 x221 x222 (ec20782_2128_1_105 X J ec_h1 c x1 x21 x221 x222)) (ec20782_2128_1_107 X J ec_h1 c x1 x21 x221 x222 (ec20782_2128_1_106 X J ec_h1 c x1 x21 x221 x222))

@[reducible] noncomputable def ec20782_2128_1_109 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_99 X J ec_h1 c x1 x21 x221 x222)))) (ec20782_2128_1_105 X J ec_h1 c x1 x21 x221 x222)) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_100 X J ec_h1 c x1 x21 x221 x222)))) (ec20782_2128_1_104 X J ec_h1 c x1 x21 x221 x222)) (@Eq J (ec20782_2128_1_106 X J ec_h1 c x1 x21 x221 x222) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_101 X J ec_h1 c x1 x21 x221 x222))))))

@[reducible] noncomputable def ec20782_2128_1_111 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_63 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_112 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_79 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_113 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_85 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_114 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_66 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_115 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_68 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_116 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_62 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_117 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_86 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_118 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (@Sigma J (ec20782_2128_1_70 X J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → Prop) → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (rel : @Sigma J (ec20782_2128_1_70 X J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → Prop) ↦ ∀ (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X), rel (ec20782_2128_1_73 X J c (ec20782_2128_1_69 X (ec20782_2128_1_56 X x1 (ec20782_2128_1_52 X x21 (ec20782_2128_1_42 X x221 x222))) ec20782_2128_1_83)) (ec20782_2128_1_91 X J ec_h1 (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c)))) (@Prod.mk (Prod Unit (@Subtype Unit fun (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))))))) (Prod (ec20782_2128_1_23 (@Subtype Unit fun (_z : Unit) ↦ And (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))))) (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))) (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))))))) Unit) (@Prod.mk Unit (@Subtype Unit fun (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c)))))))))))) Unit.unit (@Subtype.mk Unit (fun (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))))) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c)))))))) (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c)))))))))) (@Eq J (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c)))))))))) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c)))))))))))) Unit.unit (@And.intro True (And (@Eq J c c) (And (@Eq J c c) (@Eq J c c))) True.intro (@And.intro (@Eq J c c) (And (@Eq J c c) (@Eq J c c)) (@Eq.refl J c) (@And.intro (@Eq J c c) (@Eq J c c) (@Eq.refl J c) (@Eq.refl J c)))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit fun (_z : Unit) ↦ And (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))))) (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))) (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))))))) Unit (@ec20782_2128_1_31 (@Subtype Unit fun (_z : Unit) ↦ And (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))))) (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))) (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c)))))))))))) ec20782_2128_1_38 (@Subtype.mk Unit (fun (_z : Unit) ↦ And (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))) (ec20782_2128_1_15 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))))) (@Eq J (ec20782_2128_1_36 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c))))))))) (ec20782_2128_1_8 J (ec20782_2128_1_41 J (ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_76 X J (ec20782_2128_1_81 X J (ec20782_2128_1_117 X J ec_h1 (ec20782_2128_1_114 X J ec_h1 x1 (ec20782_2128_1_33 J c)) (ec20782_2128_1_113 X J ec_h1 (ec20782_2128_1_111 X J ec_h1 x21 (ec20782_2128_1_33 J c)) (ec20782_2128_1_112 X J ec_h1 (ec20782_2128_1_116 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_115 X J ec_h1 x222 c)))))))))))) Unit.unit (@And.intro (@Eq J c c) (@Eq J c c) (@Eq.refl J c) (@Eq.refl J c)))) Unit.unit)))

@[reducible] noncomputable def ec20782_2128_1_119 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → Type :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1)

@[reducible] noncomputable def ec20782_2128_1_120 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → {b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)} → (a : @Sigma J (ec20782_2128_1_70 X J)) → (∀ (p : @Sigma J (ec20782_2128_1_70 X J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → Prop), ec20782_2128_1_118 X J ec_h1 p → p a b) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1) b :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.mk (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1)

@[reducible] noncomputable def ec20782_2128_1_121 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → {a : @Sigma J (ec20782_2128_1_70 X J)} → (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) → (∀ (p : @Sigma J (ec20782_2128_1_70 X J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → Prop), ec20782_2128_1_118 X J ec_h1 p → p a b) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1) a :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.mk (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1)

@[reducible] noncomputable def ec20782_2128_1_123 :
    OAI.NumberTheory.Transcendence.CurvePeriods.Shape → (J : Type) → J → Type :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_70 X J

@[reducible] noncomputable def ec20782_2128_1_125 :
    (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C Z :=
  fun (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ ec20782_2128_1_78 Z x

@[reducible] noncomputable def ec20782_2128_1_126 :
    (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B Z :=
  fun (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ ec20782_2128_1_80 Z x

@[reducible] noncomputable def ec20782_2128_1_127 :
    (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A Z :=
  fun (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ ec20782_2128_1_74 Z x

@[reducible] noncomputable def ec20782_2128_1_128 :
    (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W Z :=
  fun (Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ ec20782_2128_1_61 Z x

@[reducible] noncomputable def ec20782_2128_1_130 :
    (P : Type) → CommSemiring P → P → P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_67 P ec_h0

@[reducible] noncomputable def ec20782_2128_1_131 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B Z → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (c : J) ↦ ec20782_2128_1_32 P X Z (F c)

@[reducible] noncomputable def ec20782_2128_1_132 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C Z → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (c : J) ↦ ec20782_2128_1_25 P X Z (F c)

@[reducible] noncomputable def ec20782_2128_1_133 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W Z → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (c : J) ↦ ec20782_2128_1_28 P X Z (F c)

@[reducible] noncomputable def ec20782_2128_1_134 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A Z → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (c : J) ↦ ec20782_2128_1_26 P X Z (F c)

@[reducible] noncomputable def ec20782_2128_1_136 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → ec20782_2128_1_10 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_54 X x

@[reducible] noncomputable def ec20782_2128_1_137 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_51 X (ec20782_2128_1_136 X x)

@[reducible] noncomputable def ec20782_2128_1_138 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_137 X x

@[reducible] noncomputable def ec20782_2128_1_142 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → ec20782_2128_1_10 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_54 X x

@[reducible] noncomputable def ec20782_2128_1_143 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_51 X (ec20782_2128_1_142 X x)

@[reducible] noncomputable def ec20782_2128_1_144 :
    (P : Type) → CommSemiring P → P → P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_130 P ec_h0

@[reducible] noncomputable def ec20782_2128_1_147 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → ec20782_2128_1_10 X (ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_54 X x

@[reducible] noncomputable def ec20782_2128_1_148 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → ec20782_2128_1_0 X (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_51 X (ec20782_2128_1_147 X x)

@[reducible] noncomputable def ec20782_2128_1_149 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_133 P X Z J F c (ec20782_2128_1_58 X x_1) (ec20782_2128_1_128 Z x)

@[reducible] noncomputable def ec20782_2128_1_150 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → Unit → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (x_2 : Unit) ↦ ec20782_2128_1_149 P X Z J F x c x_1

@[reducible] noncomputable def ec20782_2128_1_151 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_134 P X Z J F c (ec20782_2128_1_48 X (ec20782_2128_1_147 X x_1)) (ec20782_2128_1_127 Z x)

@[reducible] noncomputable def ec20782_2128_1_152 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → Unit → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (x_2 : Unit) ↦ ec20782_2128_1_151 P X Z J F x c x_1

@[reducible] noncomputable def ec20782_2128_1_153 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_132 P X Z J F c (ec20782_2128_1_40 X (ec20782_2128_1_148 X x_1)) (ec20782_2128_1_125 Z x)

@[reducible] noncomputable def ec20782_2128_1_154 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_131 P X Z J F c (ec20782_2128_1_37 X (ec20782_2128_1_148 X x_1)) (ec20782_2128_1_126 Z x)

@[reducible] noncomputable def ec20782_2128_1_155 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → Unit → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (x_2 : Unit) ↦ ec20782_2128_1_153 P X Z J F x c x_1

@[reducible] noncomputable def ec20782_2128_1_156 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → Unit → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (x_2 : Unit) ↦ ec20782_2128_1_154 P X Z J F x c x_1

@[reducible] noncomputable def ec20782_2128_1_157 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_144 P ec_h0 (ec20782_2128_1_149 P X Z J F x c x_1) (ec20782_2128_1_151 P X Z J F x c x_1)

@[reducible] noncomputable def ec20782_2128_1_158 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → Prod Unit Unit → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (p : Prod Unit Unit) ↦ ec20782_2128_1_144 P ec_h0 (ec20782_2128_1_150 P X Z J F x c x_1 (@Prod.fst Unit Unit p)) (ec20782_2128_1_152 P X Z J F x c x_1 (@Prod.snd Unit Unit p))

@[reducible] noncomputable def ec20782_2128_1_159 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_144 P ec_h0 (ec20782_2128_1_157 P ec_h0 X Z J F x c x_1) (ec20782_2128_1_154 P X Z J F x c x_1)

@[reducible] noncomputable def ec20782_2128_1_160 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → ec20782_2128_1_23 Unit → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (p : ec20782_2128_1_23 Unit) ↦ ec20782_2128_1_144 P ec_h0 (ec20782_2128_1_158 P ec_h0 X Z J F x c x_1 (@ec20782_2128_1_30 Unit p)) (ec20782_2128_1_156 P X Z J F x c x_1 (@ec20782_2128_1_27 Unit p))

@[reducible] noncomputable def ec20782_2128_1_161 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Type :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_90 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_165 :
    (P : Type) → CommSemiring P → P → P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_67 P ec_h0

@[reducible] noncomputable def ec20782_2128_1_166 :
    (P : Type) → CommSemiring P → Unit → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_72 P ec_h0

@[reducible] noncomputable def ec20782_2128_1_168 :
    (P : Type) → CommSemiring P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_71 P ec_h0

@[reducible] noncomputable def ec20782_2128_1_169 :
    (P : Type) → CommSemiring P → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_60 P ec_h0

@[reducible] noncomputable def ec20782_2128_1_172 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_81 X J x

@[reducible] noncomputable def ec20782_2128_1_173 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_82 X J x

@[reducible] noncomputable def ec20782_2128_1_174 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_43 X J (ec20782_2128_1_173 X J ec_h1 x)

@[reducible] noncomputable def ec20782_2128_1_175 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_76 X J (ec20782_2128_1_172 X J ec_h1 x)

@[reducible] noncomputable def ec20782_2128_1_176 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → ec20782_2128_1_10 X (Prod Unit J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_77 X J (ec20782_2128_1_172 X J ec_h1 x)

@[reducible] noncomputable def ec20782_2128_1_177 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_173 X J ec_h1 x))

@[reducible] noncomputable def ec20782_2128_1_178 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_65 X J (ec20782_2128_1_175 X J ec_h1 x)

@[reducible] noncomputable def ec20782_2128_1_179 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → ec20782_2128_1_0 X (Prod J (Prod J J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_64 X J (ec20782_2128_1_175 X J ec_h1 x)

@[reducible] noncomputable def ec20782_2128_1_180 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_46 X J (ec20782_2128_1_176 X J ec_h1 x)

@[reducible] noncomputable def ec20782_2128_1_181 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_176 X J ec_h1 x))

@[reducible] noncomputable def ec20782_2128_1_182 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Prod J (Prod J J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_50 X J (ec20782_2128_1_179 X J ec_h1 x)

@[reducible] noncomputable def ec20782_2128_1_183 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_34 X J (ec20782_2128_1_178 X J ec_h1 x)

@[reducible] noncomputable def ec20782_2128_1_184 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_24 X J (ec20782_2128_1_178 X J ec_h1 x)

@[reducible] noncomputable def ec20782_2128_1_185 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_49 X J (ec20782_2128_1_179 X J ec_h1 x)

@[reducible] noncomputable def ec20782_2128_1_186 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_36 J (ec20782_2128_1_182 X J ec_h1 x)

@[reducible] noncomputable def ec20782_2128_1_187 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Prod J J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_41 J (ec20782_2128_1_182 X J ec_h1 x)

@[reducible] noncomputable def ec20782_2128_1_188 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_15 J (ec20782_2128_1_187 X J ec_h1 x)

@[reducible] noncomputable def ec20782_2128_1_189 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → J → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ @Eq J (ec20782_2128_1_186 X J ec_h1 x)

@[reducible] noncomputable def ec20782_2128_1_190 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_8 J (ec20782_2128_1_187 X J ec_h1 x)

@[reducible] noncomputable def ec20782_2128_1_191 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_28 P X Z (F (ec20782_2128_1_177 X J ec_h1 x_1)) (ec20782_2128_1_174 X J ec_h1 x_1) (ec20782_2128_1_61 Z x)

@[reducible] noncomputable def ec20782_2128_1_192 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Unit → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (x_2 : Unit) ↦ ec20782_2128_1_191 P X Z J ec_h1 F x x_1

@[reducible] noncomputable def ec20782_2128_1_193 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_26 P X Z (F (ec20782_2128_1_181 X J ec_h1 x_1)) (ec20782_2128_1_180 X J ec_h1 x_1) (ec20782_2128_1_74 Z x)

@[reducible] noncomputable def ec20782_2128_1_194 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Unit → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (x_2 : Unit) ↦ ec20782_2128_1_193 P X Z J ec_h1 F x x_1

@[reducible] noncomputable def ec20782_2128_1_195 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_25 P X Z (F (ec20782_2128_1_183 X J ec_h1 x_1)) (ec20782_2128_1_184 X J ec_h1 x_1) (ec20782_2128_1_78 Z x)

@[reducible] noncomputable def ec20782_2128_1_196 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Unit → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (x_2 : Unit) ↦ ec20782_2128_1_195 P X Z J ec_h1 F x x_1

@[reducible] noncomputable def ec20782_2128_1_197 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_32 P X Z (F (ec20782_2128_1_186 X J ec_h1 x_1)) (ec20782_2128_1_185 X J ec_h1 x_1) (ec20782_2128_1_80 Z x)

@[reducible] noncomputable def ec20782_2128_1_198 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Unit → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (x_2 : Unit) ↦ ec20782_2128_1_197 P X Z J ec_h1 F x x_1

@[reducible] noncomputable def ec20782_2128_1_199 :
    (P : Type) → (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → P :=
  fun (P : Type) (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ f (ec20782_2128_1_56 X (ec20782_2128_1_174 X J ec_h1 x) (ec20782_2128_1_52 X (ec20782_2128_1_180 X J ec_h1 x) (ec20782_2128_1_42 X (ec20782_2128_1_185 X J ec_h1 x) (ec20782_2128_1_184 X J ec_h1 x))))

@[reducible] noncomputable def ec20782_2128_1_200 :
    (P : Type) → (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Unit → P :=
  fun (P : Type) (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (x_1 : Unit) ↦ ec20782_2128_1_199 P X J ec_h1 f x

@[reducible] noncomputable def ec20782_2128_1_201 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_165 P ec_h0 (ec20782_2128_1_191 P X Z J ec_h1 F x x_1) (ec20782_2128_1_193 P X Z J ec_h1 F x x_1)

@[reducible] noncomputable def ec20782_2128_1_202 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Prod Unit Unit → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (p : Prod Unit Unit) ↦ ec20782_2128_1_165 P ec_h0 (ec20782_2128_1_192 P X Z J ec_h1 F x x_1 (@Prod.fst Unit Unit p)) (ec20782_2128_1_194 P X Z J ec_h1 F x x_1 (@Prod.snd Unit Unit p))

@[reducible] noncomputable def ec20782_2128_1_203 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (_z : Unit) ↦ And (ec20782_2128_1_189 X J ec_h1 x (ec20782_2128_1_188 X J ec_h1 x)) (ec20782_2128_1_189 X J ec_h1 x (ec20782_2128_1_190 X J ec_h1 x))

@[reducible] noncomputable def ec20782_2128_1_204 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_177 X J ec_h1 x) (ec20782_2128_1_188 X J ec_h1 x)) (And (@Eq J (ec20782_2128_1_181 X J ec_h1 x) (ec20782_2128_1_186 X J ec_h1 x)) (@Eq J (ec20782_2128_1_190 X J ec_h1 x) (ec20782_2128_1_183 X J ec_h1 x))))

@[reducible] noncomputable def ec20782_2128_1_205 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) → Decidable (And (ec20782_2128_1_189 X J ec_h1 x (ec20782_2128_1_188 X J ec_h1 x)) (ec20782_2128_1_189 X J ec_h1 x (ec20782_2128_1_190 X J ec_h1 x))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ @instDecidableAnd (ec20782_2128_1_189 X J ec_h1 x (ec20782_2128_1_188 X J ec_h1 x)) (ec20782_2128_1_189 X J ec_h1 x (ec20782_2128_1_190 X J ec_h1 x)) (Classical.propDecidable (ec20782_2128_1_189 X J ec_h1 x (ec20782_2128_1_188 X J ec_h1 x))) (Classical.propDecidable (ec20782_2128_1_189 X J ec_h1 x (ec20782_2128_1_190 X J ec_h1 x)))

@[reducible] noncomputable def ec20782_2128_1_206 :
    (P : Type) → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) → @Subtype Unit (ec20782_2128_1_203 X J ec_h1 x) → P :=
  fun (P : Type) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (t : @Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1)) ↦ ec20782_2128_1_198 P X Z J ec_h1 F x x_1 (@Subtype.val Unit (ec20782_2128_1_203 X J ec_h1 x_1) t)

@[reducible] noncomputable def ec20782_2128_1_207 :
    (P : Type) → CommSemiring P → (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) → @Subtype Unit (ec20782_2128_1_204 X J ec_h1 x) → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (t : @Subtype Unit (ec20782_2128_1_204 X J ec_h1 x)) ↦ ec20782_2128_1_166 P ec_h0 (@Subtype.val Unit (ec20782_2128_1_204 X J ec_h1 x) t)

@[reducible] noncomputable def ec20782_2128_1_208 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ @ite P (And (ec20782_2128_1_189 X J ec_h1 x_1 (ec20782_2128_1_188 X J ec_h1 x_1)) (ec20782_2128_1_189 X J ec_h1 x_1 (ec20782_2128_1_190 X J ec_h1 x_1))) (ec20782_2128_1_205 X J ec_h1 x_1) (ec20782_2128_1_197 P X Z J ec_h1 F x x_1) (ec20782_2128_1_169 P ec_h0)

@[reducible] noncomputable def ec20782_2128_1_209 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_165 P ec_h0 (ec20782_2128_1_201 P ec_h0 X Z J ec_h1 F x x_1) (ec20782_2128_1_208 P ec_h0 X Z J ec_h1 F x x_1)

@[reducible] noncomputable def ec20782_2128_1_210 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) → Decidable (And True (And (@Eq J (ec20782_2128_1_177 X J ec_h1 x) (ec20782_2128_1_188 X J ec_h1 x)) (And (@Eq J (ec20782_2128_1_181 X J ec_h1 x) (ec20782_2128_1_186 X J ec_h1 x)) (@Eq J (ec20782_2128_1_190 X J ec_h1 x) (ec20782_2128_1_183 X J ec_h1 x))))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ @instDecidableAnd True (And (@Eq J (ec20782_2128_1_177 X J ec_h1 x) (ec20782_2128_1_188 X J ec_h1 x)) (And (@Eq J (ec20782_2128_1_181 X J ec_h1 x) (ec20782_2128_1_186 X J ec_h1 x)) (@Eq J (ec20782_2128_1_190 X J ec_h1 x) (ec20782_2128_1_183 X J ec_h1 x)))) instDecidableTrue (@instDecidableAnd (@Eq J (ec20782_2128_1_177 X J ec_h1 x) (ec20782_2128_1_188 X J ec_h1 x)) (And (@Eq J (ec20782_2128_1_181 X J ec_h1 x) (ec20782_2128_1_186 X J ec_h1 x)) (@Eq J (ec20782_2128_1_190 X J ec_h1 x) (ec20782_2128_1_183 X J ec_h1 x))) (Classical.propDecidable (@Eq J (ec20782_2128_1_177 X J ec_h1 x) (ec20782_2128_1_188 X J ec_h1 x))) (@instDecidableAnd (@Eq J (ec20782_2128_1_181 X J ec_h1 x) (ec20782_2128_1_186 X J ec_h1 x)) (@Eq J (ec20782_2128_1_190 X J ec_h1 x) (ec20782_2128_1_183 X J ec_h1 x)) (Classical.propDecidable (@Eq J (ec20782_2128_1_181 X J ec_h1 x) (ec20782_2128_1_186 X J ec_h1 x))) (Classical.propDecidable (@Eq J (ec20782_2128_1_190 X J ec_h1 x) (ec20782_2128_1_183 X J ec_h1 x)))))

@[reducible] noncomputable def ec20782_2128_1_211 :
    (P : Type) → CommSemiring P → (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1) → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ @ite P (And True (And (@Eq J (ec20782_2128_1_177 X J ec_h1 x) (ec20782_2128_1_188 X J ec_h1 x)) (And (@Eq J (ec20782_2128_1_181 X J ec_h1 x) (ec20782_2128_1_186 X J ec_h1 x)) (@Eq J (ec20782_2128_1_190 X J ec_h1 x) (ec20782_2128_1_183 X J ec_h1 x))))) (ec20782_2128_1_210 X J ec_h1 x) (ec20782_2128_1_168 P ec_h0) (ec20782_2128_1_169 P ec_h0)

@[reducible] noncomputable def ec20782_2128_1_212 :
    (P : Type) → CommSemiring P → (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z → (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) → ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x)) → P :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (p : ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1))) ↦ ec20782_2128_1_165 P ec_h0 (ec20782_2128_1_202 P ec_h0 X Z J ec_h1 F x x_1 (@ec20782_2128_1_30 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1)) p)) (ec20782_2128_1_206 P X Z J ec_h1 F x x_1 (@ec20782_2128_1_27 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1)) p))

theorem ec20782_2128_1_214 :
    ∀ (J : Type) (c : J), @Eq J c c :=
  fun (J : Type) (c : J) ↦ @Eq.refl J c

@[reducible] noncomputable def ec20782_2128_1_215 :
    (J : Type) → J → Prod Unit J :=
  fun (J : Type) (c : J) ↦ ec20782_2128_1_33 J c

@[reducible] noncomputable def ec20782_2128_1_216 :
    (J : Type) → J → Prop → Prop :=
  fun (J : Type) (c : J) ↦ And (@Eq J c c)

theorem ec20782_2128_1_217 :
    ∀ (J : Type) (c : J) {b : Prop}, @Eq J c c → b → And (@Eq J c c) b :=
  fun (J : Type) (c : J) ↦ @And.intro (@Eq J c c)

theorem ec20782_2128_1_218 :
    ∀ (J : Type) (c : J), And (@Eq J c c) (@Eq J c c) :=
  fun (J : Type) (c : J) ↦ @ec20782_2128_1_217 J c (@Eq J c c) (ec20782_2128_1_214 J c) (ec20782_2128_1_214 J c)

@[reducible] noncomputable def ec20782_2128_1_219 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_86 X J ec_h1 (ec20782_2128_1_66 X J ec_h1 x1 (ec20782_2128_1_215 J c)) (ec20782_2128_1_85 X J ec_h1 (ec20782_2128_1_63 X J ec_h1 x21 (ec20782_2128_1_215 J c)) (ec20782_2128_1_79 X J ec_h1 (ec20782_2128_1_62 X J ec_h1 x221 (ec20782_2128_1_35 J c (ec20782_2128_1_2 J c c))) (ec20782_2128_1_68 X J ec_h1 x222 c)))

@[reducible] noncomputable def ec20782_2128_1_220 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_81 X J (ec20782_2128_1_219 X J ec_h1 c x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_221 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_76 X J (ec20782_2128_1_220 X J ec_h1 c x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_222 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → Prod J (Prod J J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_50 X J (ec20782_2128_1_64 X J (ec20782_2128_1_221 X J ec_h1 c x1 x21 x221 x222))

@[reducible] noncomputable def ec20782_2128_1_223 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → Prod J J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_41 J (ec20782_2128_1_222 X J ec_h1 c x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_224 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_36 J (ec20782_2128_1_222 X J ec_h1 c x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_225 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_8 J (ec20782_2128_1_223 X J ec_h1 c x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_226 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → J → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ @Eq J (ec20782_2128_1_224 X J ec_h1 c x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_227 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_15 J (ec20782_2128_1_223 X J ec_h1 c x1 x21 x221 x222)

@[reducible] noncomputable def ec20782_2128_1_228 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (_z : Unit) ↦ And (ec20782_2128_1_226 X J ec_h1 c x1 x21 x221 x222 (ec20782_2128_1_227 X J ec_h1 c x1 x21 x221 x222)) (ec20782_2128_1_226 X J ec_h1 c x1 x21 x221 x222 (ec20782_2128_1_225 X J ec_h1 c x1 x21 x221 x222))

@[reducible] noncomputable def ec20782_2128_1_229 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Fintype J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_47 X J (ec20782_2128_1_82 X J (ec20782_2128_1_219 X J ec_h1 c x1 x21 x221 x222)))) (ec20782_2128_1_227 X J ec_h1 c x1 x21 x221 x222)) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_44 X J (ec20782_2128_1_77 X J (ec20782_2128_1_220 X J ec_h1 c x1 x21 x221 x222)))) (ec20782_2128_1_224 X J ec_h1 c x1 x21 x221 x222)) (@Eq J (ec20782_2128_1_225 X J ec_h1 c x1 x21 x221 x222) (ec20782_2128_1_34 X J (ec20782_2128_1_65 X J (ec20782_2128_1_221 X J ec_h1 c x1 x21 x221 x222))))))

@[reducible] noncomputable def ec20782_2128_1_230 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (c : J) → (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) → (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) → (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) → (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1) (ec20782_2128_1_73 X J c (ec20782_2128_1_69 X (ec20782_2128_1_56 X x1 (ec20782_2128_1_52 X x21 (ec20782_2128_1_42 X x221 x222))) ec20782_2128_1_83)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ @ec20782_2128_1_121 X J ec_h1 (ec20782_2128_1_73 X J c (ec20782_2128_1_69 X (ec20782_2128_1_56 X x1 (ec20782_2128_1_52 X x21 (ec20782_2128_1_42 X x221 x222))) ec20782_2128_1_83)) (ec20782_2128_1_91 X J ec_h1 (ec20782_2128_1_219 X J ec_h1 c x1 x21 x221 x222) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_229 X J ec_h1 c x1 x21 x221 x222))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_228 X J ec_h1 c x1 x21 x221 x222))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_229 X J ec_h1 c x1 x21 x221 x222)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_229 X J ec_h1 c x1 x21 x221 x222) Unit.unit (@And.intro True (ec20782_2128_1_216 J c (ec20782_2128_1_216 J c (@Eq J c c))) True.intro (@ec20782_2128_1_217 J c (ec20782_2128_1_216 J c (@Eq J c c)) (ec20782_2128_1_214 J c) (ec20782_2128_1_218 J c))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_228 X J ec_h1 c x1 x21 x221 x222))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_228 X J ec_h1 c x1 x21 x221 x222)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_228 X J ec_h1 c x1 x21 x221 x222) Unit.unit (ec20782_2128_1_218 J c))) Unit.unit))) fun (rel : @Sigma J (ec20782_2128_1_70 X J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → Prop) (all : ec20782_2128_1_118 X J ec_h1 rel) ↦ all c x1 x21 x221 x222

@[reducible] noncomputable def ec20782_2128_1_231 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → @Sigma J (ec20782_2128_1_70 X J) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (w : @Sigma J (ec20782_2128_1_70 X J)) ↦ w.2.1.2.2

@[reducible] noncomputable def ec20782_2128_1_232 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (w : @Sigma J (ec20782_2128_1_70 X J)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1) (ec20782_2128_1_73 X J w.1 (ec20782_2128_1_69 X (ec20782_2128_1_56 X w.2.1.1 (ec20782_2128_1_52 X w.2.1.2.1 (ec20782_2128_1_42 X (ec20782_2128_1_231 X J w).1 (ec20782_2128_1_231 X J w).2))) ec20782_2128_1_83)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (w : @Sigma J (ec20782_2128_1_70 X J)) ↦ ec20782_2128_1_230 X J ec_h1 w.1 w.2.1.1 w.2.1.2.1 (ec20782_2128_1_231 X J w).1 (ec20782_2128_1_231 X J w).2

@[reducible] noncomputable def ec20782_2128_1_238 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J)) (Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J))) → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_81 X J

@[reducible] noncomputable def ec20782_2128_1_239 :
    (J : Type) → (ec_h1 : Fintype J) → (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) → (motive : (b : J) → @Eq J b x2222 → Type) → motive x2222 (@rfl J x2222) → (b : J) → (e : @Eq J b x2222) → motive b e :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ OAI.NumberTheory.Transcendence.Shared.Einstein.recLeft J x2222

@[reducible] noncomputable def ec20782_2128_1_241 :
    (J : Type) → J → J → Prop :=
  fun (J : Type) (x221221 : J) ↦ @Eq J x221221

@[reducible] noncomputable def ec20782_2128_1_242 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_76 X J

@[reducible] noncomputable def ec20782_2128_1_243 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) → ec20782_2128_1_0 X (Prod J (Prod J J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_64 X J

@[reducible] noncomputable def ec20782_2128_1_244 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J) → Prod Unit J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_47 X J

@[reducible] noncomputable def ec20782_2128_1_245 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J)) (Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J))) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_82 X J

@[reducible] noncomputable def ec20782_2128_1_246 :
    (J : Type) → J → J → Prop :=
  fun (J : Type) (x22121 : J) ↦ @Eq J x22121

@[reducible] noncomputable def ec20782_2128_1_247 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_65 X J

@[reducible] noncomputable def ec20782_2128_1_248 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (Prod Unit J) → Prod Unit J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_44 X J

@[reducible] noncomputable def ec20782_2128_1_250 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_34 X J

@[reducible] noncomputable def ec20782_2128_1_251 :
    (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod Unit J :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_33 J x2222

@[reducible] noncomputable def ec20782_2128_1_252 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (Prod J (Prod J J)) → Prod J (Prod J J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_50 X J

@[reducible] noncomputable def ec20782_2128_1_253 :
    (J : Type) → J → Prod J J → Prod J (Prod J J) :=
  fun (J : Type) (x22121 : J) ↦ ec20782_2128_1_35 J x22121

@[reducible] noncomputable def ec20782_2128_1_254 :
    (J : Type) → J → J → Prod J J :=
  fun (J : Type) (x221221 : J) ↦ ec20782_2128_1_2 J x221221

@[reducible] noncomputable def ec20782_2128_1_255 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) → ec20782_2128_1_10 X (Prod Unit J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_77 X J

@[reducible] noncomputable def ec20782_2128_1_256 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_85 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_257 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_79 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_258 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_86 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_259 :
    (J : Type) → (ec_h1 : Fintype J) → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod J J :=
  fun (J : Type) (ec_h1 : Fintype J) (x221221 : J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_254 J x221221 x2222

@[reducible] noncomputable def ec20782_2128_1_260 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → Type :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_119 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_261 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (fst : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) → ec20782_2128_1_90 X J ec_h1 fst → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_91 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_263 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) ↦ ec20782_2128_1_62 X J ec_h1 x2211

@[reducible] noncomputable def ec20782_2128_1_266 :
    (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prop → Prop :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ And (@Eq J x2222 x2222)

@[reducible] noncomputable def ec20782_2128_1_267 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) ↦ ec20782_2128_1_63 X J ec_h1 x211

@[reducible] noncomputable def ec20782_2128_1_269 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) ↦ ec20782_2128_1_66 X J ec_h1 x11

@[reducible] noncomputable def ec20782_2128_1_270 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_68 X J ec_h1 x2221 x2222

@[reducible] noncomputable def ec20782_2128_1_271 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → J → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x221221 : J) ↦ ec20782_2128_1_258 X J ec_h1 (ec20782_2128_1_269 X J ec_h1 x11 (ec20782_2128_1_33 J x221221))

@[reducible] noncomputable def ec20782_2128_1_272 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → J → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x22121 : J) ↦ ec20782_2128_1_256 X J ec_h1 (ec20782_2128_1_267 X J ec_h1 x211 (ec20782_2128_1_33 J x22121))

@[reducible] noncomputable def ec20782_2128_1_275 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_257 X J ec_h1 (ec20782_2128_1_263 X J ec_h1 x2211 (ec20782_2128_1_253 J x22121 (ec20782_2128_1_254 J x221221 x221222))) (ec20782_2128_1_270 X J ec_h1 x2221 x2222)

@[reducible] noncomputable def ec20782_2128_1_277 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_256 X J ec_h1 (ec20782_2128_1_267 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_275 X J ec_h1 x2211 x22121 x221221 x221222 x2221 x2222)

@[reducible] noncomputable def ec20782_2128_1_278 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_258 X J ec_h1 (ec20782_2128_1_269 X J ec_h1 x11 (ec20782_2128_1_251 J ec_h1 x2222)) (ec20782_2128_1_256 X J ec_h1 (ec20782_2128_1_267 X J ec_h1 x211 (ec20782_2128_1_251 J ec_h1 x2222)) (ec20782_2128_1_257 X J ec_h1 (ec20782_2128_1_263 X J ec_h1 x2211 (ec20782_2128_1_35 J x2222 (ec20782_2128_1_2 J x2222 x2222))) (ec20782_2128_1_270 X J ec_h1 x2221 x2222)))

@[reducible] noncomputable def ec20782_2128_1_279 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_238 X J (ec20782_2128_1_278 X J ec_h1 x11 x211 x2211 x2221 x2222)

@[reducible] noncomputable def ec20782_2128_1_280 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_242 X J (ec20782_2128_1_279 X J ec_h1 x11 x211 x2211 x2221 x2222)

@[reducible] noncomputable def ec20782_2128_1_281 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod J (Prod J J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_252 X J (ec20782_2128_1_243 X J (ec20782_2128_1_280 X J ec_h1 x11 x211 x2211 x2221 x2222))

@[reducible] noncomputable def ec20782_2128_1_282 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_36 J (ec20782_2128_1_281 X J ec_h1 x11 x211 x2211 x2221 x2222)

@[reducible] noncomputable def ec20782_2128_1_283 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod J J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_41 J (ec20782_2128_1_281 X J ec_h1 x11 x211 x2211 x2221 x2222)

@[reducible] noncomputable def ec20782_2128_1_284 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_8 J (ec20782_2128_1_283 X J ec_h1 x11 x211 x2211 x2221 x2222)

@[reducible] noncomputable def ec20782_2128_1_285 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_15 J (ec20782_2128_1_283 X J ec_h1 x11 x211 x2211 x2221 x2222)

@[reducible] noncomputable def ec20782_2128_1_286 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ @Eq J (ec20782_2128_1_282 X J ec_h1 x11 x211 x2211 x2221 x2222)

@[reducible] noncomputable def ec20782_2128_1_287 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (_z : Unit) ↦ And (ec20782_2128_1_286 X J ec_h1 x11 x211 x2211 x2221 x2222 (ec20782_2128_1_285 X J ec_h1 x11 x211 x2211 x2221 x2222)) (ec20782_2128_1_286 X J ec_h1 x11 x211 x2211 x2221 x2222 (ec20782_2128_1_284 X J ec_h1 x11 x211 x2211 x2221 x2222))

@[reducible] noncomputable def ec20782_2128_1_288 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_244 X J (ec20782_2128_1_245 X J (ec20782_2128_1_278 X J ec_h1 x11 x211 x2211 x2221 x2222)))) (ec20782_2128_1_285 X J ec_h1 x11 x211 x2211 x2221 x2222)) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_248 X J (ec20782_2128_1_255 X J (ec20782_2128_1_279 X J ec_h1 x11 x211 x2211 x2221 x2222)))) (ec20782_2128_1_282 X J ec_h1 x11 x211 x2211 x2221 x2222)) (@Eq J (ec20782_2128_1_284 X J ec_h1 x11 x211 x2211 x2221 x2222) (ec20782_2128_1_250 X J (ec20782_2128_1_247 X J (ec20782_2128_1_280 X J ec_h1 x11 x211 x2211 x2221 x2222))))))

@[reducible] noncomputable def ec20782_2128_1_289 :
    (J : Type) → J → Prod J J → Prod J (Prod J J) :=
  fun (J : Type) (x22121 : J) ↦ ec20782_2128_1_253 J x22121

@[reducible] noncomputable def ec20782_2128_1_292 :
    (J : Type) → J → J → Prod J J :=
  fun (J : Type) (x221221 : J) ↦ ec20782_2128_1_254 J x221221

@[reducible] noncomputable def ec20782_2128_1_293 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (Prod Unit J) → Prod Unit J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_248 X J

@[reducible] noncomputable def ec20782_2128_1_294 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) → ec20782_2128_1_0 X (Prod J (Prod J J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_243 X J

@[reducible] noncomputable def ec20782_2128_1_295 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_247 X J

@[reducible] noncomputable def ec20782_2128_1_297 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (Prod J (Prod J J)) → Prod J (Prod J J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_252 X J

@[reducible] noncomputable def ec20782_2128_1_298 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) → ec20782_2128_1_10 X (Prod Unit J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_255 X J

@[reducible] noncomputable def ec20782_2128_1_299 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_242 X J

@[reducible] noncomputable def ec20782_2128_1_302 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J) → Prod Unit J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_244 X J

@[reducible] noncomputable def ec20782_2128_1_303 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J)) (Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J))) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_245 X J

@[reducible] noncomputable def ec20782_2128_1_304 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (Prod Unit J)) (Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J))) → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_238 X J

@[reducible] noncomputable def ec20782_2128_1_305 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) ↦ ec20782_2128_1_250 X J

@[reducible] noncomputable def ec20782_2128_1_306 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_258 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_307 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_257 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_309 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_256 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_310 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → (fst : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) → ec20782_2128_1_90 X J ec_h1 fst → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_261 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_312 :
    (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prop → Prop :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_266 J ec_h1 x2222

@[reducible] noncomputable def ec20782_2128_1_314 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → Type :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) ↦ ec20782_2128_1_260 X J ec_h1

@[reducible] noncomputable def ec20782_2128_1_315 :
    (J : Type) → (ec_h1 : Fintype J) → (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) → (motive : (b : J) → @Eq J b x2222 → Type) → motive x2222 (@rfl J x2222) → (b : J) → (e : @Eq J b x2222) → motive b e :=
  fun (J : Type) (ec_h1 : Fintype J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_239 J ec_h1 x2222

@[reducible] noncomputable def ec20782_2128_1_316 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) ↦ ec20782_2128_1_267 X J ec_h1 x211

@[reducible] noncomputable def ec20782_2128_1_317 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) ↦ ec20782_2128_1_269 X J ec_h1 x11

@[reducible] noncomputable def ec20782_2128_1_318 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) ↦ ec20782_2128_1_263 X J ec_h1 x2211

@[reducible] noncomputable def ec20782_2128_1_319 :
    (J : Type) → (ec_h1 : Fintype J) → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod J J :=
  fun (J : Type) (ec_h1 : Fintype J) (x221221 : J) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_259 J ec_h1 x221221 x2222

@[reducible] noncomputable def ec20782_2128_1_320 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → J → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x22121 : J) ↦ ec20782_2128_1_272 X J ec_h1 x211 x22121

@[reducible] noncomputable def ec20782_2128_1_321 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → J → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x221221 : J) ↦ ec20782_2128_1_271 X J ec_h1 x11 x221221

@[reducible] noncomputable def ec20782_2128_1_322 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_270 X J ec_h1 x2221 x2222

@[reducible] noncomputable def ec20782_2128_1_323 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_287 X J ec_h1 x11 x211 x2211 x2221 x2222

@[reducible] noncomputable def ec20782_2128_1_324 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_288 X J ec_h1 x11 x211 x2211 x2221 x2222

@[reducible] noncomputable def ec20782_2128_1_325 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_275 X J ec_h1 x2211 x22121 x221221 x221222 x2221 x2222

@[reducible] noncomputable def ec20782_2128_1_327 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) ↦ ec20782_2128_1_277 X J ec_h1 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222

@[reducible] noncomputable def ec20782_2128_1_328 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x122 : J) ↦ ec20782_2128_1_306 X J ec_h1 (ec20782_2128_1_317 X J ec_h1 x11 (ec20782_2128_1_33 J x122)) (ec20782_2128_1_327 X J ec_h1 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222)

@[reducible] noncomputable def ec20782_2128_1_329 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x122 : J) ↦ ec20782_2128_1_304 X J (ec20782_2128_1_328 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)

@[reducible] noncomputable def ec20782_2128_1_330 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x122 : J) ↦ ec20782_2128_1_299 X J (ec20782_2128_1_329 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)

@[reducible] noncomputable def ec20782_2128_1_331 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod J (Prod J J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x122 : J) ↦ ec20782_2128_1_297 X J (ec20782_2128_1_294 X J (ec20782_2128_1_330 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))

@[reducible] noncomputable def ec20782_2128_1_332 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod J J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x122 : J) ↦ ec20782_2128_1_41 J (ec20782_2128_1_331 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)

@[reducible] noncomputable def ec20782_2128_1_333 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x122 : J) ↦ ec20782_2128_1_36 J (ec20782_2128_1_331 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)

@[reducible] noncomputable def ec20782_2128_1_334 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x122 : J) ↦ ec20782_2128_1_15 J (ec20782_2128_1_332 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)

@[reducible] noncomputable def ec20782_2128_1_335 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x122 : J) ↦ ec20782_2128_1_8 J (ec20782_2128_1_332 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)

@[reducible] noncomputable def ec20782_2128_1_336 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x122 : J) ↦ @Eq J (ec20782_2128_1_333 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)

@[reducible] noncomputable def ec20782_2128_1_337 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x122 : J) (_z : Unit) ↦ And (ec20782_2128_1_336 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122 (ec20782_2128_1_334 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) (ec20782_2128_1_336 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122 (ec20782_2128_1_335 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))

@[reducible] noncomputable def ec20782_2128_1_338 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2122 : J) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x122 : J) (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_302 X J (ec20782_2128_1_303 X J (ec20782_2128_1_328 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)))) (ec20782_2128_1_334 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_293 X J (ec20782_2128_1_298 X J (ec20782_2128_1_329 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)))) (ec20782_2128_1_333 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122)) (@Eq J (ec20782_2128_1_335 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122) (ec20782_2128_1_305 X J (ec20782_2128_1_295 X J (ec20782_2128_1_330 X J ec_h1 x11 x211 x2122 x2211 x22121 x221221 x221222 x2221 x2222 x122))))))

@[reducible] noncomputable def ec20782_2128_1_339 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x2122 : J) ↦ ec20782_2128_1_321 X J ec_h1 x11 x221221 (ec20782_2128_1_309 X J ec_h1 (ec20782_2128_1_316 X J ec_h1 x211 (ec20782_2128_1_33 J x2122)) (ec20782_2128_1_325 X J ec_h1 x2211 x22121 x221221 x221222 x2221 x2222))

@[reducible] noncomputable def ec20782_2128_1_340 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x2122 : J) ↦ ec20782_2128_1_304 X J (ec20782_2128_1_339 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122)

@[reducible] noncomputable def ec20782_2128_1_341 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x2122 : J) ↦ ec20782_2128_1_299 X J (ec20782_2128_1_340 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122)

@[reducible] noncomputable def ec20782_2128_1_342 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod J (Prod J J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x2122 : J) ↦ ec20782_2128_1_297 X J (ec20782_2128_1_294 X J (ec20782_2128_1_341 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122))

@[reducible] noncomputable def ec20782_2128_1_343 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod J J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x2122 : J) ↦ ec20782_2128_1_41 J (ec20782_2128_1_342 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122)

@[reducible] noncomputable def ec20782_2128_1_344 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x2122 : J) ↦ ec20782_2128_1_36 J (ec20782_2128_1_342 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122)

@[reducible] noncomputable def ec20782_2128_1_345 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x2122 : J) ↦ ec20782_2128_1_8 J (ec20782_2128_1_343 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122)

@[reducible] noncomputable def ec20782_2128_1_346 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x2122 : J) ↦ @Eq J (ec20782_2128_1_344 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122)

@[reducible] noncomputable def ec20782_2128_1_347 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x2122 : J) ↦ ec20782_2128_1_15 J (ec20782_2128_1_343 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122)

@[reducible] noncomputable def ec20782_2128_1_348 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x2122 : J) (_z : Unit) ↦ And (ec20782_2128_1_346 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122 (ec20782_2128_1_347 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122)) (ec20782_2128_1_346 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122 (ec20782_2128_1_345 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122))

@[reducible] noncomputable def ec20782_2128_1_349 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Unit → Prop :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 x221222 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x2122 : J) (_z : Unit) ↦ And True (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_302 X J (ec20782_2128_1_303 X J (ec20782_2128_1_339 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122)))) (ec20782_2128_1_347 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122)) (And (@Eq J (ec20782_2128_1_18 J (ec20782_2128_1_293 X J (ec20782_2128_1_298 X J (ec20782_2128_1_340 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122)))) (ec20782_2128_1_344 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122)) (@Eq J (ec20782_2128_1_345 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122) (ec20782_2128_1_305 X J (ec20782_2128_1_295 X J (ec20782_2128_1_341 X J ec_h1 x11 x211 x2211 x22121 x221221 x221222 x2221 x2222 x2122))))))

@[reducible] noncomputable def ec20782_2128_1_351 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (ec20782_2128_1_57 X J ec_h1)) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (ec20782_2128_1_57 X J ec_h1)) (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_57 X J ec_h1)))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221222 : J) ↦ ec20782_2128_1_321 X J ec_h1 x11 x221221 (ec20782_2128_1_320 X J ec_h1 x211 x22121 (ec20782_2128_1_307 X J ec_h1 (ec20782_2128_1_318 X J ec_h1 x2211 (ec20782_2128_1_289 J x22121 (ec20782_2128_1_292 J x221221 x221222))) (ec20782_2128_1_322 X J ec_h1 x2221 x2222)))

@[reducible] noncomputable def ec20782_2128_1_352 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod (ec20782_2128_1_10 X (Prod Unit J)) (Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J)) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221222 : J) ↦ ec20782_2128_1_304 X J (ec20782_2128_1_351 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222)

@[reducible] noncomputable def ec20782_2128_1_353 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod (ec20782_2128_1_0 X (Prod J (Prod J J))) (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221222 : J) ↦ ec20782_2128_1_299 X J (ec20782_2128_1_352 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222)

@[reducible] noncomputable def ec20782_2128_1_354 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod J (Prod J J) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221222 : J) ↦ ec20782_2128_1_297 X J (ec20782_2128_1_294 X J (ec20782_2128_1_353 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222))

@[reducible] noncomputable def ec20782_2128_1_355 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → Prod J J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221222 : J) ↦ ec20782_2128_1_41 J (ec20782_2128_1_354 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222)

@[reducible] noncomputable def ec20782_2128_1_356 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221222 : J) ↦ ec20782_2128_1_36 J (ec20782_2128_1_354 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222)

@[reducible] noncomputable def ec20782_2128_1_357 :
    (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) → (J : Type) → (ec_h1 : Fintype J) → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X → J → J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1) → J → J :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x2211 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x22121 x221221 : J) (x2221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) (x2222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (ec20782_2128_1_53 J ec_h1)) (x221222 : J) ↦ ec20782_2128_1_15 J (ec20782_2128_1_355 X J ec_h1 x11 x211 x2211 x22121 x221221 x2221 x2222 x221222)

@[reducible] noncomputable def ec20782_2128_1_414 :
    (J : Type) → J → Prod Unit J :=
  fun (J : Type) (x221221 : J) ↦ ec20782_2128_1_33 J x221221

/-! ## Resources -/

abbrev regWB (t : Tiles) (L : ℕ) := t.P × t.Rest L

/-! ## Expand one term of the script -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Frames_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frame transfer

From convergence for rational test systems twisted by comparisons, deduce
the joint subspace property with *arbitrary* test forms over the fields
generated by those comparisons. Our statement is uniform in the marked
places and descends no ground-field extensions itself.

We also introduce the local comparison matrices (extended at finite places
by the identity) so that the formula for Betti tests is uniform.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith NumberField Matrix
open scoped Classical Kronecker

variable {K : Type} [Field K] [NumberField K]
  {n m : Type} [Fintype n] [Fintype m]
  (i : RootI K)

namespace Comparison

variable (c : Comparison K n)

/-- Matrix at any place. -/
def here : (v : Place K) → Matrix n n v.Completion
  | .inf w => (c.mat w).map (i.equiv w).symm
  | .fin _ => 1

end Comparison

namespace CmpFamily
variable (A : CmpFamily K)

/-- Local entry field. -/
def field (v : Place K) : IntermediateField K v.Completion :=
  IntermediateField.adjoin K {x | ∃ (n : Type) (_ : Fintype n) (c : Comparison K n),
    A.mem c ∧ ∃ j k, c.here i v j k = x}

end CmpFamily

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Results
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometry assembly interface

Assembly interface for results needed upstream in the proof of the
curve-period subspace theorem (e.g. for the reduction to hyperplanes).
Along with this go the local and height APIs (direct imports).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Filter Module
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type}


/-! ## Exterior powers -/

section
variable {L : Type} [Field L]

def basisMat (b : Basis d L (d → L)) : Matrix d d L :=
  Matrix.of (fun i j => b j i)

variable [Fintype d]

lemma basisMat_unit [DecidableEq d] (b : Basis d L (d → L)) : IsUnit (basisMat b) :=
  Matrix.linearIndependent_cols_iff_isUnit.mp b.linearIndependent

end

namespace BasisSystem
variable [Fintype d]

lemma unit [DecidableEq d] (B : BasisSystem S d) (v) : IsUnit (B.matrix v) :=
  Matrix.linearIndependent_rows_iff_isUnit.mp (B.li v)

end BasisSystem

/-! ## Assembly interface -/

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Cost
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global cost calculus

Cost comparisons under filtered linear maps, quotients and
restriction to a chart on a subspace.
Every test system admits a square replacement (a `BasisSystem`)
with identical filtration.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function Filter Arith
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K}
  {d e : Type}

namespace TestSystem

variable {A : TestSystem S d} {B : TestSystem S e}
  {E : LocalCoeff S}

@[implicit_reducible]
def comp (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K)) (hf : Injective f) :
    TestSystem S d where
  test v := (B.test v).comp f
  spans v := (B.spans v).comp hf

/-! ## Greedy square replacement -/

end TestSystem

/-! ## Square systems -/

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_IntegerHeight
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The ordinary projective height

Dictionary between Sharp, Mathlib height, and normalized-place API.
Also precise estimates for integer vectors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Filter Real

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {d : Type} (v : Place K)

@[simp] lemma supNormAt_zero : supNormAt v (0 : d → K) = 0 := v.abvMax_zero

/-! ## Primitive representatives -/

open Finset

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Height
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Heights for systems of tests

Line costs as heights for adelic gauges; comparisons and functoriality.
Includes naturality of the stable hull.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

open Gauge

namespace Marks
variable (S)

/-- Extend by zero at unmarked places. -/
def fill (f : S → ℝ) (v : Place K) : ℝ :=
  if h : v ∈ S then f ⟨v,h⟩ else 0

end Marks

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_QMarks
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Marking places of ℚ by ordinary primes

Statement `IntegerEquivalence`: integer formulation of the joint subspace property.
Includes convenience API for defining things on `qMarks s`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith

theorem qMarksPrimeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
attribute [local instance] qMarksPrimeFact

theorem qFinPlace_exists (p : Nat.Primes) :
    ∃ v : FinPlace ℚ, v.resPrime = p := by
  obtain ⟨v⟩ : Nonempty (PPlace ℚ p.val) := inferInstance
  exact ⟨v.1, Subtype.ext v.property⟩

theorem resPrime_bijective : Function.Bijective (FinPlace.resPrime (K := ℚ)) :=
  ⟨FinPlace.rat_resPrime_injective, qFinPlace_exists⟩

def qFinPlace : Nat.Primes ≃ FinPlace ℚ :=
  (Equiv.ofBijective _ resPrime_bijective).symm

@[simp] lemma qFinPlace_resPrime (p : Nat.Primes) :
    (qFinPlace p).resPrime = p := qFinPlace.symm_apply_apply p

def qMarks (s : Finset Nat.Primes) : Marks ℚ := ⟨s.map qFinPlace.toEmbedding⟩

namespace qMarks
variable (s : Finset Nat.Primes)

def finIndex : s ≃ (qMarks s).finite :=
  qFinPlace.subtypeEquiv (by simp [qMarks])

abbrev arch : qMarks s := (qMarks s).inf default
abbrev fin {s : Finset Nat.Primes} (p : s) : qMarks s := (qMarks s).fin (finIndex s p)

def equiv : Option s ≃ qMarks s :=
  (Equiv.optionEquivSumPUnit.{0} _).trans ((Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (Equiv.equivPUnit _).symm (finIndex s)).trans (qMarks s).equiv))

variable {s}

@[to_additive]
lemma prod {M : Type*} [CommMonoid M] (f : qMarks s → M) :
    ∏ v, f v = f (arch s) * ∏ p, f (fin p) := by
  rw [← (equiv s).prod_comp f, Fintype.prod_option]
  rfl

@[elab_as_elim] def elim {motive : qMarks s → Sort*}
    (a : motive (arch s)) (b : ∀ p, motive (fin p)) (v : qMarks s) : motive v :=
  Equiv.piCongrLeft motive (equiv s) (Option.rec a b) v

@[simp] lemma elim_arch {motive : qMarks s → Sort*}
    (a : motive (arch s)) (b : ∀ p, motive (fin p)) :
    elim (motive := motive) a b (arch s) = a :=
  (equiv s).piCongrLeft_apply_apply motive
    (Option.rec (motive := fun j => motive (equiv s j)) a b) none

@[simp] lemma elim_fin {motive : qMarks s → Sort*}
    (a : motive (arch s)) (b : ∀ p, motive (fin p)) (p) :
    elim (motive := motive) a b (fin p) = b p :=
  (equiv s).piCongrLeft_apply_apply motive
    (Option.rec (motive := fun j => motive (equiv s j)) a b) (some p)

-- Match the instance in JointSubspace specialized to ℚ. It agrees with
-- DivisionRing.toRatAlgebra, but not necessarily at instances transparency.
attribute [local instance 2000] Place.instAlgebraCompletion

lemma completion_exists_equiv (v : Place ℚ) (R : Type*) [NormedField R] [CharZero R]
    [CompleteSpace R] (hd : DenseRange fun q : ℚ => (q : R))
    (h : ∀ q : ℚ, ‖(q : R)‖ = v.abv q) :
    ∃ e : v.Completion ≃ₐ[ℚ] R, ∀ x, ‖e x‖ = ‖x‖ := by
  let f := v.extend (Rat.castHom R) h
  have hrange := (v.extend_isometry (Rat.castHom R) h).isClosedEmbedding.isClosed_range
  have surj : Function.Surjective f := fun y =>
    hrange.closure_subset (closure_mono (by
      rintro _ ⟨q,rfl⟩
      exact ⟨_, v.extend_apply _ h q⟩) (hd y))
  exact ⟨AlgEquiv.ofBijective f.toRatAlgHom ⟨f.injective, surj⟩, v.norm_extend _ h⟩

lemma arch_exists_equiv (s : Finset Nat.Primes) :
    ∃ e : (arch s).val.Completion ≃ₐ[ℚ] ℝ, ∀ x, ‖e x‖ = ‖x‖ := by
  apply completion_exists_equiv _ _ Rat.denseRange_cast
  intro q
  change _ = (default : NumberField.InfinitePlace ℚ) q
  simpa using (default : NumberField.InfinitePlace ℚ).map_ratCast q |>.symm

def archEquiv (s : Finset Nat.Primes) : (arch s).val.Completion ≃ₐ[ℚ] ℝ :=
  (arch_exists_equiv s).choose

@[simp] lemma norm_archEquiv (x) : ‖archEquiv s x‖ = ‖x‖ :=
  (arch_exists_equiv s).choose_spec x

lemma fin_exists_equiv (p : s) :
    ∃ e : (fin p).val.Completion ≃ₐ[ℚ] ℚ_[p.val.val], ∀ x, ‖e x‖ = ‖x‖ := by
  apply completion_exists_equiv _ _ (Padic.denseRange_ratCast _)
  intro q
  let w : PPlace ℚ p.val.val := ⟨qFinPlace p, congrArg Subtype.val (qFinPlace_resPrime _)⟩
  change _ = w.val.abv q
  simpa using (w.abv_ratCast q).symm

def finEquiv (p : s) : (fin p).val.Completion ≃ₐ[ℚ] ℚ_[p.val.val] :=
  (fin_exists_equiv p).choose

@[simp] lemma norm_finEquiv (p : s) (x) : ‖finEquiv p x‖ = ‖x‖ :=
  (fin_exists_equiv p).choose_spec x

end qMarks

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Integral
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integral boxes from adelic boxes

Proof of the integral box theorem assuming the adelic box
theorem and the equivalence of the integer and projective forms
of the joint property over ℚ. The comparison also works for
tightened or relaxed bounds: negative relaxation of the adelic
system forces integrality, and positive relaxation of that system
admits the integral points of the similarly relaxed box.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Filter Arith Function

/-! ## Transport to an isometrically isomorphic completion -/

namespace Tests
variable {K L L' V : Type} [Field K] [NormedField L] [NormedField L'] [Algebra K L] [Algebra K L']
  [AddCommGroup V] [Module K V]

/-- Change of local field. We give e pointing from new to old. -/
@[implicit_reducible]
def transport (A : Tests K L V) (e : L' ≃ₐ[K] L) : Tests K L' V where
  ι := A.ι
  row j := e.symm.toLinearEquiv.toLinearMap.comp (A.row j)
  wt := A.wt

variable [FiniteDimensional K V]

lemma IsBasis.transport {A : Tests K L V} {J : Type} [Fintype J] {r : J → A.ι}
    (h : A.IsBasis r) (e : L' ≃ₐ[K] L) :
    (A.transport e).IsBasis r := by
  apply isBasis_of_li h.card
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  have he : ∑ j, e (c j) • (A.row ∘ r) j = 0 := by
    ext x
    have hx := congrArg e (DFunLike.congr_fun hc x)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      map_zero, map_sum, map_mul] at hx ⊢
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hx
    exact congrArg (_ * ·) (e.apply_symm_apply _).symm
  exact (map_eq_zero e).mp ((Fintype.linearIndependent_iff.mp h.2) _ he i)

lemma Spans.transport {A : Tests K L V} (h : A.Spans) (e : L' ≃ₐ[K] L) :
    (A.transport e).Spans := by
  obtain ⟨r,hr⟩ := h.exists_isBasis
  exact (hr.transport e).spans

end Tests

/-! ## Adelic data attached to an integral box -/

namespace BoxData

attribute [local instance 2000] Place.instAlgebraCompletion

variable {S : Finset Nat.Primes} {d : Type} [Fintype d] (B : BoxData S d)

def adelic : TestSystem (qMarks S) d where
  test := qMarks.elim
    ((B.real.append (Tests.coords ℚ ℝ d)).transport (qMarks.archEquiv S))
    (fun p => ((B.padic p).append (Tests.coords ℚ _ d)).transport (qMarks.finEquiv p))
  spans := qMarks.elim
    (by rw [qMarks.elim_arch]; exact ((Tests.coords_spans ..).append_left _).transport _)
    (fun p => by rw [qMarks.elim_fin]; exact ((Tests.coords_spans ..).append_left _).transport _)

/-! ## Transfer the conclusions -/

end BoxData

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Projective_Descent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent for the subspace theorem

* Transport projective product results along field extensions.
* It suffices to work with the joint subspace property over arbitrarily
  large Galois number fields containing i, provided we can capture any given
  archimedean coefficient over large enough choices of field. We formulate
  this capture hypothesis as eventual membership in prescribed coefficient
  fields. See `descent`. Compare cor:extension of paper 6.
* Also record some details on models of algebraic closures of completions
  and compatibility with coefficients lying in the completion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
namespace Descent

open Arith NumberField Filter
open scoped Classical

attribute [local instance] primes_fact

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {d : Type} [Fintype d]

/-! ## Clarifications on the product statements -/

variable {P : IntermediateField ℚ ℂ}

/-! ## Local lifts -/

/-! ## Global descent along a field extension -/

variable (j : F →+* K) (S : Marks F)

/-- Coefficients at all places simultaneously. -/
abbrev Coeff (K : Type) [Field K] [NumberField K] :=
  ∀ w : Place K, IntermediateField K w.Completion

/-! ## Large Galois stages -/

/-! ## Descent -/

end Descent
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Punctured
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Segment paths

Path class helpers; direct (short, for nearby points) paths in the
punctured plane. To test analyticity of a path transport `T` at `x : U A`
one can use
`AnalyticAt ℂ (fun z => T (direct x (toU A z))) (x : ℂ)`.
-/

section
noncomputable section

open Set Filter Path.Homotopic.Quotient
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Curves

/-! ## More identities of the path groupoid -/

/-! ## Segment homotopies and paths -/
section segments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t : Set E}

variable {x y z : s}

lemma exists_open_convex_of_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∃ t ⊆ s, IsOpen t ∧ Convex ℝ t ∧ a ∈ t ∧ b ∈ t := by
  have hc : IsCompact (segment ℝ a b) := Path.range_segment a b ▸
    isCompact_range (Path.segment a b).continuous
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_thickening_subset_open hs h
  exact ⟨_, hsub, Metric.isOpen_thickening, (convex_segment ..).thickening δ,
    Metric.self_subset_thickening hδ _ (left_mem_segment ..),
    Metric.self_subset_thickening hδ _ (right_mem_segment ..)⟩

lemma isOpen_segment_subset (hs : IsOpen s) :
    IsOpen {p : E × E | segment ℝ p.1 p.2 ⊆ s} := by
  refine isOpen_iff_mem_nhds.mpr fun _ hp => ?_
  obtain ⟨t, hsub, ho, hc, ha, hb⟩ := exists_open_convex_of_segment_subset hs hp
  exact mem_of_superset ((ho.prod ho).mem_nhds ⟨ha,hb⟩) fun p hp =>
    (hc.segment_subset hp.1 hp.2).trans hsub

lemma eventually_segment_subset (hs : IsOpen s) {a b : E}
    (h : segment ℝ a b ⊆ s) :
    ∀ᶠ c in 𝓝 b, segment ℝ a c ⊆ s :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually
    ((isOpen_segment_subset hs).eventually_mem h)

end segments

/-! ## Punctured line -/

/-! ## Direct paths -/

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Localization_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {A : Finset ℂ}

/-! ## Quantitative geometry -/

/-- Basic sizes for the punctures, in terms of one parameter `R`. -/
structure Geometry (A : Finset ℂ) (R : ℝ) : Prop where
  large : 100 ≤ R
  card_le : (A.card : ℝ) ≤ R
  norm_le {a : ℂ} : a ∈ A → ‖a‖ ≤ R / 4
  sep {a b : ℂ} : a ∈ A → b ∈ A → a ≠ b → 4 / R ≤ dist a b

/-! ## Localization packet -/

end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_TaylorSeries
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor series (formal) of a holomorphic function

`OAI.NumberTheory.Transcendence.taylorSeries x f` is a `PowerSeries ℂ`, the series whose
evaluation at `z - x` is supposed to give `f z`. This is the same
convention as `HasFPowerSeriesAt`, in the case of scalar-valued functions
of one variable. This file establishes the connection with that Mathlib
API, and the basic algebra, differentiation, order, Cauchy bounds etc.
We provide e.g. `taylorSeries_mul` for multiplicativity on `AnalyticAt`
functions and also a bundled algebra morphism `taylorSeriesHom`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter PowerSeries Metric
open scoped Topology

/-- Taylor series at a point. Canonical interpretation for analytic functions. -/
def taylorSeries (x : ℂ) (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f x / n.factorial

variable {x : ℂ} {f g : ℂ → ℂ} {ι : Type*}

lemma coeff_taylorSeries (x f) (n : ℕ) :
    coeff n (taylorSeries x f) = iteratedDeriv n f x / n.factorial :=
  coeff_mk ..

@[simp] lemma constantCoeff_taylorSeries (x f) :
    constantCoeff (taylorSeries x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylorSeries]
  simp

@[simp] lemma coeff_one_taylorSeries (x f) :
    coeff 1 (taylorSeries x f) = deriv f x := by
  simp [coeff_taylorSeries]

lemma taylorSeries_congr (h : f =ᶠ[𝓝 x] g) : taylorSeries x f = taylorSeries x g := by
  ext
  rw [coeff_taylorSeries, coeff_taylorSeries, h.iteratedDeriv_eq]

@[simp] lemma taylorSeries_const (x c) :
    taylorSeries x (fun _ => c) = C c := by
  ext n
  cases n <;> simp [coeff_taylorSeries, coeff_C, iteratedDeriv_const]

@[simp] lemma taylorSeries_zero (x) : taylorSeries x 0 = 0 :=
  (taylorSeries_const x 0).trans (map_zero _)
@[simp] lemma taylorSeries_one (x) : taylorSeries x 1 = 1 :=
  (taylorSeries_const x 1).trans (map_one _)

@[simp] lemma taylorSeries_id (x) :
    taylorSeries x id = X + C x := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_id, map_add, coeff_X, coeff_C]
  match n with
  | 0 | 1 | _ + 2 => simp

@[simp] lemma taylorSeries_fun_id (x) :
    taylorSeries x (fun z => z) = X + C x := taylorSeries_id x

@[to_fun taylorSeries_fun_add]
lemma taylorSeries_add (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f + g) = taylorSeries x f + taylorSeries x g := by
  ext
  simp only [coeff_taylorSeries, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, map_add, add_div]

@[to_fun taylorSeries_fun_mul]
lemma taylorSeries_mul (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    taylorSeries x (f * g) = taylorSeries x f * taylorSeries x g := by
  -- As in UpperHalfPlane.qExpansion_mul
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_taylorSeries, coeff_taylorSeries, Nat.cast_choose _
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  field_simp [Nat.factorial_ne_zero]

@[to_fun taylorSeries_fun_pow]
lemma taylorSeries_pow (hf : AnalyticAt ℂ f x) (n : ℕ) :
    taylorSeries x (f ^ n) = taylorSeries x f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, taylorSeries_mul (hf.pow n) hf, ih, pow_succ]

lemma taylorSeries_deriv (x f) :
    taylorSeries x (deriv f) = PowerSeries.derivative ℂ (taylorSeries x f) := by
  ext n
  rw [coeff_taylorSeries, coeff_derivative, coeff_taylorSeries, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, ← Nat.cast_succ]
  field_simp

@[to_fun taylorSeries_fun_inv]
lemma taylorSeries_inv (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    taylorSeries x f⁻¹ = (taylorSeries x f)⁻¹ := by
  apply left_inv_eq_right_inv _ (PowerSeries.mul_inv_cancel _ (by simpa))
  rw [← taylorSeries_mul (hf.inv hn) hf, ← taylorSeries_one x]
  refine taylorSeries_congr ?_
  filter_upwards [hf.continuousAt.eventually_ne hn] with _ h using inv_mul_cancel₀ h

@[to_fun taylorSeries_fun_div]
lemma taylorSeries_div (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    taylorSeries x (f / g) = taylorSeries x f * (taylorSeries x g)⁻¹ := by
  rw [div_eq_mul_inv, taylorSeries_mul hf (hg.inv hn), taylorSeries_inv hg hn]

@[to_fun taylorSeries_fun_prod]
lemma taylorSeries_prod {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∏ i ∈ s, f i) = ∏ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      taylorSeries_mul h.1 (s.analyticAt_prod h.2), ih h.2]

@[to_fun taylorSeries_fun_sum]
lemma taylorSeries_sum {s : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (∑ i ∈ s, f i) = ∑ i ∈ s, taylorSeries x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      taylorSeries_add h.1 (s.analyticAt_sum h.2), ih h.2]

open scoped NNReal ENNReal

/-! ## Composition -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Continuation_Spec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Analytic continuation packets — specification

Shared analytic lemma for the jet constructions with curve transports.

A system on a punctured line transports columns and gives holomorphic frames locally.
To transfer a vector of scalar jets along a chain, first multiply by the Taylor series
of the initial frame, then use a universal jet continuation matrix (binomial translations
in global coordinates), then multiply by the Taylor series of the inverse final frame.
This recipe is arithmetic given arithmetic Taylor coefficients and chain points.

The result models actual transport at high precision on projecting to low modes.
More subtly, *even before projecting*, there is a model operator, a sum of transports
tensor arbitrary jet-register operators, differing at extremely high precision modulo low
rank. Its paths are controlled and it behaves the same way on low modes.

No fixed-dimensionality hypothesis; quantitative statement below.
-/

noncomputable section
open Filter
open scoped Kronecker

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel MatrixApprox

variable {A : Finset ℂ} {ι ι' ι'' : Type*} [Fintype ι] [DecidableEq ι]

/-- Number of input jets processed to produce `m` output jets. -/
def len (m : ℕ) : ℕ → ℕ
  | 0 => m
  | t+1 => 2 * len m t

end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_Branch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal branches near a point (or infinity) on a finite cover

* `Line.coord x e` is $x+X^e$ for a finite center, $X^{-e}$ for infinity.
* `L.subst ι x e` evaluates the line at that coordinate, giving Laurent series.
* `A.Branch ι x e` is a point on the finite cover above that coordinate;
  evaluate as `p.val a`.
* `A.Unwinds ι x e` says we have as many such points as possible.
  `A.exists_unwinds ι x` over an algebraically closed field in characteristic 0,
  for some positive ramification index, follows from Puiseux.

This file also computes coefficients and orders of polynomials under substitution.
We then combine local tests for elements of A:
* `reg_of_branch` and `Branch.hasOrder_some`: regularity (integrality over the
  polynomial ring) iff all branches over finite points are bounded. It is enough to check
  unwinding branches over the zeros of d.
* `mem_W_iff_charpoly`: the pole-order filtration is exactly characterized by
  degree bounds for characteristic polynomial coefficients.
  `A.chi a i` is the i-th coefficient as a polynomial (for regular a).
* `Unwinds.initial`: when all branches above a fixed point have order ≥n, their
  n-th coefficients are roots of a monic polynomial with coefficients read from
  the characteristic polynomial.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open LaurentSeries HahnSeries
attribute [local instance low] HahnSeries.powerSeriesAlgebra
open Polynomial hiding C expand

variable {k K F : Type} [Field k] [Field K] [Field F]

namespace Line

/-- None = infinity. -/
def coord (x : Option K) (e : ℕ+) : K⸨X⸩ :=
  match x with
  | none => single (-(e : ℤ)) 1
  | some y => C y + single (e : ℤ) 1

variable (x : Option K) (e : ℕ+)

@[simp] theorem coord_none :
    coord (none : Option K) e = single (-(e : ℤ)) 1 := rfl

@[simp] theorem coord_some (y : K) :
    coord (some y) e = C y + single (e : ℤ) 1 := rfl

theorem eval₂_single_eq (f : K[X]) (n : ℤ) :
    f.eval₂ C (single n 1) =
      ∑ i ∈ Finset.range (f.natDegree + 1), single ((i : ℤ)*n) (f.coeff i) := by
  simp [eval₂_eq_sum_range, single_pow, C_apply, single_mul_single]

theorem coeff_eval₂_single (f : K[X]) {n : ℤ} (hn : n ≠ 0) (m : ℕ) :
    (f.eval₂ C (single n 1)).coeff ((m : ℤ)*n) = f.coeff m := by
  rw [eval₂_single_eq]
  simp [coeff_single, mul_left_inj' hn]
  exact fun h => (coeff_eq_zero_of_natDegree_lt h).symm

theorem ne_zero_eval₂_single {f : K[X]} (hf : f ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    f.eval₂ C (single n 1) ≠ 0 := by
  intro h
  exact hf (Polynomial.ext fun m => by rw [← coeff_eval₂_single f hn m, h]; simp)
variable (ι : k →+* K)

theorem eval₂_coord_some (f : k[X]) (y : K) :
    f.eval₂ (C.comp ι) (coord (some y) e) =
      (taylor y (f.map ι)).eval₂ C (single (e : ℤ) 1) := by
  rw [← eval₂_map, taylor_apply, eval₂_comp]
  simp [add_comm]

theorem eval₂_coord_ne {f : k[X]} (hf : f ≠ 0) :
    f.eval₂ (C.comp ι) (coord x e) ≠ 0 := by
  have hf' := Polynomial.map_ne_zero (f := ι) hf
  cases x with
  | none => rw [← eval₂_map]; exact ne_zero_eval₂_single hf' (neg_ne_zero.mpr (by positivity))
  | some y =>
    rw [eval₂_coord_some]
    exact ne_zero_eval₂_single (mt (taylor_eq_zero _ _).mp hf') (by positivity)
end Line

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Paths_TWordsBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word basis, universal property, filtration and substitution

For finite alphabets, `Series.eval` is the universal property of the finite
truncations. In the infinite length case, homomorphisms taking letters
to the augmentation ideal are automatically filtration-continuous
(since we only have finitely many letters). We deduce an extensionality
lemma and construct substitution.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

variable {α β γ R S T : Type*}
  {l : List α}
  {m n : ℕ}

namespace Series

/-! ## Filtration by word length -/

/-! ## Splitting off a first letter -/

/-! ## Automatic continuity and extensionality -/

/-! ## Substitution -/

/-! ## Units -/

/-- Invertible elements commute with homomorphisms as regards inversion. -/
theorem map_ring_inverse {M N F : Type*} [MonoidWithZero M] [MonoidWithZero N]
    [FunLike F M N] [MonoidHomClass F M N] (φ : F) {x : M} (h : IsUnit x) :
    φ (Ring.inverse x) = Ring.inverse (φ x) :=
  left_inv_eq_right_inv (by rw [← map_mul, Ring.inverse_mul_cancel _ h, map_one])
    (Ring.mul_inverse_cancel _ (h.map φ))

end Series

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Integrals_FormalHol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal holonomy

The formal solution `H` of

`dH/dz = (∑_a e_a ω_a) H,    H(0)=1`

for given Taylor expansions `ω_a`: by repeated integration of formal series,
one word at a time. Leftmost letter is outermost integration.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.FormalHol
open PowerSeries

variable {K L α : Type*} [Field K] [Field L]

/-- Primitive with vanishing constant term. -/
def prim (f : K⟦X⟧) : K⟦X⟧ :=
  mk fun
    | 0 => 0
    | n+1 => coeff n f / (n+1)

lemma constantCoeff_prim (f : K⟦X⟧) : constantCoeff (prim f) = 0 := by
  simp [prim]

lemma coeff_succ_prim (f : K⟦X⟧) (n : ℕ) : coeff (n+1) (prim f) = coeff n f / (n+1) :=
  coeff_mk ..

lemma derivative_prim [CharZero K] (f : K⟦X⟧) : PowerSeries.derivative K (prim f) = f := by
  ext n; rw [coeff_derivative, coeff_succ_prim, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]

lemma map_prim (φ : K →+* L) (f : K⟦X⟧) : map φ (prim f) = prim (map φ f) := by
  ext (_|n) <;> simp [coeff_succ_prim, constantCoeff_prim, coeff_map]

/-- Individual word. -/
def word (ω : α → K⟦X⟧) : List α → K⟦X⟧
  | [] => 1
  | a :: l => prim (ω a * word ω l)

variable (n : ℕ) (ω : α → K⟦X⟧)

lemma map_word (φ : K →+* L) (l) :
    map φ (word ω l) = word (map φ ∘ ω) l := by
  induction l with
  | nil => simp [word]
  | cons a l ih => simp [word, map_prim, ih]

end OAI.NumberTheory.Transcendence.Curves.FormalHol
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_Echelon
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Galois-compatible triangular projection

Given coordinates of an arithmetic subspace, pivot projection gives an
operator of controlled height onto that subspace. We wish to preserve:
* Prescribed vanishing (coordinates zero before a cutoff).
* Invariance under semilinear symmetries (permuting coordinates).

We accept a whole family of coordinate orders to achieve both: average
the echelon projections arranged by those orders. This is useful when
a finite Galois set gives a compatible family, with polynomially many
orders.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Echelon

open Function Module Real
open scoped Classical

variable {K V J S T : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder S]

section

variable (key : J → S) (f : V →ₗ[K] J → K)

def poles : Set J :=
  {j | ∃ x : V, f x j ≠ 0 ∧ ∀ i, key i < key j → f x i = 0}

def select : V →ₗ[K] poles key f → K where
  toFun x j := f x j
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable {key f} [Fintype J]

theorem vanishes {x : V} {Z : Set J}
    (h : ∀ j ∈ Z, ∀ i, key i < key j → i ∈ Z)
    (hp : ∀ j ∈ poles key f, j ∈ Z → f x j = 0) :
    ∀ j ∈ Z, f x j = 0 := by
  by_contra! hn
  let bad := Finset.univ.filter fun j => j ∈ Z ∧ f x j ≠ 0
  obtain ⟨j,hj,hmin⟩ := bad.exists_min_image key (by simpa [bad,Finset.Nonempty])
  obtain ⟨_,hz,hne⟩ := Finset.mem_filter.mp hj
  refine hne (hp j ⟨x,hne,fun i hi => ?_⟩ hz)
  exact of_not_not fun he => hi.not_ge
    (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h j hz i hi,he⟩))

theorem bijective (hk : Injective key) (hf : Injective f) :
    Bijective (select key f) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply hf
    rw [map_zero]
    exact funext fun j => vanishes (key := key) (Z := Set.univ) (by simp)
      (fun i hi _ => congrFun hx ⟨i,hi⟩) j trivial
  intro v
  suffices ∀ Z : Finset (poles key f), ∃ x, ∀ i ∈ Z, f x i = v i by
    obtain ⟨x,hx⟩ := this Finset.univ
    exact ⟨x, funext fun i => hx i (Finset.mem_univ _)⟩
  intro Z
  induction Z using Finset.induction_on_max_value (fun (j : poles key f) => key j.val) with
  | empty => exact ⟨0, by simp⟩
  | insert j Z hj le ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy,hy'⟩ := j.property
    refine ⟨x + ((v j - f x j) / f y j) • y, fun i hi => ?_⟩
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [div_mul_cancel₀ _ hy, add_sub_cancel]
    · have ne : key i ≠ key j := fun he => hj (Subtype.ext (hk he) ▸ hi)
      rw [hy' i (lt_of_le_of_ne (le i hi) ne), mul_zero, add_zero, hx i hi]

variable (hk : Injective key) (hf : Injective f)

def eqv : V ≃ₗ[K] poles key f → K :=
  LinearEquiv.ofBijective (select key f) (bijective hk hf)

def interpolate : (J → K) →ₗ[K] V :=
  (eqv hk hf).symm.toLinearMap ∘ₗ LinearMap.pi (fun i => LinearMap.proj i.val)

end

/-- A polynomial cost. -/
@[expose] def expense (N : ℝ) := N + (N + N * (N + (N + N*N)))

end OAI.NumberTheory.Transcendence.Arith.Echelon
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Taylor_Lift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Infinitesimal lifting to power series

Common wrapper around Mathlib adic formal smoothness/unramifiedness.
Used e.g. to construct Taylor series on finite étale covers or lift Hasse derivatives.
The structure map to power series may be non-standard (not constant series).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Taylor
open PowerSeries

variable {R A S : Type*} [CommRing R] [CommRing A] [CommRing S] [Algebra R A]

theorem mk_iff {f g : S⟦X⟧} :
    Ideal.Quotient.mk (.span {X}) f = Ideal.Quotient.mk (.span {X}) g ↔
    constantCoeff f = constantCoeff g := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, X_dvd_iff,
    map_sub, sub_eq_zero]

section
variable [Algebra.FormallySmooth R A]
    (base : R →+* S⟦X⟧) (init : A →+* S)
    (h : ∀ r : R, constantCoeff (base r) = init (algebraMap R A r))

include h in
/-- Extend a map compatibly to series. -/
theorem exists_lift :
    ∃ f : A →+* S⟦X⟧,
    (∀ r, f (algebraMap R A r) = base r) ∧ ∀ a, constantCoeff (f a) = init a := by
  let := base.toAlgebra
  let I : Ideal S⟦X⟧ := .span {X}
  let q : A →ₐ[R] S⟦X⟧ ⧸ I :=
    { ((Ideal.Quotient.mk I).comp C).comp init with
        commutes' := by
          intro r
          apply mk_iff.mpr
          exact (constantCoeff_C _).trans (h r).symm }
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete q
  exact ⟨f.toRingHom, f.commutes,
    fun a => (mk_iff.mp (AlgHom.congr_fun hf a)).trans (constantCoeff_C _)⟩

end

variable (R) in
/-- Agreement on the base and on constants implies equality. -/
theorem ext [Algebra.FormallyUnramified R A] {f g : A →+* S⟦X⟧}
    (h : ∀ r : R, f (algebraMap R A r) = g (algebraMap R A r))
    (h0 : ∀ a, constantCoeff (f a) = constantCoeff (g a)) : f = g := by
  let := (g.comp (algebraMap R A)).toAlgebra
  let f' : A →ₐ[R] S⟦X⟧ := { f with commutes' := h }
  let g' : A →ₐ[R] S⟦X⟧ := { g with commutes' := fun _ => rfl }
  suffices f' = g' from congrArg AlgHom.toRingHom this
  let I : Ideal S⟦X⟧ := .span {X}
  apply Algebra.FormallyUnramified.ext_of_iInf I _ (fun a => mk_iff.mpr (h0 a))
  simpa using (inferInstance : IsHausdorff I S⟦X⟧).iInf_pow_smul

end OAI.NumberTheory.Transcendence.Curves.Taylor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Deep_CDGA_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weak graded-commutative (differential) rings

`GA` bundles a ring of "total" elements together with homogeneous
subgroups indexed by ℤ. We have strict graded commutativity (odd
elements square to zero). The grading is weak in that those subgroups
need neither span the ring nor be independent. This allows e.g. products,
germs and quotients without finiteness hypotheses. In particular, when
making cochain complexes we must take the actual indicated homogeneous
pieces, not the larger total ring! Calculations (e.g., building maps) can
stay mostly in the total ring, avoiding degree casts.

`CDGA` adds a differential of degree +1 on this same total ring.

Maps `GA.Hom`, `CDGA.Hom` work across universes. Write `φ.f` for the ring
map. `GA.deg0` is a central subring; write `φ.f0` for its induced map.

`A.Piece i` is the homogeneous piece (a typed wrapper with value `x.val`
and proof `x.property` of membership in `A.deg i`; reduces typeclass and
proof-term costs compared to the plain subtype). `A.deg0` means `A.Piece 0`.
`A.incl i` and `A.incl0` are bundled inclusions. `A.pieceEquiv` identifies
the wrapper with the usual mathlib submodule.

Implementation tip: for a concrete construction `def foo : GA` (or CDGA)
where users need to interchange `foo.carrier` with a concrete type, consider
`@[implicit_reducible] def` (as on `CDGA.only` below) for better interop.
This lets `rw` and typeclass resolution unfold it at implicit args/unification,
without the `simp` discrimination issues and performance risk of `abbrev`
(which can let `simp` reduce away just some occurrences of projections).
Prefer one form (concrete type vs GA carrier) consistently in a proof where
possible; e.g. extra instances indexed on the concrete type may not synthesize
on the carrier.

The separate file using `Cx` gives the actual complex of abelian groups.
-/

section

universe u

namespace OAI.NumberTheory.Transcendence

/-- A ring with designated homogeneous subgroups, strictly graded-commutative.
Not required to equal the direct sum! -/
structure GA where
  /-- The total ring. -/
  carrier : Type u
  [instRing : Ring carrier]
  /-- Elements of each degree. -/
  deg : ℤ → AddSubgroup carrier
  /-- Parity involution. -/
  sign : carrier →+* carrier
  sign_sign (x) : sign (sign x) = x
  one_mem : 1 ∈ deg 0
  mul_mem {i j x y} : x ∈ deg i → y ∈ deg j → x * y ∈ deg (i + j)
  sign_even {i x} : Even i → x ∈ deg i → sign x = x
  sign_odd {i x} : Odd i → x ∈ deg i → sign x = -x
  comm_even {i x} : Even i → x ∈ deg i → ∀ y, x * y = y * x
  comm_odd {i x} : Odd i → x ∈ deg i → ∀ y, x * y = sign y * x
  mul_self_odd {i x} : Odd i → x ∈ deg i → x * x = 0

namespace GA

attribute [instance] instRing
instance instCoeSortType : CoeSort GA (Type _) := ⟨carrier⟩

/-- A map preserving degrees and signs. -/
structure Hom (A B : GA) where
  f : A →+* B
  map_mem {i x} : x ∈ A.deg i → f x ∈ B.deg i
  map_sign (x : A) : f (A.sign x) = B.sign (f x)

attribute [simp] sign_sign one_mem Hom.map_sign

section
variable (A : GA) {i j : ℤ} {x y : A}

/-- Typed elements of a given degree. Isomorphic to the subtype
`↥(A.deg i)`; use this wrapper for better instance synthesis. -/
structure Piece (i : ℤ) where
  val : A
  property : val ∈ A.deg i

instance instCoeOutPieceCarrier : CoeOut (A.Piece i) A := ⟨Piece.val⟩
attribute [coe] Piece.val
attribute [simp] Piece.property

namespace Piece

variable {A}

@[ext] lemma ext {x y : A.Piece i} (h : (x : A) = y) : x = y := by
  cases x; cases y; cases h; rfl

instance instZero : Zero (A.Piece i) := ⟨⟨0, zero_mem _⟩⟩
instance instAdd : Add (A.Piece i) := ⟨fun x y => ⟨_, add_mem x.property y.property⟩⟩
instance instNeg : Neg (A.Piece i) := ⟨fun x => ⟨_, neg_mem x.property⟩⟩
instance instSub : Sub (A.Piece i) := ⟨fun x y => ⟨_, sub_mem x.property y.property⟩⟩
instance instSMulNat : SMul ℕ (A.Piece i) := ⟨fun n x => ⟨_, nsmul_mem x.property n⟩⟩
instance instSMulInt : SMul ℤ (A.Piece i) := ⟨fun n x => ⟨_, zsmul_mem x.property n⟩⟩

@[simp, norm_cast] lemma val_zero : ((0 : A.Piece i) : A) = 0 := rfl

@[simp, norm_cast] lemma val_add (x y : A.Piece i) :
    val (x + y) = (x : A) + y := rfl

@[simp, norm_cast] lemma val_sub (x y : A.Piece i) :
    val (x - y) = (x : A) - y := rfl

@[simp, norm_cast] lemma val_neg (x : A.Piece i) : val (-x) = -(x : A) := rfl

@[simp, norm_cast] lemma val_nsmul (n : ℕ) (x : A.Piece i) : val (n • x) = n • (x : A) := rfl

@[simp, norm_cast] lemma val_zsmul (n : ℤ) (x : A.Piece i) : val (n • x) = n • (x : A) := rfl

end Piece

end

end GA

/-- Weakly graded, strictly graded-commutative differential ring. -/
structure CDGA extends GA where
  d : carrier →+ carrier
  d_mem {i x} : x ∈ deg i → d x ∈ deg (i + 1)
  d_mul (x y) : d (x * y) = d x * y + sign x * d y
  d_sign (x) : d (sign x) = - sign (d x)
  d_d (x) : d (d x) = 0

instance instCoeSortCDGAType : CoeSort CDGA (Type _) := ⟨fun A => A.carrier⟩
instance instCoeCDGAGA : Coe CDGA GA := ⟨CDGA.toGA⟩

namespace CDGA

/-- Morphism of differential graded rings. -/
structure Hom (A B : CDGA) extends toGA : GA.Hom A B where
  map_d (x) : f (A.d x) = B.d (f x)

attribute [simp] d_sign d_d Hom.map_d

namespace Hom
variable {A B C D : CDGA}

instance instCoeHom : Coe (Hom A B) (GA.Hom A B) := ⟨toGA⟩

end Hom

end CDGA

/-! ## Rings concentrated in degree zero, and their adjunctions -/

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Fields_Automorphism
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Homogeneity of algebraically closed fields

Main results:

* `exists_algHom_tb` and `exists_equiv_tb`: prescribe images on a transcendence basis.
* `exists_extend`: extend a homomorphism from a small subfield to a field automorphism.
* `fixed_iff`: fixed elements under all automorphisms, in characteristic zero.
-/

section
noncomputable section

open Function Set IntermediateField Cardinal

universe u v

namespace OAI.NumberTheory.Transcendence.Fields

variable {F : Type*} {E : Type u} {D : Type v} [Field F] [Field E] [Field D]
  [Algebra F E] [Algebra F D]
  {I : Type*} {a : I → E} {b : I → D}
  {K : IntermediateField F E}

theorem exists_adjoin_equiv (ha : AlgebraicIndependent F a)
    (hb : AlgebraicIndependent F b) :
    ∃ e : adjoin F (range a) ≃ₐ[F] adjoin F (range b),
      ∀ i, (e ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ : D) = b i := by
  refine ⟨ha.aevalEquivField.symm.trans hb.aevalEquivField, fun i => ?_⟩
  let p : MvPolynomial I F := MvPolynomial.X i
  have h : ha.aevalEquivField (algebraMap _ _ p) =
      ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ :=
    Subtype.ext (by rw [ha.aevalEquivField_algebraMap_apply_coe]; exact MvPolynomial.aeval_X ..)
  rw [← h, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    hb.aevalEquivField_algebraMap_apply_coe]
  exact MvPolynomial.aeval_X ..

theorem exists_algHom_tb [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : AlgebraicIndependent F b) :
    ∃ f : E →ₐ[F] D, ∀ i, f (a i) = b i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha.1 hb
  have := ha.isAlgebraic_field
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E)
    ((adjoin F (range b)).val.comp e.toAlgHom)
  refine ⟨f, fun i => ?_⟩
  have h := DFunLike.congr_fun hf ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩
  exact h.trans (he i)

theorem cancel_small {x y z t : Cardinal.{u}} (h₁ : x + y = t) (h₂ : x + z = t)
    (h : x < ℵ₀ ∨ x < t) : y = z := by
  rcases lt_or_ge x ℵ₀ with hf | hi
  · rw [add_comm] at h₁ h₂
    exact (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₁.trans h₂.symm).le).antisymm
      (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₂.trans h₁.symm).le)
  have hx := h.resolve_left hi.not_gt
  have hi' := hi.trans hx.le
  have eq {w : Cardinal} (hw : x + w = t) : w = t :=
    (le_add_self.trans_eq hw).antisymm (not_lt.mp fun hw' =>
      (add_lt_of_lt hi' hx hw').ne hw)
  exact (eq h₁).trans (eq h₂).symm

end OAI.NumberTheory.Transcendence.Fields
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Lefschetz_Space
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Families of topological spaces

This file provides a lightweight wrapper `SpaceOver` for spaces over
a topological base and their total space (`forget`), restriction
(`onSet`), fibre (`fiber`), and pullback (`probe`). These are used to
express results like monodromy for families of diagrams. -/
section

open CategoryTheory Topology

namespace OAI.NumberTheory.Transcendence.Betti

/-- A space over the topological base `B`. -/
structure SpaceOver (B : Type) [TopologicalSpace B] where
  X : Type
  [inst : TopologicalSpace X]
  π : C(X, B)

namespace SpaceOver

attribute [instance] inst

variable {B S T U : Type} [TopologicalSpace B] [TopologicalSpace S]
    [TopologicalSpace T] [TopologicalSpace U]
    {Y Z W : SpaceOver B}

structure Hom (Y Z : SpaceOver B) where
  hom : C(Y.X, Z.X)
  «over» (y : Y.X) : Z.π (hom y) = Y.π y

attribute [simp] Hom.over

instance instCategory : Category (SpaceOver B) where
  Hom := Hom
  id Y := ⟨ContinuousMap.id Y.X, fun _ ↦ rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun _ ↦ (g.over _).trans (f.over _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] lemma Hom.ext {f g : Y ⟶ Z} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

@[simp] lemma id_hom : (𝟙 Y : Y ⟶ Y).hom = ContinuousMap.id _ := rfl

@[simp] lemma comp_hom (f : Y ⟶ Z) (g : Z ⟶ W) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-! ## Functors -/

/-! ## Transformations -/

/-! ## Change of base and constant family -/

end SpaceOver
end OAI.NumberTheory.Transcendence.Betti
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MatrixApprox_Factor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rank factorizations

* Factor a matrix through scalars indexed by any finite set of sufficient size
  (`LowRank.factor`, and `LowRank.factor_small` controlling the factors).
* Select a maximal minor; both corresponding row and column expansions
  have coefficients bounded by 1.
* Rank lower bound witness: a two-sided operation producing an identity.
* The `basisMap` for an index function and extensions by zero.
* Applications to block diagonals.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q K : Type*} {A : Matrix m n K}

section basisMap

section

variable (K) [Zero K] [One K]

open Classical in
/-- Matrix sending basis vector `j` to basis vector `f j`. -/
def basisMap (f : n → m) : Matrix m n K := (1 : Matrix m m K).submatrix id f

theorem basisMap_apply [DecidableEq m] (f : n → m) (i j) :
    basisMap K f i j = if i = f j then 1 else 0 := by
  simp only [basisMap, submatrix_apply, one_apply, id_eq]
  congr

@[simp]
theorem basisMap_id [DecidableEq m] :
    basisMap K (id : m → m) = 1 := by
  ext; rw [basisMap_apply, one_apply]; rfl

end

section

variable [Semiring K]

theorem mul_basisMap [Fintype n] (A : Matrix m n K) (f : p → n) :
    A * basisMap K f = A.submatrix id f := by
  classical
  ext
  simp [mul_apply, basisMap_apply]

theorem basisMap_comp (K : Type*) [Semiring K] [Fintype n] (f : n → m) (g : p → n) :
    basisMap K (f ∘ g) = basisMap K f * basisMap K g := by
  rw [mul_basisMap]
  rfl

end

end basisMap

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MatrixApprox_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Change of coordinates

`Coord m n K` is a change of coordinates (mutually inverse pair of
matrices), from `n` to `m`. For `G : Coord m n K`, `H : Coord p q K`,
`G.change H` takes a matrix from `q` to `n` and returns a matrix from
`p` to `m`.

* Composition: `Coord.comp_change`, `Coord.change_mul`.
* Constructors: `Coord.of` (check inverse with any decidable equalities),
  `perm`, `refl`, `map`, `diagonal`, `kronecker`, `blockDiagonal`, ...
* Estimates `Near.change`, `Coord.Small.comp`, ...
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

open scoped Kronecker

variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]

namespace Coord

section

variable [Semiring K]

@[simps]
def of [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K)
    (h : A * B = 1) (h' : B * A = 1) : Coord m n K where
  mat := A
  inv := B
  mat_inv := by intro; rw [h]; congr; exact Subsingleton.elim ..
  inv_mat := by intro; rw [h']; congr; exact Subsingleton.elim ..

@[ext]
theorem ext {G H : Coord m n K} (h : G.mat = H.mat) : G = H := by
  classical
  have e : G.inv = H.inv := by
    rw [← Matrix.mul_one G.inv, ← H.mat_inv, ← Matrix.mul_assoc, ← h,
        inv_mat, Matrix.one_mul]
  cases G; cases H
  exact Coord.mk.injEq .. |>.mpr ⟨h, e⟩

variable (G : Coord m n K)

@[simp] theorem symm_mat : G.symm.mat = G.inv := rfl
@[simp] theorem symm_inv : G.symm.inv = G.mat := rfl
@[simp] theorem symm_symm : G.symm.symm = G := rfl

variable (K) in
/-- Coordinate change attached to a bijection; sends basis vector
`i` to basis vector `e i`. -/
@[simps]
def perm (e : n ≃ m) : Coord m n K where
  mat := basisMap K e
  inv := basisMap K e.symm
  mat_inv := by intro; rw [← basisMap_comp]; simp
  inv_mat := by intro; rw [← basisMap_comp]; simp

variable (K m) in
def refl : Coord m m K := perm K (.refl _)

@[simp]
theorem perm_symm (e : n ≃ m) : (perm K e).symm = perm K e.symm := rfl

@[simp] theorem refl_mat [DecidableEq m] : (refl K m).mat = 1 := basisMap_id _
@[simp] theorem refl_inv [DecidableEq m] : (refl K m).inv = 1 := basisMap_id _
@[simp] theorem refl_symm : (refl K m).symm = refl K m := rfl

variable (H : Coord p q K)

@[simp] theorem refl_change (A : Matrix m n K) :
    (refl K m).change (refl K n) A = A := by
  classical
  simp [change]

@[simp]
theorem change_one [DecidableEq m] [DecidableEq n] :
    G.change G 1 = 1 := by simp [change]

@[simp] theorem change_zero : G.change H 0 = 0 := by simp [change]

variable [Semiring L] {F : Type*} [FunLike F K L] [RingHomClass F K L]

@[simps]
def map (σ : F) : Coord m n L where
  mat := G.mat.map σ
  inv := G.inv.map σ
  mat_inv := by intro; rw [← Matrix.map_mul, mat_inv, Matrix.map_one] <;> simp
  inv_mat := by intro; rw [← Matrix.map_mul, inv_mat, Matrix.map_one] <;> simp

end

section

variable [CommSemiring K]

@[simps (rhsMd := .default)]
def kronecker (G : Coord m n K) (H : Coord p q K) :
    Coord (m × p) (n × q) K := by
  classical
  exact of (G.mat ⊗ₖ H.mat) (G.inv ⊗ₖ H.inv)
    (by rw [← mul_kronecker_mul, mat_inv, mat_inv, one_kronecker_one])
    (by rw [← mul_kronecker_mul, inv_mat, inv_mat, one_kronecker_one])

@[simps]
def transpose (G : Coord m n K) : Coord n m K where
  mat := G.matᵀ
  inv := G.invᵀ
  mat_inv := by intro; rw [← transpose_mul, inv_mat, transpose_one]
  inv_mat := by intro; rw [← transpose_mul, mat_inv, transpose_one]

end

section

variable [Semiring K]

@[simps (rhsMd := .default)]
def ofUnits [DecidableEq m] (U : (Matrix m m K)ˣ) : Coord m m K :=
  of U (↑U⁻¹) U.mul_inv U.inv_mul

variable [DecidableEq ι] [Fintype ι]

@[simps (rhsMd := .default)]
def blockDiagonal (G : ι → Coord m n K) : Coord (m × ι) (n × ι) K := by
  classical
  refine of (Matrix.blockDiagonal fun i => (G i).mat)
    (Matrix.blockDiagonal fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)

variable {μ ν ρ τ : ι → Type*}
  [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
  [∀ i, Fintype (ρ i)] [∀ i, Fintype (τ i)]

@[simps (rhsMd := .default)]
def blockDiagonal' (G : ∀ i, Coord (μ i) (ν i) K) :
    Coord (Σ i, μ i) (Σ i, ν i) K := by
  classical
  refine of (Matrix.blockDiagonal' fun i => (G i).mat)
    (Matrix.blockDiagonal' fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)

end

end Coord


end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MatrixApprox_Route
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrices routing blocks

`route f A` applies `A i` to block `i` and sends the result into
block `f i`. This generalizes `blockDiagonal`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker

variable {m n p q ι κ τ R S : Type*}

def blockAt (A : Matrix (m × κ) (n × ι) R) (j : κ) (i : ι) : Matrix m n R :=
  A.submatrix (fun x => (x, j)) fun y => (y, i)

@[simp] theorem blockAt_apply (A : Matrix (m × κ) (n × ι) R) (j i x y) :
    blockAt A j i x y = A (x,j) (y,i) := rfl

theorem block_ext {A B : Matrix (m × κ) (n × ι) R}
    (h : ∀ j i, blockAt A j i = blockAt B j i) : A = B := by
  ext ⟨x, j⟩ ⟨y, i⟩
  exact congrFun (congrFun (h j i) x) y

theorem blockAt_mul [Fintype n] [Fintype ι] [NonUnitalNonAssocSemiring R]
    (A : Matrix (m × κ) (n × ι) R) (B : Matrix (n × ι) (p × τ) R) (j l) :
    blockAt (A * B) j l = ∑ i, blockAt A j i * blockAt B i l := by
  ext x y
  simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]

section Def

variable [Zero R] [DecidableEq κ] (f : ι → κ) (A : ι → Matrix m n R)

def route : Matrix (m × κ) (n × ι) R :=
  .of fun a b => if a.2 = f b.2 then A b.2 a.1 b.1 else 0

theorem route_apply (a b) :
    route f A a b = if a.2 = f b.2 then A b.2 a.1 b.1 else 0 := rfl

theorem blockAt_route (j i) :
    blockAt (route f A) j i = if j = f i then A i else 0 := by
  ext
  rw [blockAt_apply, route_apply]
  split_ifs <;> rfl

theorem route_id (B : κ → Matrix m n R) : route id B = blockDiagonal B := by
  ext ⟨x,j⟩ ⟨y,i⟩
  simp [route_apply, blockDiagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl

theorem route_one [One R] [DecidableEq m] :
    route id (fun _ : κ => (1 : Matrix m m R)) = 1 := by
  rw [route_id]
  exact blockDiagonal_one

end Def

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_MixedTate_Cell_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cell complexes

Here a `Cell C` is a formal finite complex of objects of a category
`C`. These formal complexes are our basic objects for many constructions:
* Cohomology (of varieties, pairs, etc.) and period comparisons by
  means of diagram-level zigzags;
* The category of geometric motives, essentially a localization on
  these formal complexes.

Concretely this is a strictly finite complex in the additive envelope of
`C`. For ease of use we keep a single index type and a degree function;
Mathlib's `Mat_` or similar constructions degree-by-degree tend to introduce
dependent types. Also this permits finite data (algorithmic use).

Grading convention: `deg` is the **chain** degree, so that a single
`X` in degree one corresponds in cohomological conventions to
the complex concentrated in degree −1, or `X[1]`. Consequently in
**cochains** `A.coh P`, the total (cohomological) degree is
`A.deg i + (internal degree)`. Total differential convention:
horizontal = cell direction (pull back by matrix entries),
vertical sign `(-1)^(A.deg i)`.

API:
* Notation `X ⟶ℤ Y` = `FreeAbelianGroup (X ⟶ Y)`, generators
  `FreeAbelianGroup.of`; `ZArrow.comp` for composition. No
  preadditive structure on `C` needed.
* `Cell C` is a preadditive category. Objects `A : Cell C`, matrix
  maps `f : A ⟶ B`; entries `f.f i j : A.X i ⟶ℤ B.X j`.
  `Cell.comp_f` expands a composite.
* `A.coh P` is a `Cx` for a presheaf complex `P : Cᵒᵖ ⥤ Cx`;
  use syntax `x : (A.coh P).E n` for cochains consistently
  (rather than definitionally equal `A.Cochain P n` syntax).
  Term `x.val i q` in degree `q` of `P(A.X i)`, zero unless
  `A.deg i + q = n` (`x.supp i q h`). Expand the differential
  with `Cell.val_d` (auto (q-1)) or `Cell.val_d'`.
* `Cell.pull P f : B.coh P ⟶ A.coh P`; `Cell.val_pull` to expand.

Tip: spell out the universes of `Cx` explicitly while proving
theorems if `simp` unexpectedly doesn't simplify, due to universe
metavariables.
-/

section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

universe v u w
variable {C : Type u} [Category.{v} C]

/-- Formal integral sums of arrows. -/
scoped notation:10 X:10 " ⟶ℤ " Y:11 => FreeAbelianGroup (X ⟶ Y)

open Opposite

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_AnalyticMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Analyticity of matrix expressions, entrywise
-/

section

namespace OAI.NumberTheory.Transcendence

open Matrix

variable {m n p 𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {x : E}
    [Fintype n]

variable [DecidableEq n]

section

variable (A : E → Matrix n n 𝕜)
    (hA : ∀ i j, AnalyticAt 𝕜 (fun z => A z i j) x)
include hA

lemma analyticAt_det : AnalyticAt 𝕜 (fun z => (A z).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hA (σ i) i)

lemma analyticAt_adjugate (i j) :
    AnalyticAt 𝕜 (fun z => (A z).adjugate i j) x := by
  simp only [adjugate_apply]
  apply analyticAt_det
  intro i' j'
  by_cases h : i' = j
  · subst i'
    simp only [updateRow_self]
    exact analyticAt_const
  · simp only [updateRow_ne h]
    exact hA i' j'

lemma analyticAt_matrix_inv (hne : (A x).det ≠ 0) (i j) :
    AnalyticAt 𝕜 (fun z => (A z)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((analyticAt_det A hA).inv hne).mul (analyticAt_adjugate A hA i j)

end

lemma analyticAt_GL_inv (A : E → GL n 𝕜)
    (hA : ∀ i j, AnalyticAt 𝕜 (fun z => (A z).val i j) x) (i j) :
    AnalyticAt 𝕜 (fun z => (A z)⁻¹.val i j) x := by
  simp only [GeneralLinearGroup.coe_inv]
  exact analyticAt_matrix_inv _ hA (Matrix.isUnits_det_units (A x)).ne_zero i j

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_Batcher
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bitonic sorting

Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g. section Network is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.
-/

section

namespace OAI.NumberTheory.Transcendence.Batcher

/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

section Network

/-- A contiguous block of records in the network. -/
abbrev Wires (b : ℕ) (α : Type*) := Fin (2 ^ b) → α

theorem double_width (b : ℕ) : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_two]

/-- Read the first half of a block. -/
def lo {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i, by rw [double_width]; omega⟩

/-- Read the second half of a block. -/
def hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i + 2 ^ b, by rw [double_width]; omega⟩

/-- Write the two halves of a block. -/
def join {b : ℕ} {α : Type*} (x y : Wires b α) (i : Fin (2 ^ (b + 1))) : α :=
  if h : (i : ℕ) < 2 ^ b then x ⟨i, h⟩
  else y ⟨i - 2 ^ b, by have := double_width b; have := i.isLt; omega⟩

@[simp] theorem lo_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    lo (join x y) = x := by funext i; simp [lo, join, i.isLt]

@[simp] theorem hi_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    hi (join x y) = y := by funext i; simp [hi, join]

@[simp] theorem join_lo_hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) :
    join (lo x) (hi x) = x := by
  funext i
  simp only [join, lo, hi]
  split <;> congr 1
  apply Fin.ext
  change i.val - 2 ^ b + 2 ^ b = i.val
  omega

variable {α : Type*} [LinearOrder α]

/-- Value written at the smaller index of a comparator. -/
def lower (up : Bool) (x y : α) : α := if up then min x y else max x y

/-- Value written at the larger index of a comparator. -/
def upper (up : Bool) (x y : α) : α := if up then max x y else min x y

/-- One merge phase. The two recursive calls are parallel disjoint blocks. -/
def merge : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x =>
    join (merge b up (fun i ↦ lower up (lo x i) (hi x i)))
      (merge b up (fun i ↦ upper up (lo x i) (hi x i)))

/-- Sort a block, with ascending order requested by `true`. -/
def sort : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x => merge (b + 1) up (join (sort b true (lo x)) (sort b false (hi x)))

end Network

/-!
# Record multiplicities in the bitonic network

Each comparator outputs its two inputs in one of the two orders. Consequently the
list of records in a whole block is permuted by the network, including repeated records.
-/

/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

section Pulse

/-- A periodic sequence whose first `ones` positions after shifting are true. -/
def pulse (width shift ones i : ℕ) : Bool := decide ((i + shift) % width < ones)

end Pulse

/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

section Correct

/-- The Boolean block with `k` ones in the specified order. -/
def orderedBits (b : ℕ) (up : Bool) (k : ℕ) : Wires b Bool :=
  fun i ↦ if up then decide (2 ^ b - k ≤ i.val) else decide (i.val < k)

end Correct

/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

section Routing

/-- The comparator partner of an array index in a layer with stride `2^j`. -/
def partner (j x : ℕ) : ℕ := x ^^^ 2 ^ j

@[simp] theorem partner_partner (j x : ℕ) : partner j (partner j x) = x :=
  Nat.xor_xor_cancel_right x (2 ^ j)

/-- A comparator partner is a valid position in the same power-of-two array. -/
theorem partner_lt {b j x : ℕ} (hx : x < 2 ^ b) (hj : j < b) : partner j x < 2 ^ b :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hj)

end Routing

/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

section Layers

variable {α : Type*}

/-- Read an aligned block of `2^k` records from the global array. -/
def block (k site : ℕ) (x : ℕ → α) : Wires k α := fun i ↦ x (site * 2 ^ k + i)

variable [LinearOrder α]

/-- A layer with stride `2^j`. The direction function is shared by the
positions of each block being merged. -/
def comparatorLayer (j : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (i : ℕ) : α :=
  let p := partner j i
  if i < p then lower (direction i) (x i) (x p) else upper (direction i) (x p) (x i)

/-- Strides in a phase are applied from `2^(k-1)` down to one. -/
def runStrides : ℕ → (ℕ → Bool) → (ℕ → α) → (ℕ → α)
  | 0, _, x => x
  | k + 1, direction, x => runStrides k direction (comparatorLayer k direction x)

/-- Even-numbered blocks in phase `a` are ascending. -/
def phaseDirection (a i : ℕ) : Bool := decide ((i / 2 ^ a) % 2 = 0)

@[simp] theorem phaseDirection_block (a site : ℕ) {i : ℕ} (hi : i < 2 ^ a) :
    phaseDirection a (site * 2 ^ a + i) = decide (site % 2 = 0) := by
  simp [phaseDirection, Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hi]

/-- Execute phases one through `a`, choosing the comparator directions
from the global block numbers. -/
def runPhases : ℕ → (ℕ → α) → (ℕ → α)
  | 0, x => x
  | a + 1, x => runStrides (a + 1) (phaseDirection (a + 1)) (runPhases a x)

end Layers

/-! ## Explicit-layer API -/

variable {α : Type*} [LinearOrder α]

structure Layer (b : ℕ) where
  j : Fin b
  a : ℕ

variable {b : ℕ}

def xorBit (j : Fin b) (i : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨partner j i, partner_lt i.isLt j.isLt⟩

def Layer.minSel (l : Layer b) (i : ℕ) : Bool :=
  (i.testBit l.j == i.testBit l.a)

def advance (x : Wires b α) (l : Layer b) : Wires b α :=
  fun i =>
    let a := x i
    let b := x (xorBit l.j i)
    if l.minSel i then min a b else max a b

def firstBlock (b : ℕ) {σ : Type*} (x : ℕ → σ) : Wires b σ := fun i => x i

def strides (b a : ℕ) : (k : ℕ) → k ≤ b → List (Layer b)
  | 0, _ => []
  | k+1, h => ⟨⟨k,h⟩,a⟩ :: strides b a k (by omega)

@[simp] theorem length_strides (a k : ℕ) (h : k ≤ b) :
    (strides b a k h).length = k := by
  induction k <;> simp [strides, *]

def phases (b : ℕ) : (a : ℕ) → a ≤ b → List (Layer b)
  | 0, _ => []
  | a+1, h => phases b a (by omega) ++ strides b (a+1) (a+1) h

theorem length_phases (a : ℕ) (h : a ≤ b) :
    (phases b a h).length ≤ a ^ 2 := by
  induction a with
  | zero => simp [phases]
  | succ a ih =>
    rw [phases,List.length_append,length_strides]
    apply (Nat.add_le_add_right (ih (by omega)) _).trans
    rw [pow_two,pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

def layers (b : ℕ) : List (Layer b) := phases b b le_rfl

theorem length_layers (b : ℕ) : (layers b).length ≤ b ^ 2 := length_phases _ _

def logbook (x : Wires b α) (i : Fin ((layers b).length + 1)) : Wires b α :=
  ((layers b).take i).foldl advance x

@[simp] theorem logbook_first (x : Wires b α) : logbook x 0 = x := by simp [logbook]

theorem logbook_succ (x : Wires b α) (i : Fin (layers b).length) :
    logbook x i.succ = advance (logbook x i.castSucc) ((layers b).get i) := by
  simp only [logbook, Fin.val_succ, Fin.val_castSucc,
    List.take_succ_eq_append_getElem i.isLt, List.foldl_append]
  rfl

end OAI.NumberTheory.Transcendence.Batcher
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_InHull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mass-bounded complex linear combinations

Used especially for path sums in continuation lemmas, where it is helpful
to retain control of coefficients while taking sums and products.
-/

section

namespace OAI.NumberTheory.Transcendence
variable {E F G : Type*}

section
variable [AddCommGroup E] [Module ℂ E]

/-- A combination from `S` with sum of coefficient norms at most the given cost. -/
inductive InHull (S : Set E) : ℝ → E → Prop where
| zero : InHull S 0 0
| atom {x : E} (hx : x ∈ S) (a : ℂ) : InHull S ‖a‖ (a • x)
| add {x y : E} {s t : ℝ} :
    InHull S s x → InHull S t y → InHull S (s+t) (x+y)
| mono {x : E} {s t : ℝ} :
    InHull S s x → s ≤ t → InHull S t x

end

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_HullApprox
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approximate combinations

For tracking bounded expansions and their error with a common precision budget.
-/

section
namespace OAI.NumberTheory.Transcendence

open Real (exp log)

variable {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- Norm-bounded and approximable by a combination, with precision
relative to the bound. Natural logarithmic conventions. -/
def HullApprox (S : Set E) (h p : ℝ) (x : E) : Prop :=
  ‖x‖ ≤ exp h ∧ ∃ y, InHull S (exp h) y ∧ ‖y‖ ≤ exp h ∧ ‖x - y‖ ≤ exp (h - p)

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Tropical_Crossing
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
-- module Solutions.OAIQ847CP.Transcendence_Torsion_ZHat
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Profinite integers

We use the product of the p-adic integers, with its product topology.
Here we develop its reduction maps and their inverse-limit property.
Also records our name `QZ` for rational numbers mod 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

instance zhatFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-- Profinite integers -/
abbrev ZHat := ∀ p : Nat.Primes, ℤ_[p.val]

namespace ZHat
open Function Topology Filter

/-- Coordinate projection. -/
def proj (p : Nat.Primes) : ZHat →+* ℤ_[p.val] :=
  Pi.evalRingHom _ _

@[simp] lemma proj_apply (p : Nat.Primes) (x : ZHat) : proj p x = x p := rfl

lemma dvd_iff {x y : ZHat} : x ∣ y ↔ ∀ p, x p ∣ y p := by
  refine ⟨fun h p => map_dvd (proj p) h, fun h => ?_⟩
  choose z hz using h
  exact ⟨z, funext hz⟩

lemma prime_pow_dvd (p : Nat.Primes) (k : ℕ) {x : ZHat} :
    (p.val : ZHat) ^ k ∣ x ↔ (p.val : ℤ_[p.val]) ^ k ∣ x p := by
  simp only [dvd_iff, Pi.pow_apply, Pi.natCast_apply]
  refine ⟨fun h => h p, fun h q => ?_⟩
  rcases eq_or_ne q p with (rfl | hp)
  · exact h
  · have hunit : IsUnit (p.val : ℤ_[q.val]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, Nat.coprime_primes q.2 p.2]
      exact fun e => hp (Subtype.ext e)
    exact (hunit.pow k).dvd

lemma exists_mod (m : ℕ) (h : m ≠ 0) :
    ∃ f : ZHat →+* ZMod m, ∀ x, f x = 0 → (m : ZHat) ∣ x := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p k hp =>
    let q : Nat.Primes := ⟨p, hp⟩
    have : Fact p.Prime := ⟨hp⟩
    change ∃ f : ZHat →+* ZMod (q.val ^ k), _
    refine ⟨(PadicInt.toZModPow k).comp (proj q), fun x hx => ?_⟩
    rw [Nat.cast_pow, prime_pow_dvd q]
    rwa [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  | coprime a b ha hb hc ia ib =>
    obtain ⟨f, hf⟩ := ia (by omega)
    obtain ⟨g, hg⟩ := ib (by omega)
    let e := (ZMod.chineseRemainder hc).symm
    refine ⟨e.toRingHom.comp (f.prod g), fun x hx => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (e.map_eq_zero_iff.mp hx)
    have hab : IsCoprime (a : ZHat) (b : ZHat) := by
      simpa using hc.isCoprime.map (Int.castRingHom ZHat)
    rw [Nat.cast_mul]
    exact hab.mul_dvd (hf x h₁) (hg x h₂)

/-- Reduction modulo `m` -/
def mod (m : ℕ) [NeZero m] : ZHat →+* ZMod m :=
  (exists_mod m (NeZero.ne _)).choose

section Mod
variable (m : ℕ) [NeZero m]

lemma mod_eq_zero (x : ZHat) :
    mod m x = 0 ↔ (m : ZHat) ∣ x := by
  refine ⟨(exists_mod m (NeZero.ne _)).choose_spec _, ?_⟩
  rintro ⟨y, rfl⟩
  simp

lemma mod_eq (x y : ZHat) :
    mod m x = mod m y ↔ (m : ZHat) ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, mod_eq_zero]

lemma surjective_mod : Surjective (mod m) :=
  ZMod.ringHom_surjective _

@[fun_prop]
lemma continuous_mod : Continuous (mod m) := by
  refine continuous_iff_isClosed.mpr (fun s _ => ?_)
  rw [show mod m ⁻¹' s = ⋃ i ∈ s, {x | mod m x = i} by ext; simp]
  refine s.toFinite.isClosed_biUnion (fun i _ => ?_)
  obtain ⟨y, rfl⟩ := surjective_mod m i
  let f (z : ZHat) := (m : ZHat) * z + y
  rw [show {x | mod m x = mod m y} = Set.range f by
    ext x
    simp only [Set.mem_ofPred_eq, mod_eq, dvd_def, sub_eq_iff_eq_add, Set.mem_range, f]
    exact exists_congr fun _ => eq_comm]
  exact (isCompact_range (by unfold f; fun_prop)).isClosed
end Mod

end ZHat
end OAI.NumberTheory.Transcendence
end
end
end


