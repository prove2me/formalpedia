-- Prove2me | Definitions.hex_ce.hex_6f.Def_OAIQ844VE041
-- name    : OAIQ844VE041
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:54:38.143865+00:00
-- url     : https://prove2.me/theorems/ce6f93d8-cc78-5170-9ddd-a4ec739a2a95
-- title:
--   Definitions bundle OAIQ844VE041 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 943 declarations of OpenAI's Lean: 511 definitions, 9 inductive types or structures, 6 instances, 416 theorems and 1 other declaration. The definitions and types are `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Configure.dec`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Configure.query`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Configure.tick`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Configure.trail`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Configure.z`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Dictionary.Domain`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Dictionary.apply`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Dictionary.atSort`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Dictionary.eval`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Dictionary.fallback`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Dictionary.family`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Dictionary.put`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Dictionary.read`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Dictionary.world`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Ultra.Seq`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Ultra.inj`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Ultra.prod`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Ultra.push`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Ultra.rel`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Ultra.test`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_193`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_203`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_208`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_211`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_214`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_217`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_219`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_221`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_236`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_265`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_273`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_484`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_118`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_119`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_123`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_125`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_127`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_133`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_135`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_5067_1_163` and 480 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_GrowthComparison`, `EffectiveVojta_HomogeneousEquations`, `EffectiveVojta_ManySortedModel_Arithmetic`, `EffectiveVojta_ManySortedModel_Dictionary`, `EffectiveVojta_ManySortedModel_Operations`, `EffectiveVojta_ManySortedModel_SaturatedCompactness`, `EffectiveVojta_ManySortedModel_SearchConfiguration`, `EffectiveVojta_Obstruction_AsymptoticEstimates`, `EffectiveVojta_Obstruction_CostTransfer`, `EffectiveVojta_Obstruction_ObstructionOfNetworks`, `EffectiveVojta_Obstruction_ProbeBounds`, `EffectiveVojta_Obstruction_TransportCosts`, `EffectiveVojta_ProjectivePatches`, `EffectiveVojta_Transfer_DensityBound`, `EffectiveVojta_Transfer_DominatingDensity`, `EffectiveVojta_Transfer_JacobianDescent`, `EffectiveVojta_Transfer_LimitingGloballyValuedField`, `EffectiveVojta_Transfer_LoebIntegral`, `EffectiveVojta_Transfer_LoebMeasure`, `EffectiveVojta_Transfer_ScaledValuations`, `Transcendence_Arith_Adelic_Basic`, `Transcendence_Arith_Gauge_Basic`, `Transcendence_Arith_Gauge_Defs`, `Transcendence_Arith_Gauge_Det`, `Transcendence_Arith_Gauge_Operations`, `Transcendence_Arith_Place_Budget`, `Transcendence_Arith_Scl_Rules`, `Transcendence_Fields_Kaehler`, `Transcendence_MatrixApprox_PiKronecker`, `Transcendence_Shared_FieldDerivation`, `Transcendence_Shared_TensorPower`, `Vojta_Geometry_ArithmeticJacobian_BoundedDegree`, `Vojta_Geometry_ArithmeticJacobian_ConjugateTensor`, `Vojta_Geometry_ArithmeticJacobian_MarkedPrimes`, `Vojta_Geometry_InvariantTheory_LeviInvariant`, `Vojta_Geometry_InvariantTheory_Matrices`, `Vojta_Geometry_InvariantTheory_OptimalWeight`, `Vojta_Geometry_InvariantTheory_Separation`, `Vojta_Geometry_InvariantTheory_StatePolytope`, `Vojta_Geometry_InvariantTheory_TensorCertificate`, `Vojta_Geometry_InvariantTheory_TensorCoordinates`, `Vojta_Geometry_LogDifferential_Basic`, `Vojta_Geometry_LogDifferential_Elimination`, `Vojta_Geometry_LogDifferential_FieldTower`, `Vojta_Geometry_LogDifferential_Isometry`, `Vojta_Geometry_LogDifferential_TangentExtension`, `Vojta_Geometry_LogDifferential_UnitCriterion`, `Vojta_Geometry_Slope_Admissibility`, `Vojta_Geometry_Slope_JacobianControl`, `Vojta_Geometry_Slope_JacobianEnvelope`, `Vojta_Geometry_Slope_QuotientSeminorm`, `Vojta_Geometry_Slope_TangentMetric`, `Vojta_Geometry_Slope_TangentSlopeBound`, `Vojta_Geometry_Slope_TangentTensorCriterion`, `Vojta_Geometry_Slope_TensorSlopeBound`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE000`, `OAIQ844VE002`, `OAIQ844VE003`, `OAIQ844VE006`, `OAIQ844VE007`, `OAIQ844VE008`, `OAIQ844VE015`, `OAIQ844VE016` and `OAIQ844VE017` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE054` and `OAIQ844VE072`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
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
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UnitInterval
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_76.hex_27.Def_OAIQ844VE000
import Definitions.hex_e5.hex_7b.Def_OAIQ844VE002
import Definitions.hex_7f.hex_3a.Def_OAIQ844VE003
import Definitions.hex_3e.hex_a4.Def_OAIQ844VE006
import Definitions.hex_fb.hex_1c.Def_OAIQ844VE007
import Definitions.hex_23.hex_da.Def_OAIQ844VE008
import Definitions.hex_1a.hex_b2.Def_OAIQ844VE015
import Definitions.hex_4b.hex_e0.Def_OAIQ844VE016
import Definitions.hex_e0.hex_02.Def_OAIQ844VE017

section
-- module Solutions.OAIQ844VE.EffectiveVojta_GrowthComparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Growth comparisons and standard part

For a nonnegative scale `H`, `Modest H x` means `x = O(H)`, `Little H x`
means `x = o(H)`, and `Minor H x` means `x ≤ o(H)`. `Limited` and `Tiny`
specialize boundedness and infinitesimality to scale one. `Unlimited x`
requires `x` to exceed every standard natural number.

The standard part `st x` defaults to zero outside the limited elements.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open ArchimedeanClass

variable {K : Type*}

variable [Field K] [LinearOrder K]

variable [IsStrictOrderedRing K]

variable {H H' x y z : K}
variable {ι : Type*} {s : Finset ι} {f : ι → K}

lemma Little.lt (h : Little H x) (hH : 0 < H) (n : ℕ) : n * |x| < H := by
  have h' := h (2 * n)
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at h'
  linarith

lemma little_iff_mk (hH : 0 < H) : Little H x ↔ mk H < mk x := by
  simp only [mk_lt_mk, abs_of_pos hH, nsmul_eq_mul]
  exact ⟨fun h => h.lt hH, fun h n => (h n).le⟩

lemma modest_iff_limited_div (hH : 0 < H) : Modest H x ↔ Limited (x / H) := by
  simp only [Modest, Limited, abs_div, abs_of_pos hH, div_le_iff₀ hH]

lemma Modest.limited_div (h : Modest H x) : Limited (x / H) := by
  obtain ⟨n, hn⟩ := h
  rcases eq_or_ne H 0 with rfl | hnz
  · exact ⟨0, by simp⟩
  · refine ⟨n, ?_⟩
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hnz)]
    exact hn.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg n))

/-! ## Modest -/

namespace Modest

lemma sub (hx : Modest H x) (hy : Modest H y) : Modest H (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma trans (hx : Modest H x) (h : Modest H' H) : Modest H' x := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := h
  refine ⟨n * m, ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  exact hn.trans (mul_le_mul_of_nonneg_left ((le_abs_self H).trans hm) (Nat.cast_nonneg n))

lemma max (hx : Modest H x) (hy : Modest H y) : Modest H (max x y) := by
  rcases max_choice x y with h | h
  · rwa [h]
  · rwa [h]

lemma of_le_of_le (hx : Modest H x) (hz : Modest H z) (h₁ : x ≤ y) (h₂ : y ≤ z) :
    Modest H y := by
  rcases le_total 0 y with h | h
  · exact hz.of_le h h₂
  · simpa only [neg_neg] using (hx.neg.of_le (neg_nonneg.mpr h) (neg_le_neg h₁)).neg

end Modest


/-! ## Limited -/

lemma Limited.modest (hx : Limited x) (hH : Unlimited H) : Modest H x :=
  hx.modest_of_one_le hH.one_lt.le

namespace Limited

lemma of_le_of_le (hx : Limited x) (hz : Limited z) (h₁ : x ≤ y) (h₂ : y ≤ z) :
    Limited y :=
  modest_one_iff.mp (hx.modest_one.of_le_of_le hz.modest_one h₁ h₂)

lemma sub (hx : Limited x) (hy : Limited y) : Limited (x - y) :=
  modest_one_iff.mp (hx.modest_one.sub hy.modest_one)

lemma max (hx : Limited x) (hy : Limited y) : Limited (max x y) :=
  modest_one_iff.mp (hx.modest_one.max hy.modest_one)

lemma pow (hx : Limited x) (n : ℕ) : Limited (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

end Limited


/-! ## One-sided little-o -/

namespace Minor

lemma nonneg (hx : Minor H x) : 0 ≤ H := by simpa using hx 0
lemma zero (hH : 0 ≤ H) : Minor H 0 := fun _ => by rw [mul_zero]; exact hH

lemma of_nonpos (hH : 0 ≤ H) (hx : x ≤ 0) : Minor H x := (zero hH).of_le hx

lemma mul_limited (hx : Minor H x) (hy : Limited y) (hy0 : 0 ≤ y) :
    Minor H (x * y) := by
  obtain ⟨m, hm⟩ := hy
  rcases le_total x 0 with h | h
  · exact of_nonpos hx.nonneg (mul_nonpos_of_nonpos_of_nonneg h hy0)
  · intro n
    have e := hx (n * m)
    rw [Nat.cast_mul, mul_assoc, mul_comm (m : K) x] at e
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((le_abs_self y).trans hm) h) (Nat.cast_nonneg n)).trans e


lemma lt (hx : Minor H x) (hH : 0 < H) (n : ℕ) : n * x < H := by
  have h' := hx (2 * n)
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at h'
  linarith

end Minor

/-! ## Two-sided little-o -/

lemma Minor.little (hx : Minor H x) (hx0 : 0 ≤ x) : Little H x := by
  change Minor H |x|
  rwa [abs_of_nonneg hx0]

namespace Little

lemma nonneg (hx : Little H x) : 0 ≤ H := hx.minor.nonneg
lemma le (hx : Little H x) : |x| ≤ H := hx.abs_minor.le
lemma modest (hx : Little H x) : Modest H x := ⟨1, by simpa using hx.le⟩
lemma zero (hH : 0 ≤ H) : Little H 0 := (Minor.zero hH).little le_rfl

lemma of_abs_le (hx : Little H x) (hy : |y| ≤ |x|) : Little H y := hx.abs_minor.of_le hy

lemma of_le (hx : Little H x) (hy : 0 ≤ y) (hyx : y ≤ x) : Little H y :=
  (hx.minor.of_le hyx).little hy

lemma add (hx : Little H x) (hy : Little H y) : Little H (x + y) :=
  (hx.abs_minor.add hy.abs_minor).of_le (abs_add_le x y)

lemma mul_limited (hx : Little H x) (hy : Limited y) : Little H (x * y) := by
  change Minor H |x * y|
  rw [abs_mul]
  exact hx.abs_minor.mul_limited hy.abs (abs_nonneg y)

lemma max (hx : Little H x) (hy : Little H y) : Little H (max x y) := by
  rcases max_choice x y with h | h
  · rwa [h]
  · rwa [h]

end Little

lemma Limited.mul_little (hx : Limited x) (hy : Little H y) : Little H (x * y) := by
  rw [mul_comm]; exact hy.mul_limited hx

/-! ## Standard part -/

lemma Limited.mk_nonneg (h : Limited x) : 0 ≤ mk x := limited_iff_mk.mp h

lemma Limited.st_le (hx : Limited x) (hy : Limited y) (h : x ≤ y) : st x ≤ st y :=
  stdPart_monotoneOn hx.mk_nonneg hy.mk_nonneg h

lemma Limited.lt (hx : Limited x) (hy : Limited y) (h : st x < st y) : x < y :=
  lt_of_not_ge (fun he => h.not_ge (hy.st_le hx he))

@[simp] lemma st_ofNat (n : ℕ) [n.AtLeastTwo] : st (ofNat(n) : K) = n := st_natCast n

lemma Limited.st_add (hx : Limited x) (hy : Limited y) : st (x + y) = st x + st y :=
  stdPart_add hx.mk_nonneg hy.mk_nonneg

lemma Limited.st_sub (hx : Limited x) (hy : Limited y) : st (x - y) = st x - st y :=
  stdPart_sub hx.mk_nonneg hy.mk_nonneg

lemma limited_of_st_ne (hx : st x ≠ 0) : Limited x := by
  have e : mk x = 0 := not_not.mp (stdPart_eq_zero.not.mp hx)
  exact limited_iff_mk.mpr e.ge

lemma Limited.st_max (hx : Limited x) (hy : Limited y) :
    st (x ⊔ y) = st x ⊔ st y := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.mpr h, sup_eq_right.mpr (hx.st_le hy h)]
  · rw [sup_eq_left.mpr h, sup_eq_left.mpr (hy.st_le hx h)]

lemma Limited.st_lt_rat_iff (hx : Limited x) (q : ℚ) :
    st x < q ↔ ∃ r : ℚ, r < q ∧ x < r := by
  constructor
  · intro h
    obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn h
    exact ⟨r, by exact_mod_cast h₂, hx.lt (.ratCast r) (by rwa [st_ratCast])⟩
  · rintro ⟨r, hr, h⟩
    exact (hx.st_le (.ratCast r) h.le).trans_lt (by rw [st_ratCast]; exact_mod_cast hr)

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HomogeneousEquations
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Homogeneous equations for closed supports

For a projective embedding over a field, `cuts_iff` says that `Cuts`
requires homogeneity and equality of the specified support with the
pullback of the ambient zero locus. `Defines.sol_iff` characterizes
the field points of the embedded variety. Every closed subscheme admits
a finite family of defining equations in the embedding.

The finite generation argument adapts `presentations` from the
period relations formalization.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace ProjectiveEmbedding

open CategoryTheory.Limits

variable (e : ProjectiveEmbedding π)

attribute [local instance] ProjectiveEmbedding.closed

lemma finite_index : Finite e.ι := Finite.of_equiv _ e.index

attribute [local instance] finite_index

end ProjectiveEmbedding

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Operations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebraic operations in many-sorted models

`M.N`, `M.Z`, `M.Q` and `M.R` are numerical sorts. Arithmetic operations
and relations on a sort are interpreted through tagged sections over the
standard contexts.

`M.ofNat` takes an internal natural number. The external cast constructs an
internal numeral from zero and successor before applying `M.ofNat`. Powers
with external natural exponents convert the exponent in the same way.
For an internal exponent use `M.pow`.
-/

section

noncomputable section

universe u

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

variable {C : Type u} (M : ManySortedModel C)

variable (A : Fam C)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
instance [∀ c, Mod (A c)] : Mod (M.ty A) :=
  ⟨fun x y => M.fn ((@OAI.NumberTheory.EffectiveVojta.Fam.arr C A (@OAI.NumberTheory.EffectiveVojta.Fam.arr C A A))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000118000792001441) (instOfNatNat (nat_lit 1000118000792001441))))) (fun c (a b : A c) => a % b) x y⟩

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Arithmetic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic on the internal numerical sorts

`M.Basic` supplies an ordered semiring of internal naturals, an ordered ring of
internal integers and ordered fields of internal rationals and reals. It also
records logarithm and exponential laws. For an additional field sort `A`,
`M.FieldLaws A` supplies the field laws and `(M.oRat A).toAlgebra` gives the
algebra over the internal rationals.

For transfer to a standard context, express formulas using the basic operations
on the sorts. The bundled structures need not agree definitionally with the
standard ones. In particular, use `nsmul_eq_mul`, `M.ofInt_intCast` and
`M.ofRat_ratCast` to express external scalar operations internally.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C) (A : Fam C)

/-! ## Classes -/

export SemiringLaws (ofNat_injective ofNat_zero ofNat_one ofNat_add ofNat_mul)
export RingLaws (ofInt_injective ofInt_zero ofInt_one ofInt_add ofInt_mul ofInt_ofNat)
export FieldLaws (ofRat_zero ofRat_one ofRat_add ofRat_mul ofRat_ofNat ofRat_ofInt)
export OrderLaws (ofNat_le)
export Basic (ofInt_le ofRat_le ofNat_self ofInt_self ofRat_self)
export LogLaws (log_zero log_one log_mul log_div log_inv log_neg_eq_log log_pow' log_le_log
  log_nonneg log_nonpos log_pos log_le_sub_one_of_pos log_exp exp_log exp_zero exp_pos
  exp_add exp_neg exp_le_exp exp_one_lt_three)

/-! ## Installing algebraic structure -/

variable [M.Basic]

instance instOrderedSubN : OrderedSub M.N where
  tsub_le_iff_right := Basic.n_sub

/-! ## Internal casts and towers -/

instance instAlgebraZTy [∀ c, Field (A c)] [M.FieldLaws A] : Algebra M.Z (M.ty A) := (M.oInt A).toAlgebra

variable {A}

section
variable [∀ c, CommRing (A c)] [M.RingLaws A]

theorem ofInt_neg (x) : (M.ofInt (-x) : M.ty A) = -M.ofInt x := map_neg (M.oInt A) x

end

/-! ## Standard naturals -/

/-! ## Logarithms -/

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_Dictionary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instDivTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instInvTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMaxTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMinTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instModTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNegTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instSubTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch

noncomputable section

universe u

variable {C : Type u} (dict : ℕ → Label C) (c : C)

namespace Dictionary

def family : Label C → Fam C
  | .sort A | .sym A _ _ => A

/-- The sort at index `i`, arbitrary if dictionary is wrong there. -/
def atSort (i : ℕ) := family (dict (2 * i))

/-- Contains copies of all sorts we need, still in universe zero by
indexing just by the natural sort codes. -/
abbrev Domain := Σ i, atSort dict i c

def fallback : Domain dict c := ⟨0, ((atSort dict 0).nonempty c).some⟩

open Classical in
/-- Embed into domain, when possible. -/
def put (A : Fam C) : A c → Domain dict c :=
  if h : ∃ f : A c → Domain dict c, Function.Injective f then h.choose
  else fun _ => fallback dict c

/-- Forget back to a given sort. -/
def read (A : Fam C) : Domain dict c → A c :=
  letI := A.nonempty c
  Function.invFun (put dict c A)

def eval : Label C → Domain dict c
  | .sym A _ f => put dict c A (f c)
  | .sort _ => fallback dict c

def apply (A B : Fam C) (f x : Domain dict c) : Domain dict c :=
  put dict c B (read dict c (A ⟶ₛ B) f (read dict c A x))

/-- The one-sorted expansion on our domain. -/
def world : World where
  D := Domain dict c
  con i := eval dict c (dict (2 * i + 1))
  un i := put dict c (atSort dict i) ∘ read dict c (atSort dict i)
  bin i := apply dict c (atSort dict i.unpair.1) (atSort dict i.unpair.2)
  truth := read dict c .prop

end Dictionary

end
end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_SaturatedCompactness
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instDivTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instInvTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMaxTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMinTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instModTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNegTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instSubTyOfTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compactness with countable saturation

We prove Łoś's theorem for the one-sorted search language and use countable
saturation of the ultraproduct for its many-sorted reduct.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Filter
open OAI.ModelTheory.Ultraproduct (sequenceFilter Holds)

universe u

namespace Ultra

variable (v : ℕ → World)

abbrev Seq := (i : ℕ) → (v i).D
abbrev rel := sequenceFilter.productSetoid (fun i => (v i).D)
abbrev inj (a : Seq v) := Quotient.mk (rel v) a

def prod : World where
  D := Quotient (rel v)
  con k := inj v (fun i => (v i).con k)
  un k := Quotient.map (fun x i => (v i).un k (x i)) (by
    intro x y h
    change ∀ᶠ i in sequenceFilter, (v i).un k (x i) = (v i).un k (y i)
    filter_upwards [show ∀ᶠ i in sequenceFilter, x i = y i from h] with i he
    rw [he])
  bin k := Quotient.map₂ (fun x y i => (v i).bin k (x i) (y i)) (by
    intro x₁ y₁ h₁ x₂ y₂ h₂
    change ∀ᶠ i in sequenceFilter, (v i).bin k (x₁ i) (x₂ i) = (v i).bin k (y₁ i) (y₂ i)
    filter_upwards [show ∀ᶠ i in sequenceFilter, x₁ i = y₁ i from h₁,
      show ∀ᶠ i in sequenceFilter, x₂ i = y₂ i from h₂] with i he₁ he₂
    rw [he₁, he₂])
  truth := Quotient.lift (fun x => ∀ᶠ i in sequenceFilter, (v i).truth (x i)) (by
    intro x y h
    apply propext
    apply eventually_congr
    filter_upwards [show ∀ᶠ i in sequenceFilter, x i = y i from h] with i he
    rw [he])

local instance dom_ne_rabf4b5_1 (w : World) : Nonempty w.D := ⟨w.con 0⟩
variable (C : Type u)

def push (A : Fam C) (x : Seq v) : (reduct C (prod v)).ty A :=
  ⟨(prod v).un A.key (inj v x), _, rfl⟩

-- Evaluating an applied predicate in the many-sorted model of a raw model
def test (A : Fam C) (w : World) (q x : w.D) : Prop :=
  let P : Fam C := .prop
  w.truth <| w.un P.key <| w.bin (Nat.pair A.key P.key)
    (w.un (A ⟶ₛ P).key q) (w.un A.key x)

end Ultra
open Ultra

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_SearchConfiguration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First-order theory and query for a search request

`Request.cfg` combines the theory recorded in the event with a query excluding
failure of the proposed output. Its parameters represent the input and output
codes as numerals.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Shallow Encodable

universe u

variable {C : Type u} {I O : Type} [Primcodable I] [Primcodable O]
  [Nonempty I] [Nonempty O] [Named I] [Named O]

namespace Configure

section Clock
variable (C)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def z : T (C := C) [] .nat := .fn .nat ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737))))) (fun _ => (0 : ℕ))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def tick : T (C := C) [.nat] .nat :=
  .app (.fn (.nat ⟶ₛ .nat) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000127001206004014004635) (instOfNatNat (nat_lit 1000127001206004014004635))))) (fun _ => Nat.succ)) (.var .zero)

end Clock

def trail (k : Label C → Label C) : Trace C :=
  .pair ((z C).trail k) ((tick C).trail k)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def dec (X : Type) [Primcodable X] [Nonempty X] [Named X]
    {Γ : List (Fam C)} : T Γ (.nat ⟶ₛ .quote X) :=
  .fn (.nat ⟶ₛ .quote X) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 148945656626621017657399521) (instOfNatNat (nat_lit 148945656626621017657399521))))) (fun _ => decodeD X)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def query (Bad : C → I → O → Prop) : F (C := C) [.nat, .nat] :=
  let f := T.fn (.quote I ⟶ₛ .quote O ⟶ₛ .prop) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 47447483829904575266484193) (instOfNatNat (nat_lit 47447483829904575266484193))))) Bad
  let x := (dec I).app (.var .zero)
  let y := (dec O).app (.var (.succ .zero))
  .neg (.truth ((f.app x).app y))

end Configure

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Gauge_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

export System (abv IsArch mean)

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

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

variable {ι : Type*}

/-- Local determinant cost with respect to basis `b`. -/
def logDet [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b : Basis ι K V) : ℝ :=
  ⨅ a, frameCost v g b a

/-! ## Constructions -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportCosts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The transport-price interface

A `Stage` records characteristic zero probes and transport data at one degree
parameter `T`. At arbitrarily large certificate primes `p`, we also want a
`Residue`: the decoder at the target, the split leakage bounds and ambient/packet
space coordinates. The price argument will show that with polynomial size control
this is impossible at arbitrarily large `T`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Transport Filter
open Real (log exp)
open Fintype (card)

section
open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {k : Type} [CommRing k]
  {n : ℕ} {L R D B V M : Type}
  [Fintype R] [DecidableEq D] [Fintype V]

/-- Decoding the target and annihilating probe differences,
even with unrestricted inputs on a few channels. -/
def CanDecode (β : ℝ) (S : L → Bool → Matrix R D k) (target : L)
    (proj : Matrix B V k) (F : L → Fin n → M → Matrix V B k) : Prop :=
  ∀ mask : Fin n → M,
    ∃ dec : Matrix ((Fin n → B) × D) ((Fin n → V) × R) k,
      ∀ (i : L) (P : Fin n → Matrix V B k) (J : Finset (Fin n)),
        (J.card : ℝ) ≤ β * n →
        (∀ j ∉ J, P j = F i j (mask j)) →
        dec * (piKronecker P ⊗ₖ (S i false - S i true)) = 0 ∧
        (i = target → dec * (piKronecker P ⊗ₖ S i false)
          = piKronecker (fun j => proj * P j) ⊗ₖ (1 : Matrix D D k))

end

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

variable {b : Bool} {x y : ℝ}

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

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

theorem wideHead (x : ℝ) (h : Wide b t n x) : t < x := by
  cases n <;> unfold Wide at h
  · exact h
  · exact h.1

theorem wideTail (x : ℝ) (h : Wide b t (n + 1) x) : Wide b t n (Rules.L b x) := by
  rw [Wide] at h
  exact h.2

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

theorem costSpecs (t : ℝ) (n : ℕ) (x : ℝ) (h : costOf n x ≤ t) :
    RealTerm.scale n x ≤ t ∧ RealTerm.scale n (RealTerm.neg x) ≤ t := by
  refine ⟨(le_abs_self _).trans h, ?_⟩
  rw [RealTerm.scale, RealTerm.neg, mul_neg]
  exact (neg_le_abs _).trans h

theorem envelopeLeft (t x y : ℝ) (h : envelope x y ≤ t) : x ≤ t :=
  (le_max_left x y).trans h
theorem envelopeRight (t x y : ℝ) (h : envelope x y ≤ t) : y ≤ t :=
  (le_max_right x y).trans h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_AsymptoticEstimates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size estimates at large degree

For fixed parameters and polynomial size bounds, the budget `ζ T H` eventually
dominates the logarithmic size of every marked tensor layout. The sum of the
logarithms of the simulation moduli eventually exceeds the height allowance
for one distinguished probe.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Filter
open Fintype (card)
open Real (exp log)

@[reducible] noncomputable def ec4604_2031_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_6 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 4)

@[reducible] noncomputable def ec4604_2031_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_11

@[reducible] noncomputable def ec4604_2031_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec4604_2031_1_1

@[reducible] noncomputable def ec4604_2031_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec4604_2031_1_5

@[reducible] noncomputable def ec4604_2031_1_31 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec4604_2031_1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4604_2031_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec4604_2031_1_9

@[reducible] noncomputable def ec4604_2031_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec4604_2031_1_9

@[reducible] noncomputable def ec4604_2031_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_34

@[reducible] noncomputable def ec4604_2031_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_28

@[reducible] noncomputable def ec4604_2031_1_39 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2031_1_21 m)

@[reducible] noncomputable def ec4604_2031_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_34

@[reducible] noncomputable def ec4604_2031_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_28

@[reducible] noncomputable def ec4604_2031_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4604_2031_1_19

@[reducible] noncomputable def ec4604_2031_1_45 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_26

@[reducible] noncomputable def ec4604_2031_1_47 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_26

@[reducible] noncomputable def ec4604_2031_1_49 :
    Nat :=
  ec4604_2031_1_41 (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_50 :
    Nat :=
  ec4604_2031_1_47 (nat_lit 1)

theorem ec4604_2031_1_51 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec4604_2031_1_34) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4604_2031_1_34 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec4604_2031_1_34

theorem ec4604_2031_1_52 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec4604_2031_1_34), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 s ec4604_2031_1_34 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec4604_2031_1_34

theorem ec4604_2031_1_53 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec4604_2031_1_34) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4604_2031_1_34 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec4604_2031_1_34

@[reducible] noncomputable def ec4604_2031_1_54 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec4604_2031_1_34 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec4604_2031_1_34

@[reducible] noncomputable def ec4604_2031_1_55 :
    Nat :=
  ec4604_2031_1_45 (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_56 :
    Nat :=
  ec4604_2031_1_35 (nat_lit 1)

theorem ec4604_2031_1_57 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec4604_2031_1_34) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec4604_2031_1_34 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec4604_2031_1_34

@[reducible] noncomputable def ec4604_2031_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_25

@[reducible] noncomputable def ec4604_2031_1_61 :
    Nat :=
  ec4604_2031_1_36 (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_62 :
    Nat :=
  ec4604_2031_1_43 (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4604_2031_1_42

@[reducible] noncomputable def ec4604_2031_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec4604_2031_1_42

@[reducible] noncomputable def ec4604_2031_1_69 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec4604_2031_1_62

@[reducible] noncomputable def ec4604_2031_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_59

@[reducible] noncomputable def ec4604_2031_1_71 :
    Nat :=
  ec4604_2031_1_35 ec4604_2031_1_9

@[reducible] noncomputable def ec4604_2031_1_72 :
    Nat :=
  ec4604_2031_1_36 ec4604_2031_1_5

@[reducible] noncomputable def ec4604_2031_1_73 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2031_1_61

@[reducible] noncomputable def ec4604_2031_1_74 :
    Nat :=
  ec4604_2031_1_41 ec4604_2031_1_9

@[reducible] noncomputable def ec4604_2031_1_75 :
    Nat :=
  Nat.mul (nat_lit 4) ec4604_2031_1_55

@[reducible] noncomputable def ec4604_2031_1_76 :
    Nat :=
  ec4604_2031_1_47 ec4604_2031_1_1

@[reducible] noncomputable def ec4604_2031_1_77 :
    Nat :=
  Nat.mul (nat_lit 3) ec4604_2031_1_49

@[reducible] noncomputable def ec4604_2031_1_80 :
    Nat :=
  ec4604_2031_1_45 ec4604_2031_1_1

@[reducible] noncomputable def ec4604_2031_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec4604_2031_1_64

@[reducible] noncomputable def ec4604_2031_1_82 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2031_1_80

@[reducible] noncomputable def ec4604_2031_1_84 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) (nat_lit 1) ec4604_2031_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3226793415307388))

@[reducible] noncomputable def ec4604_2031_1_85 :
    Nat :=
  Nat.mul (nat_lit 3) ec4604_2031_1_71

@[reducible] noncomputable def ec4604_2031_1_86 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec4604_2031_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

@[reducible] noncomputable def ec4604_2031_1_87 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2031_1_74

@[reducible] noncomputable def ec4604_2031_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_70

@[reducible] noncomputable def ec4604_2031_1_90 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec4604_2031_1_73

@[reducible] noncomputable def ec4604_2031_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_88

@[reducible] noncomputable def ec4604_2031_1_97 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec4604_2031_1_87

@[reducible] noncomputable def ec4604_2031_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_93

@[reducible] noncomputable def ec4604_2031_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_99

theorem ec4604_2031_1_102 :
    ∀ (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec4604_2031_1_101 T) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec4604_2031_1_101 T) :=
  fun (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec4604_2031_1_101 T)

@[reducible] noncomputable def ec4604_2031_1_104 :
    Nat :=
  Nat.add ec4604_2031_1_85 ec4604_2031_1_49

@[reducible] noncomputable def ec4604_2031_1_105 :
    Nat :=
  Nat.add ec4604_2031_1_69 ec4604_2031_1_72

@[reducible] noncomputable def ec4604_2031_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_100

@[reducible] noncomputable def ec4604_2031_1_112 :
    Nat :=
  Nat.add ec4604_2031_1_71 ec4604_2031_1_77

@[reducible] noncomputable def ec4604_2031_1_116 :
    Nat :=
  Nat.add ec4604_2031_1_76 ec4604_2031_1_75

@[reducible] noncomputable def ec4604_2031_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_106

@[reducible] noncomputable def ec4604_2031_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec4604_2031_1_114

@[reducible] noncomputable def ec4604_2031_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_121

@[reducible] noncomputable def ec4604_2031_1_130 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_11 ec4604_2031_1_66 ec4604_2031_1_84

theorem ec4604_2031_1_131 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec4604_2031_1_64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec4604_2031_1_42)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4604_2031_1_64 ec4604_2031_1_42 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec4604_2031_1_29)

@[reducible] noncomputable def ec4604_2031_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_129

@[reducible] noncomputable def ec4604_2031_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_132

@[reducible] noncomputable def ec4604_2031_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_136

@[reducible] noncomputable def ec4604_2031_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_139

@[reducible] noncomputable def ec4604_2031_1_143 :
    Nat :=
  Nat.add ec4604_2031_1_82 ec4604_2031_1_116

@[reducible] noncomputable def ec4604_2031_1_150 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_142

@[reducible] noncomputable def ec4604_2031_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_25 ec4604_2031_1_15 ec4604_2031_1_130

@[reducible] noncomputable def ec4604_2031_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_150

@[reducible] noncomputable def ec4604_2031_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_156

@[reducible] noncomputable def ec4604_2031_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec4604_2031_1_157

@[reducible] noncomputable def ec4604_2031_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_158

@[reducible] noncomputable def ec4604_2031_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_162

@[reducible] noncomputable def ec4604_2031_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_164

@[reducible] noncomputable def ec4604_2031_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_166

@[reducible] noncomputable def ec4604_2031_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_168

@[reducible] noncomputable def ec4604_2031_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_171

@[reducible] noncomputable def ec4604_2031_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_172

@[reducible] noncomputable def ec4604_2031_1_175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec4604_2031_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec4604_2031_1_5 ec4604_2031_1_157 ec4604_2031_1_86

@[reducible] noncomputable def ec4604_2031_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_173

@[reducible] noncomputable def ec4604_2031_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_176

theorem ec4604_2031_1_178 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2031_1_64 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec4604_2031_1_42 ec4604_2031_1_64 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec4604_2031_1_64 ec4604_2031_1_42 ec4604_2031_1_131)

@[reducible] noncomputable def ec4604_2031_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_177

theorem ec4604_2031_1_180 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4604_2031_1_28 ec4604_2031_1_175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4604_2031_1_28 ec4604_2031_1_175) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec4604_2031_1_28 ec4604_2031_1_175

theorem ec4604_2031_1_181 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4604_2031_1_28 ec4604_2031_1_175 ec4604_2031_1_28 ec4604_2031_1_175 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec4604_2031_1_28 ec4604_2031_1_175

@[reducible] noncomputable def ec4604_2031_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_179

theorem ec4604_2031_1_183 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4604_2031_1_28 ec4604_2031_1_175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4604_2031_1_28 ec4604_2031_1_175) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_28 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec4604_2031_1_28 ec4604_2031_1_175

@[reducible] noncomputable def ec4604_2031_1_184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec4604_2031_1_28 ec4604_2031_1_175

@[reducible] noncomputable def ec4604_2031_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_182

@[reducible] noncomputable def ec4604_2031_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_188

@[reducible] noncomputable def ec4604_2031_1_194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3226793415307388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_59) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3226793415307388) ec4604_2031_1_59 ec4604_2031_1_125 ec4604_2031_1_154

@[reducible] noncomputable def ec4604_2031_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3226793415307388) ec4604_2031_1_192

@[reducible] noncomputable def ec4604_2031_1_197 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec4604_2031_1_195

@[reducible] noncomputable def ec4604_2031_1_198 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec4604_2031_1_195

@[reducible] noncomputable def ec4604_2031_1_201 :
    Nat :=
  ec4604_2031_1_198 (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_202 :
    Nat :=
  ec4604_2031_1_197 (nat_lit 1)

@[reducible] noncomputable def ec4604_2031_1_203 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2031_1_202

@[reducible] noncomputable def ec4604_2031_1_204 :
    Nat :=
  Nat.mul (nat_lit 69) ec4604_2031_1_201

@[reducible] noncomputable def ec4604_2031_1_206 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_11

@[reducible] noncomputable def ec4604_2031_1_207 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_11

@[reducible] noncomputable def ec4604_2031_1_208 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec4604_2031_1_202

@[reducible] noncomputable def ec4604_2031_1_209 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_25

@[reducible] noncomputable def ec4604_2031_1_210 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_25

@[reducible] noncomputable def ec4604_2031_1_211 :
    Nat :=
  Nat.add (nat_lit 0) ec4604_2031_1_206

@[reducible] noncomputable def ec4604_2031_1_213 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 229815877298246)) ec4604_2031_1_203

@[reducible] noncomputable def ec4604_2031_1_215 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_59

@[reducible] noncomputable def ec4604_2031_1_216 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_59

@[reducible] noncomputable def ec4604_2031_1_217 :
    Nat :=
  ec4604_2031_1_12 ec4604_2031_1_211

@[reducible] noncomputable def ec4604_2031_1_218 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_70

@[reducible] noncomputable def ec4604_2031_1_219 :
    Nat :=
  Nat.mul (nat_lit 100) ec4604_2031_1_216

@[reducible] noncomputable def ec4604_2031_1_220 :
    Nat :=
  Nat.mul (nat_lit 594) ec4604_2031_1_215

@[reducible] noncomputable def ec4604_2031_1_221 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_70

@[reducible] noncomputable def ec4604_2031_1_222 :
    Nat :=
  Nat.mul (nat_lit 406) ec4604_2031_1_216

@[reducible] noncomputable def ec4604_2031_1_223 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_88

@[reducible] noncomputable def ec4604_2031_1_224 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_88

@[reducible] noncomputable def ec4604_2031_1_225 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_93

@[reducible] noncomputable def ec4604_2031_1_226 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_93

@[reducible] noncomputable def ec4604_2031_1_230 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_99

@[reducible] noncomputable def ec4604_2031_1_231 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_99

@[reducible] noncomputable def ec4604_2031_1_233 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_100

@[reducible] noncomputable def ec4604_2031_1_234 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_100

@[reducible] noncomputable def ec4604_2031_1_235 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_106

@[reducible] noncomputable def ec4604_2031_1_238 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_106

@[reducible] noncomputable def ec4604_2031_1_240 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_121

@[reducible] noncomputable def ec4604_2031_1_241 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_121

@[reducible] noncomputable def ec4604_2031_1_243 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_129

@[reducible] noncomputable def ec4604_2031_1_244 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_129

@[reducible] noncomputable def ec4604_2031_1_246 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_132

@[reducible] noncomputable def ec4604_2031_1_247 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_132

@[reducible] noncomputable def ec4604_2031_1_248 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_136

@[reducible] noncomputable def ec4604_2031_1_249 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_136

@[reducible] noncomputable def ec4604_2031_1_251 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_139

@[reducible] noncomputable def ec4604_2031_1_252 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_139

@[reducible] noncomputable def ec4604_2031_1_254 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_142

@[reducible] noncomputable def ec4604_2031_1_256 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_142

@[reducible] noncomputable def ec4604_2031_1_257 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_150

@[reducible] noncomputable def ec4604_2031_1_259 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_150

@[reducible] noncomputable def ec4604_2031_1_260 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_156

@[reducible] noncomputable def ec4604_2031_1_261 :
    Nat :=
  Nat.mul (nat_lit 256) ec4604_2031_1_259

@[reducible] noncomputable def ec4604_2031_1_262 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_156

@[reducible] noncomputable def ec4604_2031_1_263 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_158

@[reducible] noncomputable def ec4604_2031_1_264 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_158

@[reducible] noncomputable def ec4604_2031_1_265 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_162

@[reducible] noncomputable def ec4604_2031_1_266 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_162

@[reducible] noncomputable def ec4604_2031_1_267 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_164

@[reducible] noncomputable def ec4604_2031_1_268 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_164

@[reducible] noncomputable def ec4604_2031_1_270 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_166

@[reducible] noncomputable def ec4604_2031_1_272 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_166

@[reducible] noncomputable def ec4604_2031_1_273 :
    Nat :=
  Nat.mul (nat_lit 200) ec4604_2031_1_267

@[reducible] noncomputable def ec4604_2031_1_274 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_168

@[reducible] noncomputable def ec4604_2031_1_275 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_168

@[reducible] noncomputable def ec4604_2031_1_277 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_171

@[reducible] noncomputable def ec4604_2031_1_278 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_171

@[reducible] noncomputable def ec4604_2031_1_281 :
    Nat :=
  Nat.mul (nat_lit 10) ec4604_2031_1_277

@[reducible] noncomputable def ec4604_2031_1_282 :
    Nat :=
  Nat.mul (nat_lit 2) ec4604_2031_1_278

@[reducible] noncomputable def ec4604_2031_1_283 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_172

@[reducible] noncomputable def ec4604_2031_1_284 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_172

@[reducible] noncomputable def ec4604_2031_1_286 :
    Nat :=
  Nat.mul (nat_lit 160) ec4604_2031_1_283

@[reducible] noncomputable def ec4604_2031_1_287 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_173

@[reducible] noncomputable def ec4604_2031_1_288 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_173

@[reducible] noncomputable def ec4604_2031_1_289 :
    Nat :=
  Nat.mul (nat_lit 100) ec4604_2031_1_284

@[reducible] noncomputable def ec4604_2031_1_291 :
    Nat :=
  Nat.mul (nat_lit 10) ec4604_2031_1_287

@[reducible] noncomputable def ec4604_2031_1_292 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_176

@[reducible] noncomputable def ec4604_2031_1_293 :
    Nat :=
  Nat.mul (nat_lit 256) ec4604_2031_1_288

@[reducible] noncomputable def ec4604_2031_1_294 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_176

@[reducible] noncomputable def ec4604_2031_1_296 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_177

@[reducible] noncomputable def ec4604_2031_1_297 :
    Nat :=
  Nat.mul (nat_lit 65536) ec4604_2031_1_294

@[reducible] noncomputable def ec4604_2031_1_298 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_177

@[reducible] noncomputable def ec4604_2031_1_304 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_179

@[reducible] noncomputable def ec4604_2031_1_305 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_179

@[reducible] noncomputable def ec4604_2031_1_308 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_182

@[reducible] noncomputable def ec4604_2031_1_309 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_182

@[reducible] noncomputable def ec4604_2031_1_310 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_188

@[reducible] noncomputable def ec4604_2031_1_311 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_188

@[reducible] noncomputable def ec4604_2031_1_313 :
    Nat :=
  ec4604_2031_1_197 ec4604_2031_1_192

@[reducible] noncomputable def ec4604_2031_1_314 :
    Nat :=
  ec4604_2031_1_198 ec4604_2031_1_192

@[reducible] noncomputable def ec4604_2031_1_316 :
    Nat :=
  Nat.add ec4604_2031_1_204 ec4604_2031_1_219

@[reducible] noncomputable def ec4604_2031_1_317 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3342335995162)) ec4604_2031_1_316

@[reducible] noncomputable def ec4604_2031_1_319 :
    Nat :=
  Nat.add ec4604_2031_1_226 ec4604_2031_1_218

@[reducible] noncomputable def ec4604_2031_1_320 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_319

@[reducible] noncomputable def ec4604_2031_1_321 :
    Nat :=
  Nat.add ec4604_2031_1_246 ec4604_2031_1_221

theorem ec4604_2031_1_322 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec4604_2031_1_28 ec4604_2031_1_175 ec4604_2031_1_5 ec4604_2031_1_86 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec4604_2031_1_28 ec4604_2031_1_175 ec4604_2031_1_5 ec4604_2031_1_157 ec4604_2031_1_86 ec4604_2031_1_181

@[reducible] noncomputable def ec4604_2031_1_323 :
    Nat :=
  Nat.add ec4604_2031_1_233 ec4604_2031_1_235

@[reducible] noncomputable def ec4604_2031_1_324 :
    Nat :=
  Nat.add ec4604_2031_1_261 ec4604_2031_1_222

@[reducible] noncomputable def ec4604_2031_1_325 :
    Nat :=
  Nat.add ec4604_2031_1_241 ec4604_2031_1_244

@[reducible] noncomputable def ec4604_2031_1_326 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49)) ec4604_2031_1_324

@[reducible] noncomputable def ec4604_2031_1_327 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_325

@[reducible] noncomputable def ec4604_2031_1_328 :
    Nat :=
  Nat.add ec4604_2031_1_284 ec4604_2031_1_208

@[reducible] noncomputable def ec4604_2031_1_329 :
    Nat :=
  Nat.add ec4604_2031_1_215 ec4604_2031_1_278

@[reducible] noncomputable def ec4604_2031_1_330 :
    Nat :=
  Nat.add ec4604_2031_1_249 ec4604_2031_1_252

@[reducible] noncomputable def ec4604_2031_1_331 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 100663295833599)) ec4604_2031_1_329

@[reducible] noncomputable def ec4604_2031_1_332 :
    Nat :=
  Nat.add ec4604_2031_1_281 ec4604_2031_1_223

@[reducible] noncomputable def ec4604_2031_1_333 :
    Nat :=
  Nat.add ec4604_2031_1_207 ec4604_2031_1_308

@[reducible] noncomputable def ec4604_2031_1_334 :
    Nat :=
  Nat.add ec4604_2031_1_225 ec4604_2031_1_282

@[reducible] noncomputable def ec4604_2031_1_335 :
    Nat :=
  Nat.add ec4604_2031_1_220 ec4604_2031_1_293

@[reducible] noncomputable def ec4604_2031_1_336 :
    Nat :=
  Nat.add ec4604_2031_1_264 ec4604_2031_1_248

@[reducible] noncomputable def ec4604_2031_1_337 :
    Nat :=
  Nat.add ec4604_2031_1_291 ec4604_2031_1_224

@[reducible] noncomputable def ec4604_2031_1_338 :
    Nat :=
  Nat.add ec4604_2031_1_256 ec4604_2031_1_257

@[reducible] noncomputable def ec4604_2031_1_339 :
    Nat :=
  ec4604_2031_1_12 ec4604_2031_1_333

@[reducible] noncomputable def ec4604_2031_1_340 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_334

@[reducible] noncomputable def ec4604_2031_1_341 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 393215999499)) ec4604_2031_1_335

@[reducible] noncomputable def ec4604_2031_1_342 :
    Nat :=
  Nat.add ec4604_2031_1_209 ec4604_2031_1_311

@[reducible] noncomputable def ec4604_2031_1_343 :
    Nat :=
  ec4604_2031_1_14 ec4604_2031_1_337

@[reducible] noncomputable def ec4604_2031_1_344 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_336

@[reducible] noncomputable def ec4604_2031_1_345 :
    Nat :=
  Nat.add ec4604_2031_1_240 ec4604_2031_1_278

@[reducible] noncomputable def ec4604_2031_1_346 :
    Nat :=
  Nat.add ec4604_2031_1_265 ec4604_2031_1_251

@[reducible] noncomputable def ec4604_2031_1_347 :
    Nat :=
  ec4604_2031_1_14 ec4604_2031_1_342

@[reducible] noncomputable def ec4604_2031_1_349 :
    Nat :=
  Nat.add ec4604_2031_1_234 ec4604_2031_1_296

@[reducible] noncomputable def ec4604_2031_1_350 :
    Nat :=
  Nat.add ec4604_2031_1_243 ec4604_2031_1_289

@[reducible] noncomputable def ec4604_2031_1_351 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_349

@[reducible] noncomputable def ec4604_2031_1_356 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_350

@[reducible] noncomputable def ec4604_2031_1_357 :
    Nat :=
  Nat.add ec4604_2031_1_314 ec4604_2031_1_231

@[reducible] noncomputable def ec4604_2031_1_358 :
    Nat :=
  Nat.add ec4604_2031_1_273 ec4604_2031_1_260

@[reducible] noncomputable def ec4604_2031_1_359 :
    Nat :=
  Nat.add ec4604_2031_1_270 ec4604_2031_1_262

@[reducible] noncomputable def ec4604_2031_1_360 :
    Nat :=
  Nat.add ec4604_2031_1_268 ec4604_2031_1_263

@[reducible] noncomputable def ec4604_2031_1_361 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_360

@[reducible] noncomputable def ec4604_2031_1_362 :
    Nat :=
  ec4604_2031_1_12 ec4604_2031_1_358

@[reducible] noncomputable def ec4604_2031_1_363 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_357

@[reducible] noncomputable def ec4604_2031_1_364 :
    Nat :=
  Nat.add ec4604_2031_1_266 ec4604_2031_1_274

@[reducible] noncomputable def ec4604_2031_1_365 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_364

@[reducible] noncomputable def ec4604_2031_1_366 :
    Nat :=
  Nat.add ec4604_2031_1_217 ec4604_2031_1_317

@[reducible] noncomputable def ec4604_2031_1_368 :
    Nat :=
  Nat.add ec4604_2031_1_275 ec4604_2031_1_286

@[reducible] noncomputable def ec4604_2031_1_373 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_368

@[reducible] noncomputable def ec4604_2031_1_374 :
    Nat :=
  Nat.add ec4604_2031_1_309 ec4604_2031_1_272

@[reducible] noncomputable def ec4604_2031_1_375 :
    Nat :=
  Nat.add ec4604_2031_1_310 ec4604_2031_1_268

@[reducible] noncomputable def ec4604_2031_1_376 :
    Nat :=
  ec4604_2031_1_14 ec4604_2031_1_375

@[reducible] noncomputable def ec4604_2031_1_377 :
    Nat :=
  ec4604_2031_1_12 ec4604_2031_1_374

@[reducible] noncomputable def ec4604_2031_1_378 :
    Nat :=
  Nat.add ec4604_2031_1_298 ec4604_2031_1_305

@[reducible] noncomputable def ec4604_2031_1_379 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_378

@[reducible] noncomputable def ec4604_2031_1_380 :
    Nat :=
  Nat.add ec4604_2031_1_230 ec4604_2031_1_323

@[reducible] noncomputable def ec4604_2031_1_381 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_380

@[reducible] noncomputable def ec4604_2031_1_383 :
    Nat :=
  Nat.add ec4604_2031_1_332 ec4604_2031_1_210

@[reducible] noncomputable def ec4604_2031_1_384 :
    Nat :=
  ec4604_2031_1_14 ec4604_2031_1_383

@[reducible] noncomputable def ec4604_2031_1_386 :
    Nat :=
  Nat.add ec4604_2031_1_330 ec4604_2031_1_247

@[reducible] noncomputable def ec4604_2031_1_387 :
    Nat :=
  Nat.add ec4604_2031_1_238 ec4604_2031_1_338

@[reducible] noncomputable def ec4604_2031_1_388 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_386

@[reducible] noncomputable def ec4604_2031_1_389 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_387

@[reducible] noncomputable def ec4604_2031_1_390 :
    Nat :=
  Nat.add ec4604_2031_1_321 ec4604_2031_1_313

@[reducible] noncomputable def ec4604_2031_1_391 :
    Nat :=
  Nat.add ec4604_2031_1_254 ec4604_2031_1_346

@[reducible] noncomputable def ec4604_2031_1_392 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_390

@[reducible] noncomputable def ec4604_2031_1_393 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_391

@[reducible] noncomputable def ec4604_2031_1_395 :
    Nat :=
  Nat.add ec4604_2031_1_297 ec4604_2031_1_328

@[reducible] noncomputable def ec4604_2031_1_396 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 767999)) ec4604_2031_1_395

@[reducible] noncomputable def ec4604_2031_1_397 :
    Nat :=
  Nat.add ec4604_2031_1_379 ec4604_2031_1_213

@[reducible] noncomputable def ec4604_2031_1_398 :
    Nat :=
  Nat.add ec4604_2031_1_304 ec4604_2031_1_345

@[reducible] noncomputable def ec4604_2031_1_399 :
    Nat :=
  ec4604_2031_1_10 ec4604_2031_1_398

@[reducible] noncomputable def ec4604_2031_1_400 :
    Nat :=
  Nat.add ec4604_2031_1_359 ec4604_2031_1_292

@[reducible] noncomputable def ec4604_2031_1_401 :
    Nat :=
  ec4604_2031_1_12 ec4604_2031_1_400

@[reducible] noncomputable def ec4604_2031_1_404 :
    Nat :=
  Nat.add ec4604_2031_1_339 ec4604_2031_1_327

@[reducible] noncomputable def ec4604_2031_1_405 :
    Nat :=
  Nat.add ec4604_2031_1_344 ec4604_2031_1_326

@[reducible] noncomputable def ec4604_2031_1_406 :
    Nat :=
  Nat.add ec4604_2031_1_331 ec4604_2031_1_341

@[reducible] noncomputable def ec4604_2031_1_407 :
    Nat :=
  Nat.add ec4604_2031_1_343 ec4604_2031_1_340

@[reducible] noncomputable def ec4604_2031_1_409 :
    Nat :=
  Nat.add ec4604_2031_1_356 ec4604_2031_1_347

@[reducible] noncomputable def ec4604_2031_1_410 :
    Nat :=
  Nat.add ec4604_2031_1_384 ec4604_2031_1_320

@[reducible] noncomputable def ec4604_2031_1_411 :
    Nat :=
  Nat.add ec4604_2031_1_362 ec4604_2031_1_361

@[reducible] noncomputable def ec4604_2031_1_412 :
    Nat :=
  Nat.add ec4604_2031_1_365 ec4604_2031_1_373

@[reducible] noncomputable def ec4604_2031_1_413 :
    Nat :=
  Nat.add ec4604_2031_1_377 ec4604_2031_1_376

@[reducible] noncomputable def ec4604_2031_1_414 :
    Nat :=
  Nat.add ec4604_2031_1_351 ec4604_2031_1_389

@[reducible] noncomputable def ec4604_2031_1_416 :
    Nat :=
  Nat.add ec4604_2031_1_392 ec4604_2031_1_363

@[reducible] noncomputable def ec4604_2031_1_417 :
    Nat :=
  Nat.add ec4604_2031_1_397 ec4604_2031_1_366

@[reducible] noncomputable def ec4604_2031_1_419 :
    Nat :=
  Nat.add ec4604_2031_1_396 ec4604_2031_1_381

@[reducible] noncomputable def ec4604_2031_1_421 :
    Nat :=
  Nat.add ec4604_2031_1_393 ec4604_2031_1_388

@[reducible] noncomputable def ec4604_2031_1_424 :
    Nat :=
  Nat.add ec4604_2031_1_399 ec4604_2031_1_401

@[reducible] noncomputable def ec4604_2031_1_428 :
    Nat :=
  Nat.add ec4604_2031_1_404 ec4604_2031_1_405

@[reducible] noncomputable def ec4604_2031_1_429 :
    Nat :=
  Nat.add ec4604_2031_1_406 ec4604_2031_1_409

@[reducible] noncomputable def ec4604_2031_1_430 :
    Nat :=
  Nat.add ec4604_2031_1_410 ec4604_2031_1_407

@[reducible] noncomputable def ec4604_2031_1_432 :
    Nat :=
  Nat.add ec4604_2031_1_411 ec4604_2031_1_412

@[reducible] noncomputable def ec4604_2031_1_436 :
    Nat :=
  Nat.add ec4604_2031_1_419 ec4604_2031_1_414

@[reducible] noncomputable def ec4604_2031_1_437 :
    Nat :=
  Nat.add ec4604_2031_1_421 ec4604_2031_1_416

@[reducible] noncomputable def ec4604_2031_1_439 :
    Nat :=
  Nat.add ec4604_2031_1_413 ec4604_2031_1_424

@[reducible] noncomputable def ec4604_2031_1_442 :
    Nat :=
  Nat.add ec4604_2031_1_417 ec4604_2031_1_428

@[reducible] noncomputable def ec4604_2031_1_453 :
    Nat :=
  Nat.add ec4604_2031_1_432 ec4604_2031_1_429

@[reducible] noncomputable def ec4604_2031_1_456 :
    Nat :=
  Nat.add ec4604_2031_1_430 ec4604_2031_1_439

@[reducible] noncomputable def ec4604_2031_1_459 :
    Nat :=
  Nat.add ec4604_2031_1_436 ec4604_2031_1_437

@[reducible] noncomputable def ec4604_2031_1_478 :
    Nat :=
  Nat.add ec4604_2031_1_442 ec4604_2031_1_453

@[reducible] noncomputable def ec4604_2031_1_479 :
    Nat :=
  Nat.add ec4604_2031_1_456 ec4604_2031_1_459

@[reducible] noncomputable def ec4604_2880_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec4604_2880_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4604_2880_1_39

@[reducible] noncomputable def ec4604_2880_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec4604_2880_1_74

@[reducible] noncomputable def ec4604_2880_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec4604_2880_1_74

@[reducible] noncomputable def ec4604_2880_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64487423) ec4604_2880_1_74

@[reducible] noncomputable def ec4604_2880_1_114 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64487424) ec4604_2880_1_74

@[reducible] noncomputable def ec4604_2880_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4604_2880_1_74

@[reducible] noncomputable def ec4604_2880_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec4604_2880_1_74

@[reducible] noncomputable def ec4604_2880_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec4604_2880_1_74

@[reducible] noncomputable def ec4604_2880_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) ec4604_2880_1_74

@[reducible] noncomputable def ec4604_2880_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9993) ec4604_2880_1_74

@[reducible] noncomputable def ec4604_2880_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec4604_2880_1_113

theorem ec4604_2880_1_157 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec4604_2880_1_120 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec4604_2880_1_120 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec4604_2880_1_120

@[reducible] noncomputable def ec4604_2880_1_302 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec4604_2880_1_60 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec4604_2880_1_314 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4604_2880_1_302

@[reducible] noncomputable def ec4604_2880_1_315 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec4604_2880_1_302

@[reducible] noncomputable def ec4604_2880_1_316 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec4604_2880_1_302

@[reducible] noncomputable def ec4604_2880_1_324 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec4604_2880_1_302

theorem ec4604_2880_1_334 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec4604_2880_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec4604_2880_1_74)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4604_2880_1_113 ec4604_2880_1_74 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec4604_2880_1_60)

@[reducible] noncomputable def ec4604_2880_1_382 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4604_2880_1_106 ec4604_2880_1_324

theorem ec4604_2880_1_430 :
    @LE.le.{0} Real Real.instLE ec4604_2880_1_113 ec4604_2880_1_74 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec4604_2880_1_113 ec4604_2880_1_74 ec4604_2880_1_334

@[reducible] noncomputable def ec4604_2880_1_934 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_26 i)

@[reducible] noncomputable def ec4604_2880_1_935 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_932 i)

@[reducible] noncomputable def ec4604_2880_1_936 :
    Nat → Real → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2880_1_934 i)

@[reducible] noncomputable def ec4604_2880_1_939 :
    Nat → Real :=
  fun (i : Nat) ↦ ec4604_2880_1_936 i ec4604_2880_1_39

@[reducible] noncomputable def ec4604_2880_1_940 :
    Nat → Real :=
  fun (i : Nat) ↦ ec4604_2880_1_936 i ec4604_2880_1_116

@[reducible] noncomputable def ec4604_2880_1_945 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_934 i)

@[reducible] noncomputable def ec4604_2880_1_951 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_2880_1_945 i) ec4604_2880_1_116

@[reducible] noncomputable def ec4604_2880_1_953 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_2880_1_945 i)

@[reducible] noncomputable def ec4604_2880_1_955 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_2880_1_945 i)

@[reducible] noncomputable def ec4604_2880_1_962 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_2880_1_953 i)

@[reducible] noncomputable def ec4604_4909_1_41 :
    Nat → Real :=
  fun (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_19 e)

@[reducible] noncomputable def ec4604_4909_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec4604_4909_1_36

@[reducible] noncomputable def ec4604_4909_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec4604_4909_1_36

@[reducible] noncomputable def ec4604_4909_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1208925819614629173657600) ec4604_4909_1_36

@[reducible] noncomputable def ec4604_4909_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec4604_4909_1_36

@[reducible] noncomputable def ec4604_4909_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16777216) ec4604_4909_1_36

@[reducible] noncomputable def ec4604_4909_1_67 :
    Nat → Real :=
  fun (e : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec4604_4909_1_41 e)

@[reducible] noncomputable def ec4604_4909_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4604_4909_1_36

@[reducible] noncomputable def ec4604_4909_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) ec4604_4909_1_36

@[reducible] noncomputable def ec4604_4909_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec4604_4909_1_36

@[reducible] noncomputable def ec4604_4909_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec4604_4909_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec4604_4909_1_146

@[reducible] noncomputable def ec4604_4909_1_152 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec4604_4909_1_146

@[reducible] noncomputable def ec4604_4909_1_153 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec4604_4909_1_146

@[reducible] noncomputable def ec4604_4909_1_157 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4604_4909_1_146

theorem ec4604_4909_1_186 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec4604_4909_1_144) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 16) ec4604_4909_1_36)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec4604_4909_1_144 ec4604_4909_1_36 Bool.false (nat_lit 16) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 16))

@[reducible] noncomputable def ec4604_4909_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4604_4909_1_64 ec4604_4909_1_153

@[reducible] noncomputable def ec4604_4909_1_398 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_8 i)

@[reducible] noncomputable def ec4604_4909_1_400 :
    Nat → Real → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_4909_1_398 i)

@[reducible] noncomputable def ec4604_4909_1_402 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_398 i)

@[reducible] noncomputable def ec4604_4909_1_403 :
    Nat → Real :=
  fun (i : Nat) ↦ ec4604_4909_1_400 i ec4604_4909_1_68

@[reducible] noncomputable def ec4604_4909_1_409 :
    Nat → Nat → Real :=
  fun (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_401 e i)

@[reducible] noncomputable def ec4604_4909_1_411 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec4604_4909_1_402 i)

@[reducible] noncomputable def ec4604_4909_1_414 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_402 i)

@[reducible] noncomputable def ec4604_4909_1_417 :
    Nat → Nat → Real :=
  fun (e i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_4909_1_406 e i)

@[reducible] noncomputable def ec4604_4909_1_569 :
    Nat → Nat → Real :=
  fun (e i : Nat) ↦ ec4604_4909_1_409 e i

@[reducible] noncomputable def ec4604_4909_1_575 :
    Nat → Nat → Real :=
  fun (e i : Nat) ↦ ec4604_4909_1_417 e i

@[reducible] noncomputable def ec4604_5047_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec4604_5047_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec4604_5047_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 160) (nat_lit 1)

@[reducible] noncomputable def ec4604_5047_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec4604_5047_1_10

@[reducible] noncomputable def ec4604_5047_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec4604_5047_1_12

@[reducible] noncomputable def ec4604_5047_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4604_5047_1_31

@[reducible] noncomputable def ec4604_5047_1_48 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec4604_5047_1_46

@[reducible] noncomputable def ec4604_5047_1_72 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec4604_5047_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec4604_5047_1_72

@[reducible] noncomputable def ec4604_5047_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec4604_5047_1_72

@[reducible] noncomputable def ec4604_5047_1_279 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_4 i)

@[reducible] noncomputable def ec4604_5047_1_280 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4604_5047_1_4 i)

@[reducible] noncomputable def ec4604_5047_1_281 :
    Nat → Real → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_5047_1_279 i)

@[reducible] noncomputable def ec4604_5047_1_282 :
    Nat → Real → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec4604_5047_1_280 i)

@[reducible] noncomputable def ec4604_5047_1_284 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4604_5047_1_280 i)

@[reducible] noncomputable def ec4604_5047_1_286 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_279 i)

@[reducible] noncomputable def ec4604_5047_1_293 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec4604_5047_1_284 i)

@[reducible] noncomputable def ec4604_5047_1_294 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec4604_5047_1_286 i)

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.frameCost_self _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place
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

lemma arch_const_mul (v : P) (a b : ℝ) : arch v (a * b) = a * arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

section

variable [Laws P] {f g : P → ℝ}

lemma light_zero : Light (fun _ : P => 0) := by
  simpa using (light_arch (P := P) 0)

end

/-! ## Local seminorms -/

theorem isSeminorm_abv (v : P) : IsSeminorm v (abv v) where
  nonneg := (abv v).nonneg
  add_le := (abv v).add_le
  smul := map_mul (abv v)
  nonarch := System.nonarch v

variable {v : P}

namespace IsSeminorm

variable {g : V → ℝ} (hg : IsSeminorm v g)
include hg

theorem map_zero : g 0 = 0 := by simpa using hg.smul 0 0

theorem comp (f : W →ₗ[K] V) : IsSeminorm v (fun x => g (f x)) where
  nonneg _ := hg.nonneg _
  add_le x y := by rw [map_add]; exact hg.add_le ..
  smul a x := by rw [map_smul, hg.smul]
  nonarch hv x y := by simp only [map_add]; exact hg.nonarch hv _ _

theorem sum_le (s : Finset ι) (f : ι → V) :
    g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hg.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.add_le ..).trans (add_le_add le_rfl ih)

theorem sum_bound_nonarch (hv : ¬IsArch v) {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) : g (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hg.map_zero] using hC
  exact ((hg.nonarch hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

end IsSeminorm

/-! ## Local gauges -/

namespace IsGauge

variable {g : V → ℝ} (hg : IsGauge v g)
include hg

theorem zero_iff (x : V) : g x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact hg.map_zero⟩
  by_contra hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨C, hc⟩ := hg.bound f
  specialize hc x
  norm_num [h, hf] at hc

theorem pos {x : V} (hx : x ≠ 0) : 0 < g x :=
  (hg.nonneg _).lt_of_ne' ((hg.zero_iff _).not.mpr hx)

theorem bound_exp (f : V →ₗ[K] K) : ∃ c : ℝ, ∀ x, abv v (f x) ≤ exp c * g x := by
  obtain ⟨C, h⟩ := hg.bound f
  exact ⟨log C, fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_exp_log _) (hg.nonneg _))⟩

theorem bound_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ c : ℝ, ∀ x i, abv v (f i x) ≤ exp c * g x := by
  choose c h using fun i => hg.bound_exp (f i)
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, fun x i => (h i x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| hd <| Set.mem_range_self i) (hg.nonneg _))⟩

theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    IsGauge v (fun x => g (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨hg.toIsSeminorm.comp _, fun l => ?_⟩
  obtain ⟨C, h⟩ := hg.bound (l.comp r)
  refine ⟨C, fun x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h (f x)

end IsGauge

/-! ## Global gauges -/

/-! ## Sup and test gauges -/

/-! ## Estimates via a basis -/

theorem IsGauge.lower_basis [Finite ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    ∃ c : ℝ, ∀ x i, abv v (b.repr x i) ≤ exp c * g x :=
  hg.bound_finite b.coord

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Gauge_Det
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place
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

theorem evalMatrix_coord (b : Basis ι K V) (x : κ → V) :
    evalMatrix b.coord x = b.toMatrix x := rfl

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem evalMatrix_coord_self (b : Basis ι K V) :
    evalMatrix b.coord b = 1 := by simp [evalMatrix_coord]

section

variable {L : Type*} [Field L] [Algebra K L]

omit [DecidableEq ι] in
theorem evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : κ → V) :
    evalMatrix f b * (b.toMatrix x).map (algebraMap K L) = evalMatrix f x := by
  ext i j
  simp only [Matrix.mul_apply, evalMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply]
  simp_rw [mul_comm (f i _), ← Algebra.smul_def, ← map_smul, ← map_sum, Basis.sum_repr]

theorem det_evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : ι → V) :
    (evalMatrix f b).det * algebraMap K L (b.det x) = (evalMatrix f x).det := by
  rw [← evalMatrix_mul b f x, Matrix.det_mul, Basis.det_apply, RingHom.map_det]
  rfl

variable {α : AbsoluteValue L ℝ}

theorem abv_algebraMap (hα : IsSeminorm v α) (x : K) : α (algebraMap K L x) = abv v x := by
  simpa [Algebra.smul_def] using hα.smul x 1

end

/-! ## Local lower bound -/

theorem le_logDet {g : V → ℝ} {b : Basis ι K V} {c : ℝ}
    (h : ∀ a, c ≤ frameCost v g b a) : c ≤ logDet v g b :=
  have : Nonempty (Basis ι K V) := ⟨b⟩
  le_ciInf h

theorem exists_frame (v : P) (g : V → ℝ) (b : Basis ι K V) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, frameCost v g b a ≤ logDet v g b + ε := by
  by_contra! h
  exact (le_logDet fun a => (h a).le).not_gt (lt_add_of_pos_right _ hε)

theorem det_pos (v : P) (b a : Basis ι K V) : 0 < abv v (b.det a) :=
  (abv v).pos (b.isUnit_det a).ne_zero

/-! ## Change of basis -/

section

variable (v : P) (g : V → ℝ) (h : W → ℝ)

theorem frameCost_change (b b' a : Basis ι K V) :
    frameCost v g b' a = frameCost v g b a + log (abv v (b.det b')) := by
  unfold frameCost
  rw [← Basis.det_mul_det b b' a, map_mul,
    log_mul (det_pos ..).ne' (det_pos ..).ne']
  ring

end

/-! ## Monotonicity -/

/-! ## Global cost -/

/-! ## Zero and rank one -/

/-! ## The standard sup gauge -/

/-! ## Pivoting -/

open Function (update)

theorem det_update (a : Basis ι K V) (i) (x) :
    a.det (update (⇑a) i x) = a.repr x i := by
  rw [Basis.det_apply, Basis.toMatrix_update, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]

theorem frameCost_perm (v : P) (g : V → ℝ) (b a : Basis ι K V) (e : ι ≃ ι) :
    frameCost v g b (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.coe_reindex, AlternatingMap.map_perm _ _ e.symm,
    AbsoluteValue.map_units_int_smul]
  exact congrArg (· - _) (e.symm.sum_comp (fun i => log (g (a i))))

theorem frame_update (v : P) (g : V → ℝ) (b a : Basis ι K V)
    {i} {x} (h : a.repr x i ≠ 0) :
    ∃ a' : Basis ι K V, ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' = frameCost v g b a +
        (log (g x) - (log (abv v (a.repr x i)) + log (g (a i)))) := by
  obtain ⟨a', he⟩ := exists_basis_det (x := update (⇑a) i x) a (by rwa [det_update])
  refine ⟨a', he, ?_⟩
  rw [frameCost_change v g a b a', frameCost_change v g a b a,
    frameCost_self, frameCost, he, det_update]
  have e :
      (∑ j, log (g (update (⇑a) i x j))) - (∑ j, log (g (a j))) =
        log (g x) - log (g (a i)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i, Function.update_self]
    intro j hj
    rw [Function.update_of_ne hj, sub_self]
  linear_combination e

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_CostTransfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring price bounds along congruences

Apply the height-price menu directly to the prescribed tensor. Pairwise
coprimality ensures that at each finite place, at most one modulus contributes
to the valuation of their product. The upper bound may be `⊥`, so that
vanishing of every comparison tensor implies vanishing of the given tensor.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField
open Real (exp log)

variable {K I X : Type} [Field K] [NumberField K] [Finite X] [Fintype I] [Nonempty I]

/-- At most one nonunit factor per finite place. -/
lemma abv_prod {d : I → ℤ} (hd : Pairwise fun i j => IsCoprime (d i) (d j))
    (w : FinPlace K) :
    ∃ i, w.abv (↑(∏ j, d j)) = w.abv (d i) := by
  -- Choose a nonunit if available, arbitrary index otherwise.
  let p (j : I) := (d j : 𝓞 K) ∈ w.asIdeal
  let i := Classical.epsilon p
  rw [Int.cast_prod, map_prod]
  refine ⟨i, Fintype.prod_eq_single i (fun j hj => ?_)⟩
  rw [← map_intCast (algebraMap (𝓞 K) K)]
  refine (w.abv_eq_one_iff _).mpr (fun h => ?_)
  have hi : p i := Classical.epsilon_spec (p := p) ⟨j, h⟩
  exact Ideal.IsPrime.notMem_of_isCoprime_of_mem (hd hj).intCast h hi

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
end

section
-- module Solutions.OAIQ844VE.Transcendence_MatrixApprox_PiKronecker
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite Kronecker products

Basic API for Kronecker products indexed by a finite type.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix Function

variable {ι : Type*} [Fintype ι] {μ ν κ : ι → Type*} {R S : Type*}

section
variable [CommMonoid R]

theorem piKVec_smul (c : ι → R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c i • v i) = (∏ i, c i) • piKVec v := by
  funext
  exact Finset.prod_mul_distrib

theorem piKronecker_smul (c : ι → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c i • A i) = (∏ i, c i) • piKronecker A := by
  ext
  exact Finset.prod_mul_distrib

theorem piKVec_smul_const (c : R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c • v i) = (c ^ Fintype.card ι) • piKVec v := by
  rw [piKVec_smul, Finset.prod_const, Finset.card_univ]

theorem piKronecker_smul_const (c : R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c • A i) = (c ^ Fintype.card ι) • piKronecker A := by
  rw [piKronecker_smul, Finset.prod_const, Finset.card_univ]

theorem piKronecker_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : ∀ i, Matrix (μ i) (ν i) R) (f : F) :
    piKronecker (fun i => (A i).map f) = (piKronecker A).map f := by
  ext
  exact (map_prod f _ _).symm

end

section
variable [CommMonoidWithZero R]

theorem piKronecker_diagonal [∀ i, DecidableEq (μ i)] (v : ∀ i, μ i → R) :
    piKronecker (fun i => diagonal (v i)) = diagonal (piKVec v) := by
  ext
  simp only [piKronecker_apply, diagonal_apply, Fintype.prod_ite_zero, ← funext_iff,
    piKVec_apply]

end

section
variable [CommSemiring R]

variable [DecidableEq ι]

theorem piKronecker_vecMul [∀ i, Fintype (μ i)]
    (v : ∀ i, μ i → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKVec v ᵥ* piKronecker A = piKVec (fun i => v i ᵥ* A i) := by
  funext x
  exact piKVec_dotProduct v (fun i j => A i j (x i))

variable [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]

/-- Pi Kronecker as monoid hom. -/
def piKroneckerHom : (∀ i, Matrix (μ i) (μ i) R) →*
    Matrix (∀ i, μ i) (∀ i, μ i) R where
  toFun := piKronecker
  map_one' := piKronecker_one
  map_mul' := piKronecker_mul

theorem isUnit_piKronecker {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    IsUnit (piKronecker A) :=
  (show IsUnit A from Pi.isUnit_iff.mpr hA).map piKroneckerHom

end

/-! ## Tensor coordinates -/

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Gauge_Operations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

section

variable {p : V →ₗ[K] W} {g : V → ℝ}

namespace IsSeminorm

variable (hg : IsSeminorm v g)
include hg

theorem quotient_le (p : V →ₗ[K] W) (x) : _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.quotient g p (p x) ≤ g x :=
  csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hg.nonneg _⟩ ⟨x, rfl, rfl⟩

theorem quotient (hp : Surjective p) : IsSeminorm v (quotient g p) := by
  let q := Gauge.quotient g p
  have h0 (y) : 0 ≤ q y := le_quotient hp (fun _ _ => hg.nonneg _)
  show IsSeminorm v q
  refine ⟨h0, fun y z => ?_, fun a y => ?_, fun hv y z => ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_quotient hp ?_
    rintro x rfl
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_quotient hp ?_
    rintro w rfl
    rw [sub_le_iff_le_add', ← map_add]
    exact (hg.quotient_le p _).trans (hg.add_le ..)
  · have H (a : K) (y : W) : q (a • y) ≤ abv v a * q y := by
      apply le_mul_quotient hp ((abv v).nonneg _)
      rintro x rfl
      rw [← map_smul, ← hg.smul]
      exact hg.quotient_le ..
    apply le_antisymm (H ..)
    by_cases ha : a = 0
    · rw [ha, _root_.map_zero, zero_mul]; exact h0 _
    have h := H a⁻¹ (a • y)
    rw [inv_smul_smul₀ ha, map_inv₀, ← div_eq_inv_mul] at h
    exact (le_div_iff₀' ((abv v).pos ha)).mp h
  · by_contra h
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (lt_of_not_ge h)
    obtain ⟨x, rfl, hx⟩ := exists_lift_lt hp h₁
    obtain ⟨w, rfl, hw⟩ := exists_lift_lt hp h₂
    exact (lt_irrefl _) (((hg.quotient_le p (x + w)).trans (hg.nonarch hv _ _)).trans_lt
      (by rw [map_add]; exact max_lt hx hw))

end IsSeminorm

theorem IsGauge.quotient (hg : IsGauge v g) (hp : Surjective p) :
    IsGauge v (quotient g p) := by
  refine ⟨hg.toIsSeminorm.quotient hp, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp (f.comp p)
  refine ⟨exp c, fun y => le_mul_quotient hp (exp_pos _).le ?_⟩
  rintro x rfl
  exact hc x

theorem IsGauge.exists_lift (hg : IsGauge v g) (hp : Surjective p)
    (y) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, p x = y ∧ g x ≤ exp ε * Gauge.quotient g p y := by
  by_cases hy : y = 0
  · exact ⟨0, by rw [map_zero, hy], by rw [hy, hg.map_zero, (hg.quotient hp).map_zero, mul_zero]⟩
  obtain ⟨x, hpx, hx⟩ := exists_lift_lt hp
    (lt_mul_of_one_lt_left ((hg.quotient hp).pos hy) (one_lt_exp_iff.mpr hε))
  exact ⟨x, hpx, hx.le⟩

end

/-! ## Dual -/

/-! ## Tensor seminorm -/

/-! ## Contractions -/

/-! ## Descent to a tensor of quotients -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Place_Budget
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

namespace FinPlace

variable (w : FinPlace K)

lemma exists_nat_pow {x : K} (hx : 1 ≤ w.abv x) : ∃ n : ℕ, w.abv x = w.step ^ n := by
  have hx0 : x ≠ 0 := w.abv.pos_iff.mp (zero_lt_one.trans_le hx)
  rw [w.abv_eq_step hx0] at hx ⊢
  have hn := (one_le_zpow_iff_right₀ w.one_lt_step).mp hx
  exact ⟨_, by rw [← zpow_natCast, Int.toNat_of_nonneg hn]⟩

lemma exists_nat_denom {r : ℝ} (hr : 1 ≤ r) (hx : ∃ x, w.abv x = r) :
    ∃ d : ℕ, (d:ℝ) = r ^ w.deg ∧ w.abv d * r ≤ 1 := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨n, hn⟩ := w.exists_nat_pow hr
  have hd : w.abv x ^ w.deg = ((w.resPrime.val : ℝ) ^ w.f) ^ n := by
    rw [hn, ←pow_mul, Nat.mul_comm, pow_mul, step_pow_deg, absNorm_eq, Nat.cast_pow]
  refine ⟨(w.resPrime.val ^ w.f) ^ n, by rw [hd, Nat.cast_pow, Nat.cast_pow], ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, abv_resPrime,
    inv_pow, inv_pow, ← hd]
  rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _), mul_one]
  exact le_self_pow₀ hr w.deg_pos.ne'

lemma exists_nat_denom_all {R : FinPlace K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ w, 1 ≤ R w)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R w) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) = ∏ᶠ w, R w ^ w.deg ∧
      ∀ w : FinPlace K, w.abv D * R w ≤ 1 := by
  choose d hd hd' using fun w => exists_nat_denom w (hR w) (hx w)
  have hdF : HasFiniteMulSupport d := by
    refine hf.subset ?_
    intro w hw (he : R w = 1)
    exact hw (by simpa [he] using hd w)
  have e : ((∏ᶠ w, d w):ℕ) = (∏ᶠ w, R w ^ w.deg : ℝ) := by
    rw [Nat.cast_finprod']
    exact finprod_congr hd
  refine ⟨_, ?_, e, fun w => ?_⟩
  · have h : 1 ≤ ∏ᶠ w, R w ^ w.deg :=
      one_le_finprod (fun w => one_le_pow₀ (hR w))
    exact_mod_cast e.symm ▸ zero_lt_one.trans_le h
  · obtain ⟨n, hn⟩ := dvd_finprod hdF w
    rw [hn, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) (hd' w)).trans
      (w.isNonarchimedean.apply_natCast_le_one)

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ObstructionOfNetworks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One-target obstruction from transport networks

Polarization and packet realization convert certificates for the distinguished
target into decoding data. A transport network then produces a stage of
polynomial size with residue data at arbitrarily large certificate primes.
For sufficiently large degree this contradicts `ProbeCost.eventually_undecodable`.

Only decoding at the target is required. The price argument needs a nonzero
determinant there and simulation congruences at the helper labels.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open OAI.NumberTheory.ABC Assembly Decoder Transport Filter Real PrimeTransport ProbeCost
open Fintype (card)

variable {T q : ℕ}

@[reducible] noncomputable def ec91635_4282_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91635_4282_1_23

@[reducible] noncomputable def ec91635_4426_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 390) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 13) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 195) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 65) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91635_4426_1_59

@[reducible] noncomputable def ec91635_4426_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec91635_4426_1_53

@[reducible] noncomputable def ec91635_4426_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec91635_4426_1_62

@[reducible] noncomputable def ec91635_4426_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91635_4426_1_58

@[reducible] noncomputable def ec91635_4426_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91635_4426_1_62

@[reducible] noncomputable def ec91635_4426_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec91635_4426_1_57

@[reducible] noncomputable def ec91635_4426_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91635_4426_1_62

@[reducible] noncomputable def ec91635_4426_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91635_4426_1_59

@[reducible] noncomputable def ec91635_4426_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec91635_4426_1_59

@[reducible] noncomputable def ec91635_4426_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec91635_4426_1_59

@[reducible] noncomputable def ec91635_4426_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 146625) ec91635_4426_1_97

@[reducible] noncomputable def ec91635_4426_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec91635_4426_1_97

@[reducible] noncomputable def ec91635_4426_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec91635_4426_1_97

@[reducible] noncomputable def ec91635_4426_1_148 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91635_4426_1_97

@[reducible] noncomputable def ec91635_4426_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec91635_4426_1_97

@[reducible] noncomputable def ec91635_4426_1_152 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91635_4426_1_97

@[reducible] noncomputable def ec91635_4426_1_157 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec91635_4426_1_97

@[reducible] noncomputable def ec91635_4426_1_162 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91635_4426_1_97

@[reducible] noncomputable def ec91635_4426_1_164 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec91635_4426_1_97

@[reducible] noncomputable def ec91635_4426_1_166 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec91635_4426_1_97

theorem ec91635_4426_1_169 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec91635_4426_1_166 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec91635_4426_1_166 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec91635_4426_1_166

@[reducible] noncomputable def ec91635_4426_1_248 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_102 ec91635_4426_1_53

theorem ec91635_4426_1_255 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

@[reducible] noncomputable def ec91635_4426_1_371 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec91635_4426_1_388 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec91635_4426_1_371

@[reducible] noncomputable def ec91635_4426_1_389 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec91635_4426_1_371

@[reducible] noncomputable def ec91635_4426_1_391 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91635_4426_1_371

@[reducible] noncomputable def ec91635_4426_1_392 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91635_4426_1_371

@[reducible] noncomputable def ec91635_4426_1_393 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec91635_4426_1_371

@[reducible] noncomputable def ec91635_4426_1_465 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_152 ec91635_4426_1_389

@[reducible] noncomputable def ec91635_4426_1_499 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91635_4426_1_487

@[reducible] noncomputable def ec91635_4426_1_508 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91635_4426_1_499

section

@[reducible] noncomputable def ec91635_5525_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 4)

@[reducible] noncomputable def ec91635_5525_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec91635_5525_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec91635_5525_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec91635_5525_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

@[reducible] noncomputable def ec91635_5525_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

@[reducible] noncomputable def ec91635_5525_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec91635_5525_1_18

@[reducible] noncomputable def ec91635_5525_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91635_5525_1_38

@[reducible] noncomputable def ec91635_5525_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91635_5525_1_38

@[reducible] noncomputable def ec91635_5525_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec91635_5525_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec91635_5525_1_114

open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

end

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (T : ℕ)

theorem ec24948_3334_1_126 :
    ∀ {a b : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec24948_3334_1_49)))))) a) b → @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec24948_3334_1_49)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec24948_3334_1_49))))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec24948_3334_1_49)))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec24948_3334_1_49))))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec24948_3334_1_49))))))) :=
  @Mathlib.Tactic.Ring.Common.inv_single.{0} Real ec24948_3334_1_49

theorem ec24948_3334_1_129 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec24948_3334_1_49)))))) b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec24948_3334_1_49))))) a c) d → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec24948_3334_1_49))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.div_pf.{0} Real ec24948_3334_1_49

theorem ec24948_3334_1_136 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec24948_3334_1_49))))) a' b') c → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec24948_3334_1_49))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.div_congr.{0} Real ec24948_3334_1_49

@[reducible] noncomputable def ec24948_3334_1_193 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 159873) ec24948_3334_1_138

@[reducible] noncomputable def ec24948_3334_1_203 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec24948_3334_1_138

@[reducible] noncomputable def ec24948_3334_1_208 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec24948_3334_1_138

@[reducible] noncomputable def ec24948_3334_1_211 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec24948_3334_1_138

@[reducible] noncomputable def ec24948_3334_1_214 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec24948_3334_1_138

@[reducible] noncomputable def ec24948_3334_1_217 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec24948_3334_1_138

@[reducible] noncomputable def ec24948_3334_1_219 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec24948_3334_1_138

@[reducible] noncomputable def ec24948_3334_1_221 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 155457) ec24948_3334_1_138

theorem ec24948_3334_1_232 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec24948_3334_1_164 a n (nat_lit 1) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_3334_1_164))) a n :=
  @Mathlib.Meta.NormNum.IsNNRat.to_isNat.{0} Real ec24948_3334_1_164

@[reducible] noncomputable def ec24948_3334_1_236 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_221

@[reducible] noncomputable def ec24948_3334_1_265 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_193

theorem ec24948_3334_1_271 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec24948_3334_1_219 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec24948_3334_1_219 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec24948_3334_1_219

@[reducible] noncomputable def ec24948_3334_1_273 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_3334_1_214

theorem ec24948_3334_1_361 :
    ∀ {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_223 b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_223 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @ec24948_3334_1_32 ec24948_3334_1_223

theorem ec24948_3334_1_373 :
    ∀ {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_223 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec24948_3334_1_223) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @ec24948_3334_1_26 ec24948_3334_1_223

@[reducible] noncomputable def ec24948_3334_1_484 :
    Real :=
  ec24948_3334_1_6 (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec24948_3334_1_123)))))

theorem ec24948_3334_1_632 :
    ∀ (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_223 ec24948_3334_1_369) ec24948_3334_1_223 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec24948_3334_1_223) ec24948_3334_1_369) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec24948_3334_1_223) :=
  @ec24948_3334_1_373 ec24948_3334_1_369 ec24948_3334_1_223

theorem ec24948_3334_1_638 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_223 ec24948_3334_1_369) ec24948_3334_1_223 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_223 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec24948_3334_1_369)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec24948_3334_1_223) :=
  @ec24948_3334_1_361 ec24948_3334_1_369 ec24948_3334_1_223

theorem ec24948_3334_1_698 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_370 ec24948_3334_1_369) ec24948_3334_1_369 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_3334_1_370 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec24948_3334_1_369)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec24948_3334_1_369) :=
  @ec24948_3334_1_32 ec24948_3334_1_370 ec24948_3334_1_369 ec24948_3334_1_369

@[reducible] noncomputable def ec24948_5067_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec24948_5067_1_88

@[reducible] noncomputable def ec24948_5067_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec24948_5067_1_88

@[reducible] noncomputable def ec24948_5067_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4675) ec24948_5067_1_88

@[reducible] noncomputable def ec24948_5067_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2253) ec24948_5067_1_88

theorem ec24948_5067_1_126 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_5067_1_97 (@Int.rawCast.{0} Real ec24948_5067_1_97 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec24948_5067_1_97

@[reducible] noncomputable def ec24948_5067_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec24948_5067_1_88

@[reducible] noncomputable def ec24948_5067_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec24948_5067_1_88

theorem ec24948_5067_1_134 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_5067_1_97 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec24948_5067_1_97)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec24948_5067_1_97

@[reducible] noncomputable def ec24948_5067_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1485) ec24948_5067_1_88

theorem ec24948_5067_1_142 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec24948_5067_1_97)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_5067_1_97 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec24948_5067_1_97

@[reducible] noncomputable def ec24948_5067_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec24948_5067_1_125

theorem ec24948_5067_1_212 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_5067_1_154 (@Nat.rawCast.{0} Real ec24948_5067_1_154 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec24948_5067_1_154

theorem ec24948_5067_1_231 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_5067_1_154 (@Nat.rawCast.{0} Real ec24948_5067_1_154 (nat_lit 10)) (nat_lit 10) :=
  ec24948_5067_1_212 (nat_lit 10)

@[reducible] noncomputable def ec24948_5067_1_232 :
    Real :=
  ec24948_5067_1_198 (nat_lit 3)

theorem ec24948_5067_1_236 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_5067_1_154 (@Nat.rawCast.{0} Real ec24948_5067_1_154 (nat_lit 3)) (nat_lit 3) :=
  ec24948_5067_1_212 (nat_lit 3)

theorem ec24948_5067_1_241 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_5067_1_154 (@Nat.rawCast.{0} Real ec24948_5067_1_154 (nat_lit 1)) (nat_lit 1) :=
  ec24948_5067_1_212 (nat_lit 1)

theorem ec24948_5067_1_246 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_5067_1_154 (@Nat.rawCast.{0} Real ec24948_5067_1_154 (nat_lit 4)) (nat_lit 4) :=
  ec24948_5067_1_212 (nat_lit 4)

theorem ec24948_5067_1_248 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_5067_1_154 (@Nat.rawCast.{0} Real ec24948_5067_1_154 (nat_lit 11)) (nat_lit 11) :=
  ec24948_5067_1_212 (nat_lit 11)

theorem ec24948_5067_1_283 :
    @Eq.{1} Nat ec24948_5067_1_240 ec24948_5067_1_240 :=
  @rfl.{1} Nat ec24948_5067_1_240

theorem ec24948_5067_1_286 :
    ∀ {b c : Real} (x : Real) (e : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5067_1_243 b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec24948_5067_1_243) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) b)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) c) :=
  @ec24948_5067_1_19 ec24948_5067_1_243

theorem ec24948_5067_1_293 :
    ∀ {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5067_1_243 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec24948_5067_1_243) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @ec24948_5067_1_29 ec24948_5067_1_243

theorem ec24948_5067_1_300 :
    ∀ {b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5067_1_234 b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec24948_5067_1_234) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @ec24948_5067_1_32 ec24948_5067_1_234

theorem ec24948_5067_1_303 :
    ∀ {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5067_1_232 b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5067_1_232 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @ec24948_5067_1_4 ec24948_5067_1_232

theorem ec24948_5067_1_305 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) ec24948_5067_1_234) ec24948_5067_1_234 :=
  ec24948_5067_1_24 ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_307 :
    Real :=
  ec24948_5067_1_12 (@Zero.toOfNat0.{0} Real (@NegZeroClass.toZero.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))))

theorem ec24948_5067_1_311 :
    @Eq.{1} (Real → Real → Real) ec24948_5067_1_269 ec24948_5067_1_269 :=
  ec24948_5067_1_53 ec24948_5067_1_269

theorem ec24948_5067_1_322 :
    @Eq.{1} (Real → Real → Real) ec24948_5067_1_256 ec24948_5067_1_256 :=
  ec24948_5067_1_53 ec24948_5067_1_256

theorem ec24948_5067_1_326 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec24948_5067_1_256 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_5067_1_15)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5067_1_15))) a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5067_1_15))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5067_1_15))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_5067_1_15))) a b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec24948_5067_1_15 ec24948_5067_1_256

theorem ec24948_5067_1_333 :
    ∀ (T : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec24948_5067_1_63 T) ec24948_5067_1_240) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec24948_5067_1_63 T) ec24948_5067_1_240) b) :=
  fun (T : Nat) ↦ @ec24948_5067_1_31 (ec24948_5067_1_63 T) ec24948_5067_1_240

@[reducible] noncomputable def ec24948_5067_1_342 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec24948_5067_1_97))))))

theorem ec24948_5067_1_344 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec24948_5067_1_269 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec24948_5067_1_97))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_5067_1_97 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_5067_1_97 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_5067_1_97 (ec24948_5067_1_269 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec24948_5067_1_97 ec24948_5067_1_269

theorem ec24948_5067_1_350 :
    @Eq.{1} (Real → Real) ec24948_5067_1_342 ec24948_5067_1_342 :=
  @Eq.refl.{1} (Real → Real) ec24948_5067_1_342

@[reducible] noncomputable def ec24948_5067_1_357 :
    Real → Real :=
  ec24948_5067_1_269 ec24948_5067_1_243

@[reducible] noncomputable def ec24948_5067_1_363 :
    Real → Real :=
  ec24948_5067_1_256 ec24948_5067_1_232

@[reducible] noncomputable def ec24948_5067_1_364 :
    Real → Real :=
  ec24948_5067_1_256 ec24948_5067_1_243

theorem ec24948_5067_1_374 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec24948_5067_1_243 ec24948_5067_1_243 → @Eq.{1} Prop (f ec24948_5067_1_243) (f ec24948_5067_1_243) :=
  @congrArg.{1, 1} Real Prop ec24948_5067_1_243 ec24948_5067_1_243

theorem ec24948_5067_1_376 :
    ∀ {a : Real} {a' b : Int}, @Eq.{1} (Real → Real) ec24948_5067_1_342 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec24948_5067_1_97))))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_5067_1_97 a a' → @Eq.{1} Int (Int.neg a') b → @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_5067_1_97 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec24948_5067_1_97)))))) a) b :=
  @Mathlib.Meta.NormNum.isInt_neg.{0} Real ec24948_5067_1_97 ec24948_5067_1_342

theorem ec24948_5067_1_389 :
    ∀ {b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec24948_5067_1_256 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_5067_1_15)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5067_1_15))) ec24948_5067_1_232 a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5067_1_15))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5067_1_15))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_5067_1_15))) ec24948_5067_1_232 b) c :=
  @ec24948_5067_1_326 ec24948_5067_1_232

theorem ec24948_5067_1_393 :
    ∀ {b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec24948_5067_1_256 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_5067_1_15)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5067_1_15))) ec24948_5067_1_243 a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5067_1_15))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec24948_5067_1_15))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec24948_5067_1_15))) ec24948_5067_1_243 b) c :=
  @ec24948_5067_1_326 ec24948_5067_1_243

theorem ec24948_5067_1_409 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_5067_1_97 ec24948_5067_1_245 (Int.ofNat (nat_lit 12)) :=
  @ec24948_5067_1_142 ec24948_5067_1_245 (nat_lit 12) (ec24948_5067_1_212 (nat_lit 12))

theorem ec24948_5067_1_412 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec24948_5067_1_97 ec24948_5067_1_243 (Int.ofNat (nat_lit 1)) :=
  @ec24948_5067_1_142 ec24948_5067_1_243 (nat_lit 1) ec24948_5067_1_241

theorem ec24948_5067_1_422 :
    ∀ {b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec24948_5067_1_269 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec24948_5067_1_154))))) → @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_5067_1_154 ec24948_5067_1_243 a' → @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_5067_1_154 b b' → @Eq.{1} Nat (Nat.add a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real ec24948_5067_1_154 (ec24948_5067_1_269 ec24948_5067_1_243 b) c :=
  @Mathlib.Meta.NormNum.isNat_add.{0} Real ec24948_5067_1_154 ec24948_5067_1_269 ec24948_5067_1_243

theorem ec24948_5067_1_431 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5067_1_243 ec24948_5067_1_243) ec24948_5067_1_243 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5067_1_243 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec24948_5067_1_243)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec24948_5067_1_243) :=
  @ec24948_5067_1_4 ec24948_5067_1_243 ec24948_5067_1_243 ec24948_5067_1_243

theorem ec24948_5067_1_433 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5067_1_235 ec24948_5067_1_243) ec24948_5067_1_235 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5067_1_235 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec24948_5067_1_243)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec24948_5067_1_235) :=
  @ec24948_5067_1_4 ec24948_5067_1_235 ec24948_5067_1_243 ec24948_5067_1_235

theorem ec24948_5067_1_441 :
    @Eq.{1} Real ec24948_5067_1_243 ec24948_5067_1_243 :=
  @Eq.symm.{1} Real ec24948_5067_1_243 ec24948_5067_1_243 (@rfl.{1} Real ec24948_5067_1_243)

@[reducible] noncomputable def ec24948_5067_1_516 :
    Nat → Real :=
  fun (T : Nat) ↦ ec24948_5067_1_463 T ec24948_5067_1_232

@[reducible] noncomputable def ec24948_5067_1_588 :
    Nat → Real :=
  fun (T : Nat) ↦ ec24948_5067_1_269 (ec24948_5067_1_516 T) ec24948_5067_1_234

@[reducible] noncomputable def ec24948_5067_1_589 :
    Nat → Real :=
  fun (T : Nat) ↦ ec24948_5067_1_269 (ec24948_5067_1_519 T) ec24948_5067_1_234

theorem ec24948_5067_1_598 :
    ∀ (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5067_1_589 T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (T : Nat) ↦ ec24948_5067_1_18 (ec24948_5067_1_589 T)

theorem ec24948_5067_1_601 :
    ∀ (T : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_588 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec24948_5067_1_588 T) :=
  fun (T : Nat) ↦ ec24948_5067_1_20 (ec24948_5067_1_588 T)

theorem ec24948_5067_1_650 :
    ∀ (T : Nat) (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5067_1_243 (ec24948_5067_1_519 T)) (ec24948_5067_1_519 T) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec24948_5067_1_243) (ec24948_5067_1_519 T)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) (ec24948_5067_1_519 T)) :=
  fun (T : Nat) ↦ @ec24948_5067_1_293 (ec24948_5067_1_519 T) (ec24948_5067_1_519 T)

theorem ec24948_5067_1_652 :
    @Eq.{1} Real (ec24948_5067_1_256 ec24948_5067_1_235 ec24948_5067_1_243) (@Nat.rawCast.{0} Real ec24948_5067_1_154 (nat_lit 4)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_5067_1_256 ec24948_5067_1_235 ec24948_5067_1_243) (nat_lit 4) ec24948_5067_1_154 (@ec24948_5067_1_326 ec24948_5067_1_235 ec24948_5067_1_243 (nat_lit 4) (nat_lit 1) (nat_lit 4) ec24948_5067_1_322 ec24948_5067_1_246 ec24948_5067_1_241 (@Eq.refl.{1} Nat (nat_lit 4)))

theorem ec24948_5067_1_653 :
    @Eq.{1} Real (ec24948_5067_1_364 ec24948_5067_1_243) (@Nat.rawCast.{0} Real ec24948_5067_1_154 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec24948_5067_1_364 ec24948_5067_1_243) (nat_lit 1) ec24948_5067_1_154 (@ec24948_5067_1_393 ec24948_5067_1_243 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec24948_5067_1_322 ec24948_5067_1_241 ec24948_5067_1_241 (@Eq.refl.{1} Nat (nat_lit 1)))

theorem ec24948_5067_1_683 :
    ∀ (T : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec24948_5067_1_243 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5067_1_63 T) ec24948_5067_1_240) ec24948_5067_1_243)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec24948_5067_1_63 T) ec24948_5067_1_240) ec24948_5067_1_243) :=
  fun (T : Nat) ↦ ec24948_5067_1_431 (ec24948_5067_1_63 T) ec24948_5067_1_240 ec24948_5067_1_653

theorem ec24948_5067_1_733 :
    ∀ (T : Nat), @Eq.{1} Real (ec24948_5067_1_63 T) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec24948_5067_1_519 T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (T : Nat) ↦ @ec24948_5067_1_41 (ec24948_5067_1_519 T) (ec24948_5067_1_63 T) ec24948_5067_1_240 ec24948_5067_1_283 (@Eq.mpr.{0} (@Eq.{1} Real (ec24948_5067_1_519 T) (ec24948_5067_1_519 T)) (@Eq.{1} Real (ec24948_5067_1_519 T) (ec24948_5067_1_519 T)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec24948_5067_1_519 T) (ec24948_5067_1_519 T)) (@Eq.{1} Real (ec24948_5067_1_519 T) (ec24948_5067_1_519 T))) (ec24948_5067_1_374 (fun (_a : Real) ↦ @Eq.{1} Real (ec24948_5067_1_519 T) (ec24948_5067_1_463 T _a)) ec24948_5067_1_441)) (@Eq.refl.{1} Real (ec24948_5067_1_519 T)))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ProjectivePatches
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Standard affine patches of a projective embedding

The homogeneous coordinates index an affine cover. On each patch the
coordinates are rescaled so the indexed component equals one.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace ProjectiveEmbedding

open CategoryTheory.Limits

variable (e : ProjectiveEmbedding π) (i : Fin e.n)

attribute [local instance] ProjectiveEmbedding.closed

@[expose] def stdOpen : X.Opens := e.j ⁻¹ᵁ PSpace.chart (e.index i)

@[expose] def ratio (k : Fin e.n) : X.Raw :=
  e.j.rawMap ((PSpace e.ι).rawOf _ (PSpace.ratio (e.index i) (e.index k)))

end ProjectiveEmbedding

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_DensityBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Costs controlled by a density

`Controlled d` (`|x| ≤ n • d` for some standard `n`) in a lattice ordered group;
elementary API paralleling `Modest` in `OAI.NumberTheory.EffectiveVojta.GrowthComparison`.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

variable {A : Type*} [AddCommGroup A] [Lattice A]

namespace Controlled

variable {d x y z : A}

variable [IsOrderedAddMonoid A]

variable {ι : Type*} {s : Finset ι} {u : ι → A}

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {F : Type*} [FunLike F A R] [AddMonoidHomClass F A R]

omit [IsOrderedAddMonoid A] in
lemma modest (hx : Controlled d x) (f : F) (hf : Monotone f) : Modest (f d) (f x) := by
  obtain ⟨n, hn⟩ := hx
  rw [abs_le'] at hn
  refine ⟨n, ?_⟩
  rw [abs_le', ← nsmul_eq_mul, ← map_nsmul, ← map_neg]
  exact ⟨hf hn.1, hf hn.2⟩

end Controlled

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_DominatingDensity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Abstract cost system; a density controlling countably many costs

We isolate what is needed for Loeb measure and integration:
a module of internal finitely supported functions (costs),
an internal positive linear functional (mean),
ability to clip on internal sets, and countable saturation on
costs and places.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

variable {R A P : Type*}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A]
variable (L : Costs R A P)

/-- Nonnegative cost of limited mass. -/
structure Density where
  d : A
  nonneg : 0 ≤ d
  finite : Limited (L.mean d)

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_FieldDerivation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Derivations of field extensions in characteristic zero

Shared utility (exponential papers: the right-equivariant tangent
argument). The main result `derivation_of_independent` solves arbitrarily
prescribed increments on an algebraically independent family. Conversely,
elements algebraic over that family have their increments uniquely
determined.

This file includes, with modifications (module/import changes, universe
generality, namespace, additional results), sections lines 452–489 and
547–643 of

OAI/LinearAlgebra/MatrixExponent/Rectangle/Verification/Geometry/Jacobian.lean
(openai/math, commit 231fff3d84657fd4e36282e32c099d048bbe6b68);
Apache 2.0, see LICENSE.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.FieldDerivation

/-!
# Lifting values on independent elements to dual numbers

A field of characteristic zero is formally smooth over any subfield.
It is also formally smooth over the polynomial subalgebra generated
by independent elements, since passing to its fraction field is a
localization. Consequently we can specify first-order increments
on the generators and on the coefficient field simultaneously.
-/

/-! # Independent coordinates and derivations of field extensions -/

section

variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]

/-! ## Uniqueness and converses -/

variable {y : E}

open IntermediateField

variable {s : Set E} {D D' : Derivation K E E}

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem algebraicIndependent_iff_deriv {ι : Type*} {x : ι → E} :
    AlgebraicIndependent K x ↔
      ∀ v : ι → E, ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  refine ⟨derivation_of_independent, fun h => ?_⟩
  classical
  apply algebraicIndependent_of_finite_type' (algebraMap K E).injective
  intro t _ _ i hi halg
  obtain ⟨D, hD⟩ := h fun j => if j ∈ t then 0 else 1
  have hne : D (x i) ≠ 0 := by rw [hD, ite_eq_right hi]; exact one_ne_zero
  let s := x '' t
  have his : IsAlgebraic (adjoin K s) (x i) :=
    halg.extendScalars (IsFractionRing.injective (Algebra.adjoin K s) (adjoin K s))
  apply hne
  apply deriv_zero_of_isAlgebraic_adjoin his
  rintro _ ⟨j, hj, rfl⟩
  rw [hD, ite_eq_left hj]

end

end OAI.NumberTheory.Transcendence.FieldDerivation
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Fields_Kaehler
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Differentials realize the algebraic matroid in characteristic zero

Small API for algebraic independence, algebraicity, closure, change of base
and transcendence degrees via differentials.
-/

section
noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence.Fields

open IntermediateField Set KaehlerDifferential Module

variable {F : Type*} {E : Type u} [Field F] [Field E] {ι : Type*}

section Dual

variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {x : ι → V}

theorem li_iff_dual :
    LinearIndependent F x ↔ ∀ y : ι → F, ∃ f : V →ₗ[F] F, ∀ i, f (x i) = y i := by
  classical
  refine ⟨exists_linearMap, fun h => ?_⟩
  choose f hf using fun i => h (fun j => if i = j then 1 else 0)
  exact .of_pairwise_dual_eq_zero_one x f (fun i j hij => (hf i j).trans (ite_eq_right hij))
    (fun i => (hf i i).trans (ite_eq_left rfl))

end Dual

variable [Algebra F E]
  {s t : Set E} {x : E} {a : ι → E} {K L M : IntermediateField F E}

variable [CharZero E]

open FieldDerivation in
theorem ai_iff_li_differential :
    AlgebraicIndependent F a ↔ LinearIndependent E (D F E ∘ a) := by
  rw [algebraicIndependent_iff_deriv, li_iff_dual]
  refine forall_congr' fun y => ⟨fun ⟨d, h⟩ => ?_, fun ⟨f, h⟩ => ?_⟩
  · exact ⟨d.liftKaehlerDifferential,
      fun i => (d.liftKaehlerDifferential_comp_D (a i)).trans (h i)⟩
  exact ⟨f.compDer (D F E), h⟩

open FieldDerivation in
theorem mem_dSpan : D F E x ∈ dSpan F s ↔ x ∈ (adjoin F s).acl := by
  rw [mem_acl]
  constructor
  · intro hx
    refine isAlgebraic_iff_deriv_zero.mpr fun d => ?_
    have h : ∀ y ∈ s, (d.restrictScalars F) y = 0 := fun y hy =>
      d.map_algebraMap ⟨y, subset_adjoin F s hy⟩
    have := le_ker_lift.mpr h hx
    rw [LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D] at this
    exact this
  · intro hx
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun f hf => ?_
    exact deriv_zero_of_isAlgebraic_adjoin (D := f.compDer (D F E)) hx
      (fun _ hy => (Submodule.mem_dualAnnihilator _).mp hf _ (D_mem_dSpan hy))

theorem D_eq_zero : D F E x = 0 ↔ IsAlgebraic F x := by
  rw [← Submodule.mem_bot E, ← dSpan_empty, mem_dSpan, adjoin_empty, acl_bot,
    mem_algebraicClosure_iff]

theorem dSpan_le_iff : dSpan F s ≤ dSpan F t ↔ s ⊆ (adjoin F t).acl := by
  rw [dSpan_le]
  simp only [mem_dSpan]
  rfl


section

variable (F s K L)

@[simp] theorem dSpan_adjoin : dSpan F (adjoin F s : Set E) = dSpan F s :=
  le_antisymm (dSpan_le_iff.mpr (le_acl _)) (dSpan_mono (subset_adjoin ..))

end

theorem dSpan_eq_top : dSpan F s = ⊤ ↔ (adjoin F s).acl = ⊤ := by
  rw [eq_top_iff, eq_top_iff, ← dSpan_univ, dSpan_le_iff]
  rfl

theorem tb_iff_li_span :
    IsTranscendenceBasis F a ↔ LinearIndependent E (D F E ∘ a) ∧
      Submodule.span E (range (D F E ∘ a)) = ⊤ := by
  rw [tb_iff, ai_iff_li_differential, ← dSpan_range, dSpan_eq_top]


/-- Differential basis associated to a transcendence basis. -/
def kaehlerBasis (ha : IsTranscendenceBasis F a) : Basis ι E Ω[E⁄F] :=
  Basis.mk (tb_iff_li_span.mp ha).1 (tb_iff_li_span.mp ha).2.ge

@[simp] theorem kaehlerBasis_apply (ha : IsTranscendenceBasis F a) (i : ι) :
    kaehlerBasis ha i = D F E (a i) :=
  Basis.mk_apply ..


/-! ## Change of base -/


/-! ## Derivations -/

variable {V : Type*} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

theorem deriv_ext (ha : IsTranscendenceBasis F a)
    {d d' : Derivation F E V} (h : ∀ i, d (a i) = d' (a i)) : d = d' := by
  have he : d.liftKaehlerDifferential = d'.liftKaehlerDifferential := by
    apply (kaehlerBasis ha).ext
    simpa only [kaehlerBasis_apply, Derivation.liftKaehlerDifferential_comp_D]
  exact Derivation.ext fun x => by
    rw [← d.liftKaehlerDifferential_comp_D x, he, Derivation.liftKaehlerDifferential_comp_D]

theorem exists_derivation (ha : AlgebraicIndependent F a) (y : ι → V) :
    ∃ d : Derivation F E V, ∀ i, d (a i) = y i := by
  obtain ⟨g, hg⟩ := exists_linearMap (ai_iff_li_differential.mp ha) y
  exact ⟨g.compDer (D F E), hg⟩

theorem extend_derivation {A : Type*} [Field A] [Algebra F A] [Algebra A E] [Module A V]
    [IsScalarTower F A E] [IsScalarTower F A V] [IsScalarTower A E V]
    (d : Derivation F A V) :
    ∃ d' : Derivation F E V, d'.compAlgebraMap A = d := by
  have : CharZero A := CharZero.of_module E
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F A
  obtain ⟨d', h⟩ := exists_derivation (hs.1.map' (IsScalarTower.toAlgHom F A E).injective)
    (fun i => d i)
  exact ⟨d', deriv_ext hs h⟩

end OAI.NumberTheory.Transcendence.Fields
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LogDifferential_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Logarithmic differentials over a valued field

Definitions and statement of the isometry and residue lemmas. Used to
control loss in local Jacobian inequalities when passing between fields
in the proof of Theorem A.

All valuations here may have arbitrary rank and value group; we only need
that they are trivial on the ground field of characteristic zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

/-- Lattice of logarithmic differentials (no finite generation implied). -/
def logLattice (O : ValuationSubring K) : Submodule O Ω[K⁄k] :=
  Submodule.span O (Set.range (dlog k))

lemma dlog_mem (O : ValuationSubring K) (x : K) : dlog k x ∈ logLattice k O :=
  Submodule.subset_span ⟨_, rfl⟩

lemma self_smul_dlog (x : K) : x • dlog k x = KaehlerDifferential.D k K x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [dlog, smul_smul, mul_inv_cancel₀ hx, one_smul]

lemma dlog_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlog k (x * y) = dlog k x + dlog k y := by
  rw [add_comm]
  unfold dlog
  rw [Derivation.leibniz, smul_add, smul_smul, smul_smul]
  rw [show (x * y)⁻¹ * x = y⁻¹ by rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hx, mul_one]]
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hy, mul_one]

lemma map_dlog (L : Type*) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    (x : K) :
    KaehlerDifferential.map k k K L (dlog k x) = dlog k (algebraMap K L x) := by
  unfold dlog
  rw [map_smul, KaehlerDifferential.map_D, ← map_inv₀, IsScalarTower.algebraMap_smul]

lemma span_dlog : Submodule.span K (Set.range (dlog k (K := K))) = ⊤ := by
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  rw [← self_smul_dlog]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/--
Two basic lemmas on the log lattice: isometry on passing to a subfield,
and valuative residues. The valuation is assumed trivial on the
characteristic-zero base field.
-/
structure DlogIsometry : Prop where
  /-- If an integral log differential comes from a subfield (up to
  extension of scalars), then it is an integral combination of dlogs of
  elements of the subfield. -/
  restrict (k E : Type) {K : Type} [Field k] [CharZero k] [Field E] [Field K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (ω : Ω[K⁄k]) (h : ω ∈ logLattice k O)
    (h' : ω ∈ Submodule.span K (Set.range (fun x => dlog k (algebraMap E K x)))) :
    ω ∈ Submodule.span O (Set.range (fun x => dlog k (algebraMap E K x)))

  /-- For an additive map out of the value group into any residue extension,
  applying this map is consistent with all integral dlog relations. -/
  residue (k : Type) {K κ : Type} [Field k] [CharZero k] [Field K] [Field κ]
    [Algebra k K] (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (red : O →+* κ) [IsLocalHom red]
    (ord : K → κ)
    (hz : ∀ x, x ∈ O → x⁻¹ ∈ O → ord x = 0)
    (hm : ∀ x y : K, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y)
    {ι : Type} (s : Finset ι) (a : ι → O) (x : ι → K)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, red (a i) * ord (x i) = 0

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LogDifferential_FieldTower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Field extension lemmas on differentials

Some supplements to the characteristic-zero field theory API.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry

open KaehlerDifferential OAI.NumberTheory.Transcendence.Fields

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

lemma span_dlog_eq (s : Set K) :
    Submodule.span K (dlog k '' s) = dSpan k s := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ _ (D_mem_dSpan hx)
  · rw [dSpan_le]
    intro x hx
    rw [← self_smul_dlog]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

lemma dlog_mem_dSpan_iff {x : K} {s : Set K} :
    dlog k x ∈ dSpan k s ↔ D k K x ∈ dSpan k s := by
  constructor
  · intro h
    rw [← self_smul_dlog]
    exact Submodule.smul_mem _ _ h
  · intro h
    exact Submodule.smul_mem _ _ h

variable {k}

variable {ι : Type*}

variable (L : Type*) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [CharZero L]

lemma exists_extend_dual (f : Ω[K⁄k] →ₗ[K] L) :
    ∃ g : Ω[L⁄k] →ₗ[L] L, ∀ w, g (KaehlerDifferential.map k k K L w) = f w := by
  obtain ⟨d, hd⟩ := extend_derivation (E := L) (f.compDer (D k K))
  refine ⟨d.liftKaehlerDifferential, fun w => ?_⟩
  have htop : w ∈ Submodule.span K (Set.range (D k K)) := by
    rw [span_range_derivation]
    trivial
  induction htop using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨x, rfl⟩ := hw
    rw [map_D, Derivation.liftKaehlerDifferential_comp_D]
    exact DFunLike.congr_fun hd x
  | zero => simp
  | add => simp_all only [map_add]
  | smul => simp_all only [map_smul, LinearMap.map_smul_of_tower]

lemma li_map_iff {x : ι → Ω[K⁄k]} :
    LinearIndependent L (KaehlerDifferential.map k k K L ∘ x) ↔ LinearIndependent K x := by
  constructor
  · intro h
    refine LinearIndependent.of_comp (KaehlerDifferential.map k k K L) (h.restrict_scalars ?_)
    simpa [Algebra.smul_def] using (algebraMap K L).injective
  · intro h
    rw [li_iff_dual]
    intro y
    obtain ⟨f, hf⟩ := OAI.NumberTheory.Transcendence.Fields.exists_linearMap h y
    obtain ⟨g, hg⟩ := exists_extend_dual L f
    exact ⟨g, fun i => (hg _).trans (hf i)⟩

-- Adapted from `Transcendence.Fields.ker_dProj` for algebraMap
omit [CharZero L] in
lemma ker_relative :
    (KaehlerDifferential.map k K L L).ker = dSpan k (Set.range (algebraMap K L)) := by
  refine le_antisymm ?_ (dSpan_le.mpr ?_)
  · let S := dSpan k (Set.range (algebraMap K L))
    have H : (⊤ : Submodule K Ω[K⁄k]) ≤
        (S.restrictScalars K).comap (KaehlerDifferential.map k k K L) := by
      rw [← span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, KaehlerDifferential.map_D]
      exact D_mem_dSpan (s := Set.range (algebraMap K L)) (Set.mem_range_self _)
    rw [← range_mapBaseChange]
    rintro _ ⟨x, rfl⟩
    induction x with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | tmul _ y => rw [mapBaseChange_tmul]; exact Submodule.smul_mem _ _ (@H y trivial)
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, map_D]
    exact (D K L).map_algebraMap x

lemma dlog_mem_span_iff {x : L} :
    dlog k x ∈ Submodule.span L (Set.range (fun y => dlog k (algebraMap K L y))) ↔
    IsAlgebraic K x := by
  change _ ∈ Submodule.span _ (Set.range (dlog k ∘ (algebraMap K L))) ↔ _
  rw [Set.range_comp, span_dlog_eq, dlog_mem_dSpan_iff, ← ker_relative, LinearMap.mem_ker, map_D]
  exact OAI.NumberTheory.Transcendence.Fields.D_eq_zero

variable (k K)

lemma span_dlog_of_algebraic [Algebra.IsAlgebraic K L] :
    Submodule.span L (Set.range (fun y => dlog k (algebraMap K L y))) = ⊤ := by
  apply top_unique
  rw [← span_dlog, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact (dlog_mem_span_iff L).mpr (Algebra.IsAlgebraic.isAlgebraic _)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LogDifferential_Elimination
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elimination for log differentials over a valued field

The main local lemma for isometry, formulated with a log symbol so
it can also track residues.

Setup: algebraically closed valued extension K of a trivially valued
field k of characteristic zero. Let L(x) be dlog(x) (relative to k),
optionally decorated with extra data such as a residue. L must take
values in a module over the valuation ring and obey the log rules:

* multiplicative to additive on nonzero elements, L(0)=0,
* xL(x) additive on the valuation ring.

If an integral linear combination of L-symbols has differential part
in the K-linear span of the dlogs of a subfield E over k, we can rewrite it
as an **integral** combination of L-symbols of elements of E.

Key steps:

1. Algebraic. Induction on degree for an algebraic x. We do an integral
   implicit differentiation of the minimal polynomial; for this to work
   we center it at a point y that is zero or of lower degree, sufficiently
   close to x (take one closest among 0 and all critical points). The necessary
   valuation bound for coefficients comes from splitting the derivative.
2. Transcendental. For E(x), by factoring, we need besides symbols from E
   only L(x-y) for algebraic y. These give a chain of one-generator extensions
   (a closer y also takes care of a farther y), and are detected at differential
   level. This eliminates one transcendental at a time.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Dlog

open Polynomial

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M]

variable {O : ValuationSubring K} [Module O M] {l : K → M}

namespace IsLog

variable (hl : IsLog O l)
include hl

open IntermediateField

variable [IsAlgClosed K] {E : Type*} [Field E] [Algebra E K]
variable (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)

include hv

variable [CharZero K]

variable {k : Type*} [Field k] [Algebra k K] [Algebra k E] [IsScalarTower k E K]

lemma simple_eliminate (f : M →ₗ[O] Ω[K⁄k]) (hf : ∀ x, f (l x) = dlog k x)
    (x : K) (m : M) (hm : m ∈ Submodule.span O (l '' (E⟮x⟯ : Set K)))
    (he : f m ∈ Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))) :
    m ∈ Submodule.span O (Set.range (fun y => l (algebraMap E K y))) := by
  let S := Submodule.span O (Set.range (fun y => l (algebraMap E K y)))
  have hs y : l (algebraMap E K y) ∈ S := Submodule.subset_span ⟨y, rfl⟩
  let V := Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))
  have hle : S ≤ (V.restrictScalars O).comap f := Submodule.span_le.mpr (by
    rintro _ ⟨y, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hf]
    exact Submodule.subset_span ⟨y, rfl⟩)
  obtain ⟨w, hw⟩ := hl.simple_rep hv x S hs hm
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine S.add_mem hy ?_
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact zero_mem _
  have hd := V.sub_mem he (show f y ∈ V from hle hy)
  have hc' : algebraMap O K c ≠ 0 := show (c : K) ≠ 0 by simpa using hc
  rw [map_add, add_sub_cancel_left, map_smul, hf, ← IsScalarTower.algebraMap_smul K,
    V.smul_mem_iff hc'] at hd
  exact S.smul_mem _ (hl.mem_alg hv S hs ((dlog_mem_span_iff K).mp hd))

/-- Elimination theorem: differential membership up to K-scaling
allows elimination retaining integrality and supplementary data. -/
theorem eliminate (f : M →ₗ[O] Ω[K⁄k]) (hf : ∀ x, f (l x) = dlog k x)
    (m : M) (hm : m ∈ Submodule.span O (Set.range l))
    (he : f m ∈ Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))) :
    m ∈ Submodule.span O (Set.range (fun y => l (algebraMap E K y))) := by
  rw [← Set.image_univ] at hm
  obtain ⟨t, _, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp hm
  let S := Submodule.span O (Set.range (fun y => l (algebraMap E K y)))
  refine induction_on_adjoin_finset t
    (fun F : IntermediateField E K => m ∈ Submodule.span O (l '' (F : Set K)) → m ∈ S)
    ?_ ?_ ?_
  · apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨y, rfl⟩
  · intro F x _ ih hx
    apply ih
    have : IsScalarTower k F K := .of_algebraMap_eq fun _ => rfl
    have h := hl.simple_eliminate (E := F) hv f hf x m hx
      (Submodule.span_mono (by
        rintro _ ⟨y, rfl⟩
        exact ⟨⟨_, F.algebraMap_mem y⟩, rfl⟩) he)
    refine Submodule.span_mono ?_ h
    rintro _ ⟨y, rfl⟩
    exact ⟨_, y.property, rfl⟩
  · exact (Submodule.mem_span_image_iff_exists_fun O).mpr
      ⟨t, IntermediateField.subset_adjoin _ _, c, hc⟩

end IsLog
end OAI.NumberTheory.Vojta.Geometry.Dlog
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LogDifferential_UnitCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The unit test

Consequence of the valuative residues principle: dlog of a nonzero non-unit
is not spanned integrally by dlogs of units. We choose an additive map on the
value group detecting this non-unit, by divisibility (the residue field has
characteristic zero).
-/

section

namespace OAI.NumberTheory.Vojta.Geometry

namespace Dlog

variable {K κ : Type} [Field K] [Field κ] {O : ValuationSubring K}

open Additive in
lemma order_extend {A : Type} [AddCommGroup A] [CharZero κ]
    (f : A →+ Additive Kˣ) (g : A →+ κ)
    (h : ∀ a, O.valuation ((toMul (f a) : Kˣ) : K) = 1 → g a = 0) :
    ∃ ord, OrderMap O ord ∧ ∀ a, ord ↑(toMul (f a)) = g a := by
  classical
  let v := MonoidHom.toAdditive (Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom)
  obtain ⟨e, he⟩ := factor (v.comp f) g (by
    intro a ha
    exact h a (congrArg (fun x => ((toMul x : O.ValueGroupˣ) : O.ValueGroup)) ha))
  let ord (x : K) := if hx : x = 0 then (0 : κ) else e (v (ofMul (Units.mk0 x hx)))
  refine ⟨ord, ⟨?_, ?_⟩, ?_⟩
  · intro x hx hx'
    unfold ord
    split
    · rfl
    · rename_i hx0
      have h0 : v (ofMul (Units.mk0 x hx0)) = 0 :=
        toMul.injective <| Units.ext <| (val_eq_one_iff x hx0).mpr ⟨hx, hx'⟩
      rw [h0, map_zero]
  · intro x y hx hy
    unfold ord
    rw [dite_eq_right (mul_ne_zero hx hy), dite_eq_right hx, dite_eq_right hy,
      Units.mk0_mul, ofMul_mul, map_add, map_add]
  · intro a
    unfold ord
    rw [dite_eq_right (Units.ne_zero _), Units.mk0_val]
    exact he a

open Additive in
lemma exists_order_one (κ : Type) [Field κ] [CharZero κ] (x : K)
    (hn : ¬ (x ∈ O ∧ x⁻¹ ∈ O)) :
    ∃ ord : K → κ, OrderMap O ord ∧ ord x = 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, inv_zero] at hn
    exact hn ⟨O.zero_mem, O.zero_mem⟩
  let u := Units.mk0 x hx
  let f : ℤ →+ Additive Kˣ :=
    { toFun := fun n => ofMul (u ^ n)
      map_zero' := by simp
      map_add' := by simp [zpow_add] }
  have hpos : 0 < O.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  have hinj : Function.Injective (fun n : ℤ => O.valuation x ^ n) := by
    rcases lt_or_gt_of_ne (mt ((val_eq_one_iff x hx).mp) hn) with h|h
    · exact (zpow_right_strictAnti₀ hpos h).injective
    · exact (zpow_right_strictMono₀ h).injective
  obtain ⟨ord, hm, ho⟩ := order_extend (O := O) f (Int.castAddHom κ) (by
    intro n hn
    change O.valuation ↑(u ^ n) = 1 at hn
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀] at hn
    have he : n = 0 := hinj (hn.trans (zpow_zero _).symm)
    rw [he, map_zero])
  refine ⟨ord, hm, ?_⟩
  have : ord ↑(u ^ (1 : ℤ)) = (1 : ℤ) := ho 1
  rwa [zpow_one, Int.cast_one] at this

end Dlog

lemma DlogIsometry.unit (h : DlogIsometry) (k : Type) {K : Type}
    [Field k] [CharZero k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O) (x : K)
    (hx : dlog k x ∈ Submodule.span O (dlog k '' {y : K | y ∈ O ∧ y⁻¹ ∈ O})) :
    x ∈ O ∧ x⁻¹ ∈ O := by
  by_contra hn
  let red := IsLocalRing.residue O
  have := Dlog.residue_char_zero k hk red
  obtain ⟨ord, hm, ho⟩ := Dlog.exists_order_one (IsLocalRing.ResidueField O) x hn
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp hx
  have he := h.residue k O hk red ord hm.vanishes hm.mul
    (ι := Option t) Finset.univ (Option.elim · (-1) c) (Option.elim · x Subtype.val) (by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, neg_smul, one_smul,
        hc, neg_add_cancel])
  have hz (i : t) : ord i = 0 :=
    hm.vanishes _ (ht i.property).1 (ht i.property).2
  simp [Fintype.sum_option, hz, ho] at he

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LogDifferential_Isometry
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of isometry and residues

Both assertions when the ambient valued field is algebraically closed
are immediate applications of elimination. Descend using extensions
of duals (for isometry) and additive maps between the residue targets
(for residues).
-/

namespace OAI.NumberTheory.Vojta.Geometry
namespace Dlog

variable {K : Type} [Field K]

open OAI.NumberTheory.Transcendence

variable {k L : Type} [Field k] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

local notation "pull" => KaehlerDifferential.map k k K L
local notation "down " P : max => ValuationSubring.comap P (algebraMap K L)
local notation : max "lift " P : max => RZ.valuationMap (B := P) (algebraMap K L) le_rfl

lemma map_sum_pull (P : ValuationSubring L) {ι : Type} (s : Finset ι)
    (a : ι → down P) (x : ι → K) :
    pull (∑ i ∈ s, a i • dlog k (x i)) =
      ∑ i ∈ s, lift P (a i) • dlog k (algebraMap K L (x i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← IsScalarTower.algebraMap_smul K, map_smul, map_dlog,
    ← IsScalarTower.algebraMap_smul L, ← IsScalarTower.algebraMap_smul L (lift P _)]
  rfl

lemma dlog_isLog (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) :
    IsLog O (dlog k) where
  zero := dlog_zero k
  mul := dlog_mul k
  add x y := by
    have h (z : O) : z • dlog k (z : K) = KaehlerDifferential.D k K z := by
      rw [← IsScalarTower.algebraMap_smul K, ValuationSubring.algebraMap_apply, self_smul_dlog]
    rw [h, h, h, AddMemClass.coe_add, map_add]

variable [CharZero k]

lemma descend (P : ValuationSubring L)
    {ι : Type} (x : ι → Ω[K⁄k]) (ω : Ω[K⁄k])
    (h : pull ω ∈ Submodule.span P (Set.range (pull ∘ x))) :
    ω ∈ Submodule.span (down P) (Set.range x) := by
  rw [← Set.image_univ] at h
  obtain ⟨t, _, a, ha⟩ := (Submodule.mem_span_image_iff_exists_fun P).mp h
  refine dual_test _ (P.valuation.comap (algebraMap K L))
    (fun y => (P.valuation_le_one_iff _).mp) (Submodule.span _ (Set.range x)) t x
    (fun i _ => Submodule.subset_span ⟨_, rfl⟩) ω ?_
  intro f c hfc
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  obtain ⟨g, hg⟩ := exists_extend_dual L ((Algebra.linearMap K L).comp f)
  change ∀ z, g (pull z) = algebraMap K L (f z) at hg
  change P.valuation (algebraMap K L (f ω)) ≤ _
  rw [← hg, ← ha, map_sum]
  refine P.valuation.map_sum_le (fun i _ => ?_)
  rw [Function.comp_apply, ← IsScalarTower.algebraMap_smul L, map_smul, hg, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left' (P.valuation_le_one _)).trans (hfc i i.property)

lemma restrict_aux [IsAlgClosed L] {E : Type} [Field E] [Algebra k E] [Algebra E K]
    [Algebra E L] [IsScalarTower k E K] [IsScalarTower E K L] [IsScalarTower k E L]
    (P : ValuationSubring L) (hk : ∀ x, algebraMap k K x ∈ down P)
    (ω : Ω[K⁄k]) (h : ω ∈ logLattice k (down P))
    (h' : ω ∈ Submodule.span K (Set.range (fun x => dlog k (algebraMap E K x)))) :
    ω ∈ Submodule.span (down P) (Set.range (fun x => dlog k (algebraMap E K x))) := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  have eq : pull ∘ (fun x => dlog k (algebraMap E K x)) =
      (fun x => dlog k (algebraMap E L x)) := by
    ext x
    rw [Function.comp_apply, map_dlog, ← IsScalarTower.algebraMap_apply]
  apply descend P
  rw [eq]
  refine (dlog_isLog k P).eliminate (val_nat P (up_hyp P hk))
    LinearMap.id (fun _ => rfl) _ ?_ ?_
  · rw [logLattice, ← Set.image_univ] at h
    obtain ⟨t, _, a, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp h
    rw [map_sum_pull P _ a Subtype.val]
    exact sum_mem (fun _ _ => Submodule.smul_mem _ _ (dlog_mem k P _))
  · rw [← eq, LinearMap.id_apply]
    let V := Submodule.span L (Set.range (pull ∘ (fun x => dlog k (algebraMap E K x))))
    change ω ∈ (V.restrictScalars K).comap pull
    refine Submodule.span_le.mpr ?_ h'
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x, rfl⟩

open IsLocalRing

lemma residue_closed [IsAlgClosed L] (P : ValuationSubring L)
    (hk : ∀ x, algebraMap k L x ∈ P)
    (ord : L → ResidueField P) (ho : OrderMap P ord)
    {ι : Type} (s : Finset ι) (a : ι → P) (x : ι → L)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, residue P (a i) * ord (x i) = 0 := by
  have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
  let l (z) := (dlog k z, ord z)
  have van (z : P) : z • ord z = 0 := by
    rw [Algebra.smul_def]
    by_cases hz : z ∈ maximalIdeal P
    · exact mul_eq_zero.mpr (.inl ((residue_eq_zero_iff z).mpr hz))
    have he := (P.valuation_eq_one_iff z).mp (not_not.mp hz)
    exact mul_eq_zero.mpr (.inr (ho.vanishes _ z.property
      (by rw [← P.valuation_le_one_iff, map_inv₀, he, inv_one])))
  have hl : IsLog P l := by
    refine ⟨Prod.ext (dlog_zero k) ho.zero,
      fun hy hz => Prod.ext (dlog_mul k hy hz) (ho.mul _ _ hy hz),
      fun y z => Prod.ext ((dlog_isLog k P).add y z) ?_⟩
    change (y + z) • ord ((y + z : P) : L) = y • ord y + z • ord z
    rw [van, van, van, add_zero]
  let m := ∑ i ∈ s, a i • l (x i)
  have he := hl.eliminate (E := k) (val_nat P hk) (LinearMap.fst P _ _) (fun _ => rfl) m
    (sum_mem (fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) (by
      unfold m
      rw [LinearMap.fst_apply, Prod.fst_sum]
      rw [show (∑ i ∈ s, (a i • l (x i)).1) = 0 from h]
      exact zero_mem _)
  have hz : m ∈ (LinearMap.snd P _ _).ker := by
    refine Submodule.span_le.mpr ?_ he
    rintro _ ⟨z, rfl⟩
    exact ho.vanishes _ (hk z) (by rw [← map_inv₀]; exact hk _)
  have : m.2 = 0 := hz
  unfold m at this
  simp only [Prod.snd_sum, Prod.smul_snd, l, Algebra.smul_def] at this
  exact this

variable {κ : Type} [Field κ]

open Additive in
lemma extend_order [CharZero κ] (P : ValuationSubring L)
    (ord : K → κ) (ho : OrderMap (down P) ord) :
    ∃ ord', OrderMap P ord' ∧ ∀ x, ord' (algebraMap K L x) = ord x := by
  let f := MonoidHom.toAdditive (Units.map (algebraMap K L).toMonoidHom)
  let g : Additive Kˣ →+ κ := {
    toFun := fun a => ord (toMul a : Kˣ)
    map_zero' := ho.vanishes 1 (one_mem _) (by rw [inv_one]; exact one_mem _)
    map_add' := fun a b => ho.mul _ _ (toMul a : Kˣ).ne_zero (toMul b).ne_zero
  }
  obtain ⟨ord', ho', he⟩ := order_extend (O := P) f g (by
    intro a ha
    obtain ⟨h1, h2⟩ := (val_eq_one_iff _ (toMul (f a)).ne_zero).mp ha
    refine ho.vanishes (toMul a : Kˣ) h1 ?_
    rw [ValuationSubring.mem_comap, map_inv₀]
    exact h2)
  refine ⟨ord', ho', fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, map_zero, ho'.zero, ho.zero]
  exact he (ofMul (Units.mk0 x hx))

lemma residue_aux [IsAlgClosed L] (P : ValuationSubring L)
    (hk : ∀ x, algebraMap k K x ∈ down P)
    (red : (down P) →+* κ) [IsLocalHom red]
    (ord : K → κ) (ho : OrderMap (down P) ord)
    {ι : Type} (s : Finset ι) (a : ι → down P) (x : ι → K)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, red (a i) * ord (x i) = 0 := by
  by_contra hn
  let := (ResidueField.lift red).toAlgebra
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ResidueField (down P)) hn
  let g := ResidueField.map (lift P)
  have hfg b z : g (f (red b * z)) = residue P (lift P b) * g (f z) := by
    have e : red b * z = residue (down P) b • z := rfl
    rw [e, map_smul, smul_eq_mul, map_mul, ResidueField.map_residue]
  have := residue_char_zero k (up_hyp P hk) (residue P)
  obtain ⟨ord', ho', he⟩ := extend_order P (fun y => g (f (ord y))) (by
    constructor
    · intro y hy hy'
      rw [ho.vanishes y hy hy', map_zero, map_zero]
    · intro y z hy hz
      rw [ho.mul _ _ hy hz, map_add, map_add])
  have hr := residue_closed P (up_hyp P hk) ord' ho' s (fun i => lift P (a i))
    (fun i => algebraMap K L (x i)) (by rw [← map_sum_pull P s a x, h, map_zero])
  apply hf
  apply g.injective
  simpa only [map_sum, hfg, map_zero, he] using hr

end Dlog

/-- Isometry and residue lemmas, for use in the proof of Theorem A. -/
theorem dlogIsometry : DlogIsometry := by
  constructor
  · intro k E K _ _ _ _ _ _ _ _ O
    obtain ⟨P, rfl⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension (algebraMap K (AlgebraicClosure K)) O
    exact Dlog.restrict_aux P
  · intro k K κ _ _ _ _ _ O
    obtain ⟨P, rfl⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension (algebraMap K (AlgebraicClosure K)) O
    intro hk red _ ord hz hm ι s a x h
    exact Dlog.residue_aux P hk red ord ⟨hz, hm⟩ s a x h

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_JacobianControl
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Jacobian control on GloballyValuedFields

The arithmetic ultralimit will satisfy `GloballyValuedField.LogJac`. Roughly this says that
on finite-type purely transcendental subfields, the determinant heights of tuples of
differentials dlog y (with an independent chart at each place)
are bounded above by the corresponding reduced boundary counts.
In this GloballyValuedField normalization these counts are integrals of a step weight τ,
zero e.g. in the Archimedean region in the intended application.
-/

section
noncomputable section

open MeasureTheory Module

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {K V : Type} [Field K] [MeasurableSpace V]

def logJacAt (G : GloballyValuedField K V) (τ : V → ℝ)
    {k : Type} [Field k] [Algebra k K] {E : IntermediateField k K}
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι E Ω[E⁄k])
    (y : ι → E) (v : V) : ℝ :=
  Real.log (G.abs v (b.det (fun i => dlog k (y i)) : K)) -
    if (∀ i, G.abs v (y i : K) = 1) then 0 else τ v

/-- Archimedean-free GloballyValuedField Jacobian inequality after dividing by a scale. -/
def LogJac (G : GloballyValuedField K V) (k : Type) [Field k] [Algebra k K] (τ : V → ℝ) : Prop :=
  ∀ (E : IntermediateField k K) (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : ι → E),
    AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ →
    ∀ (b : Basis ι E Ω[E⁄k]) (α : Type) [Fintype α] [Nonempty α]
    (y : α → ι → E),
    (∀ a i, y a i ≠ 0) →
    (∀ a, b.det (fun i => dlog k (y a i)) ≠ 0) →
    ∫ v, (⨆ a, G.logJacAt τ b (y a) v) ∂G.μ ≤ 0

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_JacobianEnvelope
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Determinant bounds via the LogJac upper envelope

The LogJac hypothesis controls Jacobian integrals with arbitrary local choices
among finitely many dlog-coordinate charts. We need a common upper envelope to
work with *all* dlog coordinates at once. Countability and monotone convergence
suffice (`LogJac.envelope_raw`).

To control tangent slopes we test against all dlogs at places with zero
step, and against dlogs of *units* at places with positive step.
`LogJac.detBound` proves that this choice works on all cotangent subspaces
spanned by exact differentials. The dlog isometry immediately lets us bound
determinants by exp(g + τ) where g is the envelope. The improvement to
exp(g) comes from the step condition and valuative residues; see `sharpen`
and `unit_of_lat_mem` below.
-/

section
noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {V : Type} [MeasurableSpace V]

variable {K ι : Type} [Field K] [Fintype ι]
  {G : GloballyValuedField K V} {τ : V → ℝ}

variable {k : Type} [Field k] [Algebra k K] [DecidableEq ι]

lemma LogJac.envelope_raw [Countable K] (hj : G.LogJac k τ) (hs : G.Steps τ)
    (E : IntermediateField k K) (x : ι → E)
    (hx : AlgebraicIndependent k x)
    (hgen : IntermediateField.adjoin k (Set.range x) = ⊤)
    (b : Basis ι E Ω[E⁄k]) :
    ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
      ∀ᵐ v ∂G.μ, ∀ y : ι → E,
        G.abs v (b.det (fun i => dlog k (y i)) : K) ≤
          Real.exp (g v + if ∀ i, G.abs v (y i : K) = 1 then 0 else τ v) := by
  let Good (y : ι → E) := b.det (fun i => dlog k (y i)) ≠ 0
  have nz (y : Subtype Good) (i : ι) : y.val i ≠ 0 := by
    intro h
    exact y.2 (b.det.map_coord_zero i (by simp [h]))
  let f (y : Subtype Good) := G.logJacAt τ b y.val
  have hf y : Integrable (f y) G.μ :=
    (G.integrable _).sub (hs.integrable_charge _ (fun i => by exact_mod_cast nz y i))

  have hs' (s : Finset (Subtype Good)) (h : s.Nonempty) :
      ∫ v, s.sup' h f v ∂G.μ ≤ 0 := by
    have : Nonempty s := h.coe_sort
    have ineq := hj E ι x hx hgen b s
      (fun y => y.val.val) (fun y => nz y.val) (fun y => y.val.property)
    have eq (v : V) : s.sup' h f v = ⨆ y : s, f y.val v := by
      rw [Finset.sup'_apply]
      apply le_antisymm
      · exact Finset.sup'_le _ _ (fun y hy =>
          le_ciSup (f := fun y : s => f y.val v) (Set.finite_range _).bddAbove ⟨y, hy⟩)
      · exact ciSup_le (fun y => Finset.le_sup' (fun i => f i v) y.property)
    simp_rw [eq]
    exact ineq
  obtain ⟨g, hg, hi, hh⟩ := upper_envelope hf hs'
  refine ⟨g, hg, hi, ?_⟩
  filter_upwards [hh] with v hv y
  by_cases hy : b.det (fun i => dlog k (y i)) = 0
  · rw [hy]; simpa using Real.exp_nonneg _
  · exact (Real.log_le_iff_le_exp ((G.abs v).pos (by exact_mod_cast hy))).mp
      (sub_le_iff_le_add.mp (hv ⟨y, hy⟩))

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

/-! ## Eliminating the step loss on a subspace -/

open KaehlerDifferential

variable {V K k ι U : Type} [MeasurableSpace V] [Field K] [Field k] [Algebra k K]
  [AddCommGroup U] [Module K U]

variable (k) in
/-- The cotangent unit probes for our tangent metric. A step of zero
permits arbitrary dlogs; with a positive step we use dlogs of units only. -/
def lat (G : GloballyValuedField K V) (τ : V → ℝ) (v : V) : Submodule (G.localO v) Ω[K⁄k] :=
  Submodule.span _ (dlog k '' {x | τ v = 0 ∨ G.abs v x = 1})

variable {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

lemma lat_mem {x : K} (hx : τ v = 0 ∨ G.abs v x = 1) :
    dlog k x ∈ G.lat k τ v :=
  Submodule.subset_span ⟨x, hx, rfl⟩

variable [Fintype ι]

variable [DecidableEq ι]

lemma cramer_bound (L : Submodule (G.localO v) U) (b : Basis ι K U)
    {c : ℝ} (hc : ∀ w : ι → U, (∀ i, w i ∈ L) → G.abs v (b.det w) ≤ c)
    (a : Basis ι K U) (ha : ∀ i, a i ∈ L)
    {x : U} (hx : x ∈ L) (i : ι) :
    G.abs v (b.det a) * G.abs v (a.repr x i) ≤ c := by
  have h := hc (Function.update (⇑a) i x) (fun j => by
    rw [Function.update_apply]
    split
    · exact hx
    · exact ha _)
  rwa [b.det.eq_smul_basis_det a, AlternatingMap.smul_apply,
       OAI.NumberTheory.Transcendence.Arith.Gauge.det_update, smul_eq_mul, map_mul] at h

/-- Eliminating a one-step loss: suppose `L` is contained in the module
generated by `u`, and among `u` we have determinant bound exp(c+d)
where d is at most a valuation step, improved to exp(c) among the `u`
in `L`. Then the sharp bound exp(c) holds on all of `L`.

Indeed, if a basis in `L` gives determinant too large, apply Cramer
to expand each generator in that basis: coefficients are < exp(d)
in absolute value, hence integral by the step condition. So every
generator belongs to `L` and multilinearity concludes. -/
lemma sharpen {E : Type} (u : E → U) (L : Submodule (G.localO v) U) (b : Basis ι K U)
    (hL : L ≤ Submodule.span (G.localO v) (Set.range u))
    (c d : ℝ)
    (gap : ∀ x : K, Real.log (G.abs v x) ≤ 0 ∨ d ≤ Real.log (G.abs v x))
    (cheap : ∀ y : ι → E, G.abs v (b.det (u ∘ y)) ≤ Real.exp (c + d))
    (sharp : ∀ y : ι → E, (∀ i, u (y i) ∈ L) → G.abs v (b.det (u ∘ y)) ≤ Real.exp c)
    (w : ι → U) (hw : ∀ i, w i ∈ L) :
    G.abs v (b.det w) ≤ Real.exp c := by
  by_contra! bad
  obtain ⟨a, rfl⟩ := OAI.NumberTheory.Transcendence.Arith.Gauge.exists_basis_det b
    ((map_ne_zero _).mp ((Real.exp_nonneg _).trans_lt bad).ne')
  let h := bound_span_range u b.det.toMultilinearMap (Real.exp_nonneg _) cheap
  have mem (y : E) : u y ∈ L := by
    rw [← a.sum_repr (u y)]
    refine L.sum_mem fun i _ => ?_
    let x := a.repr (u y) i
    suffices hx : G.abs v x ≤ 1 from L.smul_mem (⟨x, hx⟩ : G.localO v) (hw i)
    by_contra! hx
    have hlog := (gap x).resolve_left (Real.log_pos hx).not_ge
    apply not_lt_of_ge (cramer_bound _ b h a (fun j => hL (hw j))
      (Submodule.subset_span ⟨y, rfl⟩) i)
    rw [Real.exp_add]
    exact mul_lt_mul bad ((Real.le_log_iff_exp_le (zero_lt_one.trans hx)).mp hlog)
      (Real.exp_pos _) ((G.abs v).nonneg _)
  exact bad.not_ge <| bound_span_range u b.det.toMultilinearMap (Real.exp_nonneg _)
    (fun y => sharp y (fun _ => mem _)) a (fun i => hL (hw i))

variable {E : IntermediateField k K}

/-- Lift the chart elements through `f`, recording change of determinant coordinates. -/
lemma chart_lift (f : U →ₗ[K] Ω[K⁄k]) (b : Basis ι K U) (b' : Basis ι E Ω[E⁄k])
    (hb : ∀ i, f (b i) = map k k E K (b' i)) :
    ∃ u : E → U, (∀ y, f (u y) = dlog k (y : K)) ∧
      ∀ y : ι → E, b.det (u ∘ y) = (b'.det (fun i => dlog k (y i)) : K) := by
  let u y := b.equivFun.symm (fun i => algebraMap E K (b'.repr (dlog k y) i))
  refine ⟨u, fun y => ?_, fun y => ?_⟩
  · rw [← IntermediateField.algebraMap_apply, ← map_dlog]
    unfold u
    rw [Basis.equivFun_symm_apply, map_sum]
    simp_rw [map_smul, hb, IsScalarTower.algebraMap_smul]
    have h := congrArg (map k k E K) (b'.sum_repr (dlog k y))
    rw [map_sum] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    exact ((map k k E K).map_smul _ _).symm
  · rw [Basis.det_apply, Basis.det_apply, ← IntermediateField.algebraMap_apply, RingHom.map_det]
    congr 1
    ext i j
    rw [Basis.toMatrix_apply, Function.comp_apply, ← Basis.equivFun_apply]
    unfold u
    rw [LinearEquiv.apply_symm_apply]
    rfl

variable [CharZero k]

omit [DecidableEq ι] in
lemma lat_comap_le (iso : DlogIsometry) (hk : ∀ z, algebraMap k K z ∈ G.localO v)
    (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    (b : Basis ι K U) (x : ι → E) (hb : ∀ i, f (b i) = D k K (x i : K))
    (u : E → U) (hu : ∀ y, f (u y) = dlog k (y : K)) :
    (G.lat k τ v).comap (f.restrictScalars (G.localO v)) ≤
      Submodule.span (G.localO v) (Set.range u) := by
  let F := f.restrictScalars (G.localO v)
  have eq : F ∘ u = fun y => dlog k (algebraMap E K y) := funext hu
  apply (Submodule.map_le_map_iff_of_injective (f := F) hf ..).mp
  rw [Submodule.map_span, ← Set.range_comp, eq]
  rintro _ ⟨w, hw, rfl⟩
  apply iso.restrict k E (G.localO v) hk (f w)
  · exact (Submodule.span_mono (Set.image_subset_range _ _) : G.lat k τ v ≤ _) hw
  · rw [← b.sum_repr w, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, hb, ← self_smul_dlog]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x i, rfl⟩))

lemma unit_of_lat_mem (iso : DlogIsometry) (hk : ∀ z, algebraMap k K z ∈ G.localO v)
    (hτ : τ v ≠ 0) {y : K} (hy : y ≠ 0) (hw : dlog k y ∈ G.lat k τ v) :
    G.abs v y = 1 := by
  have h : G.lat k τ v ≤
      Submodule.span (G.localO v) (dlog k '' {x | x ∈ G.localO v ∧ x⁻¹ ∈ G.localO v}) := by
    refine Submodule.span_mono (Set.image_mono ?_)
    intro x (hx : τ v = 0 ∨ G.abs v x = 1)
    simp [localO_mem, hx.resolve_left hτ]
  have hu := iso.unit k (G.localO v) hk y (h hw)
  rw [localO_mem, localO_mem, map_inv₀, inv_le_one₀ ((G.abs v).pos hy)] at hu
  exact le_antisymm hu.1 hu.2

variable (k) in
/-- Determinant control of every intersection lattice along an independent tuple. -/
def DetBound (G : GloballyValuedField K V) (τ : V → ℝ) : Prop :=
  ∀ {ι U : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup U] [Module K U]
    {t : ι → K}, AlgebraicIndependent k t →
    ∀ (b : Basis ι K U) (f : U →ₗ[K] Ω[K⁄k]), Function.Injective f →
    (∀ i, f (b i) = D k K (t i)) →
    ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
      ∀ᵐ v ∂G.μ, ∀ w : ι → U, (∀ i, f (w i) ∈ G.lat k τ v) →
        G.abs v (b.det w) ≤ Real.exp (g v)

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_JacobianDescent
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


open Module MeasureTheory KaehlerDifferential
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

namespace OAI.NumberTheory.EffectiveVojta.Transfer

namespace Descent

/-! ## Equivalent envelope bound -/

variable {K V k : Type} [Field k] [Field K] [Algebra k K] [MeasurableSpace V]
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Simultaneous envelope bound for both lattices, `lat` with
σ = 0 and with σ = τ. (Testing at all σ ≤ τ is just a convenient
way of packaging those two cases.) -/
def Bound (G : GloballyValuedField K V) (τ : V → ℝ)
    {S : Submodule K Ω[K⁄k]} (b : Basis I K S) : Prop :=
  ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
    ∀ᵐ v ∂G.μ, ∀ σ : V → ℝ, σ v ≤ τ v →
      ∀ w : I → S, (∀ i, (w i).val ∈ G.lat k σ v) →
        G.abs v (b.det w) ≤ Real.exp (g v + (τ v - σ v))

variable (k) in
def Envelope (G : GloballyValuedField K V) (τ : V → ℝ) : Prop :=
  ∀ (s : Set K) {I : Type} [Fintype I] [DecidableEq I]
    (b : Basis I K (dSpan k s)), Bound G τ b

variable {G : GloballyValuedField K V} {τ : V → ℝ}

section
variable {S : Submodule K Ω[K⁄k]}

lemma Bound.changeBasis {b : Basis I K S} (hb : Bound G τ b)
    {J : Type} [Fintype J] [DecidableEq J] (a : Basis J K S) : Bound G τ a := by
  obtain ⟨g, gi, gn, h⟩ := hb
  let c := b.reindex (b.indexEquiv a)
  let d := a.det c
  refine ⟨fun v => Real.log (G.abs v d) + g v, (G.integrable d).add gi, ?_, ?_⟩
  · rwa [integral_add (G.integrable d) gi, G.prod_eq, zero_add]
  filter_upwards [h] with v hv σ hσ w hw
  have hd := (G.abs v).pos (a.isUnit_det c).ne_zero
  rw [a.det.eq_smul_basis_det c, AlternatingMap.smul_apply, smul_eq_mul, map_mul]
  rw [add_assoc, Real.exp_add, Real.exp_log hd]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  rw [Basis.det_reindex]
  exact hv σ hσ _ (fun i => hw _)

open IntermediateField in
lemma exact_bound [Countable K] [CharZero k]
    (hj : G.LogJac k τ) (hs : G.Steps τ)
    (hk : ∀ᵐ v ∂G.μ, ∀ z, G.abs v (algebraMap k K z) ≤ 1)
    {t : I → K} (ht : AlgebraicIndependent k t)
    (b : Basis I K S) (hb : ∀ i, (b i).val = D k K (t i)) :
    Bound G τ b := by
  let F := adjoin k (Set.range t)
  let x (i : I) : F := ⟨t i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hx : AlgebraicIndependent k x := .of_comp F.val ht
  have ha : adjoin k (Set.range x) = ⊤ := by
    apply lift_injective F
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  have htb : IsTranscendenceBasis k x := tb_iff.mpr ⟨hx, top_unique (ha.ge.trans (le_acl _))⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let b' := kaehlerBasis htb
  obtain ⟨u, hu, hd⟩ := chart_lift S.subtype b b' (fun i => by
    rw [kaehlerBasis_apply, map_D]; exact hb i)
  obtain ⟨g, hgi, hgn, hg⟩ := hj.envelope_raw hs F x hx ha b'
  refine ⟨g, hgi, hgn, ?_⟩
  filter_upwards [hg, hk, hs.nonneg, hs.discrete] with v hv hk' hτ gap σ hσ w hw
  -- As in LogJac.detBound, eliminate a one-step loss on the subspace,
  -- by the Cramer argument sharpen, since the lattice inclusion from
  -- isometry controls the lattice in terms of field-F generators.
  refine sharpen u _ b
    (lat_comap_le (τ := σ) dlogIsometry hk' S.subtype S.subtype_injective b x hb u hu)
    _ _ gap ?_ ?_ w hw
  · intro y
    rw [hd]
    refine (hv y).trans (Real.exp_le_exp.mpr
      (add_le_add (le_add_of_nonneg_right (sub_nonneg.mpr hσ)) ?_))
    split <;> simp [hτ]
  · intro y hy
    rw [hd]
    by_cases hz : ∃ i, y i = 0
    · obtain ⟨i, hi⟩ := hz
      rw [b'.det.map_coord_zero i (by simp [hi])]
      simpa using Real.exp_nonneg _
    refine (hv y).trans (Real.exp_le_exp.mpr (add_le_add le_rfl ?_))
    by_cases h : σ v = 0
    · rw [h, sub_zero]
      split <;> simp [hτ]
    have hu' (i) : G.abs v (y i : K) = 1 := by
      apply unit_of_lat_mem dlogIsometry hk' h
      · exact_mod_cast not_exists.mp hz i
      rw [← hu]
      exact hy i
    rw [ite_eq_left hu']
    exact sub_nonneg.mpr hσ

end

lemma envelope [Countable K] [CharZero k] [CharZero K]
    (hj : G.LogJac k τ) (hs : G.Steps τ)
    (hk : ∀ᵐ v ∂G.μ, ∀ z, G.abs v (algebraMap k K z) ≤ 1) :
    Envelope k G τ := by
  classical
  intro s J _ _
  obtain ⟨T, hsub, hspan, hli⟩ := exists_linearIndependent K (D k K '' s)
  have eq : dSpan k s = Submodule.span K (Set.range (Subtype.val (p := (· ∈ T)))) := by
    rw [Subtype.range_val]
    exact hspan.symm
  rw [eq]
  intro a
  let b := Basis.span hli
  let : Fintype T := Fintype.ofEquiv J (a.indexEquiv b)
  choose t _ ht using (fun i : T => hsub i.property)
  have hai : AlgebraicIndependent k t := by
    rw [ai_iff_li_differential, show D k K ∘ t = Subtype.val from funext ht]
    exact hli
  have hb (i) : (b i).val = D k K (t i) := by rw [Basis.span_apply, ht]
  exact (exact_bound hj hs hk hai b hb).changeBasis a

/-- The image of a differential basis under field extension. -/
lemma exists_basis_map {E : Type} [Field E] [Algebra k E] [Algebra E K]
    [IsScalarTower k E K] [CharZero K] {J : Type} (a : Basis J E Ω[E⁄k]) :
    ∃ b : Basis J K (dSpan k (Set.range (algebraMap E K))),
      ∀ i, (b i).val = map k k E K (a i) := by
  let m := map k k E K
  have h : D k K ∘ (algebraMap E K) = m ∘ D k E :=
    funext fun x => (map_D k k E K x).symm
  have he : Submodule.span E (Set.range (m ∘ D k E)) =
      Submodule.span E (Set.range (m ∘ a)) := by
    rw [Set.range_comp, Set.range_comp, ← Submodule.map_span, ← Submodule.map_span,
      span_range_derivation, a.span_eq]
  rw [dSpan_range, h, ← Submodule.span_span_of_tower E, he, Submodule.span_span_of_tower]
  exact ⟨Basis.span ((li_map_iff K).mpr a.linearIndependent),
    fun i => by rw [Basis.span_apply]; rfl⟩

lemma Envelope.logJac [CharZero K] (h : Envelope k G τ) (hs : G.Steps τ) :
    G.LogJac k τ := by
  intro E J _ _ _ _ _ a A _ _ y hy hn
  let S := dSpan k (Set.range (algebraMap E K))
  obtain ⟨b, hb⟩ := exists_basis_map (K := K) a
  obtain ⟨u, hu, hd⟩ := chart_lift S.subtype b a hb
  obtain ⟨g, gi, gn, hg⟩ := h _ b
  let f i := G.logJacAt τ a (y i)
  simp_rw [← Finset.sup'_univ_eq_ciSup]
  have hi (i) : Integrable (f i) G.μ :=
    (G.integrable _).sub (hs.integrable_charge _ (fun j => by exact_mod_cast hy i j))
  have hi' : Integrable (fun v => Finset.univ.sup' Finset.univ_nonempty (fun i => f i v)) G.μ := by
    simp_rw [← Finset.sup'_apply]
    exact Finset.sup'_induction _ f (p := fun g => Integrable g G.μ)
      (fun _ h1 _ h2 => h1.sup h2) (fun i _ => hi i)
  refine (integral_mono_ae hi' gi ?_).trans gn
  filter_upwards [hg, hs.nonneg] with v hv hτ
  refine Finset.sup'_le _ _ (fun i _ => ?_)
  unfold f
  rw [logJacAt, sub_le_iff_le_add,
    Real.log_le_iff_le_exp ((G.abs v).pos (by exact_mod_cast hn i)), ← hd]
  split
  · rename_i hunit
    have hw (j) : S.subtype (u (y i j)) ∈ G.lat k τ v := by
      rw [hu]; exact lat_mem (.inr (hunit j))
    simpa using hv τ le_rfl (u ∘ y i) hw
  · have hw (j) : S.subtype (u (y i j)) ∈ G.lat k 0 v := by
      rw [hu]; exact lat_mem (.inl rfl)
    simpa using hv 0 hτ (u ∘ y i) hw

/-! ## Local determinant gluing -/

open OAI.NumberTheory.Transcendence.Arith

variable {U : Type} [AddCommGroup U] [Module K U]

/-! ## Controlling the horizontal (constant) directions -/

variable {k₀ : Type} [Field k₀] [Algebra k₀ k] [Algebra k₀ K] [IsScalarTower k₀ k K]

section

variable [CharZero k₀] [CharZero K]

/-- Integral log forms in the horizontal space have integral coordinates
wrt the basis coming from k. -/
lemma horizontal_coord {J : Type}
    (a : Basis J k Ω[k⁄k₀]) {b : Basis J K (dSpan k₀ (Set.range (algebraMap k K)))}
    (hb : ∀ i, (b i).val = map k₀ k₀ k K (a i))
    (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (w : dSpan k₀ (Set.range (algebraMap k K)))
    (hw : w.val ∈ logLattice k₀ O) (j : J) :
    b.coord j w ∈ O := by
  -- Reduce lattice membership from dlogs over K to dlogs over k.
  have hk₀ x : algebraMap k₀ K x ∈ O := by
    rw [IsScalarTower.algebraMap_apply k₀ k K]
    exact hk _
  have hs := dlogIsometry.restrict k₀ k O hk₀ w.val hw (by
    change _ ∈ Submodule.span K (Set.range (dlog k₀ ∘ algebraMap k K))
    rw [Set.range_comp, span_dlog_eq]
    exact w.property)
  -- Test this membership against a functional extending the coordinate
  -- functional over k; it also computes the requested coordinate.
  classical
  obtain ⟨f, hf⟩ := exists_extend_dual K ((Algebra.linearMap k K).comp (a.coord j))
  have he : b.coord j = f.comp (Submodule.subtype _) := b.ext fun i => by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, hb, hf]
    simp [Finsupp.single_apply]
  rw [he, LinearMap.comp_apply, Submodule.subtype_apply]
  generalize w.val = z at hs ⊢
  induction hs using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y, rfl⟩ := h
    dsimp only
    rw [← map_dlog, hf]
    exact hk _
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c _ _ hx =>
    rw [f.map_smul_of_tower]
    exact mul_mem c.property hx

/-- On a subspace of the horizontal space, choose some of those
coordinates to give the determinant bound. -/
lemma horizontal_basis (f : U →ₗ[K] Ω[K⁄k₀]) (hf : Function.Injective f)
    (hhor : ∀ u, map k₀ k K K (f u) = 0) (e : Basis I K U) :
    ∃ c : Basis I K U, ∀ O : ValuationSubring K, (∀ x, algebraMap k K x ∈ O) →
      ∀ w : I → U, (∀ i, f (w i) ∈ logLattice k₀ O) → c.det w ∈ O := by
  let H := dSpan k₀ (Set.range (algebraMap k K))
  let g := f.codRestrict H (by unfold H; rw [← ker_relative]; exact hhor)
  let a := Free.chooseBasis k Ω[k⁄k₀]
  obtain ⟨b, hb⟩ := exists_basis_map (K := K) a
  let t := LinearMap.pi fun j => (b.coord j).comp g
  have ht : Function.Injective t := by
    intro x y h
    have hg : g x = g y := b.ext_elem (fun j => congrFun h j)
    exact hf (congrArg Subtype.val hg)
  obtain ⟨c, piv⟩ := Gauge.exists_pivot e ht
  refine ⟨c, fun O hk w hw => ?_⟩
  have hm i j : c.toMatrix w i j ∈ O := by
    obtain ⟨r, hr⟩ := piv i
    rw [Basis.toMatrix_apply, ← hr]
    exact horizontal_coord a hb O hk (g (w j)) (hw j) r
  let M : Matrix I I O := .of fun i j => ⟨_, hm i j⟩
  change (O.subtype.mapMatrix M).det ∈ O
  rw [← RingHom.map_det]
  exact M.det.property

end

/-! ## Descending to k₀ -/

lemma lat_map {v : V} :
    G.lat k₀ τ v ≤
      (G.lat k τ v).comap ((map k₀ k K K).restrictScalars (G.localO v)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  change map k₀ k K K (dlog k₀ x) ∈ G.lat k τ v
  rw [dlog, map_smul, map_D]
  exact lat_mem hx

lemma Envelope.descend [CharZero k₀] [CharZero K]
    (h : Envelope k G τ)
    (hk : ∀ᵐ v ∂G.μ, ∀ z, G.abs v (algebraMap k K z) ≤ 1) :
    Envelope k₀ G τ := by
  intro s J _ _ b₀
  -- Project from S to the relative space T.
  let S := dSpan k₀ s
  let T := dSpan k s
  have he : S.map (map k₀ k K K) = T := by
    -- As Transcendence.Fields.map_dSpan but for an algebraMap.
    unfold S T dSpan
    rw [Submodule.map_span, Set.image_image]
    simp only [map_D, Algebra.algebraMap_self, RingHom.id_apply]
  let p : S →ₗ[K] T := (map k₀ k K K).restrict fun x hx => he.le ⟨x, hx, rfl⟩
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨x, hx, hx'⟩ := he.ge y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hx'⟩
  have : Module.Finite K S := Module.Finite.of_basis b₀
  have := Module.Finite.of_surjective p hp

  -- Choose bases for the resulting short exact sequence.
  let b := finBasis K T
  have hi := (LinearMap.ker p).subtype_injective
  obtain ⟨a, ha⟩ := horizontal_basis (k := k)
    (S.subtype.comp (LinearMap.ker p).subtype) (S.subtype_injective.comp hi)
    (fun u => congrArg Subtype.val (LinearMap.mem_ker.mp u.property))
    (finBasis K _)
  obtain ⟨d, hd⟩ := Gauge.exists_compatibleDet hi hp p.exact_subtype_ker_map a b

  -- Use the same envelope for d as for b.
  obtain ⟨g, gi, gn, hg⟩ := h s b
  refine Bound.changeBasis (b := d) ⟨g, gi, gn, ?_⟩ b₀
  filter_upwards [hk, hg] with v hkv hv σ hσ w hw
  rw [← one_mul (Real.exp _)]
  refine det_bound hd hi ((G.lat k₀ σ v).comap (S.subtype.restrictScalars (G.localO v)))
    _ _ ?_ ?_ w hw
  · have le : G.lat k₀ σ v ≤ logLattice k₀ (G.localO v) :=
      Submodule.span_mono (Set.image_subset_range _ _)
    exact fun x hx => ha _ hkv x (fun i => le (hx i))
  · exact fun y hy => hv σ hσ _ (fun i => lat_map (hy i))

end Descent

/-- Descend the Jacobian estimate through a field of constants. -/
theorem logJac_rat {K V k : Type} [Field k] [CharZero k] [Field K]
    [Countable K] [CharZero K] [Algebra k K] [MeasurableSpace V]
    (G : GloballyValuedField K V) (τ : V → ℝ)
    (hsmall : ∀ᵐ v ∂G.μ, ∀ x : k, G.abs v (algebraMap k K x) ≤ 1)
    (hs : G.Steps τ) (hj : G.LogJac k τ) : G.LogJac ℚ τ :=
  ((Descent.envelope hj hs hsmall).descend hsmall).logJac hs

end OAI.NumberTheory.EffectiveVojta.Transfer
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_LoebMeasure
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loeb measure

Carathéodory extension (via Mathlib `AddContent.measure`) of the standard
part of the mean, localized to a density. Spots are the places where
the density is strictly positive. A generating Boolean algebra comes
from cost indicators.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

namespace Density

open Set _root_.MeasureTheory
open scoped ENNReal Classical

variable {R A P : Type*}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A]
variable {L : Costs R A P} (D : Density L) {x y : A}

structure Spot where
  place : P
  pos : 0 < L.eval place D.d

lemma ctrl : Controlled D.d D.d := .self D.nonneg

lemma limited (hx : Controlled D.d x) : Limited (L.mean x) :=
  modest_one_iff.mp ((hx.modest _ L.mean_mono).trans D.finite.modest_one)

lemma eq_zero (hx : Controlled D.d x) {v : P} (hv : L.eval v D.d ≤ 0) : L.eval v x = 0 := by
  obtain ⟨n, hn⟩ := hx.modest _ (L.eval_mono v)
  rw [le_antisymm hv (L.eval_nonneg D.nonneg v), mul_zero, abs_nonpos_iff] at hn
  exact hn

lemma le (hx : Controlled D.d x) (hy : Controlled D.d y)
    (h : ∀ v : D.Spot, L.eval v.place x ≤ L.eval v.place y) : x ≤ y := by
  refine L.le.mpr fun v => ?_
  rcases lt_or_ge 0 (L.eval v D.d) with hv | hv
  · exact h ⟨v, hv⟩
  · rw [D.eq_zero hx hv, D.eq_zero hy hv]

structure Indicator (s : Set D.Spot) (x : A) : Prop where
  ctrl : Controlled D.d x
  eval : ∀ v : D.Spot, L.eval v.place x = if v ∈ s then L.eval v.place D.d else 0

lemma zero : D.Indicator ∅ 0 := ⟨.zero, by simp⟩

lemma one : D.Indicator univ D.d := ⟨D.ctrl, by simp⟩

def events : Set (Set D.Spot) := {s | ∃ x, D.Indicator s x}

variable {D} {s t : Set D.Spot}

lemma Indicator.mem (hx : D.Indicator s x) : s ∈ D.events := ⟨x, hx⟩

lemma Indicator.unique (hx : D.Indicator s x) (hy : D.Indicator s y) : x = y :=
  le_antisymm (D.le hx.ctrl hy.ctrl fun v => by rw [hx.eval, hy.eval])
    (D.le hy.ctrl hx.ctrl fun v => by rw [hx.eval, hy.eval])

lemma Indicator.nonneg (hx : D.Indicator s x) : 0 ≤ x := by
  refine D.le .zero hx.ctrl fun v => ?_
  rw [map_zero, hx.eval]
  split
  · exact v.pos.le
  · exact le_rfl

lemma Indicator.mem_iff (hx : D.Indicator s x) (v : D.Spot) :
    v ∈ s ↔ 0 < L.eval v.place x := by
  by_cases h : v ∈ s <;> simp [hx.eval v, h, v.pos]

lemma Indicator.add (hx : D.Indicator s x) (hy : D.Indicator t y) (h : Disjoint s t) :
    D.Indicator (s ∪ t) (x + y) := by
  refine ⟨hx.ctrl.add hy.ctrl, fun v => ?_⟩
  by_cases hs : v ∈ s
  · have ht : v ∉ t := disjoint_left.mp h hs
    simp [hx.eval, hy.eval, hs, ht]
  · simp [hx.eval, hy.eval, hs]

variable (D)

lemma pos_event (b : A) : {v : D.Spot | 0 < L.eval v.place b} ∈ D.events := by
  obtain ⟨x, hx⟩ := L.clip D.d b
  refine ⟨x, ?_, fun v => by simp [hx]⟩
  refine ⟨1, ?_⟩
  rw [one_smul, L.abs_le_iff]
  intro v
  have hd := L.eval_nonneg D.nonneg v
  rw [hx]
  split
  · exact (abs_of_nonneg hd).le
  · rwa [abs_zero]

lemma isSetRing : IsSetRing D.events where
  empty_mem := D.zero.mem
  union_mem := by
    rintro s t ⟨x, hx⟩ ⟨y, hy⟩
    have e : s ∪ t = {v : D.Spot | 0 < L.eval v.place (x + y)} := by
      ext v
      rw [mem_union, mem_ofPred_eq, map_add, hx.eval, hy.eval]
      by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;> simp [hs, ht, v.pos]
    rw [e]
    exact D.pos_event _
  sdiff_mem := by
    rintro s t ⟨x, hx⟩ ⟨y, hy⟩
    have e : s \ t = {v : D.Spot | 0 < L.eval v.place (x - y)} := by
      ext v
      rw [mem_sdiff, mem_ofPred_eq, map_sub, hx.eval, hy.eval, sub_pos]
      by_cases hs : v ∈ s <;> by_cases ht : v ∈ t <;> simp [hs, ht, v.pos, v.pos.le]
    rw [e]
    exact D.pos_event _

lemma compact {s : ℕ → Set D.Spot} (hs : ∀ n, s n ∈ D.events) (h : Antitone s)
    (hn : ∀ n, (s n).Nonempty) : (⋂ n, s n).Nonempty := by
  choose b hb using hs
  obtain ⟨v, hv⟩ := L.satPlace b fun n => by
    obtain ⟨w, hw⟩ := hn n
    exact ⟨w.place, fun i hi => ((hb i).mem_iff w).mp (h hi.le hw)⟩
  have hd : 0 < L.eval v D.d := lt_of_not_ge fun he => (hv 0).ne' (D.eq_zero (hb 0).ctrl he)
  exact ⟨⟨v, hd⟩, mem_iInter.mpr fun i => ((hb i).mem_iff _).mpr (hv i)⟩

def mass (s : Set D.Spot) : ℝ≥0∞ :=
  if h : ∃ x, D.Indicator s x then ENNReal.ofReal (st (L.mean h.choose)) else 0

lemma mass_eq (hx : D.Indicator s x) : D.mass s = ENNReal.ofReal (st (L.mean x)) := by
  have h : ∃ y, D.Indicator s y := ⟨x, hx⟩
  rw [mass, dite_eq_left h, h.choose_spec.unique hx]

def content : AddContent ℝ≥0∞ D.events :=
  D.isSetRing.addContent_of_union D.mass (by simp [D.mass_eq D.zero]) (by
    rintro s t ⟨x, hx⟩ ⟨y, hy⟩ h
    rw [D.mass_eq (hx.add hy h), D.mass_eq hx, D.mass_eq hy, map_add,
      (D.limited hx.ctrl).st_add (D.limited hy.ctrl),
      ENNReal.ofReal_add (st_nonneg (L.mean_nonneg hx.nonneg)) (st_nonneg (L.mean_nonneg hy.nonneg))])

open Filter in
lemma sigma : D.content.IsSigmaSubadditive := by
  refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum D.isSetRing fun _ hf =>
    addContent_iUnion_eq_sum_of_tendsto_zero D.isSetRing D.content ?_ ?_ hf
  · rintro s ⟨x, hx⟩
    change D.mass s ≠ ∞
    rw [D.mass_eq hx]
    exact ENNReal.ofReal_ne_top
  · intro s hs h he
    obtain ⟨n, hn⟩ : ∃ n, s n = ∅ := by
      by_contra! hn
      exact (D.compact hs h hn).ne_empty he
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun i hi => ?_)
    have hi' : s i = ∅ := subset_empty_iff.mp (hn ▸ h hi)
    simp [hi']

instance instMeasurableSpaceSpot : MeasurableSpace D.Spot := MeasurableSpace.generateFrom D.events

lemma measurableSet (hs : s ∈ D.events) : MeasurableSet s :=
  MeasurableSpace.measurableSet_generateFrom hs

/-- The (uncompleted) Loeb measure. -/
def μ : Measure D.Spot :=
  D.content.measure D.isSetRing.isSetSemiring le_rfl D.sigma

lemma measure_eq (hx : D.Indicator s x) : D.μ s = ENNReal.ofReal (st (L.mean x)) :=
  (D.content.measure_eq D.isSetRing.isSetSemiring rfl D.sigma hx.mem).trans (D.mass_eq hx)

lemma real_eq (hx : D.Indicator s x) : D.μ.real s = st (L.mean x) := by
  rw [Measure.real, D.measure_eq hx, ENNReal.toReal_ofReal (st_nonneg (L.mean_nonneg hx.nonneg))]

instance instIsFiniteMeasureSpotμ : IsFiniteMeasure D.μ where
  measure_univ_lt_top := by rw [D.measure_eq D.one]; exact ENNReal.ofReal_lt_top

end Density

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_LoebIntegral
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loeb integration

To prove the integral formula for every controlled cost `x`, bound
the signed discrepancy `err x` **uniformly**, by induction on a control
constant; apply to arbitrary multiples of `x`.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

namespace Density

open Set _root_.MeasureTheory
open scoped ENNReal Classical

variable {R A P : Type*}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A]
variable {L : Costs R A P} (D : Density L) {x y : A}

def ratio (x : A) (v : D.Spot) : R := L.eval v.place x / L.eval v.place D.d

def read (x : A) (v : D.Spot) : ℝ := st (D.ratio x v)

lemma limited_ratio (hx : Controlled D.d x) (v : D.Spot) : Limited (D.ratio x v) :=
  (hx.modest _ (L.eval_mono v.place)).limited_div

lemma level (x : A) (t : R) : MeasurableSet {v : D.Spot | D.ratio x v < t} := by
  have e : {v : D.Spot | D.ratio x v < t} = {v | 0 < L.eval v.place (t • D.d - x)} := by
    ext v
    simp only [mem_ofPred_eq, ratio, div_lt_iff₀ v.pos, map_sub, map_smul, smul_eq_mul, sub_pos]
  rw [e]
  exact D.measurableSet (D.pos_event _)

lemma measurable (x : A) : Measurable (D.read x) := by
  have ge (y : A) (t : R) : Measurable fun v => t ≤ D.ratio y v := by
    simpa only [not_lt] using (measurableSet_setOfPred.mp (D.level y t)).not
  have lm : Measurable fun v => Limited (D.ratio x v) := by
    simp only [Limited, abs_le]
    refine Measurable.exists fun n => (ge x _).and ?_
    simpa only [ratio, map_neg, neg_div, neg_le_neg_iff] using ge (-x) (-(n : R))
  change @Measurable _ _ _ (borel ℝ) _
  rw [Real.borel_eq_generateFrom_Iio_rat, iUnion_singleton_eq_range]
  apply measurable_generateFrom
  rintro _ ⟨q, rfl⟩
  have key (a : R) : st a < q ↔
      (Limited a ∧ ∃ r : ℚ, r < q ∧ a < r) ∨ (¬ Limited a ∧ 0 < (q : ℝ)) := by
    by_cases ha : Limited a
    · simp only [ha.st_lt_rat_iff, ha, true_and, not_true_eq_false, false_and, or_false]
    · have hz : st a = 0 := by_contra fun hn => ha (limited_of_st_ne hn)
      simp [hz, ha]
  change MeasurableSet {v | st (D.ratio x v) < q}
  simp only [key, measurableSet_setOfPred]
  refine (lm.and ?_).or (lm.not.and measurable_const)
  exact Measurable.exists fun r => measurable_const.and (measurableSet_setOfPred.mp (D.level x r))

lemma integrable (hx : Controlled D.d x) : Integrable (D.read x) D.μ := by
  obtain ⟨n, hn⟩ := id hx
  refine Integrable.of_bound (D.measurable x).aestronglyMeasurable n
    (.of_forall fun v => ?_)
  have hr : |D.ratio x v| ≤ (n : R) := by
    rw [ratio, abs_div, abs_of_pos v.pos, div_le_iff₀ v.pos]
    simpa only [map_nsmul, nsmul_eq_mul] using L.abs_le_iff.mp hn v.place
  simpa only [Real.norm_eq_abs, read, st_abs, st_natCast] using
    ((D.limited_ratio hx v).abs.st_le (Limited.natCast n) hr)

def err (x : A) : ℝ := (∫ v, D.read x v ∂D.μ) - st (L.mean x)

lemma add (hx : Controlled D.d x) (hy : Controlled D.d y) :
    D.err (x + y) = D.err x + D.err y := by
  have e : D.read (x + y) = fun v => D.read x v + D.read y v := by
    ext v
    rw [read, read, read, ← (D.limited_ratio hx v).st_add (D.limited_ratio hy v)]
    simp [ratio, add_div]
  simp only [err, e, integral_add (D.integrable hx) (D.integrable hy), map_add,
    (D.limited hx).st_add (D.limited hy)]
  exact add_sub_add_comm _ _ _ _

lemma indicator {s : Set D.Spot} (hx : D.Indicator s x) : D.err x = 0 := by
  have e : D.read x = s.indicator (fun _ => 1) := by
    ext v
    by_cases h : v ∈ s <;> simp [read, ratio, hx.eval, h, v.pos.ne']
  rw [err, e, integral_indicator (D.measurableSet hx.mem), setIntegral_const, D.real_eq hx,
    smul_eq_mul, mul_one, sub_self]

lemma nsmul (hx : Controlled D.d x) (n : ℕ) : D.err (n • x) = n * D.err x := by
  induction n with
  | zero => simp [D.indicator D.zero]
  | succ n ih =>
    rw [succ_nsmul, D.add (hx.nsmul n) hx, ih, Nat.cast_succ, add_mul, one_mul]

/-- Inductively peel off indicator layers. -/
lemma bound_aux (n : ℕ) (hx : Controlled D.d x)
    (hl : -D.d ≤ x) (hu : x ≤ n • D.d) : D.err x ≤ st (L.mean D.d) := by
  induction n generalizing x with
  | zero =>
    rw [zero_smul] at hu
    have hint : (∫ v, D.read x v ∂D.μ) ≤ 0 := by
      apply integral_nonpos
      intro v
      have he := L.eval_mono v.place hu
      rw [map_zero] at he
      exact st_nonpos (div_nonpos_of_nonpos_of_nonneg he v.pos.le)
    have he := (D.limited D.ctrl.neg).st_le (D.limited hx) (L.mean_mono hl)
    rw [map_neg, st_neg] at he
    rw [err]
    linarith only [he, hint]
  | succ n ih =>
    obtain ⟨y, hy⟩ := D.pos_event x
    have hc := hx.sub hy.ctrl
    have e := D.add hc hy.ctrl
    rw [sub_add_cancel, D.indicator hy, add_zero] at e
    rw [e]
    apply ih hc
    · refine D.le D.ctrl.neg hc fun v => ?_
      rw [map_sub, hy.eval]
      split
      · rename_i h
        rw [mem_ofPred_eq] at h
        rw [map_neg, le_sub_iff_add_le, neg_add_cancel]
        exact h.le
      · rw [sub_zero]
        exact L.eval_mono _ hl
    · refine D.le hc (D.ctrl.nsmul n) fun v => ?_
      rw [map_sub, hy.eval]
      split
      · rw [sub_le_iff_le_add, ← map_add, ← succ_nsmul]
        exact L.eval_mono _ hu
      · rename_i h
        rw [mem_ofPred_eq, not_lt] at h
        rw [sub_zero]
        exact h.trans (L.eval_nonneg (nsmul_nonneg D.nonneg _) _)

lemma bound (hx : Controlled D.d x) : D.err x ≤ st (L.mean D.d) := by
  obtain ⟨n, hn⟩ := id hx
  rw [abs_le'] at hn
  have e := D.add hx (D.ctrl.nsmul n)
  rw [D.nsmul D.ctrl, D.indicator D.one, mul_zero, add_zero] at e
  rw [← e]
  refine D.bound_aux (n + n) (hx.add (D.ctrl.nsmul _)) ?_ ?_
  · exact (neg_nonpos.mpr D.nonneg).trans (neg_le_iff_add_nonneg'.mp hn.2)
  · rw [add_nsmul]
    exact add_le_add hn.1 le_rfl

lemma nonpos (hx : Controlled D.d x) : D.err x ≤ 0 := by
  by_contra! h
  obtain ⟨n, hn⟩ := exists_lt_nsmul h (st (L.mean D.d))
  rw [nsmul_eq_mul, ← D.nsmul hx] at hn
  exact hn.not_ge (D.bound (hx.nsmul n))

theorem integral (hx : Controlled D.d x) :
    ∫ v, D.read x v ∂D.μ = st (L.mean x) := by
  suffices D.err x = 0 from sub_eq_zero.mp this
  apply le_antisymm (D.nonpos hx)
  have e := D.add hx hx.neg
  rw [add_neg_cancel, D.indicator D.zero] at e
  exact e.le.trans (add_le_of_nonpos_right (D.nonpos hx.neg))

end Density

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_LimitingGloballyValuedField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


/-!
# Constructing a limiting globally valued field

Variant of `OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Construction` using the `Costs`
and Loeb-measure construction. From a suitable cost-valued log on
a countable field we get a density and globally valued field on its spots. All
elements with infinitesimal L¹ log norm are trivial everywhere.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

open _root_.MeasureTheory

variable {E : Type} [Field E]

lemma make_abs (f : E → ℝ) (h0 : f 0 = 0)
    (hm : ∀ {x y}, x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y)
    (ha : ∀ {x y}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → f (x + y) ≤ f x ⊔ f y) :
    ∃ a : AbsoluteValue E ℝ, IsNonarchimedean a ∧ ∀ x, Real.log (a x) = f x := by
  classical
  let g (x : E) := if x = 0 then 0 else Real.exp (f x)
  have g0 : g 0 = 0 := ite_eq_left rfl
  have mul (x y : E) : g (x * y) = g x * g y := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [g0]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [g0]
    simp [g, hx, hy, hm hx hy, Real.exp_add]
  have hn (x : E) : 0 ≤ g x := by unfold g; split <;> positivity
  have na : IsNonarchimedean g := by
    intro x y
    rcases eq_or_ne x 0 with rfl | hx
    · rw [zero_add]; exact le_sup_right
    rcases eq_or_ne y 0 with rfl | hy
    · rw [add_zero]; exact le_sup_left
    rcases eq_or_ne (x + y) 0 with h | h
    · rw [h, g0]; exact (hn x).trans le_sup_left
    simpa [g, hx, hy, h, Real.exp_monotone.map_sup] using Real.exp_monotone (ha hx hy h)
  let a : AbsoluteValue E ℝ :=
    ⟨⟨g, mul⟩, hn, fun x => by simp [g], fun _ _ => na.add_le hn⟩
  refine ⟨a, na, fun x => ?_⟩
  change Real.log (g x) = _
  by_cases hx : x = 0 <;> simp [g, hx, h0]

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_ScaledValuations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading at a scale

Convenience relational form of “`st (x / s) = r`” keeping track of
modesty hypotheses.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure ReadAt (s x : R) (r : ℝ) : Prop where
  scale_pos : 0 < s
  modest : Modest s x
  eq : st (x / s) = r

namespace ReadAt

variable {s x y : R} {r t : ℝ}

lemma mono (hx : ReadAt s x r) (hy : ReadAt s y t) (h : x ≤ y) : r ≤ t := by
  rw [← hx.eq, ← hy.eq]
  exact hx.modest.limited_div.st_le hy.modest.limited_div
    (div_le_div_of_nonneg_right h hx.scale_pos.le)

lemma lt (hx : ReadAt s x r) (hy : ReadAt s y t) (h : r < t) : x < y :=
  lt_of_not_ge fun he => h.not_ge (hy.mono hx he)

lemma zero (hs : 0 < s) : ReadAt s 0 0 := ⟨hs, .zero, by simp⟩

lemma add (hx : ReadAt s x r) (hy : ReadAt s y t) : ReadAt s (x + y) (r + t) := by
  refine ⟨hx.scale_pos, hx.modest.add hy.modest, ?_⟩
  rw [add_div, hx.modest.limited_div.st_add hy.modest.limited_div, hx.eq, hy.eq]

lemma neg (hx : ReadAt s x r) : ReadAt s (-x) (-r) :=
  ⟨hx.scale_pos, hx.modest.neg, by rw [neg_div, st_neg, hx.eq]⟩

lemma sub (hx : ReadAt s x r) (hy : ReadAt s y t) : ReadAt s (x - y) (r - t) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

lemma abs (hx : ReadAt s x r) : ReadAt s |x| |r| := by
  refine ⟨hx.scale_pos, hx.modest.abs, ?_⟩
  rw [← hx.eq, ← st_abs, abs_div, abs_of_pos hx.scale_pos]

variable {ι : Type*} {t : Finset ι} {f : ι → R} {g : ι → ℝ}

lemma sup' (ht : t.Nonempty) (h : ∀ i ∈ t, ReadAt s (f i) (g i)) :
    ReadAt s (t.sup' ht f) (t.sup' ht g) := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' ht f
  have he' : t.sup' ht g = g i := by
    refine le_antisymm (Finset.sup'_le _ _ ?_) (Finset.le_sup' _ hi)
    exact fun j hj => (h j hj).mono (h i hi) (he ▸ Finset.le_sup' _ hj)
  rw [he, he']
  exact h i hi

end ReadAt

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

lemma light.comp_base {g : Option Nat.Primes → ℝ} (hg : Summable g) :
    light (fun v : Emb K ↦ g v.base) :=
  ⟨_, hg.abs, fun _ ↦ le_rfl⟩

lemma light_zero : light (fun _ : Emb K ↦ (0 : ℝ)) := light.comp_base summable_zero

lemma light_sum {s : Finset ι} {f : ι → Emb K → ℝ} (h : ∀ i ∈ s, light (f i)) :
    light (fun v ↦ ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact light_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi)))

end

/-! ## Positivity of the mean -/

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_TensorPower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concrete tensor powers

API specializes `MatrixApprox.piKronecker` to all factors the same.

* `tmat d A`: tensor-power matrix for slots indexed by `d`.
* `tspace d V`: submodule generated by pure tensors from `V`.
* `tLie d A`: infinitesimal action as a sum of slot terms.
* `flatten`: equivalence from tensors of tensors to tensors.

See `Shared.TensorWedge` for alternating tensors, `Shared.TensorAnalysis` for calculus.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TPower

open Matrix Function MatrixApprox
export MatrixApprox (piKVec piKVec_apply)

variable {R S d β ι κ μ : Type*}

/-- Tensor-power matrix for slots indexed by `d`. -/
def tmat (d : Type*) [Fintype d] [CommMonoid R] (A : Matrix ι κ R) :
    Matrix (d → ι) (d → κ) R := piKronecker fun _ => A

section
variable (d) [Fintype d] [CommMonoid R]

theorem tmat_transpose (A : Matrix ι κ R) :
    tmat d (Aᵀ) = (tmat d A)ᵀ := rfl

theorem tmat_smul (a : R) (A : Matrix ι κ R) :
    tmat d (a • A) = a ^ Fintype.card d • tmat d A :=
  piKronecker_smul_const a (fun _ => A)

theorem tmat_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : Matrix ι κ R) (f : F) :
    tmat d (A.map f) = (tmat d A).map f :=
  piKronecker_map (fun _ => A) f

end

variable [Fintype d]

section
variable [CommSemiring R]

@[simp] theorem tmat_one [DecidableEq ι] : tmat d (1 : Matrix ι ι R) = 1 :=
  piKronecker_one

theorem tmat_diagonal [DecidableEq ι] (x : ι → R) :
    tmat d (diagonal x) = diagonal (piKVec (fun _ => x)) :=
  piKronecker_diagonal _

end

end OAI.NumberTheory.Transcendence.TPower
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LogDifferential_TangentExtension
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extension of tangent vectors (duals to differentials)
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry

variable (k K N : Type*) [Field k] [Field K] [Field N]
    [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N]
    [Algebra.IsAlgebraic K N] [CharZero N]

lemma dual_ext {M : Type*} [AddCommGroup M] [Module N M] {f g : Ω[N⁄k] →ₗ[N] M}
    (h : ∀ x, f (dlog k (algebraMap K N x)) = g (dlog k (algebraMap K N x))) :
    f = g := by
  apply LinearMap.ext_on (span_dlog_of_algebraic k K N)
  rintro _ ⟨x, rfl⟩
  exact h x

open Module
omit [Algebra.IsAlgebraic K N] in
theorem exists_dual (f : Dual K Ω[K⁄k]) :
    ∃ g : Dual N Ω[N⁄k], ∀ x, g (dlog k (algebraMap K N x)) =
      algebraMap K N (f (dlog k x)) := by
  obtain ⟨g, hg⟩ := exists_extend_dual N ((Algebra.linearMap K N).comp f)
  exact ⟨g, fun x => by rw [← map_dlog, hg]; rfl⟩

def extendDual : Dual K Ω[K⁄k] →ₗ[K] Dual N Ω[N⁄k] where
  toFun f := (exists_dual k K N f).choose
  map_add' f g := by
    apply dual_ext k K N
    intro x
    rw [(exists_dual k K N _).choose_spec]
    simp [LinearMap.add_apply, (exists_dual k K N _).choose_spec]
  map_smul' r f := by
    apply dual_ext k K N
    intro x
    rw [(exists_dual k K N _).choose_spec]
    simp [LinearMap.smul_apply, (exists_dual k K N _).choose_spec, Algebra.smul_def]

lemma extendDual_dlog (f : Dual K Ω[K⁄k]) (x : K) :
    extendDual k K N f (dlog k (algebraMap K N x)) = algebraMap K N (f (dlog k x)) :=
  (exists_dual k K N f).choose_spec x

lemma extendDual_D (f : Dual K Ω[K⁄k]) (x : K) :
    extendDual k K N f (KaehlerDifferential.D k N (algebraMap K N x)) =
      algebraMap K N (f (KaehlerDifferential.D k K x)) := by
  simp only [← self_smul_dlog, map_smul, extendDual_dlog, smul_eq_mul, map_mul]

variable {k K N} {L : Type*} [Field L] [CharZero L]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L]

lemma extendDual_natural (σ : N →ₐ[K] L) (f : Dual K Ω[K⁄k]) (x : N) :
    extendDual k K L f (dlog k (σ x)) = σ (extendDual k K N f (dlog k x)) := by
  let : Algebra N L := σ.toRingHom.toAlgebra
  have : IsScalarTower K N L := .of_algebraMap_eq fun x => (σ.commutes x).symm
  have : IsScalarTower k N L := .of_algebraMap_eq fun y => by
    rw [IsScalarTower.algebraMap_apply k K N, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
  have h : ((extendDual k K L f).restrictScalars N).comp (KaehlerDifferential.map k k N L) =
      (Algebra.linearMap N L).comp (extendDual k K N f) := by
    apply dual_ext k K N
    intro y
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Algebra.linearMap_apply,
      map_dlog, ← IsScalarTower.algebraMap_apply, extendDual_dlog]
  change extendDual k K L f (dlog k (algebraMap N L x)) = _
  rw [← map_dlog]
  exact DFunLike.congr_fun h (dlog k x)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_ArithmeticJacobian_ConjugateTensor
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor norm over conjugates

A basis of Ω on a copy of K gives a nonzero alternating form `s`
on derivations (extend them and take the determinant of values on
the basis). Tensor norm down to the invariant field by multiplying
conjugate forms, and symmetrize by summing over the group so the
result takes values in the invariant field.

The output `exists_tensor` gives a nonzero multilinear map compatible
with all bounds from log charts, allowing a different chart on each
conjugate copy for local estimates. It takes as input any data of
fields and group action; applications to arithmetic limits follow later.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Module

variable {L E I : Type} [Field L] [CharZero L] [Field E] [CharZero E]
  [Algebra L E] [FiniteDimensional L E] [Fintype I] [DecidableEq I]

local notation "T" => Derivation ℚ L L

section
open KaehlerDifferential

variable (E)

/-- Extend a derivation on L to E and use it to evaluate differentials. -/
def extend : T →ₗ[L] Dual E Ω[E⁄ℚ] :=
  (extendDual ℚ L E).comp (linearMapEquivDerivation ℚ L).symm.toLinearMap

lemma extend_D (d : T) (x : L) :
    extend E d (D ℚ E (algebraMap L E x)) = algebraMap L E (d x) := by
  refine (extendDual_D ℚ _ _ d.liftKaehlerDifferential x).trans ?_
  rw [Derivation.liftKaehlerDifferential_comp_D]

variable {E}

/-- Determinant of log derivatives in E. -/
@[expose] def logdet (d : I → T) (x : I → E) : E :=
  (Matrix.of fun i j => extend E (d i) (dlog ℚ (x j))).det

lemma logdet_map (σ : E →ₐ[L] E) (d : I → T) (x : I → E) :
    σ (logdet d x) = logdet d (fun j => σ (x j)) := by
  rw [logdet, σ.map_det, logdet]
  apply congrArg Matrix.det
  ext i j
  exact (extendDual_natural σ (d i).liftKaehlerDifferential (x j)).symm

end

section Determinant

variable {K : Type} [Field K] [CharZero K]

lemma dual_expand {J : Type} [Fintype J] (b : Basis J L E) (f : Dual E Ω[E⁄ℚ]) :
    ∃ d : J → T, (∑ j, b j • extend E (d j)) = f := by
  let u := KaehlerDifferential.map ℚ ℚ L E
  let g (j : J) : Dual L Ω[L⁄ℚ] :=
    (b.coord j).comp ((f.restrictScalars L).comp u)
  let D := KaehlerDifferential.linearMapEquivDerivation ℚ L (M := L)
  refine ⟨fun j => D (g j), dual_ext ℚ L E fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (b.sum_repr _)
  rw [LinearMap.smul_apply]
  change b j * (extendDual ℚ L E (D.symm (D (g j)))) _ = _
  rw [D.symm_apply_apply, extendDual_dlog]
  rw [Algebra.smul_def, mul_comm _ (b j)]
  rw [← map_dlog]
  rfl

lemma detect (m : MultilinearMap E (fun _ : I => Dual E Ω[E⁄ℚ]) E)
    (f : I → Dual E Ω[E⁄ℚ]) (hf : m f ≠ 0) :
    ∃ d : I → T, m (fun i => extend E (d i)) ≠ 0 := by
  by_contra! h
  let b := Module.finBasis L E
  choose d hd using fun i => dual_expand b (f i)
  apply hf
  rw [← funext hd, m.map_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [m.map_smul_univ, h (fun i => d i (r i)), smul_zero]

end Determinant

variable {K : Type} [Field K] [CharZero K]

lemma reference (θ : K →+* E) (b : Basis I K Ω[K⁄ℚ]) :
    ∃ s : MultilinearMap L (fun _ : I => T) E, (∃ d, s d ≠ 0) ∧
      ∀ d (x : I → K), s d * θ (b.det (fun j => dlog ℚ (x j))) =
        logdet d (fun j => θ (x j)) := by
  let := θ.toAlgebra
  let u := KaehlerDifferential.map ℚ ℚ K E
  let m : MultilinearMap E (fun _ : I => Dual E Ω[E⁄ℚ]) E :=
    Matrix.detRowAlternating.toMultilinearMap.compLinearMap (fun _ =>
      LinearMap.pi fun j => LinearMap.applyₗ (u (b j)))
  refine ⟨(m.restrictScalars L).compLinearMap (fun _ => extend E), ?_, ?_⟩
  · choose f hf using fun i =>
      exists_extend_dual E ((Algebra.linearMap K E).comp (b.coord i))
    refine detect m f ?_
    change (Matrix.of fun i j => f i (u (b j))).det ≠ 0
    have : Matrix.of (fun i j => f i (u (b j))) = 1 := by
      ext i j
      rw [Matrix.of_apply, hf, LinearMap.comp_apply, Algebra.linearMap_apply]
      simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [this, Matrix.det_one]
    exact one_ne_zero
  · intro d x
    let P i := ((extend E (d i)).restrictScalars K).comp u
    refine (eval_det b P (fun j => dlog ℚ (x j))).trans (congrArg Matrix.det ?_)
    ext i j
    exact congrArg (extend E (d i)) (map_dlog ..)

variable {G : Type} [Group G] [Fintype G] [MulSemiringAction G E]

/-- Nonzero tensor on derivations over the invariant field.
For bounding its values locally, one chart suffices for each conjugate
of K, evaluated on derivations from a specified set `ball`. -/
lemma exists_tensor
    (fixed : ∀ z : E, (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E))
    (θ : G → K →+* E)
    (heq : ∀ g h x, g • θ h x = θ (g * h) x)
    (b : Basis I K Ω[K⁄ℚ])
    {A : Type} (f : A → I → K) (J : A → K)
    (hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j))) (hne : ∀ a, J a ≠ 0) :
    ∃ m : MultilinearMap L (fun _ : Σ _ : G, I => T) L, m ≠ 0 ∧
      ∀ (w : AbsoluteValue E ℝ), IsNonarchimedean w →
        ∀ (ball : Set T) (C : G → ℝ),
        (∀ g, ∃ a, ∀ d : I → T, (∀ i, d i ∈ ball) →
          w (logdet d (fun j => θ g (f a j))) ≤ Real.exp (C g) * w (θ g (J a))) →
        ∀ d, (∀ p, d p ∈ ball) → w (algebraMap L E (m d)) ≤ Real.exp (∑ g, C g) := by
  obtain ⟨s, hs, hdet⟩ := reference (L := L) (θ 1) b
  obtain ⟨m, hm, hm'⟩ := tensor_norm fixed s hs
  refine ⟨m, hm, ?_⟩
  intro w hw ball C hc d hd
  have bound (g : G) (d : I → T) (hd : ∀ i, d i ∈ ball) :
      w (g • s d) ≤ Real.exp (C g) := by
    obtain ⟨a, ha⟩ := hc g
    have heq' x : conjugate fixed g (θ 1 x) = θ g x := by
      change g • θ 1 x = _
      rw [heq, mul_one]
    have hd' := congrArg (conjugate fixed g) (hdet d (f a))
    rw [← hJ, map_mul, logdet_map] at hd'
    simp only [heq'] at hd'
    apply le_of_mul_le_mul_right _ (w.pos ((map_ne_zero (θ g)).mpr (hne a)))
    rw [← map_mul]
    exact (congrArg w hd').le.trans (ha d hd)
  rw [hm']
  refine (hw.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun h _ => ?_)
  rw [map_prod, ← Equiv.sum_comp (Equiv.mulLeft h) C, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => w.nonneg _) fun _ _ =>
    bound _ _ (fun _ => hd _)

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_ArithmeticJacobian_MarkedPrimes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Marking primes

For any finite list of tests, mark all finite places where their
(nonzero) values might fail to be units. Marking is done by an
ordinary squarefree integer of bounded height, hence at marked
places it has valuation exactly one in rational steps.

This lemma is used to plant a variable-uniformizer function
in a limit field, so we can read the cost in the localized
determinant estimate at limit places.
-/

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open OAI.NumberTheory.Transcendence.Arith Module

variable {K : Type} [Field K] [NumberField K]
variable {I : Type}

/-- Places away from a marked set pass all tests; at marked places
the marker has exactly valuation one in rational steps. -/
@[expose] def Marks (r : ℕ) (x : I → K) : Prop :=
  ∀ v : FinPlace K,
    (v.abv r = 1 ∧ ∀ i, x i ≠ 0 → v.abv (x i) = 1) ∨
    v.abv r = (v.resPrime.val : ℝ)⁻¹

lemma abv_one (v : FinPlace K) {n : ℕ} (h : ¬ v.resPrime.val ∣ n) :
    v.abv n = 1 := by
  refine le_antisymm (v.isNonarchimedean.apply_natCast_le_one)
    (le_of_not_gt fun hv => h ?_)
  rw [← v.natCast_mem, ← v.abv_lt_one_iff, NumberField.RingOfIntegers.coe_eq_algebraMap,
    map_natCast]
  exact hv

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_TangentTensorCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tangent tensor bound

Final output of the slope-transfer stage in the proof of A. Applied to a
limit GloballyValuedField built from arithmetic data. For the analytic and algebraic arguments
this is a convenient concrete formulation auxiliary-free: for the explicitly
given tangent unit balls we control all multilinear forms.
-/

open MeasureTheory
namespace OAI.NumberTheory.Vojta.Geometry

@[expose] def TensorBound : Prop :=
  ∀ (K V k : Type) [Field k] [CharZero k] [Field K] [Countable K] [Algebra k K]
    [MeasurableSpace V] [FiniteDimensional K (Derivation k K K)]
    (G : GloballyValuedField K V) (τ : V → ℝ),
    (∀ᵐ v ∂G.μ, ∀ x : k, G.abs v (algebraMap k K x) ≤ 1) →
    G.Steps τ →
    G.LogJac k τ →
    ∀ (ι : Type) [Fintype ι] (t : MultilinearMap K (fun _ : ι ↦ Derivation k K K) K), t ≠ 0 →
    ∀ (g : V → ℝ), Integrable g G.μ →
    (∀ᵐ v ∂G.μ, ∀ d : ι → Derivation k K K,
      (∀ i x, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (d i x / x) ≤ 1) →
      G.abs v (t d) ≤ Real.exp (g v)) →
    0 ≤ ∫ v, g v ∂G.μ

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_ArithmeticJacobian_BoundedDegree
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic Jacobian estimate in bounded degree

Final deduction: use the conjugacy data to produce an arithmetic limit,
apply the slope tensor bound over the invariant field to the tensor norm
of a differential, and compare the local and global computations.
-/

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter _root_.MeasureTheory Module OAI.NumberTheory.Transcendence.Arith

section Dimension

variable (L E : Type) [Field L] [Field E] [CharZero L] [CharZero E]
    [Algebra L E] [FiniteDimensional L E] [Algebra.EssFiniteType ℚ E]
open IntermediateField

include E in
lemma finite_der : FiniteDimensional L (Derivation ℚ L L) := by
  have : FiniteDimensional L (Dual E Ω[E⁄ℚ]) := Module.Finite.trans E _
  refine FiniteDimensional.of_injective (extend (L := L) E) ?_
  intro d d' h
  apply DFunLike.ext
  intro x
  apply (algebraMap L E).injective
  rw [← extend_D, ← extend_D, h]

end Dimension

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_InvariantTheory_Matrices
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix Module OAI.LinearAlgebra.GeneralLinear

variable {n : ℕ}

/-! ## Upper block and block diagonal group -/

variable {α : Type} [LinearOrder α]

def par (R : Type) [CommRing R] (w : Fin n → α) : Subgroup (Gn n R) where
  carrier := {g | g.val.BlockTriangular w}
  one_mem' := blockTriangular_one
  mul_mem' := BlockTriangular.mul
  inv_mem' := by
    intro g h
    change BlockTriangular g⁻¹.val w
    simpa using blockTriangular_inv_of_blockTriangular (M := g.val) h

def levi (R : Type) [CommRing R] (w : Fin n → α) : Subgroup (Gn n R) :=
  par R w ⊓ par R (OrderDual.toDual ∘ w)

section

variable {R S : Type} [CommRing R] [CommRing S] {w : Fin n → α} {g : Gn n R}

lemma mem_par : g ∈ par R w ↔ ∀ ⦃i j⦄, w j < w i → g i j = 0 := Iff.rfl

lemma mem_levi : g ∈ levi R w ↔ ∀ ⦃i j⦄, w i ≠ w j → g i j = 0 :=
  ⟨fun ⟨h, k⟩ _ _ hij => hij.lt_or_gt.elim (fun h' => mem_par.mp k h') (fun h' => mem_par.mp h h'),
    fun h => ⟨mem_par.mpr fun _ _ h' => h h'.ne', mem_par.mpr fun _ _ h' => h h'.ne'⟩⟩

lemma diag_mem_levi (u : Fin n → Rˣ) : Gn.diag u ∈ levi R w :=
  mem_levi.mpr fun _ _ h => diagonal_apply_ne _ (ne_of_apply_ne _ h)

lemma map_mem_par (h : g ∈ par R w) (f : R →+* S) : Gn.map f g ∈ par S w :=
  BlockTriangular.map f h

lemma map_mem_levi (h : g ∈ levi R w) (f : R →+* S) : Gn.map f g ∈ levi S w :=
  ⟨map_mem_par h.1 f, map_mem_par h.2 f⟩

lemma N_le_par (hw : Monotone w) : Gn.N n R ≤ par R w := by
  intro g hg
  refine mem_par.mpr fun i j hij => ?_
  have h := hw.reflect_lt hij
  exact ((Gn.mem_N g).mp hg h.le).trans (Matrix.one_apply_ne h.ne')

end

/-! ## Lifting invertible matrices -/

lemma mem_range_gn_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (g : Gn n S) :
    g ∈ (Gn.map f).range ↔
      (∀ i j, g i j ∈ Set.range f) ∧ (∀ i j, g⁻¹ i j ∈ Set.range f) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [← map_inv]
    exact ⟨fun i j => ⟨_, rfl⟩, fun i j => ⟨_, rfl⟩⟩
  · rintro ⟨h, h'⟩
    choose x hx using h
    choose y hy using h'
    have X : (of x).map f = g.val := Matrix.ext hx
    have Y : (of y).map f = g⁻¹.val := Matrix.ext hy
    have XY : of x * of y = 1 := map_injective hf (by simp [X, Y])
    have YX : of y * of x = 1 := map_injective hf (by simp [X, Y])
    exact ⟨⟨_, _, XY, YX⟩, Units.ext X⟩

variable {K : Type} [Field K]

def glInt (n : ℕ) (O : ValuationSubring K) : Subgroup (Gn n K) :=
  (Gn.map O.subtype).range

lemma mem_glInt {O : ValuationSubring K} {g : Gn n K} :
    g ∈ glInt n O ↔ (∀ i j, g i j ∈ O) ∧ (∀ i j, g⁻¹ i j ∈ O) := by
  simpa [glInt] using mem_range_gn_map O.subtype Subtype.val_injective g

lemma tinv_mem_glInt {O : ValuationSubring K} {g : Gn n K} (h : g ∈ glInt n O) :
    Gn.tinv g ∈ glInt n O := by
  rw [mem_glInt] at *
  exact ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩

lemma perm_mem_glInt (O : ValuationSubring K) (p : Equiv.Perm (Fin n)) :
    Gn.perm K p ∈ glInt n O := by
  have a (q : Equiv.Perm (Fin n)) (i j) : Gn.perm K q i j ∈ O := by
    rw [Gn.perm_apply]
    split <;> simp
  rw [mem_glInt, ← map_inv]
  exact ⟨a _, a _⟩

open Elimination

lemma left_mem_glInt (O : ValuationSubring K) {A : Mat n n K} {i j : Fin n}
    (h0 : A i j ≠ 0)
    (h : ∀ r, A r j ≠ 0 → O.valuation (A r j) ≤ O.valuation (A i j)) :
    left A i j ∈ glInt n O := by
  have h1 (a b : Fin n) : (1 : Mat n n K) a b ∈ O := by simp [one_apply]; split <;> simp
  have h2 (a b) : op i (fun r => A r j / A i j) a b ∈ O := by
    rw [op_apply]
    split
    · by_cases h' : A a j = 0
      · simp [h']
      rw [← O.valuation_le_one_iff, map_div₀,
        div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr h0))]
      exact h _ h'
    · simp
  rw [mem_glInt, val_left, val_left_inv]
  exact ⟨fun a b => O.sub_mem (h1 ..) (h2 ..), fun a b => add_mem (h1 ..) (h2 ..)⟩

lemma right_mem_glInt (O : ValuationSubring K) {A : Mat n n K} {i j : Fin n}
    (h0 : A i j ≠ 0)
    (h : ∀ c, A i c ≠ 0 → O.valuation (A i c) ≤ O.valuation (A i j)) :
    right A i j ∈ glInt n O :=
  tinv_mem_glInt ((glInt n O).inv_mem (left_mem_glInt O (A := Aᵀ) (i := j) (j := i) h0 h))

lemma iwasawa (O : ValuationSubring K) (g : Gn n K) :
    ∃ x ∈ par K id, ∃ y ∈ glInt n O, g = x * y := by
  have piv : Pivotable (Gn.N n K) (glInt n O) :=
    pivotable_N (fun A i j => O.valuation (A i j)) (fun _ _ _ => right_mem_glInt O)
  obtain ⟨x, hx, y, hy, u, p, rfl⟩ := piv.decomp g
  exact ⟨_, (par K id).mul_mem (N_le_par monotone_id hx) (diag_mem_levi u).1,
    _, (glInt n O).mul_mem (perm_mem_glInt O p) hy, mul_assoc ..⟩

lemma elim_mem_levi {w : Fin n → α} {g : Gn n K} (h : g ∈ levi K w)
    {i j : Fin n} (hij : g i j ≠ 0) :
    left g.val i j ∈ levi K w ∧ right g.val i j ∈ levi K w := by
  rw [mem_levi] at h
  have e : w i = w j := by_contra fun hn => hij (h hn)
  constructor <;> refine mem_levi.mpr fun a b hne => ?_
  · rw [val_left, Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hne), op_apply]
    split
    · rename_i hb
      have ha : w a ≠ w j := by simpa [hb.1, e] using hne
      rw [h ha, zero_div, sub_zero]
    · exact sub_zero _
  · rw [val_right, Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hne), transpose_apply, op_apply]
    split
    · rename_i ha
      have hb : w i ≠ w b := by simpa [ha.1, e] using hne
      rw [h hb, zero_div, sub_zero]
    · exact sub_zero _

lemma reduced_inside (G H : Subgroup (Gn n K)) (hHG : H ≤ G)
    (piv : ∀ A ∈ G, (∃ i j, Bad A.val i j) →
      ∃ i j, Bad A.val i j ∧ left A.val i j ∈ H ∧ right A.val i j ∈ H)
    {g : Gn n K} (hg : g ∈ G) :
    ∃ x ∈ H, ∃ y ∈ H, Reduced (x * g * y).val := by
  let s (B : Mat n n K) : Set (Fin n × Fin n) := {ij | Isolated B ij.1 ij.2}
  let S := {t | ∃ x ∈ H, ∃ y ∈ H, t = s (x * g * y).val}
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hmax⟩ := S.toFinite.exists_maximal
    ⟨_, 1, H.one_mem, 1, H.one_mem, rfl⟩
  let B := x * g * y
  refine ⟨x, hx, y, hy, ?_⟩
  intro r c hne
  by_contra hn
  obtain ⟨i, j, hij, hL, hR⟩ := piv B (G.mul_mem (G.mul_mem (hHG hx) hg) (hHG hy))
    ⟨r, c, hne, hn⟩
  have hS : s (clearPivot B.val i j) ∈ S :=
    ⟨_, H.mul_mem hL hx, _, H.mul_mem hy hR, by simp [clearPivot, B, Matrix.mul_assoc]⟩
  have he : s (clearPivot B.val i j) ⊆ s B.val :=
    hmax hS (fun _ => clearPivot_preserves hij)
  exact hij.not_iso (he (a := (i, j)) (isolated_clearPivot hij.ne))

lemma cartan {w : Fin n → α} (O : ValuationSubring K)
    {g : Gn n K} (h : g ∈ levi K w) :
    ∃ x ∈ levi K w ⊓ glInt n O, ∃ y ∈ levi K w ⊓ glInt n O,
      ∃ u, g = x * Gn.diag u * y := by
  let G := levi K w
  let H := G ⊓ glInt n O
  obtain ⟨x, hx, y, hy, r⟩ := reduced_inside G H inf_le_left (by
    intro A hA bad
    obtain ⟨i, j, hij, hL, hR⟩ := exists_best (fun i j => O.valuation (A i j)) bad
    have l := elim_mem_levi hA hij.ne
    exact ⟨i, j, hij, ⟨l.1, left_mem_glInt _ hij.ne hL⟩, ⟨l.2, right_mem_glInt _ hij.ne hR⟩⟩) h
  obtain ⟨u, p, e⟩ := r.monomial
  have hP : Gn.perm K p ∈ G := (G.mul_mem_cancel_left (diag_mem_levi u)).mp
    (e ▸ G.mul_mem (G.mul_mem hx.1 h) hy.1)
  exact ⟨_, H.inv_mem hx, _, H.mul_mem ⟨hP, perm_mem_glInt ..⟩ (H.inv_mem hy), u, by
    rw [mul_assoc, ← mul_assoc (Gn.diag _), ← e, mul_inv_cancel_right, inv_mul_cancel_left]⟩

/-! ## Bases torsor -/

section

variable {E : Type} [AddCommGroup E] [Module K E]

def changeMatrix (e b : Basis (Fin n) K E) : Gn n K :=
  ⟨e.toMatrix b, b.toMatrix e,
    by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self],
    by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]⟩

lemma changeMatrix_mul (a b c : Basis (Fin n) K E) :
    changeMatrix a b * changeMatrix b c = changeMatrix a c :=
  Units.ext (Basis.toMatrix_mul_toMatrix ..)

lemma changeMatrix_surj (e : Basis (Fin n) K E) (g : Gn n K) :
    ∃ b, changeMatrix e b = g := by
  let A := g.val
  have h : IsUnit A.det := g.isUnit.map Matrix.detMonoidHom
  refine ⟨e.map (Matrix.toLinearEquiv e A h), Units.ext ?_⟩
  change e.toMatrix _ = A
  refine Eq.trans ?_ (LinearMap.toMatrix_toLin e e A)
  ext i j
  rw [Basis.toMatrix_apply, Basis.map_apply, LinearMap.toMatrix_apply]
  rfl

lemma triangulate (O : ValuationSubring K) (e b : Basis (Fin n) K E) :
    ∃ c : Basis (Fin n) K E, Upper e c ∧
      (∀ j k, c.repr (b j) k ∈ O) ∧ (∀ j k, b.repr (c j) k ∈ O) := by
  obtain ⟨x, hx, y, hy, he⟩ := iwasawa O (changeMatrix e b)
  obtain ⟨c, rfl⟩ := changeMatrix_surj e x
  obtain rfl : changeMatrix c b = y :=
    mul_left_cancel ((changeMatrix_mul e c b).trans he)
  rw [mem_glInt] at hy
  exact ⟨c, fun _ _ h => mem_par.mp hx h, fun j k => hy.1 k j, fun j k => hy.2 k j⟩

end

/-! ## Normalizing a flag representative -/

lemma flag_normal_form {w : Fin n → α} (hw : Monotone w) (g : Gn n K) :
    ∃ x ∈ Gn.N n K, ∃ p, ∃ y ∈ par K w,
      g = x * Gn.perm K p * y := by
  obtain ⟨x, hx, y, hy, u, p, rfl⟩ := Gn.bruhat g
  let v : Fin n → Kˣ := u ∘ p
  have e : Gn.diag u * Gn.perm K p = Gn.perm K p * Gn.diag v := by
    apply Units.ext
    ext i j
    rw [Units.val_mul, Units.val_mul, Gn.val_diag, Gn.val_diag, diagonal_mul, mul_diagonal,
      Gn.perm_apply]
    split
    · subst i
      rw [mul_one, one_mul]
      rfl
    · rw [mul_zero, zero_mul]
  refine ⟨x, hx, p, _, (par K w).mul_mem (diag_mem_levi v).1 (N_le_par hw hy), ?_⟩
  rw [mul_assoc x _ (Gn.perm K p), e, ← mul_assoc x _ (Gn.diag v), mul_assoc]

/-! ## Character on a Levi subgroup -/

section

variable {R S : Type} [CommRing R] [CommRing S]

/-- The block of `A` at weight `k`. -/
def atWeight (w : Fin n → ℕ) (A : Mat n n R) (k : ℕ) :
    Matrix {i // w i = k} {i // w i = k} R :=
  A.submatrix Subtype.val Subtype.val

lemma atWeight_mul {w : Fin n → ℕ} {g : Gn n R}
    (hg : g ∈ levi R w) (B : Mat n n R) (k : ℕ) :
    atWeight w (g.val * B) k = atWeight w g.val k * atWeight w B k := by
  ext i j
  rw [atWeight, submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro l hl
    have h : w i ≠ w l := fun he => hl ⟨⟨l, he.symm.trans i.2⟩, rfl⟩
    rw [mem_levi.mp hg h, zero_mul]
  · intro
    rfl

/-- Block-determinant character, multiplicative on the Levi of weight `w`. -/
def charOne (w : Fin n → ℕ) (A : Mat n n R) : R :=
  ∏ k ∈ Finset.univ.image w, (atWeight w A k).det ^ k

lemma charOne_mul {w : Fin n → ℕ} {g : Gn n R}
    (hg : g ∈ levi R w) (B : Mat n n R) :
    charOne w (g.val * B) = charOne w g.val * charOne w B := by
  simp only [charOne, atWeight_mul hg, det_mul, mul_pow, Finset.prod_mul_distrib]

lemma charOne_of_upper (w : Fin n → ℕ) {A : Mat n n R}
    (h : A.BlockTriangular id) :
    charOne w A = ∏ i, (A i i) ^ w i := by
  refine Eq.trans ?_ (Finset.prod_fiberwise_of_maps_to
    (g := w) (t := Finset.univ.image w) (fun i hi => Finset.mem_image_of_mem w hi) _)
  unfold charOne
  refine Finset.prod_congr rfl fun k _ => ?_
  have h' : (atWeight w A k).BlockTriangular id := fun _ _ hij => h hij
  rw [det_of_isUpperTriangular h', ← Finset.prod_pow,
    Finset.prod_subtype _ (p := fun i => w i = k) (by simp)]
  exact Finset.prod_congr rfl fun i _ => congrArg (fun e : ℕ => (A i i) ^ e) i.2.symm

lemma charOne_one (w : Fin n → ℕ) : charOne w (1 : Mat n n R) = 1 := by
  simp [charOne_of_upper w blockTriangular_one]

lemma charOne_diag (w : Fin n → ℕ) (u : Fin n → Rˣ) :
    charOne w (Gn.diag u).val = ∏ i, (u i).val ^ w i := by
  simp [charOne_of_upper w (blockTriangular_diagonal _)]

lemma charOne_transpose (w : Fin n → ℕ) (A : Mat n n R) :
    charOne w Aᵀ = charOne w A := by
  unfold charOne
  exact Finset.prod_congr rfl fun k _ => congrArg (· ^ k) (det_transpose (atWeight w A k))

lemma map_charOne (f : R →+* S) (w : Fin n → ℕ) (A : Mat n n R) :
    f (charOne w A) = charOne w (A.map f) := by
  simp only [charOne, map_prod, map_pow, RingHom.map_det]
  rfl

end

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_InvariantTheory_TensorCoordinates
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary tensor coordinate calculations

Preliminaries for the tensor certificate proof.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix Module OAI.LinearAlgebra.GeneralLinear OAI.NumberTheory.Transcendence.MatrixApprox

variable {ι : Type}

abbrev Matrices (n : ι → ℕ) (R : Type) := ∀ i, Mat (n i) (n i) R

abbrev GLs (n : ι → ℕ) (R : Type) [CommRing R] := ∀ i, Gn (n i) R

variable {n : ι → ℕ}

variable {R S : Type} [CommRing R] [CommRing S]

def mats : GLs n R →* Matrices n R :=
  MonoidHom.piMap fun _ => Units.coeHom _

def permG (R : Type) [CommRing R] : Perms n →* GLs n R :=
  MonoidHom.piMap fun _ => Gn.perm R

lemma permG_apply (p : Perms n) (i : ι) : permG R p i = Gn.perm R (p i) := rfl

def mapG (f : R →+* S) : GLs n R →* GLs n S :=
  MonoidHom.piMap fun _ => Gn.map f

def diagG (u : Cell n → Rˣ) : GLs n R :=
  fun i => Gn.diag (slot u i)

def trG (g : GLs n R) : GLs n R :=
  fun i => Gn.tinv ((g i)⁻¹)

lemma trG_val (g : GLs n R) (i : ι) : (trG g i).val = (g i).valᵀ := rfl

def subgroups (H : ∀ i, Subgroup (Gn (n i) R)) : Subgroup (GLs n R) :=
  (Subgroup.pi Set.univ H).copy {g | ∀ i, g i ∈ H i} (by ext; simp [Subgroup.mem_pi])

section
variable {α : Type} [LinearOrder α]

def Par (R : Type) [CommRing R] (w : Cell n → α) : Subgroup (GLs n R) :=
  subgroups fun i => par R (slot w i)

def Levi (R : Type) [CommRing R] (w : Cell n → α) : Subgroup (GLs n R) :=
  subgroups fun i => levi R (slot w i)

variable {w : Cell n → α} {g : GLs n R}

lemma Levi_le_Par : Levi R w ≤ Par R w := fun _ h i => (h i).1

lemma diagG_mem_Levi (u : Cell n → Rˣ) : diagG u ∈ Levi R w :=
  fun _ => diag_mem_levi _

lemma trG_mem_Levi (hg : g ∈ Levi R w) : trG g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ h => mem_levi.mp (hg i) h.symm

lemma mapG_mem_Par (hg : g ∈ Par R w) (f : R →+* S) :
    mapG f g ∈ Par S w := fun i => map_mem_par (hg i) f

lemma mapG_mem_Levi (hg : g ∈ Levi R w) (f : R →+* S) :
    mapG f g ∈ Levi S w := fun i => map_mem_levi (hg i) f

lemma mem_Levi_of_mapG (f : R →+* S) (hf : Function.Injective f)
    (hg : mapG f g ∈ Levi S w) : g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ h => hf ((mem_levi.mp (hg i) h).trans (map_zero f).symm)

end

variable [Fintype ι]

/-! ## Weights -/

/-! ## Character -/

def character (w : Cell n → ℕ) (g : GLs n R) : R :=
  ∏ i, charOne (slot w i) (g i).val

section
variable {w : Cell n → ℕ} {g : GLs n R}

lemma character_mul (hg : g ∈ Levi R w) (h : GLs n R) :
    character w (g * h) = character w g * character w h := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => charOne_mul (hg i) _

lemma character_one (w : Cell n → ℕ) : character w (1 : GLs n R) = 1 := by
  simp [character, charOne_one]

lemma character_isUnit (hg : g ∈ Levi R w) : IsUnit (character w g) := by
  rw [isUnit_iff_exists_inv]
  exact ⟨_, by rw [← character_mul hg g⁻¹, mul_inv_cancel, character_one]⟩

lemma map_character (f : R →+* S) (w : Cell n → ℕ) (g : GLs n R) :
    f (character w g) = character w (mapG f g) := by
  simp only [character, map_prod, map_charOne]
  rfl

lemma character_trG (w : Cell n → ℕ) (g : GLs n R) :
    character w (trG g) = character w g := by
  simp [character, trG_val, charOne_transpose]

lemma character_diagG (w : Cell n → ℕ) (u : Cell n → Rˣ) :
    character w (diagG u) = ∏ a, (u a).val ^ w a := by
  simp only [character, diagG, charOne_diag, Fintype.prod_sigma]
  rfl

end

/-! ## Group action on tensors -/

def kron (g : GLs n R) : Matrix (Tup n) (Tup n) R := piKronecker (mats g)

lemma kron_apply (g : GLs n R) (j k : Tup n) :
    kron g j k = ∏ i, g i (j i) (k i) := rfl

lemma kron_mapG (f : R →+* S) (g : GLs n R) :
    kron (mapG f g) = (kron g).map f :=
  piKronecker_map (mats g) f

lemma kron_Par_ne {A : Type} [LinearOrder A] {w : Cell n → A} {g : GLs n R}
    (hg : g ∈ Par R w) {j k : Tup n} (h : kron g j k ≠ 0) (i : ι) :
    w ⟨i, j i⟩ ≤ w ⟨i, k i⟩ :=
  le_of_not_gt fun hn => h (Finset.prod_eq_zero (Finset.mem_univ i) (mem_par.mp (hg i) hn))

lemma wt_le_Par {w : Weight n} {g : GLs n R} (hg : g ∈ Par R w)
    {j k : Tup n} (h : kron g j k ≠ 0) :
    wt w j ≤ wt w k := Finset.sum_le_sum fun i _ => kron_Par_ne hg h i

lemma kron_diagG (u : Cell n → Rˣ) :
    kron (diagG u) = diagonal (wtProd (fun a => (u a).val)) :=
  piKronecker_diagonal (slot (fun a => (u a).val))

lemma kron_one : kron (1 : GLs n R) = 1 := piKronecker_one

section

variable [DecidableEq ι]

lemma kron_mul (g h : GLs n R) : kron (g * h) = kron g * kron h :=
  piKronecker_mul (mats g) (mats h)

/-- Coordinate change of basis. -/
def act (x : Tup n → R) (g : GLs n R) : Tup n → R :=
  x ᵥ* kron g

lemma act_apply (x : Tup n → R) (g : GLs n R) (k : Tup n) :
    act x g k = ∑ j, x j * kron g j k := rfl

lemma act_one (x : Tup n → R) : act x 1 = x := by simp [act, kron_one]

lemma act_mul (x : Tup n → R) (g h : GLs n R) :
    act x (g * h) = act (act x g) h := by rw [act, act, act, kron_mul, vecMul_vecMul]

lemma act_ne {x : Tup n → R} (hx : x ≠ 0) (g : GLs n R) : act x g ≠ 0 := by
  intro hn
  apply hx
  rw [← act_one x, ← mul_inv_cancel g, act_mul, hn, act, zero_vecMul]

lemma comp_act (f : R →+* S) (x : Tup n → R) (g : GLs n R) :
    f ∘ act x g = act (f ∘ x) (mapG f g) := by
  funext j
  simp only [Function.comp_apply, act, kron_mapG, RingHom.map_vecMul]

lemma act_diagG (x : Tup n → R) (u : Cell n → Rˣ) (j : Tup n) :
    act x (diagG u) j = x j * wtProd (fun a => (u a).val) j := by
  rw [act, kron_diagG, vecMul_diagonal]

lemma act_smul (c : R) (x : Tup n → R) (g : GLs n R) :
    act (c • x) g = c • act x g := smul_vecMul ..

lemma act_permG (x : Tup n → R) (p : Perms n) (k : Tup n) :
    act x (permG R p) k = x (permTup p k) := by
  rw [act_apply]
  have (j : Tup n) : kron (permG R p) j k = if j = permTup p k then 1 else 0 := by
    simp only [kron_apply, permG_apply, Gn.perm_apply, Fintype.prod_ite_zero,
      Finset.prod_const_one, funext_iff]
    rfl
  simp [this]

lemma lower_act_Par {w : Weight n} {x : Tup n → R} {r : ℚ} {g : GLs n R}
    (hg : g ∈ Par R w)
    (h : ∀ j, x j ≠ 0 → r ≤ wt w j)
    (k : Tup n) (hne : act x g k ≠ 0) : r ≤ wt w k := by
  rw [act_apply] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact (h j (left_ne_zero_of_mul hj)).trans (wt_le_Par hg (right_ne_zero_of_mul hj))

end

/-! ## Coordinate-free bridge -/

section

variable {K : Type} [Field K] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

variable (e : ∀ i, Basis (Fin (n i)) K (E i))

lemma act_coords [DecidableEq ι] (t : MultilinearMap K E K)
    (b : ∀ i, Basis (Fin (n i)) K (E i)) :
    act (coords e t) (fun i => changeMatrix (e i) (b i)) = coords b t := by
  funext k
  symm
  have h := t.map_sum (fun i j => (e i).repr (b i (k i)) j • e i j)
  simp only [Basis.sum_repr, MultilinearMap.map_smul_univ, smul_eq_mul] at h
  rw [coords, h, act_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end

/-! ## Tensor powers -/

open OAI.NumberTheory.Transcendence.TPower

section
variable {J A : Type} [CommMonoid A]

/-- Monomials (words) of length m in x, as a pure tensor. -/
def monos (m : ℕ) (x : J → A) : (Fin m → J) → A :=
  piKVec (fun _ => x)

lemma monos_apply (m : ℕ) (x : J → A) (w : Fin m → J) :
    monos m x w = ∏ l, x (w l) := rfl

lemma monos_vecMul [Fintype J] (m : ℕ) (x : J → R) (B : Matrix J J R) :
    monos m (x ᵥ* B) = monos m x ᵥ* tmat (Fin m) B :=
  (piKronecker_vecMul (fun _ => x) (fun _ => B)).symm

lemma monos_smul (m : ℕ) (c : R) (x : J → R) :
    monos m (c • x) = c ^ m • monos m x := by
  simpa only [monos, Fintype.card_fin] using piKVec_smul_const c (fun _ : Fin m => x)

end

variable {m : ℕ}

lemma monos_wtProd {A : Type} [CommMonoid A] (d : Cell n → A) (w : Word n m) :
    monos m (wtProd d) w = ∏ a, d a ^ counts w a := by
  simp only [monos_apply, wtProd_count, counts]
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]

lemma tmat_kron_diagG (d : Cell n → Rˣ) (m : ℕ) :
    tmat (Fin m) (kron (diagG d)) = diagonal (fun w => ∏ a, (d a).val ^ counts w a) := by
  rw [kron_diagG, tmat_diagonal]
  exact congrArg diagonal (funext (monos_wtProd _))

lemma monos_act [DecidableEq ι] (m : ℕ) (x : Tup n → R) (g : GLs n R) :
    monos m (act x g) = monos m x ᵥ* tmat (Fin m) (kron g) :=
  monos_vecMul ..

/-! ## Passing to associated graded -/

section

variable {v : Weight n} {g g' : GLs n R}

lemma kron_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    {j k : Tup n} (hle : wt v k ≤ wt v j) :
    kron g j k = kron g' j k := by
  by_cases h : ∀ i, v ⟨i, j i⟩ ≤ v ⟨i, k i⟩
  · have eqs := (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).mp
      (le_antisymm (Finset.sum_le_sum fun i _ => h i) hle)
    exact Finset.prod_congr rfl fun i hi => he i _ _ (eqs i hi)
  · have aux {g} (hg : g ∈ Par R v) : kron g j k = 0 :=
      by_contra fun hn => h (kron_Par_ne hg hn)
    rw [aux hg, aux hg']

variable [DecidableEq ι] {x : Tup n → R}

lemma act_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    {k : Tup n} (hle : ∀ j, x j ≠ 0 → wt v k ≤ wt v j) :
    act x g k = act x g' k := by
  rw [act_apply, act_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : x j = 0
  · simp [h]
  rw [kron_congr_blocks hg hg' he (hle j h)]

lemma monos_act_congr_blocks
    (hg : g ∈ Par R v) (hg' : g' ∈ Par R v)
    (he : ∀ i j k, slot v i j = slot v i k → g i j k = g' i j k)
    (hle : ∀ j, x j ≠ 0 → v ⬝ᵥ v ≤ wt v j)
    {w : Word n m} (hw : ∀ a, (counts w a : ℚ) = m * v a) :
    monos m (act x g) w = monos m (act x g') w := by
  by_cases h : ∀ l, v ⬝ᵥ v ≤ wt v (w l)
  · have hc : ∑ l, mark (w l) = (m : ℚ) • v :=
      (counts_cast w).symm.trans (funext hw)
    have eq : ∑ _l : Fin m, v ⬝ᵥ v = ∑ l, wt v (w l) := by
      simp [← dotProduct_mark, ← dotProduct_sum, hc, dotProduct_smul]
    have eqs := (Finset.sum_eq_sum_iff_of_le (fun l _ => h l)).mp eq
    exact Finset.prod_congr rfl fun l hl => act_congr_blocks hg hg' he fun j hj =>
      (eqs l hl).ge.trans (hle j hj)
  · obtain ⟨l, hl⟩ := not_forall.mp h
    have aux {g} (hg : g ∈ Par R v) : monos m (act x g) w = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (by_contra fun hn =>
        hl (lower_act_Par hg hle (w l) hn))
    rw [aux hg, aux hg']

end

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_InvariantTheory_StatePolytope
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational nearest point on a state polytope

A nonempty finite family of rational vectors has a rational convex combination
closest to zero. We first use the ordinary Euclidean projection theorem and
then transfer complementary slackness to ℚ. This gives a weight optimization
lemma for tensors in fixed coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Module Filter Topology
open scoped RealInnerProductSpace

section

/-! ## Scaling weights -/

variable {ι : Type} {n : ι → ℕ}

namespace Scale

variable {w : Weight n} {m : ℕ} {c : Cell n → ℕ} (h : Scale w m c)
include h

lemma levi_to_weight {R : Type} [CommRing R] {g : GLs n R}
    (hg : g ∈ Levi R c) : g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ ne => mem_levi.mp (hg i) (h.eq_iff.not.mpr ne)

end Scale

/-! ## Best weight in fixed coordinates -/

variable [Fintype ι]

variable {s : Set (Tup n)} {v w : Weight n}

/-! ## Tensors -/

variable {R S : Type} [CommRing R] [CommRing S] {x : Tup n → R}

open Function (support)

variable [DecidableEq ι]

lemma Feasible.act_Par (h : Feasible (support x) w)
    {g : GLs n R} (hg : g ∈ Par R w) :
    Feasible (support (act x g)) w :=
  lower_act_Par hg h

lemma Feasible.permute (h : Feasible (support x) w) (p : Perms n) :
    Feasible (support (act x (permG R p))) (w ∘ permCell p) := by
  intro j hj
  rw [score_perm, wt_perm]
  apply h
  change x _ ≠ 0
  rwa [← act_permG x]

end
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_InvariantTheory_OptimalWeight
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Optimal weight

We optimize over all bases, geometrically. There are only finitely many
possible supports; we already know how to optimize in fixed coordinates.
As at a fixed support, the optimizer is essentially unique (Kempf):
using a common basis adapted to both flags, furnished by Bruhat decomposition,
we return to fixed coordinates. In particular we can descend the optimizer
to the ground field by a trace argument.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open OAI.LinearAlgebra.GeneralLinear Matrix
open Function (support)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {K L : Type} [Field K] [Field L]

@[expose] def Bound (x : Tup n → K) (r : ℚ) : Prop :=
  ∀ (L : Type) [Field L] (f : K →+* L) (g : GLs n L) (w : Weight n),
    Feasible (support (act (f ∘ x) g)) w → score w ≤ r

/-- A weight maximizing `score` among all feasible weights in all bases.
The tensor `x` is written in a maximizing basis. -/
structure Optimal (x : Tup n → K) (w : Weight n) : Prop where
  ne : x ≠ 0
  feasible : Feasible (support x) w
  bound : Bound x (score w)

variable {x : Tup n → K} {w : Weight n}

lemma Bound.comp {r : ℚ} (h : Bound x r) (f : K →+* L) :
    Bound (f ∘ x) r :=
  fun _ _ f' => h _ (f'.comp f)

lemma Bound.after_act {r : ℚ} (h : Bound x r) (g : GLs n K) :
    Bound (act x g) r := by
  intro L _ f g' w hw
  rw [comp_act, ← act_mul] at hw
  exact h _ _ _ _ hw

omit [Fintype ι] [DecidableEq ι] in
lemma comp_ne (hx : x ≠ 0) (f : K →+* L) : f ∘ x ≠ 0 :=
  fun h => hx (funext fun j => (map_eq_zero f).mp (congrFun h j))

namespace Optimal

lemma comp (h : Optimal x w) (f : K →+* L) :
    Optimal (f ∘ x) w :=
  ⟨comp_ne h.ne f, h.feasible.comp f, h.bound.comp f⟩

lemma act_Par (h : Optimal x w) {g : GLs n K} (hg : g ∈ Par K w) :
    Optimal (act x g) w :=
  ⟨act_ne h.ne _, h.feasible.act_Par hg, h.bound.after_act _⟩

lemma centered (h : Optimal x w) : Centered (support x) w := by
  apply h.feasible.centered (Function.support_nonempty_iff.mpr h.ne)
  intro v hv
  apply h.bound _ (RingHom.id K) 1
  rw [act_one]
  exact hv

lemma permute (h : Optimal x w) (p : Perms n) :
    Optimal (act x (permG K p)) (w ∘ permCell p) :=
  ⟨act_ne h.ne _, h.feasible.permute p,
    by rw [score_perm]; exact h.bound.after_act _⟩

end Optimal

omit [Fintype ι] [DecidableEq ι] in
lemma flag_decomp (hw : Increasing w) (g : GLs n K) :
    ∃ a : GLs n K, (∀ i, a i ∈ Gn.N _ K) ∧
      ∃ p, ∃ b ∈ Par K w, g = a * permG K p * b := by
  choose a ha p b hb e using fun i => flag_normal_form (hw i) (g i)
  exact ⟨a, ha, p, b, hb, funext e⟩

lemma undo_Par {g b : GLs n K} (hb : b ∈ Par K w)
    (h : Feasible (support (act x (g * b))) w) :
    Feasible (support (act x g)) w := by
  have := h.act_Par ((Par K w).inv_mem hb)
  rwa [← act_mul, mul_inv_cancel_right] at this

/-- Uniqueness of optimal flag (in the form needed here). -/
lemma Optimal.unique (h : Optimal x w) (hw : Increasing w) {g : GLs n K}
    (h' : Feasible (support (act x g)) w) : g ∈ Par K w := by
  obtain ⟨a, ha, p, b, hb, rfl⟩ := flag_decomp hw g
  have hpa : a ∈ Par K w := fun i => N_le_par (hw i) (ha i)
  have hop := (h.act_Par hpa).permute p
  rw [← act_mul] at hop
  have he := (undo_Par hb h').eq_centered hop.centered (score_perm w p).le
  refine (Par K w).mul_mem ((Par K w).mul_mem hpa ?_) hb
  refine fun i => mem_par.mpr fun j k hjk => ?_
  rw [permG_apply, Gn.perm_apply, ite_eq_right]
  rintro rfl
  exact hjk.ne (congrFun he ⟨i, k⟩)

lemma optimal_sum {I : Type} [Fintype I] [Nonempty I]
    (hw : Increasing w) (a : I → GLs n K)
    (ha : ∀ j, Optimal (act x (a j)) w) {g : GLs n K}
    (he : ∀ i, (g i).val = ∑ j, (a j i).val) :
    Optimal (act x g) w := by
  inhabit I
  have rel (j : I) : (a default)⁻¹ * a j ∈ Par K w := by
    apply (ha default).unique hw
    rw [← act_mul, mul_inv_cancel_left]
    exact (ha j).feasible
  rw [← mul_inv_cancel_left (a default) g, act_mul]
  apply (ha default).act_Par
  refine fun i => mem_par.mpr fun k l hkl => ?_
  rw [Pi.mul_apply, Units.val_mul, he, Matrix.mul_sum, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun j _ => mem_par.mp (rel j i) hkl

/-! ## Finite-extension witness -/

lemma comp_act_alg {R S : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (g : GLs n R) :
    f.toRingHom ∘ act (algebraMap K R ∘ x) g =
    act (algebraMap K S ∘ x) (mapG f.toRingHom g) := by
  have : f.toRingHom ∘ (algebraMap K R ∘ x) = algebraMap K S ∘ x :=
    funext fun _ => f.commutes _
  rw [comp_act, this]

omit [DecidableEq ι] in
lemma finite_model [Algebra K L] (g : GLs n L) :
    ∃ A : Subalgebra K L, Algebra.FiniteType K A ∧
      ∃ a : GLs n A, mapG A.val.toRingHom a = g := by
  let entries (g : GLs n L) (t : Σ i, Fin (n i) × Fin (n i)) := g t.1 t.2.1 t.2.2
  let A := Algebra.adjoin K (Set.range (entries g) ∪ Set.range (entries g⁻¹))
  refine ⟨A, A.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr
    ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩), ?_⟩
  choose a ha using fun i =>
    (mem_range_gn_map A.val.toRingHom Subtype.val_injective (g i)).mpr
      ⟨fun j k => ⟨⟨_, Algebra.subset_adjoin (.inl ⟨⟨i, j, k⟩, rfl⟩)⟩, rfl⟩,
       fun j k => ⟨⟨_, Algebra.subset_adjoin (.inr ⟨⟨i, j, k⟩, rfl⟩)⟩, rfl⟩⟩
  exact ⟨a, funext ha⟩

lemma finite_witness (f : K →+* L) (g : GLs n L)
    (h : Feasible (support (act (f ∘ x) g)) w) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (b : GLs n E), Feasible (support (act (algebraMap K E ∘ x) b)) w := by
  let := f.toAlgebra
  obtain ⟨A, hA, a, rfl⟩ := finite_model (K := K) g
  have ha : Feasible (support (act (algebraMap K A ∘ x) a)) w := by
    apply Feasible.of_comp A.val.toRingHom Subtype.val_injective
    rw [comp_act_alg]
    exact h
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  let q := Ideal.Quotient.mkₐ K M
  refine ⟨A ⧸ M, inferInstance, inferInstance,
    finite_of_finite_type_of_isJacobsonRing K _, mapG q.toRingHom a, ?_⟩
  rw [← comp_act_alg]
  exact ha.comp _

lemma exists_bound_witness (hx : x ≠ 0) :
    ∃ w : Weight n, Increasing w ∧ Bound x (score w) ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (b : GLs n E), Feasible (support (act (algebraMap K E ∘ x) b)) w := by
  let S : Set (Set (Tup n)) :=
    {s | ∃ (L : Type) (_ : Field L) (f : K →+* L) (g : GLs n L), support (act (f ∘ x) g) = s}
  obtain ⟨_, ⟨L, _, f, g, rfl⟩, w, hw, hmax⟩ := exists_max_feasible S
    ⟨_, K, inferInstance, RingHom.id K, 1, rfl⟩ (by
      rintro _ ⟨L, _, f, g, rfl⟩
      exact Function.support_nonempty_iff.mpr (act_ne (comp_ne hx f) g))
  let p : Perms n := fun i => Tuple.sort (slot w i)
  have hop := hw.permute p
  rw [← act_mul] at hop
  refine ⟨w ∘ permCell p, fun i => Tuple.monotone_sort (slot w i), ?_,
    finite_witness f _ hop⟩
  rw [score_perm]
  exact fun L' _ f' g' => hmax _ ⟨L', _, f', g', rfl⟩

/-! ## Descent -/

variable [CharZero K] {E : Type} [Field E] [Algebra K E] [FiniteDimensional K E]

/-- Taking trace of an echelon representative leaves it invertible. -/
lemma descent_sum (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    {m : ℕ} {a : Gn m E} (ha : a ∈ Gn.N m E) (p : Equiv.Perm (Fin m)) :
    ∃ g : Gn m K, (Gn.map (algebraMap K L) g).val =
      ∑ σ : E →ₐ[K] L, (Gn.map σ.toRingHom (a * Gn.perm E p)).val := by
  let B := a.val.map (Algebra.trace K E)
  rw [Gn.mem_N] at ha
  have ht : B.BlockTriangular id := by
    intro i j (h : j < i)
    simp [B, ha h.le, Matrix.one_apply_ne h.ne']
  have hu : IsUnit B := by
    rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular ht, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _
    rw [show B i i = Algebra.trace K E (a i i) from rfl, ha le_rfl, Matrix.one_apply_eq,
      ← map_one (algebraMap K E), Algebra.trace_algebraMap, nsmul_one]
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let b := hu.unit
  have e : (Gn.map (algebraMap K L) b).val = ∑ σ : E →ₐ[K] L, (Gn.map σ.toRingHom a).val := by
    ext i j
    rw [Matrix.sum_apply]
    exact trace_eq_sum_embeddings L (x := a i j)
  exact ⟨b * Gn.perm K p, by simp only [map_mul, Gn.map_perm, Units.val_mul, e, Matrix.sum_mul]⟩

lemma descent_optimal (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (hx : x ≠ 0) (hw : Increasing w) (hb : Bound x (score w))
    (g : GLs n E)
    (h : Feasible (support (act (algebraMap K E ∘ x) g)) w) :
    ∃ g : GLs n K, Optimal (act x g) w := by
  obtain ⟨a, ha, p, b, hbp, rfl⟩ := flag_decomp hw g
  let c := a * permG E p
  have hc : Optimal (act (algebraMap K E ∘ x) c) w :=
    ⟨act_ne (comp_ne hx _) _, undo_Par hbp h, (hb.comp _).after_act _⟩
  have conjugate (σ : E →ₐ[K] L) :
      Optimal (act (algebraMap K L ∘ x) (mapG σ.toRingHom c)) w := by
    rw [← comp_act_alg]
    exact hc.comp _
  choose g hg using fun i => descent_sum (K := K) L (ha i) (p i)
  refine ⟨g, act_ne hx _, ?_, hb.after_act _⟩
  apply Feasible.of_comp (algebraMap K L) (algebraMap K L).injective
  rw [comp_act]
  have : Nonempty (E →ₐ[K] L) := ⟨IsAlgClosed.lift⟩
  exact (optimal_sum hw _ conjugate hg).feasible

theorem exists_optimal (hx : x ≠ 0) :
    ∃ w, Increasing w ∧ ∃ g : GLs n K, Optimal (act x g) w := by
  obtain ⟨w, hw, hb, E, _, _, _, g, hg⟩ := exists_bound_witness hx
  exact ⟨w, hw, descent_optimal (AlgebraicClosure K) hx hw hb g hg⟩

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_InvariantTheory_Separation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor invariant separates from zero

Consider the orbit of a row vector (over a characteristic zero field)
under a transpose-stable monoid of rational matrices.
Suppose no valuative degeneration of the orbit to zero exists:
consider the algebra of all functions on the monoid, over the field;
under an algebra homomorphism from it to a valued field extending
the trivially valued field, the orbit coordinates can't all map into
the maximal ideal of the valuation ring.
Then an invariant rational functional applied to some positive tensor
power of the vector is nonzero.

We first use the valuative characterization of closure, in an elementary
form. This gives a positive-degree tensor-power expression, a priori
inhomogeneous and non-invariant, that evaluates identically one on the orbit.
A variant of Reynolds averaging finishes the argument. Here is how this
latter part works:

* Work in the function space on the monoid with values in the field.
  Call a rational subspace good if shift-stable and avoiding the constant
  one.
* Consider one positive-degree term, i.e. a rational tensor coefficient
  vector evaluated on the orbit (and scaled by some fixed scalar).
  Suppose invariant tensors contribute the zero function. Then (`enlarge`)
  adjoining all those functions (varying the coefficient vector while
  fixing the degree and scalar) to any good subspace leaves a good
  subspace. Otherwise consider the vectors giving the function one modulo
  the subspace. The orthogonally distinguished point of this affine space
  is invariant: matrices act on this affine space, and by transpose
  stability also preserve orthogonality to its direction.
* This would imply any finite sum of such terms can be absorbed by a good
  subspace, impossible since one is such a sum.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Matrix OAI.NumberTheory.Transcendence.TPower

/-! ## Valuative closure -/

variable {K R I : Type} [Field K] [CommRing R]

section

variable (K) [Algebra K R]

def positiveSpan (y : I → R) : Submodule K R :=
  Submodule.span K {r | ∃ m : ℕ, 0 < m ∧ ∃ w, monos m y w = r}

variable {K}

lemma positiveSpan_mul {y : I → R} {a : R} (ha : a ∈ Algebra.adjoin K (Set.range y)) :
    ∀ b ∈ positiveSpan K y, a * b ∈ positiveSpan K y := by
  let W := positiveSpan K y
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    intro b hb
    induction hb using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨m, -, w, rfl⟩ := h
      exact Submodule.subset_span ⟨m + 1, Nat.succ_pos _, Fin.cons i w,
        by simp [monos_apply, Fin.prod_univ_succ]⟩
    | zero => rw [mul_zero]; exact W.zero_mem
    | add _ _ _ _ h h' => rw [mul_add]; exact W.add_mem h h'
    | smul _ _ _ h => rw [mul_smul_comm]; exact W.smul_mem _ h
  | algebraMap => intro b hb; rw [← Algebra.smul_def]; exact W.smul_mem _ hb
  | add x z _ _ h k => intro b hb; rw [add_mul]; exact W.add_mem (h b hb) (k b hb)
  | mul x z _ _ h k => intro b hb; rw [mul_assoc]; exact h _ (k b hb)

lemma one_mem_positiveSpan {y : I → R} (h : NoZeroLimit K y) :
    1 ∈ positiveSpan K y := by
  by_contra hn
  let A := Algebra.adjoin K (Set.range y)
  let W := positiveSpan K y
  let q : Ideal A :=
    { carrier := {r | r.val ∈ W}
      add_mem' := fun ha hb => W.add_mem ha hb
      zero_mem' := W.zero_mem
      smul_mem' := fun a _ hb => positiveSpan_mul a.prop _ hb }
  have : 1 ∉ q := hn
  obtain ⟨p, hp, hle⟩ := q.exists_le_maximal (fun eq => this (eq.symm ▸ Submodule.mem_top))
  obtain ⟨L, _, φ, O, mem, lt⟩ := valuation_center A.val.toRingHom Subtype.val_injective p
  refine h L φ O (fun x => mem (algebraMap K A x)) fun i =>
    lt ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ (hle ?_)
  exact (show y i ∈ W from Submodule.subset_span
    ⟨1, one_pos, fun _ => i, by simp [monos_apply]⟩)

end

/-! ## Reynolds averaging -/

variable [CharZero K] {G : Type} [Monoid G]

variable [Fintype I]

def expr (y : G → I → K) (m : ℕ) (c : K) :
    ((Fin m → I) → ℚ) →ₗ[ℚ] (G → K) where
  toFun a g := c * (monos m (y g) ⬝ᵥ (Rat.castHom K ∘ a))
  map_add' a b := by
    have : Rat.castHom K ∘ (a + b) = Rat.castHom K ∘ a + Rat.castHom K ∘ b :=
      funext fun _ => map_add _ _ _
    funext
    simp only [this, Pi.add_apply, dotProduct_add, mul_add]
  map_smul' r a := by
    have : Rat.castHom K ∘ (r • a) = r • (Rat.castHom K ∘ a) :=
      funext fun _ => map_rat_smul _ _ _
    funext
    simp only [this, Pi.smul_apply, RingHom.id_apply, dotProduct_smul, mul_smul_comm]

omit [Monoid G] in
lemma expr_single (y : G → I → K) (m : ℕ) (c : K) [DecidableEq I] (w : Fin m → I) :
    expr y m c (Pi.single w 1) = c • monos m (Function.swap y) w := by
  have : Rat.castHom K ∘ Pi.single w 1 = Pi.single w 1 := by
    funext x
    by_cases h : x = w <;> simp [h]
  funext g
  change c * (_ ⬝ᵥ _) = c * _
  rw [this, dotProduct_single, mul_one, monos_apply, monos_apply, Finset.prod_apply]

lemma expr_shift (y : G → I → K) (A : G → Matrix I I ℚ)
    (hy : ∀ g h, y (g * h) = y g ᵥ* (A h).map (Rat.castHom K))
    (m : ℕ) (c : K) (h : G) (a : (Fin m → I) → ℚ) :
    shift h (expr y m c a) = expr y m c (tmat (Fin m) (A h) *ᵥ a) := by
  let f := Rat.castHom K
  let B := tmat (Fin m) (A h)
  have : f ∘ (B *ᵥ a) = B.map f *ᵥ (f ∘ a) := funext (f.map_mulVec B a)
  funext g
  change c * (monos m (y (g * h)) ⬝ᵥ _) = c * (_ ⬝ᵥ (f ∘ (B *ᵥ a)))
  rw [hy, monos_vecMul, tmat_map, this, dotProduct_mulVec]

theorem exists_invariant (A : G → Matrix I I ℚ)
    (trans : ∀ g, ∃ h, A h = (A g)ᵀ)
    (y : G → I → K)
    (hy : ∀ g h, y (g * h) = y g ᵥ* (A h).map (Rat.castHom K))
    (hlim : NoZeroLimit K (Function.swap y)) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : (Fin m → I) → ℚ,
      (∀ g, tmat (Fin m) (A g) *ᵥ a = a) ∧
      monos m (y 1) ⬝ᵥ (Rat.castHom K ∘ a) ≠ 0 := by
  classical
  by_contra! hn
  suffices positiveSpan K (Function.swap y) ≤ absorbable K G from
    one_not_absorbable (this (one_mem_positiveSpan hlim))
  apply Submodule.span_le.mpr
  rintro _ ⟨m, hm, w, rfl⟩ c W hW
  refine ⟨W ⊔ (expr y m c).range, le_sup_left, ?_,
    Submodule.mem_sup_right ⟨_, expr_single y m c w⟩⟩
  refine enlarge _ ?_ _ (expr_shift y A hy m c) ?_ hW
  · intro g
    obtain ⟨h, e⟩ := trans g
    exact ⟨h, (congrArg _ e).trans (tmat_transpose ..)⟩
  · intro x hx
    funext g
    rw [← one_mul g]
    change shift g (expr y m c x) 1 = 0
    rw [expr_shift y A hy, hx]
    exact mul_eq_zero_of_right c (hn m hm x hx)

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_InvariantTheory_LeviInvariant
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separating invariant at optimal weight

Apply the separation criterion to a twist of the action of the Levi.
To test the valuative condition, use Cartan decomposition; the obstruction
to tending to zero under diagonal matrices will be convex hull membership
of the scaled twisting character in the residue field tensor's state
polytope, as ensured by optimality.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open OAI.LinearAlgebra.GeneralLinear Matrix
open OAI.NumberTheory.Transcendence.TPower

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {d : ℕ} {p : Cell n → ℕ}

section Valuation

variable {L : Type} [Field L] (O : ValuationSubring L)

omit [Fintype ι] in
lemma lift_integral (g : GLs n L) (hg : g ∈ Levi L p)
    (hi : ∀ i, g i ∈ glInt _ O) :
    ∃ a ∈ Levi O p, mapG O.subtype a = g := by
  choose a ha using hi
  have h : mapG O.subtype a = g := funext ha
  exact ⟨a, mem_Levi_of_mapG O.subtype Subtype.val_injective (h.symm ▸ hg), h⟩

omit [Fintype ι] in
lemma cartan_Levi (g : GLs n L) (hg : g ∈ Levi L p) :
    ∃ a ∈ Levi O p, ∃ b ∈ Levi O p, ∃ u,
      g = mapG O.subtype a * diagG u * mapG O.subtype b := by
  choose h hh k hk u e using fun i => cartan O (hg i)
  obtain ⟨a, ha, ea⟩ := lift_integral O (p := p) h (fun i => (hh i).1) (fun i => (hh i).2)
  obtain ⟨b, hb, eb⟩ := lift_integral O (p := p) k (fun i => (hk i).1) (fun i => (hk i).2)
  exact ⟨a, ha, b, hb, fun z => u z.1 z.2, by rw [ea, eb]; exact funext e⟩

lemma val_char {a : GLs n O} (ha : a ∈ Levi O p) :
    O.valuation (character p (mapG O.subtype a)) = 1 := by
  rw [← map_character]
  exact (O.valuation_eq_one_iff _).mp (character_isUnit ha)

variable {w : Weight n}

lemma weighted_word {m : ℕ} (hp : Scale w d p)
    {z : Word n m} (hz : Scale w m (counts z)) (c : L) (u : Cell n → Lˣ) :
    (∏ l, (c * wtProd (fun a => (u a).val) (z l))) ^ d =
      (c ^ d * character p (diagG u)) ^ m := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← monos_apply, monos_wtProd, character_diagG, mul_pow, mul_pow,
    ← pow_mul, ← pow_mul, mul_comm m d, ← Finset.prod_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← pow_mul', ← pow_mul', hz.mul_swap hp]

variable [DecidableEq ι]

lemma act_integral_small (x : Tup n → L) (hx : ∀ j, O.valuation (x j) < 1)
    (a : GLs n O) (k : Tup n) :
    O.valuation (act x (mapG O.subtype a) k) < 1 := by
  rw [act_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [map_mul, kron_mapG, Matrix.map_apply]
  have : O.valuation (O.subtype (kron a j k)) ≤ 1 := (O.valuation_le_one_iff _).mpr (kron a j k).2
  exact lt_of_le_of_lt (mul_le_of_le_one_right' this) (hx j)

lemma diag_nonsmall (hp : Scale w d p)
    (x : Tup n → O) (hx : Centered (Function.support (IsLocalRing.residue O ∘ x)) w)
    (u : Cell n → Lˣ) (c : L)
    (hc : O.valuation (c ^ d * character p (diagG u)) = 1) :
    ¬ ∀ j, O.valuation (c * act (O.subtype ∘ x) (diagG u) j) < 1 := by
  intro hn
  obtain ⟨m, z, hs, hz⟩ := hx
  have lt (l : Fin m) : O.valuation (c * wtProd (fun a => (u a).val) (z l)) < 1 := by
    have e : O.valuation (O.subtype (x (z l))) = 1 :=
      (O.valuation_eq_one_iff _).mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hs l))
    have := hn (z l)
    rwa [act_diagG, Function.comp_apply, mul_left_comm, map_mul, e, one_mul] at this
  have hlt : O.valuation ((c ^ d * character p (diagG u)) ^ m) < 1 := by
    rw [← weighted_word hp hz, map_pow, map_prod]
    refine pow_lt_one₀ zero_le ?_ hp.pos.ne'
    let l : Fin m := ⟨0, hz.pos⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right'
      (Finset.prod_le_one' (fun i _ => (lt i).le))) (lt l)
  rw [map_pow, hc, one_pow] at hlt
  exact lt_irrefl _ hlt

lemma levi_nonsmall (hp : Scale w d p)
    (x : Tup n → O) (hx : Optimal (IsLocalRing.residue O ∘ x) w)
    {g : GLs n L} (hg : g ∈ Levi L p) (c : L)
    (hc : c ^ d * character p g = 1) :
    ¬ ∀ j, O.valuation (c * act (O.subtype ∘ x) g j) < 1 := by
  intro hn
  obtain ⟨a, ha, b, hb, u, rfl⟩ := cartan_Levi O g hg
  have hc' : O.valuation (c ^ d * character p (diagG u)) = 1 := by
    have := congrArg O.valuation hc
    rwa [mul_assoc (mapG _ a), character_mul (mapG_mem_Levi ha O.subtype),
      character_mul (diagG_mem_Levi u), map_mul, map_mul, map_mul,
      val_char O ha, val_char O hb, one_mul, mul_one, map_one, ← map_mul] at this
  have hxa : Optimal (IsLocalRing.residue O ∘ act x a) w := by
    rw [comp_act]
    exact hx.act_Par (mapG_mem_Par (Levi_le_Par (hp.levi_to_weight ha)) _)
  apply diag_nonsmall O hp (act x a) hxa.centered u c hc'
  intro j
  rw [comp_act]
  have ht := act_integral_small O (c • act (O.subtype ∘ x)
    (mapG O.subtype a * diagG u * mapG O.subtype b)) hn b⁻¹ j
  rw [act_smul, ← act_mul, map_inv, mul_inv_cancel_right, act_mul] at ht
  exact ht

end Valuation

variable {K : Type} [Field K] {w : Weight n}

lemma noZeroLimit_twist [DecidableEq ι] {R : Type} [CommRing R] [Algebra K R]
    (hp : Scale w d p) {x : Tup n → K} (hx : Optimal x w)
    {g : GLs n R} (hg : g ∈ Levi R p) (c : R) (hc : c ^ d * character p g = 1) :
    NoZeroLimit K (c • act (algebraMap K R ∘ x) g) := by
  intro L _ φ O mem lt
  let f : K →+* O := (φ.comp (algebraMap K R)).codRestrict O mem
  apply levi_nonsmall O hp (f ∘ x) (hx.comp ((IsLocalRing.residue O).comp f))
    (mapG_mem_Levi hg φ) (φ c)
    (by rw [← map_character, ← map_pow, ← map_mul, hc, map_one])
  intro j
  have := lt j
  rw [Pi.smul_apply, smul_eq_mul, map_mul, ← Function.comp_apply (f := φ) (g := act _ _),
    comp_act] at this
  exact this

lemma noZeroLimit_family [DecidableEq ι] (hp : Scale w d p) {x : Tup n → K}
    (hx : Optimal x w)
    {I : Type} (g : I → GLs n K) (hg : ∀ i, g i ∈ Levi K p)
    (c : I → K) (hc : ∀ i, (c i) ^ d * character p (g i) = 1) :
    NoZeroLimit K (Function.swap (fun i => c i • act x (g i))) := by
  let e (i : I) := Pi.evalRingHom (fun _ => K) i
  let unpack (k : ℕ) : Gn k (I → K) ≃* (I → Gn k K) :=
    (Units.mapEquiv Matrix.piRingEquiv.toMulEquiv).trans MulEquiv.piUnits
  let G : GLs n (I → K) := fun j => (unpack _).symm (fun i => g i j)
  have hG : G ∈ Levi (I → K) p := fun j => mem_levi.mpr fun _ _ h =>
    funext fun i => mem_levi.mp (hg i j) h
  have hchar : c ^ d * character p G = 1 := by
    funext i
    change e i (_ * _) = 1
    rw [map_mul, map_pow, map_character]
    exact hc i
  have he : Function.swap (fun i => c i • act x (g i)) =
      c • act (algebraMap K (I → K) ∘ x) G := by
    funext j i
    change c i * _ = c i * _
    exact congrArg (c i * ·) (congrFun (comp_act (e i) (algebraMap K (I → K) ∘ x) G).symm j)
  rw [he]
  exact noZeroLimit_twist hp hx hG c hchar

/-! ## Rational points of twisted Levi -/

def twists (d : ℕ) (p : Cell n → ℕ) : Submonoid (ℚ × GLs n ℚ) where
  carrier := {z | z.2 ∈ Levi ℚ p ∧ z.1 ^ d * character p z.2 = 1}
  one_mem' := ⟨(Levi ℚ p).one_mem, by simp [character_one]⟩
  mul_mem' := by
    rintro ⟨c, g⟩ ⟨b, h⟩ ⟨hg, eg⟩ ⟨hh, eh⟩
    refine ⟨(Levi ℚ p).mul_mem hg hh, ?_⟩
    change (c * b) ^ d * character p (g * h) = 1
    change g ∈ Levi ℚ p at hg
    rw [mul_pow, character_mul hg, mul_mul_mul_comm]
    exact (congrArg₂ (· * ·) eg eh).trans (one_mul _)

variable [DecidableEq ι]

/-- The coefficient tensor is invariant under the twisted Levi over ℚ. -/
@[expose] def Fixed (d : ℕ) (p : Cell n → ℕ) {m : ℕ} (a : Word n m → ℚ) : Prop :=
  ∀ (c : ℚ) (g : GLs n ℚ), g ∈ Levi ℚ p → c ^ d * character p g = 1 →
    tmat (Fin m) (c • kron g) *ᵥ a = a

lemma exists_fixed [CharZero K] (hp : Scale w d p) {x : Tup n → K} (hx : Optimal x w) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Word n m → ℚ,
      Fixed d p a ∧ monos m x ⬝ᵥ (Rat.castHom K ∘ a) ≠ 0 := by
  let A (z : twists d p) := z.val.1 • kron z.val.2
  let f := Rat.castHom K
  let c (z : twists d p) := f z.val.1
  let g (z : twists d p) := mapG f z.val.2
  let y (z : twists d p) := c z • act x (g z)
  have trans (z : twists d p) : ∃ u, A u = (A z)ᵀ := by
    have ht : (z.val.1, trG z.val.2) ∈ twists d p :=
      ⟨trG_mem_Levi z.prop.1, by simpa only [character_trG] using z.prop.2⟩
    exact ⟨⟨_, ht⟩, rfl⟩
  have equiv (z u : twists d p) : y (z * u) = y z ᵥ* (A u).map f := by
    have e : (A u).map f = c u • kron (g u) := by
      unfold g
      rw [kron_mapG]
      ext
      exact map_mul f _ _
    rw [e, vecMul_smul]
    change f (_ * _) • act x (mapG f (_ * _)) = c u • act (c z • act x (g z)) (g u)
    rw [map_mul, map_mul, act_mul, act_smul, mul_comm, mul_smul]
  have hlim : NoZeroLimit K (Function.swap y) := by
    apply noZeroLimit_family hp hx g (fun z => mapG_mem_Levi z.prop.1 f) c
    intro z
    unfold c g
    rw [← map_character, ← map_pow, ← map_mul, z.prop.2, map_one]
  have ey : y 1 = x := by
    change f 1 • act x (mapG f 1) = x
    rw [map_one, map_one, act_one, one_smul]
  obtain ⟨m, hm, a, ha, hne⟩ := exists_invariant A trans y equiv hlim
  rw [ey] at hne
  exact ⟨m, hm, a, fun c g h k => ha ⟨(c, g), h, k⟩, hne⟩

theorem exists_fixed_int [CharZero K] (hp : Scale w d p)
    {x : Tup n → K} (hx : Optimal x w) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : Word n m → ℤ,
      Fixed d p (ivec ℚ a) ∧ monos m x ⬝ᵥ ivec K a ≠ 0 := by
  obtain ⟨m, hm, b, hb, hne⟩ := exists_fixed hp hx
  obtain ⟨D, hD, a, e⟩ := integer_multiple b
  have eK : ivec K a = (D : K) • (Rat.castHom K ∘ b) := by
    funext i
    simpa [ivec] using congrArg (Rat.castHom K) (e i)
  refine ⟨m, hm, a, ?_, ?_⟩
  · rw [show ivec ℚ a = (D : ℚ) • b from funext e]
    intro c g hg hc
    rw [mulVec_smul, hb c g hg hc]
  · rw [eK, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') hne

/-- Test invariance on diagonal matrices to constrain the counts
of each word in the support. -/
lemma Fixed.scale_counts (hp : Scale w d p)
    {m : ℕ} (hm : 0 < m) {a : Word n m → ℚ} (ha : Fixed d p a)
    {z : Word n m} (hz : a z ≠ 0) :
    Scale w m (counts z) := by
  refine ⟨hm, fun i => ?_⟩
  let c : ℚ := 2 ^ p i
  let u (j : Cell n) : ℚˣ := if j = i then Units.mk0 (2 ^ d) (by positivity) else 1
  have eu (f : Cell n → ℕ) : ∏ j, (u j).val ^ f j = ((2 : ℚ) ^ d) ^ f i := by
    simp [u, apply_ite Units.val, ite_pow]
  have hu : (c⁻¹) ^ d * character p (diagG u) = 1 := by
    rw [character_diagG, eu]
    unfold c
    rw [inv_pow, pow_right_comm, inv_mul_cancel₀ (by positivity)]
  have eq := congrFun (ha c⁻¹ (diagG u) (diagG_mem_Levi u) hu) z
  rw [tmat_smul, Fintype.card_fin, tmat_kron_diagG, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    mulVec_diagonal, eu, inv_pow, inv_mul_eq_iff_eq_mul₀ (by unfold c; positivity)] at eq
  unfold c at eq
  rw [← pow_mul, ← pow_mul] at eq
  have h := (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective (mul_right_cancel₀ hz eq)
  have := congrArg (Nat.cast (R := ℚ)) h
  rw [Nat.cast_mul, Nat.cast_mul, hp.cast, mul_assoc, mul_comm (w i)] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.pos.ne') this

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_InvariantTheory_TensorCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The tensor certificate

We prove `tensorPrinciple` using separation and the Levi invariant.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open OAI.LinearAlgebra.GeneralLinear Module Matrix
open OAI.NumberTheory.Transcendence.TPower

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {w : Weight n} {m d : ℕ} {p : Cell n → ℕ}
variable {K R S : Type} [Field K] [CommRing R] [CommRing S]

/-! ## Polynomial extension of invariance -/

section
variable [DecidableEq ι] {a : Word n m → ℤ}

def transport (a : Word n m → ℤ) (g : GLs n R) : Word n m → R :=
  tmat (Fin m) (kron g) *ᵥ ivec R a

lemma map_transport (f : R →+* S) (a : Word n m → ℤ) (g : GLs n R) (z : Word n m) :
    f (transport a g z) = transport a (mapG f g) z := by
  unfold transport
  have h : f ∘ ivec R a = ivec S a := funext fun z => map_intCast f (a z)
  rw [RingHom.map_mulVec, h, kron_mapG, tmat_map]

lemma Fixed.interpolate (ha : Fixed d p (ivec ℚ a))
    {J : Type} (f : MvPolynomial J ℚ →+* S) (g : GLs n (MvPolynomial J ℚ))
    (hg : g ∈ Levi _ p) (hc : character p g = 1) :
    transport a (mapG f g) = ivec S a := by
  funext z
  have : transport a g z = (a z : MvPolynomial J ℚ) := by
    apply MvPolynomial.funext
    intro x
    let e := MvPolynomial.eval x
    have h := ha 1 _ (mapG_mem_Levi hg e) (by rw [← map_character, hc]; simp)
    rw [one_smul] at h
    rw [map_transport, map_intCast]
    exact congrFun h z
  rw [← map_transport, this, map_intCast]
  rfl

end

/-! ## Upper triangular change of basis -/

def diagVals (g : GLs n R) (a : Cell n) : R := g a.1 a.2 a.2

def Tri (g : GLs n R) : Prop := ∀ i, g i ∈ par R id

omit [Fintype ι] in
lemma Tri.par {g : GLs n R} (hg : Tri g) (hw : Increasing w) :
    g ∈ Par R w :=
  fun i => mem_par.mpr fun _ _ h => mem_par.mp (hg i) ((hw i).reflect_lt h)

omit [Fintype ι] in
lemma Tri.unit {g : GLs n K} (hg : Tri g) (a : Cell n) :
    IsUnit (diagVals g a) := by
  have h := (g a.1).isUnit
  rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular (hg a.1), IsUnit.prod_iff] at h
  exact h _ (Finset.mem_univ a.2)

lemma generic_unipotent (p : Cell n → ℕ) :
    ∃ g ∈ Levi (MvPolynomial (Entries n) ℚ) p, character p g = 1 ∧
      ∀ i j k, slot p i j = slot p i k →
        g i j k = if j < k then MvPolynomial.X ⟨i, j, k⟩ else (1 : Mat (n i) (n i) _) j k := by
  let A : Matrices n (MvPolynomial (Entries n) ℚ) := fun i => of fun j k =>
    if j < k ∧ slot p i j = slot p i k then MvPolynomial.X ⟨i, j, k⟩
    else (1 : Mat (n i) (n i) _) j k
  have fits (i) : (Pattern.full _).Fits (A i) :=
    fun _ _ h => ite_eq_right fun h' => h h'.1
  let g := fun i => Matrix.GeneralLinearGroup.mk'' (A i) (by rw [(fits i).det]; exact isUnit_one)
  refine ⟨g, ?_, Finset.prod_eq_one ?_, ?_⟩
  · refine fun i => mem_levi.mpr fun j k h => ?_
    change A i j k = 0
    simp [A, h, ne_of_apply_ne _ h]
  · intro i _
    have upper : (A i).BlockTriangular id :=
      N_le_par monotone_id (show g i ∈ Gn.N _ _ from fits i)
    change charOne (slot p i) (A i) = 1
    simp [charOne_of_upper _ upper, (fits i).diag]
  · intro i j k h
    change A i j k = _
    simp [A, h]

variable [DecidableEq ι] {a : Word n m → ℤ}

/-- Replace upper triangular g, keeping its same-weight blocks, by a
Levi factor fixing a times a diagonal. -/
lemma Fixed.replace [CharZero K] (hp : Scale w d p) (ha : Fixed d p (ivec ℚ a))
    {g : GLs n K} (hg : Tri g) :
    ∃ h ∈ Levi K w, transport a h = ivec K a ∧
      ∃ u : Cell n → Kˣ, (∀ i, (u i).val = diagVals g i) ∧
        ∀ i j k, slot w i j = slot w i k → g i j k = (h * diagG u) i j k := by
  let u := fun i => (hg.unit i).unit
  obtain ⟨b, hb, hc, he⟩ := generic_unipotent p
  let f := MvPolynomial.eval₂Hom (Rat.castHom K)
    (fun z : Entries n => g z.1 z.2.1 z.2.2 / (u ⟨z.1, z.2.2⟩).val)
  refine ⟨mapG f b, mapG_mem_Levi (hp.levi_to_weight hb) f, ha.interpolate f b hb hc,
    u, fun _ => rfl, fun i j k hjk => ?_⟩
  rw [Pi.mul_apply, Units.val_mul, diagG, Gn.val_diag, mul_diagonal]
  change g i j k = f (b i j k) * (u ⟨i, k⟩).val
  rw [he i j k (hp.eq_iff.mpr hjk)]
  rcases lt_trichotomy j k with h|rfl|h
  · simp [h, f]
  · rw [ite_eq_right (lt_irrefl _), one_apply_eq, map_one, one_mul]
    rfl
  · rw [ite_eq_right h.not_gt, one_apply_ne h.ne', map_zero, zero_mul]
    exact mem_par.mp (hg i) h

def contract (a : Word n m → ℤ) (x : Tup n → R) : R :=
  monos m x ⬝ᵥ ivec R a

def WithCounts (a : Word n m → ℤ) (c : Cell n → ℕ) : Prop :=
  ∀ z, a z ≠ 0 → counts z = c

variable {c : Cell n → ℕ}

lemma contract_act (x : Tup n → R) (g : GLs n R) :
    contract a (act x g) = monos m x ⬝ᵥ transport a g := by
  rw [contract, transport, monos_act, dotProduct_mulVec]

lemma contract_diagG (hc : WithCounts a c) (x : Tup n → R) (u : Cell n → Rˣ) :
    contract a (act x (diagG u)) = contract a x * ∏ i, (u i).val ^ c i := by
  rw [contract_act, transport, tmat_kron_diagG, contract, dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mulVec_diagonal]
  by_cases hz : a z = 0
  · simp [ivec, hz]
  rw [hc z hz, mul_comm _ (ivec R a z), mul_assoc]

lemma Fixed.equivariant [CharZero K] (hp : Scale w d p) (ha : Fixed d p (ivec ℚ a))
    (hm : 0 < m) (hc : WithCounts a c)
    (hw : Increasing w) {x : Tup n → K} (hx : Feasible (Function.support x) w)
    {g : GLs n K} (hg : Tri g) :
    contract a (act x g) = contract a x * ∏ i, diagVals g i ^ c i := by
  obtain ⟨h, hh, htr, u, hu, he⟩ := ha.replace hp hg
  have hpar := Levi_le_Par ((Levi K w).mul_mem hh (diagG_mem_Levi u))
  trans contract a (act x (h * diagG u))
  · unfold contract dotProduct
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : a z = 0
    · simp [ivec, hz]
    have hscale := ha.scale_counts hp hm (show ivec ℚ a z ≠ 0 by simpa [ivec])
    rw [monos_act_congr_blocks (hg.par hw) hpar he hx hscale.cast]
  rw [act_mul, contract_diagG hc, contract_act, htr]
  simp [hu, contract]

structure GoodContract (x : Tup n → K) where
  m : ℕ
  positive : 0 < m
  a : Word n m → ℤ
  c : Cell n → ℕ
  counts_eq : WithCounts a c
  increasing : Increasing c
  total : ∀ i, ∑ j, slot c i j = m
  ne : contract a x ≠ 0
  equivariant : ∀ g : GLs n K, Tri g →
    contract a (act x g) = contract a x * ∏ i, diagVals g i ^ c i

lemma goodContract_exists [CharZero K] (hw : Increasing w)
    {x : Tup n → K} (hx : Optimal x w) : Nonempty (GoodContract x) := by
  obtain ⟨d, _, _, hp⟩ := hx.centered
  obtain ⟨m, hm, a, ha, hne⟩ := exists_fixed_int hp hx
  have scale (z : Word n m) (hz : a z ≠ 0) : Scale w m (counts z) :=
    ha.scale_counts hp hm (by simpa [ivec])
  obtain ⟨z, hz⟩ : ∃ z, a z ≠ 0 := by
    by_contra! hn
    exact hne (by simp [dotProduct, ivec, hn])
  have hc : WithCounts a (counts z) := fun b hb =>
    funext fun i =>
      Nat.cast_injective (R := ℚ) (((scale b hb).cast i).trans ((scale z hz).cast i).symm)
  exact ⟨⟨m, hm, a, counts z, hc, (scale z hz).increasing hw, counts_sum z, hne,
    fun _ => ha.equivariant hp hm hc hw hx.feasible⟩⟩

/-! ## Valuative estimates -/

lemma contract_mem (a : Word n m → ℤ) (O : ValuationSubring K)
    (x : Tup n → K) (r : K) (h : ∀ j, r * x j ∈ O) :
    r ^ m * contract a x ∈ O := by
  rw [contract, ← smul_eq_mul, ← smul_dotProduct, ← monos_smul, dotProduct]
  simp only [monos_apply, Pi.smul_apply, smul_eq_mul, ivec]
  exact sum_mem fun z _ => mul_mem (prod_mem fun _ _ => h _) (intCast_mem O _)

lemma GoodContract.bound {x : Tup n → K} (b : GoodContract x)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (y : Tup n → K) (d : Cell n → ℝ) (r : ℝ)
    (h : ∀ j, v (y j) ≤ r * wtProd d j) :
    v (contract b.a y) ≤ r ^ b.m * ∏ i, d i ^ b.c i := by
  let s := Finset.univ.filter fun z => b.a z ≠ 0
  have eq (y : Tup n → K) : ∑ z ∈ s, monos b.m y z * ivec K b.a z = contract b.a y :=
    Finset.sum_subset (Finset.subset_univ _) (by
      intro z _ hn; simp [s] at hn; simp [ivec, hn])
  have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
    b.ne (by rw [← eq, he, Finset.sum_empty])
  obtain ⟨z, hz, hle⟩ := hv.finset_image_add_of_nonempty
    (fun z => monos b.m y z * ivec K b.a z) hs
  rw [← eq]
  refine hle.trans ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right (v.nonneg _)
    (hv.apply_intCast_le_one)).trans ?_

  rw [monos_apply, map_prod]
  refine (Finset.prod_le_prod (fun _ _ => v.nonneg _) (fun _ _ => h _)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← monos_apply, monos_wtProd, b.counts_eq z (Finset.mem_filter.mp hz).2]

/-! ## Conclusion -/

variable {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {t : MultilinearMap K E K} (e : ∀ i, Basis (Fin (n i)) K (E i))

lemma GoodContract.change (b : GoodContract (coords e t))
    (f : ∀ i, Basis (Fin (n i)) K (E i)) (hf : ∀ i, Upper (e i) (f i)) :
    contract b.a (coords e t) *
      (∏ i, ∏ j, ((e i).repr (f i j) j) ^ slot b.c i j) =
      contract b.a (coords f t) := by
  rw [← act_coords e t f, b.equivariant _ (fun i => mem_par.mpr fun _ _ h => hf i _ _ h),
    Fintype.prod_sigma]
  rfl

def GoodContract.cert (b : GoodContract (coords e t)) : Certificate n t where
  basis := e
  w := slot b.c
  m := b.m
  m_pos := b.positive
  w_mono := b.increasing
  w_sum := b.total
  q := contract b.a (coords e t)
  q_ne := b.ne
  mem O f hf r h := by
    rw [mul_assoc, b.change e f hf]
    exact contract_mem _ _ _ _ h
  le v hv f hf d r h := by
    have eq := congrArg v (b.change e f hf)
    rw [map_mul] at eq
    simp only [map_prod, map_pow] at eq
    rw [eq]
    have := b.bound v hv (coords f t) (fun a => d a.1 a.2) r h
    rw [Fintype.prod_sigma] at this
    exact this

theorem tensorPrinciple : TensorPrinciple where
  exists_cert := by
    intro K ι _ _ _ E _ _ _ n hdim t ht
    classical
    let e := fun i => Module.finBasisOfFinrankEq K (E i) (hdim i)
    obtain ⟨w, hw, g, h⟩ := exists_optimal (coords_ne e ht)
    choose f hf using fun i => changeMatrix_surj (e i) (g i)
    rw [← funext hf, act_coords] at h
    obtain ⟨b⟩ := goodContract_exists hw h
    exact ⟨b.cert f⟩
  triangulate := triangulate

end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_QuotientSeminorm
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

open OAI.NumberTheory.Transcendence.Arith

namespace UltrametricSeminorm

instance instSystemSpot : Gauge.System (Spot K) K where
  abv := Spot.v
  IsArch _ := False
  nonarch s _ := s.hv
  mean _ := 0
  light _ := True

lemma isSeminorm (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) :
    Gauge.IsSeminorm (Spot.mk v hv) p where
  nonneg := p.nonneg
  smul := p.smul
  add_le _ _ := p.nonarch.add_le p.nonneg
  nonarch _ := p.nonarch

lemma Nondegenerate.isGauge {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (hv : IsNonarchimedean v) :
    Gauge.IsGauge (Spot.mk v hv) p :=
  ⟨p.isSeminorm hv, hp⟩

/-- Quotient seminorm along a surjective linear map. -/
def quotient (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) (f : E →ₗ[K] F)
    (hf : Function.Surjective f) : UltrametricSeminorm v F where
  toFun := Gauge.quotient p f
  nonneg' := ((p.isSeminorm hv).quotient hf).nonneg
  smul' := ((p.isSeminorm hv).quotient hf).smul
  add_le' := ((p.isSeminorm hv).quotient hf).nonarch id

section
variable (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v) (f : E →ₗ[K] F)
variable (hf : Function.Surjective f)

lemma quotient_le (x : E) : p.quotient hv f hf (f x) ≤ p x :=
  (p.isSeminorm hv).quotient_le f x

lemma le_quotient {y : F} {r : ℝ} (h : ∀ x, f x = y → r ≤ p x) :
    r ≤ p.quotient hv f hf y := Gauge.le_quotient hf h

lemma le_mul_quotient {y : F} {r c : ℝ} (hc : 0 ≤ c) (h : ∀ x, f x = y → r ≤ c * p x) :
    r ≤ c * p.quotient hv f hf y := Gauge.le_mul_quotient hf hc h

lemma quotient_eq_iInf (y : F) :
    p.quotient hv f hf y = ⨅ x : {x // f x = y}, p x := by
  have : Nonempty {x // f x = y} := by
    obtain ⟨x, hx⟩ := hf y
    exact ⟨⟨x, hx⟩⟩
  apply le_antisymm
  · exact le_ciInf fun x => by simpa only [x.property] using p.quotient_le hv f hf x
  · refine p.le_quotient _ _ _ fun x hx => ?_
    apply ciInf_le _ (⟨x, hx⟩ : {x // f x = y})
    exact ⟨0, Set.forall_mem_range.mpr fun _ => p.nonneg _⟩

end

namespace Nondegenerate

variable {p : UltrametricSeminorm v E} (hp : p.Nondegenerate)
include hp

lemma quotient (hv : IsNonarchimedean v) (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    (p.quotient hv f hf).Nondegenerate := ((hp.isGauge hv).quotient hf).bound

lemma exists_lift (hv : IsNonarchimedean v) (f : E →ₗ[K] F) (hf : Function.Surjective f)
    (y : F) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, f x = y ∧ p x ≤ Real.exp ε * p.quotient hv f hf y :=
  (hp.isGauge hv).exists_lift hf y hε

end Nondegenerate
end UltrametricSeminorm

/-- Quotient metric induced along a surjective linear map. -/
def AdelicMetric.quotient {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V} (m : AdelicMetric G E)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) : AdelicMetric G F :=
  fun v => (m v).quotient (G.nonarch v) f hf

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_Admissibility
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Admissibility of adelic metrics

The local bounds and determinant calculations integrate over the place space.
-/

section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}

namespace AdelicMetric.Good

variable {m : AdelicMetric G E}

lemma quotient [FiniteDimensional K E] (hm : m.Good)
    (f : E →ₗ[K] F) (hf : Function.Surjective f) :
    (m.quotient f hf).Good where
  measurable y := by
    apply G.aemeasurable_of_countable
    intro h
    have : Countable E := (finBasis K E).equivFun.injective.countable
    simp only [AdelicMetric.quotient, UltrametricSeminorm.quotient_eq_iInf]
    exact AEMeasurable.iInf fun x => hm.measurable x
  bounded y := by
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨r, hr, h⟩ := hm.bounded x
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv
    exact ((m v).quotient_le _ _ _ x).trans hv
  lower l := by
    obtain ⟨r, hr, h⟩ := hm.lower (l.comp f)
    refine ⟨r, hr, ?_⟩
    filter_upwards [h] with v hv y
    apply (m v).le_mul_quotient _ _ _ (Real.exp_pos _).le
    rintro x rfl
    exact hv x

open OAI.NumberTheory.Transcendence.Arith

end AdelicMetric.Good
end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_TangentMetric
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The tangent metric

Here we build the tangent metric, assuming the determinant bound. It tests
dlogs of units, or all dlogs if the step is zero. A priori, supremal
seminorms over an infinite family might not even be finite; determinant
control is used to get adelicity. We also check closure of unit balls
under Lie bracket.
-/

section
noncomputable section

open MeasureTheory Module KaehlerDifferential

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {V k K ι : Type} [MeasurableSpace V] [Field K] [Field k] [Algebra k K]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

lemma pair_dlog (d : Derivation k K K) (x : K) :
    pair d (dlog k x) = d x / x := by
  rw [dlog, map_smul, smul_eq_mul, pair_D, div_eq_inv_mul]

variable (k K) in
lemma differential_basis [CharZero K] [FiniteDimensional K (Derivation k K K)] :
    ∃ (I : Type) (_ : Fintype I) (t : I → K), AlgebraicIndependent k t ∧
      ∃ b : Basis I K Ω[K⁄k], ∀ i, b i = D k K (t i) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  let b := OAI.NumberTheory.Transcendence.Fields.kaehlerBasis hs
  have := finite_differentials k K
  have := b.linearIndependent.finite
  exact ⟨s, Fintype.ofFinite _, _, hs.1, b, OAI.NumberTheory.Transcendence.Fields.kaehlerBasis_apply hs⟩

/-! ## Denominator estimates -/

lemma lat_smul_mem {a : K} (ha : G.abs v a ≤ 1) {ω} (hω : ω ∈ G.lat k τ v) :
    a • ω ∈ G.lat k τ v :=
  (G.lat k τ v).smul_mem (⟨a, ha⟩ : G.localO v) hω

lemma lat_mem_D {x : K} (hx : G.abs v x ≤ 1) :
    D k K x ∈ G.lat k τ v := by
  have unit (y : K) (hy : G.abs v y = 1) : D k K y ∈ G.lat k τ v := by
    rw [← self_smul_dlog]
    exact lat_smul_mem hy.le (lat_mem (.inr hy))
  rcases hx.eq_or_lt with h|h
  · exact unit x h
  · have h1 : G.abs v (1 + x) = 1 := by
      rw [(G.nonarch v).add_eq_left_of_lt (by rwa [map_one]), map_one]
    simpa using unit (1+x) h1

/-- After columnwise scaling of adelically bounded cost, basis
differentials belong to the lattice everywhere. -/
lemma scale_basis (G : GloballyValuedField K V) (τ : V → ℝ) [Fintype ι]
    (b : Basis ι K Ω[K⁄k]) {t : ι → K}
    (hb : ∀ i, b i = D k K (t i)) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ v i, ∃ a : K, Real.exp (-g v) ≤ G.abs v a ∧
        G.abs v a ≤ 1 ∧ a • b i ∈ G.lat k τ v := by
  obtain ⟨r, hr, hm⟩ := G.log_majorant t
  refine ⟨fun v => r v + r v, hr.add hr, fun v i => ?_⟩
  dsimp only
  rcases le_or_gt (G.abs v (t i)) 1 with h | h
  · refine ⟨1, ?_, (map_one _).le, ?_⟩
    · rw [map_one, Real.exp_le_one_iff, neg_nonpos]
      exact add_nonneg (hm v).1 (hm v).1
    rw [one_smul, hb]
    exact lat_mem_D h
  · have hi := inv_le_one_of_one_le₀ h.le
    refine ⟨-((t i)⁻¹ ^ 2), ?_, ?_, ?_⟩
    · rw [Real.exp_neg, Real.exp_add, AbsoluteValue.map_neg, map_pow, map_inv₀, inv_pow, sq]
      have hp := zero_lt_one.trans h
      exact inv_anti₀ (mul_pos hp hp) (mul_self_le_mul_self hp.le ((hm v).2 i))
    · rw [AbsoluteValue.map_neg, map_pow, map_inv₀]
      exact pow_le_one₀ (by positivity) hi
    · rw [hb, ← Derivation.leibniz_inv]
      exact lat_mem_D (by rwa [map_inv₀])

lemma DetBound.lat_coord [Fintype ι] (h : G.DetBound k τ)
    {t : ι → K} (ht : AlgebraicIndependent k t)
    (b : Basis ι K Ω[K⁄k]) (hb : ∀ i, b i = D k K (t i)) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ᵐ v ∂G.μ, ∀ ω ∈ G.lat k τ v, ∀ i, G.abs v (b.repr ω i) ≤ Real.exp (g v) := by
  classical
  obtain ⟨f, hf, -, hdet⟩ := h ht b LinearMap.id Function.injective_id hb
  obtain ⟨r, hr, hs⟩ := G.scale_basis τ b hb
  refine ⟨fun v => f v - Fintype.card ι * (-r v), hf.sub (hr.neg.const_mul _), ?_⟩
  filter_upwards [hdet] with v hv ω hω i
  choose a hlo hup ha using hs v
  have hh := hv (fun j => a j • Function.update (⇑b) i ω j) (fun j => by
    rw [Function.update_apply]
    split
    · exact lat_smul_mem (hup j) hω
    · exact ha j)
  rw [b.det.map_smul_univ, OAI.NumberTheory.Transcendence.Arith.Gauge.det_update, smul_eq_mul, map_mul,
    map_prod] at hh
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), Real.exp_nat_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ((G.abs v).nonneg _)) hh
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Real.exp_nonneg _) (fun j _ => hlo j)

lemma DetBound.lat_eval [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) (d : Derivation k K K) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ᵐ v ∂G.μ, ∀ ω ∈ G.lat k τ v, G.abs v (pair d ω) ≤ Real.exp (g v) := by
  obtain ⟨_, _, _, ht, b, hb⟩ := differential_basis k K
  obtain ⟨f, hf, hw⟩ := h.lat_coord ht b hb
  obtain ⟨r, hr, hd⟩ := G.log_majorant (fun i => pair d (b i))
  refine ⟨fun v => f v + r v, hf.add hr, ?_⟩
  filter_upwards [hw] with v hv ω hω
  rw [Real.exp_add]
  exact pair_bound b d ω (Real.exp_nonneg _) (Real.exp_nonneg _) (hd v).2 (hv _ hω)

/-! ## Polar seminorm -/

/-- `p` tests exactly against our differential lattice. -/
def IsPolar (G : GloballyValuedField K V) (τ : V → ℝ) (v : V) (p : UltrametricSeminorm (G.abs v) (Derivation k K K)) : Prop :=
  ∀ d c, p d ≤ c ↔ ∀ ω ∈ G.lat k τ v, G.abs v (pair d ω) ≤ c

lemma exists_polar
    (h : ∀ d : Derivation k K K, ∃ c, ∀ ω ∈ G.lat k τ v, G.abs v (pair d ω) ≤ c) :
    ∃ p : UltrametricSeminorm (G.abs v) (Derivation k K K), G.IsPolar τ v p := by
  let q (d : Derivation k K K) (ω : G.lat k τ v) := G.abs v (pair d ω)
  have hb d : BddAbove (Set.range (q d)) := by
    obtain ⟨c, hc⟩ := h d
    exact ⟨c, Set.forall_mem_range.mpr fun ω => hc _ ω.property⟩
  refine ⟨⟨fun d => iSup (q d), ?_, ?_, ?_⟩, ?_⟩
  · exact fun _ => Real.iSup_nonneg fun _ => (G.abs v).nonneg _
  · intro d e
    refine ciSup_le fun ω => ?_
    unfold q
    rw [map_add, LinearMap.add_apply]
    exact (G.nonarch v _ _).trans (max_le_max (le_ciSup (hb d) ω) (le_ciSup (hb e) ω))
  · intro a d
    rw [Real.mul_iSup_of_nonneg ((G.abs v).nonneg _)]
    refine iSup_congr fun ω => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul]
  · exact fun d c => (ciSup_le_iff (hb d)).trans Subtype.forall

variable {p : UltrametricSeminorm (G.abs v) (Derivation k K K)}

variable {m : AdelicMetric G (Derivation k K K)}

/-! ## Regularity -/

lemma IsPolar.preserve (hp : G.IsPolar τ v p) (d : Derivation k K K) (hd : p d ≤ 1)
    (x : K) (hx : G.abs v x ≤ 1) : G.abs v (d x) ≤ 1 := by
  rw [← pair_D]
  exact (hp d 1).mp hd _ (lat_mem_D hx)

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_TangentSlopeBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open MeasureTheory Module KaehlerDifferential
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {V k K ι J U : Type} [MeasurableSpace V] [Field k] [Field K] [Algebra k K]
  [Fintype ι] [AddCommGroup U] [Module K U]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

/-- Approximate a bounded lattice from inside by a finite free one. -/
lemma exists_close_basis [DecidableEq ι] (L : Submodule (G.localO v) U)
    (b : Basis ι K U) {C : ℝ}
    (h : ∀ w : ι → U, (∀ i, w i ∈ L) → G.abs v (b.det w) ≤ C)
    (b₀ : Basis ι K U) (h₀ : ∀ i, b₀ i ∈ L)
    {c : ℝ} (hc : 1 < c) :
    ∃ a : Basis ι K U, (∀ i, a i ∈ L) ∧ ∀ x ∈ L, ∀ i, G.abs v (a.repr x i) ≤ c := by
  let S := (fun w => G.abs v (b.det w)) '' {w : ι → U | ∀ i, w i ∈ L}
  have hb : BddAbove S := ⟨C, Set.forall_mem_image.mpr h⟩
  have mem : G.abs v (b.det b₀) ∈ S := ⟨b₀, h₀, rfl⟩
  have pos : 0 < sSup S :=
    ((G.abs v).pos (b.isUnit_det b₀).ne_zero).trans_le (le_csSup hb mem)
  obtain ⟨_, ⟨w, hw, rfl⟩, hi⟩ :=
    exists_lt_of_lt_csSup ⟨_, mem⟩ (div_lt_self pos hc)
  have pc := zero_lt_one.trans hc
  have pa := (div_pos pos pc).trans hi
  obtain ⟨a, rfl⟩ := Gauge.exists_basis_det b ((map_ne_zero _).mp pa.ne')
  refine ⟨a, hw, fun x hx i => ?_⟩
  exact le_of_mul_le_mul_left ((cramer_bound L b (fun _ h => le_csSup hb ⟨_, h, rfl⟩)
    a hw hx i).trans ((div_lt_iff₀ pc).mp hi).le) pa

lemma DetBound.ae_close_basis [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) :
    ∀ᵐ v ∂G.μ, ∀ c : ℝ, 1 < c →
      ∃ (J : Type) (_ : Fintype J) (a : Basis J K Ω[K⁄k]),
        (∀ j, a j ∈ G.lat k τ v) ∧
        ∀ ω ∈ G.lat k τ v, ∀ j, G.abs v (a.repr ω j) ≤ c := by
  classical
  obtain ⟨J, hJ, _, ht, b, hb⟩ := differential_basis k K
  obtain ⟨_, -, -, hd⟩ := h ht b LinearMap.id Function.injective_id hb
  obtain ⟨_, -, hs⟩ := G.scale_basis τ b hb
  filter_upwards [hd] with v hv c hc
  choose x hx _ hm using hs v
  have hu (j : J) : IsUnit (x j) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero _).mp ((Real.exp_pos _).trans_le (hx j)).ne')
  exact ⟨J, hJ, exists_close_basis _ b hv (b.isUnitSMul hu)
    (fun j => by rw [Basis.isUnitSMul_apply]; exact hm j) hc⟩

lemma quotient_det_estimate [DecidableEq ι] [Fintype J]
    (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    {p : UltrametricSeminorm (G.abs v) (Derivation k K K)} (hp : G.IsPolar τ v p)
    (b : Basis ι K U) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w : ι → U, (∀ i, f (w i) ∈ G.lat k τ v) → G.abs v (b.det w) ≤ C)
    (a : Basis J K Ω[K⁄k]) (ha : ∀ j, a j ∈ G.lat k τ v)
    {c : ℝ} (hc : ∀ ω ∈ G.lat k τ v, ∀ j, G.abs v (a.repr ω j) ≤ c) :
    (p.quotient (G.nonarch v) (project f) (project_onto hf)).det b.dualBasis ≤
      C * c ^ Fintype.card ι := by
  let q := p.quotient (G.nonarch v) (project f) (project_onto hf)
  let test := a.equivFun.toLinearMap.comp f
  have hi : Function.Injective test := a.equivFun.injective.comp hf
  -- Select a pivot basis e of U: integral combinations of the a,
  -- dual basis lifted from the a-coordinates.
  obtain ⟨e, piv, small⟩ := Gauge.exists_pivot_small (G.abs v) b hi
  have mem i : f (e i) ∈ G.lat k τ v := by
    rw [← a.sum_repr (f (e i))]
    exact Submodule.sum_mem _ fun j _ => lat_smul_mem (small i j) (ha j)
  have norm i : q (e.dualBasis i) ≤ c := by
    obtain ⟨j, hj⟩ := piv i
    obtain ⟨d, hd⟩ := (pair (k := k)).surjective (a.coord j)
    have eq : project f d = e.dualBasis i := by
      ext x
      change pair d (f x) = _
      rw [hd, Basis.dualBasis_apply]
      exact hj x
    rw [← eq]
    refine (p.quotient_le _ _ _ d).trans ((hp d _).mpr fun ω hω => ?_)
    rw [hd]
    exact hc ω hω j
  refine (q.det_le b.dualBasis e.dualBasis).trans ?_
  rw [dualBasis_det, ← Finset.card_univ, ← Finset.prod_const]
  exact mul_le_mul (h e mem)
    (Finset.prod_le_prod (fun _ _ => q.nonneg _) (fun i _ => norm i))
    (Finset.prod_nonneg (fun _ _ => q.nonneg _)) hC

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Slope_TensorSlopeBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slope inequality by a InvariantTheory certificate and flags

The certificate gives full flags on each factor and monotone weights.
We split each flag triangularly at a place using near-optimal quotient lifts.
Taking the local limit yields a bound on the invariant by a power of the multilinear norm
times a product of powers of norms of the graded lines. Integrating kills
the invariant by the product formula; weighted sums of degrees are controlled
by summation by parts along each flag and the lower bounds on quotient slopes.
-/

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry
namespace Flag

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}

variable {n : ℕ} (b : Basis (Fin n) K E)

variable (m : AdelicMetric G E)

def line (i : Fin n) : AdelicMetric G K :=
  (m.sub (cut b (i.val + 1))).quotient (proj b i) (proj_surj b i)

def cost (i : Fin n) (v : V) : ℝ := Real.log (line b m i v 1)

lemma adapted {v : V} (hm : (m v).Nondegenerate) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis (Fin n) K E,
      InvariantTheory.Upper b a ∧ (∀ i, b.repr (a i) i = 1) ∧
      ∀ i, m v (a i) ≤ Real.exp (ε + cost b m i v) := by
  have step (i : Fin n) :
      ∃ x : E, (∀ j, i < j → b.repr x j = 0) ∧ b.repr x i = 1 ∧
        m v x ≤ Real.exp (ε + cost b m i v) := by
    have h : (m.sub (cut b (i.val + 1)) v).Nondegenerate :=
      hm.comp _ (Submodule.injective_subtype _)
    have hpos : 0 < line b m i v 1 :=
      (h.quotient (G.nonarch v) _ (proj_surj b i)).pos one_ne_zero
    obtain ⟨x, hx, hle⟩ := h.exists_lift (G.nonarch v) _ (proj_surj b i) 1 hε
    refine ⟨x, x.2, hx, ?_⟩
    rw [Real.exp_add, cost, Real.exp_log hpos]
    exact hle
  choose x hx diag hle using step
  have hd : b.det x = 1 := by
    have ht : (b.toMatrix x).BlockTriangular id := fun _ _ h => hx _ _ h
    rw [Basis.det_apply, Matrix.det_of_isUpperTriangular ht]
    simp [Basis.toMatrix_apply, diag]
  obtain ⟨li, sp⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (by rw [hd]; exact one_ne_zero))
  refine ⟨Basis.mk li sp.ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨hx, diag, hle⟩

variable [FiniteDimensional K E]

lemma good_line (hm : m.Good) (i : Fin n) : (line b m i).Good :=
  (hm.sub _).quotient _ _

lemma integrable (hm : m.Good) (i : Fin n) :
    Integrable (cost b m i) G.μ :=
  (good_line b m hm i).integrable _

end Flag

open Filter Topology

/-- The pointwise (local) estimate for the invariant. -/
lemma local_estimate
    {K : Type} [Field K] {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
    {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {n : ι → ℕ} {t : MultilinearMap K E K}
    (c : InvariantTheory.Certificate n t) (m : ∀ i, AdelicMetric G (E i))
    (v : V) (g : ℝ)
    (hm : ∀ i, (m i v).Nondegenerate)
    (hg : ∀ x, G.abs v (t x) ≤ Real.exp g * ∏ i, m i v (x i)) :
    Real.log (G.abs v c.q) ≤
      c.m * g + ∑ i, ∑ j, c.w i j * Flag.cost (c.basis i) (m i) j v := by
  let f i j := Flag.cost (c.basis i) (m i) j v
  let R (ε : ℝ) := c.m * g + ∑ i, ∑ j, c.w i j * (ε + f i j)
  have hR : Continuous R := by unfold R; fun_prop
  suffices Real.log (G.abs v c.q) ≤ R 0 by simpa [R, f]
  apply ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((hR.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  choose a upper diag hle using fun i =>
    Flag.adapted (c.basis i) (m i) (hm i) (show 0 < ε from hε)
  apply (Real.log_le_iff_le_exp ((G.abs v).pos c.q_ne)).mpr
  have h := c.le (G.abs v) (G.nonarch v) a upper
    (fun i j => Real.exp (ε + f i j)) (Real.exp g)
    (fun j => (hg _).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun _ _ => (m _ v).nonneg _) (fun _ _ => hle _ _))
      (Real.exp_pos _).le))
  unfold R
  rw [Real.exp_add]
  simpa [diag, Real.exp_sum, Real.exp_nat_mul] using h

end OAI.NumberTheory.Vojta.Geometry
end
end


